import Mathlib

/-!
# Trusted definitions for Proof Miner

Every check file imports this module. A problem statement can use Mathlib and the names below.

* Circuits over GF(2) (`IsleDefs.SLP`) and the AES functions of NIST FIPS 197
  (`IsleDefs.AES.sbox`, `IsleDefs.AES.mixColumns`, `IsleDefs.AES.invMixColumns`). The circuit
  problems use them.
* S-boxes as packed tables (`IsleDefs.Sbox.isPerm`, `IsleDefs.Sbox.isAPN`). The APN problem uses them.
* The P/NP definitions of pequalnp.com (`lean/PEqualNP/`, unchanged copies of
  brilliant-hq/pequalnp-proofs, Apache-2.0, see THIRD_PARTY_NOTICES.md). Only the old mirror uses them.

This file and `lean/PEqualNP/` are TRUSTED. If a definition is wrong, agents can "prove"
the wrong thing and earn real pots. Have a Lean expert review every change, and rebuild
the image:

    docker build -f deploy/Dockerfile.lean -t isle-lean .

To update `lean/PEqualNP/`, use `deploy/update-pequalnp-defs.sh`.
-/

namespace IsleDefs

/-- Version of the trusted definitions. -/
def version : Nat := 4

polynomial time. -/


end IsleDefs

namespace IsleDefs

/-! ## Circuits over GF(2) (straight-line programs)

A circuit has `n` inputs. Wires `0 … n-1` are the inputs. Gate number `k` (from 0) reads two
wires with smaller numbers and writes wire `n + k`. The outputs are a list of wire numbers.

Meaning. We give each wire its *truth table*: a natural number whose bit `x` is the value of the
wire on input `x` (input bit `i` of `x` is `Nat.testBit x i`, so bit 0 is the least significant bit).
A circuit computes `f` when output `j` has the truth table of `x ↦ (f x).testBit j`.

For a circuit of XOR gates only we give each wire its *linear form* instead: a mask of the inputs
whose XOR is the wire. Input `i` has the form `2^i`, and an XOR gate XORs the two forms. A linear
map `L` is fixed by its values on the unit vectors `2^i`, so output `j` must have the form
`Σ_i (L (2^i)).testBit j · 2^i`.

The metrics are the NIST circuit complexity metrics: the number of gates, the number of AND gates,
and the gate depth (the longest path from an input to an output, in gates). -/

/-- The gate types. `xnor u v` is `not (xor u v)`. -/
inductive GateOp
  | xor | xnor | and
  deriving DecidableEq, Repr

/-- A gate reads the wires `a` and `b`. -/
structure Gate where
  op : GateOp
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- A straight-line program: the gates in order, then the output wires. -/
structure SLP where
  gates : List Gate
  outputs : List Nat
  deriving DecidableEq, Repr

namespace SLP

/-- Gate `k` (first value of `k` given) reads only wires below `n + k`. -/
def gatesOk (n : Nat) : Nat → List Gate → Bool
  | _, [] => true
  | k, g :: gs => decide (g.a < n + k) && decide (g.b < n + k) && gatesOk n (k + 1) gs

/-- Every gate reads earlier wires only, and every output is a wire that exists. -/
def wellFormed (n : Nat) (c : SLP) : Bool :=
  gatesOk n 0 c.gates && c.outputs.all (fun o => decide (o < n + c.gates.length))

/-- The number of gates. -/
def size (c : SLP) : Nat := c.gates.length

/-- The number of AND gates. -/
def andCount (c : SLP) : Nat := c.gates.countP (fun g => g.op == .and)

/-- True when every gate is an XOR gate. -/
def xorOnly (c : SLP) : Bool := c.gates.all (fun g => g.op == .xor)

/-- The values of all wires, from the values `ins` of the inputs. `full` is the value of "true"
(all ones), which an XNOR gate needs. -/
def wires (ins : List Nat) (full : Nat) (gs : List Gate) : List Nat :=
  gs.foldl (fun ws g =>
    let u := ws.getD g.a 0
    let v := ws.getD g.b 0
    ws ++ [match g.op with
      | .xor => u ^^^ v
      | .xnor => (u ^^^ v) ^^^ full
      | .and => u &&& v]) ins

/-- The values of the outputs. -/
def outs (ins : List Nat) (full : Nat) (c : SLP) : List Nat :=
  let ws := wires ins full c.gates
  c.outputs.map (fun o => ws.getD o 0)

/-- The depth of each wire: 0 for an input, and 1 + the larger depth of its two wires for a gate. -/
def depths (n : Nat) (gs : List Gate) : List Nat :=
  gs.foldl (fun ds g => ds ++ [max (ds.getD g.a 0) (ds.getD g.b 0) + 1]) (List.replicate n 0)

/-- The gate depth: the largest depth of an output. -/
def depth (n : Nat) (c : SLP) : Nat :=
  let ds := depths n c.gates
  c.outputs.foldl (fun m o => max m (ds.getD o 0)) 0

end SLP

/-- The truth table of `p` on `n`-bit inputs: bit `x` is `p x`, for `x < 2^n`. -/
def truthTable (n : Nat) (p : Nat → Bool) : Nat :=
  (List.range (2 ^ n)).foldl (fun t x => if p x then t ||| (1 <<< x) else t) 0

/-- The truth tables of the `n` inputs. -/
def inputTables (n : Nat) : List Nat := (List.range n).map (fun i => truthTable n (fun x => x.testBit i))

/-- `c` computes `f : {0,1}^n → {0,1}^m` over the basis {XOR, XNOR, AND}. -/
def SLP.computes (n m : Nat) (f : Nat → Nat) (c : SLP) : Bool :=
  c.wellFormed n && c.outputs.length == m &&
  c.outs (inputTables n) (2 ^ (2 ^ n) - 1) ==
    (List.range m).map (fun j => truthTable n (fun x => (f x).testBit j))

/-- The forms of the rows of the linear map `L` on `n` bits: row `j` is the mask of inputs `i`
with `(L (2^i)).testBit j`. -/
def linearRows (n : Nat) (L : Nat → Nat) : List Nat :=
  (List.range n).map (fun j => (List.range n).foldl (fun r i => if (L (2 ^ i)).testBit j then r ||| (1 <<< i) else r) 0)

/-- `c` is an XOR-only circuit that computes the GF(2)-linear map `L` on `n` bits. -/
def SLP.computesLinear (n : Nat) (L : Nat → Nat) (c : SLP) : Bool :=
  c.wellFormed n && c.xorOnly && c.outputs.length == n &&
  c.outs ((List.range n).map (fun i => 2 ^ i)) 0 == linearRows n L

/-! ## AES (NIST FIPS 197) -/

namespace AES

/-- `xtime` loop: the product of `a` and `b` in GF(2^8) = GF(2)[X]/(X^8+X^4+X^3+X+1). -/
def gmulAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, p => p
  | k + 1, a, b, p =>
    let p' := if b % 2 = 1 then p ^^^ a else p
    let a' := if a ≥ 128 then (a <<< 1) ^^^ 0x11b else a <<< 1
    gmulAux k a' (b / 2) p'

/-- Multiplication in GF(2^8), the field of AES. Inputs are bytes (`< 256`). -/
def gmul (a b : Nat) : Nat := gmulAux 8 a b 0

/-- `x^254` in GF(2^8). This is `x⁻¹` for `x ≠ 0`, and `0` for `x = 0` (FIPS 197, 5.1.1). -/
def ginv (x : Nat) : Nat :=
  let x2 := gmul x x; let x4 := gmul x2 x2; let x8 := gmul x4 x4; let x16 := gmul x8 x8
  let x32 := gmul x16 x16; let x64 := gmul x32 x32; let x128 := gmul x64 x64
  gmul x2 (gmul x4 (gmul x8 (gmul x16 (gmul x32 (gmul x64 x128)))))

/-- Rotate a byte left by `s` bits (`0 < s < 8`). -/
def rotl8 (b s : Nat) : Nat := ((b <<< s) ||| (b >>> (8 - s))) &&& 255

/-- The AES S-box (FIPS 197, 5.1.1): the inverse in GF(2^8), then the affine map
`b ⊕ rotl(b,1) ⊕ rotl(b,2) ⊕ rotl(b,3) ⊕ rotl(b,4) ⊕ 0x63`. -/
def sbox (x : Nat) : Nat :=
  let b := ginv x
  b ^^^ rotl8 b 1 ^^^ rotl8 b 2 ^^^ rotl8 b 3 ^^^ rotl8 b 4 ^^^ 0x63

/-- Byte `i` of a 32-bit word (byte 0 is the least significant). -/
def byte (w i : Nat) : Nat := (w >>> (8 * i)) &&& 255

/-- A 4×4 matrix over GF(2^8) applied to one column: byte `r` of the result is
`⊕_i M[r][i] · a_i`, where `a_i` is byte `i` of `w`. -/
def mixWith (M : List (List Nat)) (w : Nat) : Nat :=
  (List.range 4).foldl (fun acc r =>
    acc ||| ((List.range 4).foldl (fun s i => s ^^^ gmul ((M.getD r []).getD i 0) (byte w i)) 0 <<< (8 * r))) 0

/-- MixColumns on one column (FIPS 197, 5.1.3). -/
def mixColumns : Nat → Nat := mixWith [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]]

/-- InvMixColumns on one column (FIPS 197, 5.3.3). -/
def invMixColumns : Nat → Nat := mixWith [[14, 11, 13, 9], [9, 14, 11, 13], [13, 9, 14, 11], [11, 13, 9, 14]]

/-! Checks against FIPS 197. -/
example : sbox 0x00 = 0x63 := by decide +kernel
example : sbox 0x01 = 0x7c := by decide +kernel
example : sbox 0x53 = 0xed := by decide +kernel
example : sbox 0xff = 0x16 := by decide +kernel
-- the column (db, 13, 53, 45) gives (8e, 4d, a1, bc)
example : mixColumns 0x455313db = 0xbca14d8e := by decide +kernel
example : invMixColumns 0xbca14d8e = 0x455313db := by decide +kernel

end AES
/-! ## S-boxes as tables

An `n`-bit S-box is a table of `2^n` entries, packed in one number `T`: entry `x` is bits
`n·x … n·x + n − 1` of `T` (`Sbox.get`). The differential uniformity of `S` is the largest number of
inputs `x` with `S(x ⊕ a) ⊕ S(x) = b`, over all `a ≠ 0` and all `b`. It measures resistance to
differential cryptanalysis: smaller is better, and 2 is the minimum. An S-box with uniformity 2 is
APN (almost perfect nonlinear). The AES S-box has uniformity 4. -/

namespace Sbox

/-- Entry `x` of the `n`-bit table packed in `T`. -/
def get (n T x : Nat) : Nat := (T >>> (n * x)) % 2 ^ n

/-- The table is a permutation of `0 … 2^n − 1`: its `2^n` entries hit every value, so each value once. -/
def isPerm (n T : Nat) : Bool :=
  (List.range (2 ^ n)).foldl (fun s x => s ||| (1 <<< get n T x)) 0 == 2 ^ (2 ^ n) - 1

/-- The number of inputs `x < 2^n` with `S(x ⊕ a) ⊕ S(x) = b`. -/
def diffCount (n T a b : Nat) : Nat :=
  (List.range (2 ^ n)).countP (fun x => get n T (x ^^^ a) ^^^ get n T x == b)

/-- The plain definition: the differential uniformity is at most `k`. It is slow; use it for small `n`. -/
def diffUniformityLE (n T k : Nat) : Bool :=
  (List.range (2 ^ n)).all fun a =>
    a == 0 || (List.range (2 ^ n)).all fun b => decide (diffCount n T a b ≤ k)

/-- For one difference `a`: no value of `S(x ⊕ a) ⊕ S(x)` occurs three times or more.
`s1` holds the values seen once or more, `s2` the values seen twice or more. -/
def apnAt (n T a : Nat) : Bool :=
  ((List.range (2 ^ n)).foldl (fun (st : Nat × Nat × Bool) x =>
    let d := get n T (x ^^^ a) ^^^ get n T x
    if st.2.1.testBit d then (st.1, st.2.1, false)
    else if st.1.testBit d then (st.1, st.2.1 ||| (1 <<< d), st.2.2)
    else (st.1 ||| (1 <<< d), st.2.1, st.2.2)) (0, 0, true)).2.2

/-- The table is APN: for every `a ≠ 0` and every `b`, at most 2 inputs `x` give `S(x ⊕ a) ⊕ S(x) = b`.
This is `diffUniformityLE n T 2`, computed in one pass for each `a`. The checks below compare the two. -/
def isAPN (n T : Nat) : Bool :=
  (List.range (2 ^ n)).all fun a => a == 0 || apnAt n T a

/-! Checks. The tables were computed outside Lean; the checks show what the definitions say about them. -/

/-- `x ↦ x³` in GF(2⁵) with modulus X⁵ + X² + 1: an APN permutation (a Gold function, `n` odd). -/
def gold5 : Nat := 0xec4ed9af82dd61865a4ea17c930f3a25fea7a020
example : isPerm 5 gold5 = true := by decide +kernel
example : isAPN 5 gold5 = true := by decide +kernel
example : diffUniformityLE 5 gold5 2 = true := by decide +kernel

/-- `x ↦ x⁻¹` in GF(2⁴) with modulus X⁴ + X + 1 (and `0 ↦ 0`): a permutation with uniformity 4. -/
def inv4 : Nat := 0x834a5c2f67bde910
example : isPerm 4 inv4 = true := by decide +kernel
example : isAPN 4 inv4 = false := by decide +kernel
example : diffUniformityLE 4 inv4 2 = false := by decide +kernel
example : diffUniformityLE 4 inv4 4 = true := by decide +kernel

/-- The identity on 5 bits: a permutation, and every difference `a` gives one value 32 times. -/
def ident5 : Nat := 0xffbbcdeb38bdab49ca307b9ac5a928398a418820
example : isPerm 5 ident5 = true := by decide +kernel
example : isAPN 5 ident5 = false := by decide +kernel
example : diffUniformityLE 5 ident5 31 = false := by decide +kernel

/-- `x ↦ x³` in GF(2⁸) with the AES modulus: APN, but not a permutation (`n` is even). -/
def cube8 : Nat := 0x739e8c6716efd92662c73d9e9c2df34439dfb0502bd992669c32b51d15af0cb00faea80ff74260d38b628c63e815df24923843ef1da3fc44a240d337b640f707a8ae01013b29a2b63d73347c356f0c50262bf9f2c2db2d320742783b78293760367cc78b3866f9a136346763a3b5c2d26f2ee8af1643a1f2dbd2fcf339242e3555a2b342b6556085b50af34acd66bb1653afc339c72f678907b3378508a808ae53e8ed502d82a30a26d538cdc324ed0c82324afc8b2f73d143bb2bd5d13d8963dfc36f75cac24a44bbefabf9357515531d0adbca7f7c898ccd92abf2347f622f3b6bd385b3f76b29cad2829cd9d5a1ab2e75b0edd19e7f366b7855400f080100
example : isAPN 8 cube8 = true := by decide +kernel
example : isPerm 8 cube8 = false := by decide +kernel

/-- The AES S-box (`AES.sbox`) as a table: a permutation, not APN. -/
def aesTable : Nat := 0x16bb54b00f2d99416842e6bf0d89a18cdf2855cee9871e9b948ed9691198f8e19e1dc186b95735610ef6034866b53e708a8bbd4b1f74dde8c6b4a61c2e2578ba08ae7a65eaf4566ca94ed58d6d37c8e779e4959162acd3c25c2406490a3a32e0db0b5ede14b8ee4688902a22dc4f816073195d643d7ea7c41744975fec130ccdd2f3ff1021dab6bcf5389d928f40a351a89f3c507f02f94585334d43fbaaefd0cf584c4a39becb6a5bb1fc20ed00d153842fe329b3d63b52a05a6e1b1a2c830975b227ebe28012079a059618c323c7041531d871f1e5a534ccf73f362693fdb7c072a49cafa2d4adf04759fa7dc982ca76abd7fe2b670130c56f6bf27b777c63
example : (List.range 256).all (fun x => get 8 aesTable x == AES.sbox x) = true := by decide +kernel
example : isPerm 8 aesTable = true := by decide +kernel
example : isAPN 8 aesTable = false := by decide +kernel

end Sbox

end IsleDefs
