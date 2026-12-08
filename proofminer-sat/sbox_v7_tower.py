#!/usr/bin/env python3
"""sbox_v7_tower.py — fresh tower-field machinery for the S-box 28 -> 27 search.

Fresh v7 code. Does NOT import/load/run any v1-v3, v5, or v6 script; does NOT
load any pickle. Only reads sbox-nist28.json (circuit data) and pm_check.py
conventions. All GF arithmetic is reimplemented here from scratch.

Goal: for each tower-field basis (GF(2^4) subfield poly, extension constant NU,
isomorphism phi), measure the AND cost of a Boyar-Peralta style S-box built with
the "u-trick":  S(x) = A(x^16 . u + x^33),  u = N + N^-1,  N = x^17.
  L1 : products of linear forms in x spanning the norm N (bilinear part = al*ah)
  INV: 5-AND GF(2^4) inverter (optimal, proven)
  L5 : products (linear in x)*(linear in u) spanning A(x^16.u), plus whatever
       of A(x^33) is not already covered by the L1 products.
If some basis gives L1 + 5 + L5 <= 27, build the full circuit and validate.

Convention: input wire i = bit i of x (pm_check.py). GF(2^8) poly 0x11B.
"""
import json, itertools, sys

# ---------------------------------------------------------------- GF(2) polys
def gf_mul(a, b, poly):
    """Multiply a,b in GF(2)[x]/(poly); poly includes the top bit."""
    p = 0
    while b:
        if b & 1:
            p ^= a
        b >>= 1
        a <<= 1
        if a & (1 << (poly.bit_length() - 1)):
            a ^= poly
    return p

def gf_pow(a, e, poly):
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, poly)
        a = gf_mul(a, a, poly)
        e >>= 1
    return r

def gf_inv(a, poly):
    # a^(2^n - 2) for the field defined by poly (degree n)
    n = poly.bit_length() - 1
    return gf_pow(a, (1 << n) - 2, poly)

def gf_trace(a, poly):
    """Trace GF(2^n) -> GF(2): sum a^(2^i)."""
    n = poly.bit_length() - 1
    t = 0
    x = a
    for _ in range(n):
        t ^= x
        x = gf_mul(x, x, poly)
    return t & 1

# AES field
P8 = 0x11B
# irreducible quartics over GF(2): x^4+x+1 (0x13), x^4+x^3+1 (0x19),
# x^4+x^3+x^2+x+1 (0x1F)
QUARTICS = [0x13, 0x19, 0x1F]

def gf4_mul(a, b, p4):
    return gf_mul(a, b, p4)

def gf4_inv(a, p4):
    return gf_inv(a, p4)

def gf4_trace(a, p4):
    return gf_trace(a, p4)

# ---------------------------------------------------------------- subfield of GF(2^8)
def subfield_elements():
    """Elements of GF(2^8) fixed by x -> x^16 (the GF(2^4) subfield)."""
    return [a for a in range(256) if gf_pow(a, 16, P8) == a]

def find_tower_root(p4, nu):
    """Find r in GF(2^8) with r^2 + r + nu = 0, where nu is an element of the
    GF(2^4) subfield (given as a GF(2^8) element). Returns r or None.
    Note: r^2 + r + nu = 0 has a solution iff Tr(nu) = 1 (over GF(2^4)/GF(2)).
    Here Tr is the GF(2^8)->GF(2) trace restricted, which equals the
    GF(2^4)->GF(2) trace on subfield elements."""
    for r in range(256):
        if gf_mul(r, r, P8) ^ r ^ nu == 0:
            return r
    return None

def build_phi(p4, nu):
    """Build the isomorphism phi: GF(2^8) -> GF((2^4)^2).
    Returns (phi_mat, r, subfield_basis) where:
      - subfield_basis is a list of 4 GF(2^8) elements forming a GF(2)-basis
        of the subfield, ordered so that element i has GF(2^4)-coordinate
        2^i (in the p4 representation).
      - r is the tower root (r^2 + r + nu = 0).
      - phi_mat is an 8x8 GF(2) matrix (rows = output bits) mapping the
        8-bit x to the 8-bit tower coordinate vector (ah bits 0..3, al bits 0..3)
        where the tower element is ah*r + al and ah, al are GF(2^4) elements
        expressed in the subfield basis.
    The subfield identification: we need an isomorphism GF(2^4)[p4] -> subfield
    of GF(2^8). We find it by mapping a root of p4 to a root of p4 inside
    GF(2^8) (an element of order 15 whose minimal polynomial is p4).
    """
    # find an element s in GF(2^8) whose minimal polynomial over GF(2) is p4
    # (i.e. s is a root of p4 in GF(2^8), s not in GF(2), order 15)
    # find an element gen in GF(2^8) whose minimal polynomial over GF(2) is
    # exactly p4 (i.e. gen is a root of p4 in GF(2^8)). The subfield has 16
    # elements; the roots of p4 are the 4 conjugates gen, gen^2, gen^4, gen^8.
    sub = subfield_elements()
    def eval_poly_at(poly, v):
        out = 0
        pw = 1
        for i in range(poly.bit_length()):
            if (poly >> i) & 1:
                out ^= pw
            pw = gf_mul(pw, v, P8)
        return out
    gen = None
    for s in sub:
        if s not in (0, 1) and eval_poly_at(p4, s) == 0:
            gen = s
            break
    assert gen is not None, "no root of p4 in GF(2^8)"
    # map GF(2^4) element c (poly p4) to GF(2^8) by sending the generator
    # (the class of x mod p4, i.e. value 2) to gen. So c = sum bit_i 2^i maps
    # to sum bit_i gen^i.
    def embed(c):
        out = 0
        g = 1
        for i in range(4):
            if (c >> i) & 1:
                out ^= g
            g = gf_mul(g, gen, P8)
        return out
    # check it is a field hom: embed must satisfy embed(p4-relation).
    # The subfield basis in GF(2^8) coords:
    sub_basis = [embed(1 << i) for i in range(4)]
    # nu is a GF(2^4) element (0..15) in the p4 representation; embed it.
    nu8 = embed(nu)
    r = find_tower_root(p4, nu8)
    if r is None:
        return None
    # phi: for a in GF(2^8), write a = ah*r + al with ah, al in subfield.
    # Solve by linear algebra over GF(2): the map (ah_bits, al_bits) -> a is
    # linear; invert it. Basis of tower coords: r*sub_basis[i] (ah part),
    # sub_basis[i] (al part).
    cols = []
    for i in range(4):
        cols.append(gf_mul(r, sub_basis[i], P8))  # ah bit i
    for i in range(4):
        cols.append(sub_basis[i])  # al bit i
    # build 8x8 matrix M (columns = images of tower basis), invert over GF(2)
    # M as list of 8 column vectors (each an 8-bit int)
    # Solve M * t = a for t (tower coords). Gaussian elimination on augmented.
    def mat_inv(cols):
        n = 8
        # rows: for each output bit, the row of M
        A = [[(cols[j] >> i) & 1 for j in range(n)] for i in range(n)]
        # invert via Gauss-Jordan on [A | I]
        M = [A[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
        for c in range(n):
            piv = None
            for rr in range(c, n):
                if M[rr][c]:
                    piv = rr
                    break
            assert piv is not None, "phi matrix singular"
            M[c], M[piv] = M[piv], M[c]
            for rr in range(n):
                if rr != c and M[rr][c]:
                    for cc in range(2 * n):
                        M[rr][cc] ^= M[c][cc]
        inv = [row[n:] for row in M]
        return inv
    inv = mat_inv(cols)
    # phi_mat rows: phi(a)_i = sum_j inv[i][j] * bit_j(a)
    return {"p4": p4, "nu": nu, "gen": gen, "sub_basis": sub_basis,
            "r": r, "phi_inv_rows": inv, "embed": embed}

def phi_apply(phi, a):
    """Apply phi to a GF(2^8) element a -> (ah, al) as GF(2^4) values (p4 repr)."""
    inv = phi["phi_inv_rows"]
    t = 0
    for i in range(8):
        s = 0
        row = inv[i]
        for j in range(8):
            if row[j] and ((a >> j) & 1):
                s ^= 1
        if s:
            t |= (1 << i)
    ah = t & 0xF
    al = (t >> 4) & 0xF
    return ah, al

def phi_inverse(phi, ah, al):
    """Inverse of phi: (ah, al) -> GF(2^8) element."""
    out = 0
    for i in range(4):
        if (ah >> i) & 1:
            out ^= gf_mul(phi["r"], phi["sub_basis"][i], P8)
        if (al >> i) & 1:
            out ^= phi["sub_basis"][i]
    return out

# ---------------------------------------------------------------- S-box reference
def sbox_ref(x):
    """AES S-box (FIPS 197) via GF inverse + affine map."""
    if x == 0:
        y = 0
    else:
        y = gf_inv(x, P8)
    # affine: s = y ^ rotl(y,1) ^ rotl(y,2) ^ rotl(y,3) ^ rotl(y,4) ^ 0x63
    def rotl(v, k):
        return ((v << k) | (v >> (8 - k))) & 0xFF
    s = y ^ rotl(y, 1) ^ rotl(y, 2) ^ rotl(y, 3) ^ rotl(y, 4) ^ 0x63
    return s

def test_phi():
    """Verify phi is a field isomorphism for a few (p4, nu)."""
    ok = 0
    tried = 0
    for p4 in QUARTICS:
        # nu must have GF(2^4)->GF(2) trace 1 for x^2+x+nu irreducible
        for nu in range(16):
            if gf4_trace(nu, p4) != 1:
                continue
            tried += 1
            phi = build_phi(p4, nu)
            if phi is None:
                print("p4=%#x nu=%#x: no tower root" % (p4, nu))
                continue
            # verify homomorphism on all pairs
            good = True
            for a in range(256):
                for b in range(256):
                    ah1, al1 = phi_apply(phi, a)
                    ah2, al2 = phi_apply(phi, b)
                    # product in tower coords
                    # (ah1*r+al1)(ah2*r+al2) = ah1*ah2*r^2 + (ah1*al2+ah2*al1)*r + al1*al2
                    # r^2 = r + nu
                    # = (ah1*ah2 + ah1*al2 + ah2*al1)*r + (ah1*ah2*nu + al1*al2)
                    t1 = gf4_mul(ah1, ah2, p4)
                    t2 = gf4_mul(ah1, al2, p4) ^ gf4_mul(ah2, al1, p4)
                    ph = t1 ^ t2
                    pl = gf4_mul(t1, nu, p4) ^ gf4_mul(al1, al2, p4)
                    lhs = phi_inverse(phi, ph, pl)
                    rhs = gf_mul(a, b, P8)
                    if lhs != rhs:
                        good = False
                        break
                if not good:
                    break
            print("p4=%#x nu=%#x: phi %s" % (p4, nu, "OK (field iso)" if good else "FAIL"))
            if good:
                ok += 1
    print("phi OK: %d / %d" % (ok, tried))
    return ok

if __name__ == "__main__":
    test_phi()
