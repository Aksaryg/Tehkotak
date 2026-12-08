#!/usr/bin/env python3
"""sbox_v8_bilin_direct.py — DIRECT matrix-coefficient encoding for S-box bilinear rank.

Fresh v8 code. Unlike v7 CEGIS (pattern-based; the CNF grows with |P| and round 1
with 256 patterns never finished), this encodes the bilinear identity DIRECTLY
on coefficient matrices, so it is EXACT (no CEGIS rounds, no spurious solutions)
and SMALL (~10k vars for k=13).

Setup: with u = N^-1, S(x) = A(x^16 . u) (linear part only; the affine constant
0x63 is added later for free). The map (x: 8 bits, u: 4 bits) -> A_lin(x^16.u)
is bilinear. Each output b is an 8x4 binary matrix M_b, where M_b[j][l] is the
coefficient of x_j*u_l. A rank-1 product (a.x)(b.u) contributes the rank-1
matrix a*b^T. We need the smallest k such that all 8 M_b lie in the span of k
rank-1 matrices. Then L5 = k, and the S-box costs 9 (norm) + 5 (inv) + k ANDs.
If k <= 13, total <= 27 (submittable). Lower bound k >= 8 (the 8 M_b are
independent). Likely k ~= 13.

Uses sbox_v7_tower.py field machinery (fresh v7, safe) and the same triangular
symmetry break on the coefficients as v7 (valid: the 8 outputs are independent,
so a matching assigns a distinct product to each output; permuting products
into triangular form loses no decomposition).
"""
import sys, time, json
sys.path.insert(0, ".")
from sbox_v7_tower import build_phi, gf_mul, gf_pow, P8
from pysat.formula import CNF
from pysat.solvers import Cadical153

def rotl(v, k):
    return ((v << k) | (v >> (8 - k))) & 0xFF

def Lmap(z):
    return z ^ rotl(z, 1) ^ rotl(z, 2) ^ rotl(z, 3) ^ rotl(z, 4)

def build_M(p4, nu):
    """Return (phi, M, out_tt). M[b][j][l] = coeff of x_j*u_l in output b of
    A_lin(x^16 . embed(u)). out_tt[b] = 4096-bit truth table over (x,u)."""
    phi = build_phi(p4, nu)
    out_tt = [0] * 8
    for x in range(256):
        x16 = gf_pow(x, 16, P8)
        for u in range(16):
            v = Lmap(gf_mul(x16, phi["embed"](u), P8))
            idx = (x << 4) | u
            for b in range(8):
                if (v >> b) & 1:
                    out_tt[b] |= (1 << idx)
    M = [[[0] * 4 for _ in range(8)] for _ in range(8)]
    for b in range(8):
        for j in range(8):
            for l in range(4):
                idx = ((1 << j) << 4) | (1 << l)
                M[b][j][l] = (out_tt[b] >> idx) & 1
    # sanity: the map must be bilinear (out == sum M[j][l] x_j u_l on all pairs)
    for x in range(256):
        for u in range(16):
            idx = (x << 4) | u
            for b in range(8):
                s = 0
                for j in range(8):
                    if (x >> j) & 1:
                        for l in range(4):
                            if (u >> l) & 1:
                                s ^= M[b][j][l]
                assert s == ((out_tt[b] >> idx) & 1), "map is not bilinear"
    return phi, M, out_tt

class Enc:
    def __init__(self):
        self.cnf = CNF()
        self.nvar = 0
    def var(self):
        self.nvar += 1
        return self.nvar
    def add(self, clause):
        self.cnf.append([c for c in clause if c != 0])
    def xor2(self, a, b):
        c = self.var()
        self.add([-a, -b, -c]); self.add([a, b, -c])
        self.add([a, -b, c]);  self.add([-a, b, c])
        return c
    def xor_many(self, lits):
        lits = list(lits)
        if not lits:
            return 0
        if len(lits) == 1:
            return lits[0]
        acc = lits[0]
        for l in lits[1:]:
            acc = self.xor2(acc, l)
        return acc
    def and2(self, a, b):
        c = self.var()
        self.add([-c, a]); self.add([-c, b]); self.add([c, -a, -b])
        return c
    def and3(self, a, b, c0):
        t = self.and2(a, b)
        return self.and2(t, c0)


def add_card_ge(enc, lits, bound):
    """Add the constraint sum(lits) >= bound (lits are var ids, all positive
    literals). Sequential counter (Sinz). Introduces O(len*bound) aux vars.
    lits must be plain var ids (no 0)."""
    n = len(lits)
    if bound <= 0:
        return
    if bound > n:
        enc.add([])  # impossible
        return
    # s[i][j] (i=0..n-1, j=1..bound): at least j of lits[0..i] are 1.
    s = [[enc.var() for _ in range(bound)] for _ in range(n)]
    # s[0][0] == lits[0]; s[0][j>0] == 0
    enc.add([-s[0][0], lits[0]]); enc.add([s[0][0], -lits[0]])
    for j in range(1, bound):
        enc.add([-s[0][j]])
    for i in range(1, n):
        # s[i][0] = lits[i] OR s[i-1][0]
        a, b, c = lits[i], s[i-1][0], s[i][0]
        enc.add([-c, a, b]); enc.add([c, -a]); enc.add([c, -b])
        for j in range(1, bound):
            # t = lits[i] AND s[i-1][j-1]; s[i][j] = t OR s[i-1][j]
            t = enc.and2(lits[i], s[i-1][j-1])
            d, e, f = t, s[i-1][j], s[i][j]
            enc.add([-f, d, e]); enc.add([f, -d]); enc.add([f, -e])
    # assert s[n-1][bound-1] == 1
    enc.add([s[n-1][bound-1]])

def solve_direct(M, k, use_symbreak=True):
    """Encode and solve. Returns (status, model-or-None, nvars, nclauses)."""
    enc = Enc()
    avars = [[enc.var() for _ in range(8)] for _ in range(k)]
    bvars = [[enc.var() for _ in range(4)] for _ in range(k)]
    cvars = [[enc.var() for _ in range(k)] for _ in range(8)]
    if use_symbreak:
        for i in range(min(8, k)):
            enc.add([cvars[i][i]])
            for b in range(i):
                enc.add([-cvars[b][i]])
    # Each output matrix has rank 4, so each output needs >= 4 products.
    for b in range(8):
        add_card_ge(enc, cvars[b], 4)
    for b in range(8):
        for j in range(8):
            for l in range(4):
                t = M[b][j][l]
                terms = []
                for i in range(k):
                    terms.append(enc.and3(cvars[b][i], avars[i][j], bvars[i][l]))
                xv = enc.xor_many(terms)
                if xv == 0:
                    if t == 1:
                        enc.add([])
                else:
                    enc.add([xv] if t == 1 else [-xv])
    nvars = enc.nvar
    nclauses = len(enc.cnf.clauses)
    with Cadical153(bootstrap_with=enc.cnf.clauses) as solver:
        ok = solver.solve()
        if not ok:
            return "unsat", None, nvars, nclauses
        model = set(solver.get_model())
    def val(v):
        return 1 if v in model else 0
    A = [sum(val(avars[i][j]) << j for j in range(8)) for i in range(k)]
    B = [sum(val(bvars[i][j]) << j for j in range(4)) for i in range(k)]
    C = [[val(cvars[b][i]) for i in range(k)] for b in range(8)]
    return "sat", {"a": A, "b": B, "c": C}, nvars, nclauses

def verify_full(M, k, model):
    """Verify the decomposition reproduces every M_b entry."""
    A, B, C = model["a"], model["b"], model["c"]
    bad = 0
    for b in range(8):
        for j in range(8):
            for l in range(4):
                s = 0
                for i in range(k):
                    if C[b][i] and ((A[i] >> j) & 1) and ((B[i] >> l) & 1):
                        s ^= 1
                if s != M[b][j][l]:
                    bad += 1
    return bad == 0, bad

def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--p4", type=lambda s: int(s, 0), default=0x13)
    ap.add_argument("--nu", type=lambda s: int(s, 0), default=0x8)
    ap.add_argument("--no-symbreak", action="store_true")
    args = ap.parse_args()
    t0 = time.time()
    phi, M, out_tt = build_M(args.p4, args.nu)
    print("== direct2 bilinear rank (card>=4): k=%d, p4=%#x nu=%#x ==" % (args.k, args.p4, args.nu), flush=True)
    print("  targets built + bilinearity verified (%.1fs)" % (time.time() - t0), flush=True)
    t1 = time.time()
    status, model, nvars, nclauses = solve_direct(M, args.k, use_symbreak=not args.no_symbreak)
    print("  encode+solve: status=%s vars=%d clauses=%d (%.1fs)" % (status, nvars, nclauses, time.time() - t1), flush=True)
    print("result:", status, flush=True)
    if status == "sat":
        ok, bad = verify_full(M, args.k, model)
        print("  full verification: %s (bad entries: %d)" % ("OK" if ok else "FAIL", bad), flush=True)
        if ok:
            print("A (linear forms in x):", ["%02x" % a for a in model["a"]], flush=True)
            print("B (linear forms in u):", ["%x" % b for b in model["b"]], flush=True)
            print("C (coeffs per output):", flush=True)
            for b in range(8):
                print("  out %d: %s" % (b, "".join(str(c) for c in model["c"][b])), flush=True)
            with open("sbox_v8b_bilin_k%d.json" % args.k, "w") as f:
                json.dump({"k": args.k, "p4": args.p4, "nu": args.nu,
                           "a": model["a"], "b": model["b"], "c": model["c"]}, f)
            print("saved sbox_v8b_bilin_k%d.json" % args.k, flush=True)

if __name__ == "__main__":
    main()
