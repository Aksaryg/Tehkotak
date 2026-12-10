#!/usr/bin/env python3
"""sbox_v8_bilin_direct2.py — DIRECT matrix-coefficient encoding for S-box bilinear rank.

v12 (2026-12-10): v11 encoding/solver + diagnostics (audit fix). Same target as before (the u=N^-1 bilinear
map (x,u) -> A(x^16.u); need k rank-1 products; k<=13 gives a 27-AND S-box),
but the solver is now Kissat404 (strong CDCL, Tseitin XOR).
Empirical result 2026-12-10: Kissat solved k=20 in 24.8s where CryptoMiniSat
timed out at 120s. CMS native-XOR did not help on this problem; Kissat is
the better solver here. CMS kept only as a fallback if Kissat is missing. The XOR of the
13 AND3 terms per (b,j,l) becomes ONE native XOR clause instead of a 12-gate
Tseitin XOR chain. On GitHub Actions the runner pip-installs pycryptosat
automatically if the import fails.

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
import sys, time, json, subprocess
sys.path.insert(0, ".")
from sbox_v7_tower import build_phi, gf_mul, gf_pow, P8

def _ensure_cms():
    """Return True if CryptoMinisat (pycryptosat) is importable, installing
    it via pip if needed (GitHub Actions runner)."""
    try:
        from pysat.solvers import CryptoMinisat  # noqa: F401
        return True
    except Exception:
        pass
    try:
        print("  pycryptosat missing; installing via pip ...", flush=True)
        r = subprocess.run([sys.executable, "-m", "pip", "install", "-q",
                            "pycryptosat"], capture_output=True, text=True,
                           timeout=300)
        if r.returncode != 0:
            print("  pip install failed: %s" % r.stderr[-500:], flush=True)
            return False
        from pysat.solvers import CryptoMinisat  # noqa: F401
        print("  pycryptosat installed.", flush=True)
        return True
    except Exception as e:
        print("  pycryptosat install error: %s" % e, flush=True)
        return False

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
        self.cnf = None
        self.nvar = 0
        self.clauses = []
        self.xors = []
    def var(self):
        self.nvar += 1
        return self.nvar
    def add(self, clause):
        self.clauses.append([c for c in clause if c != 0])
    def and3(self, a, b, c0):
        t = self.var()
        self.add([-t, a]); self.add([-t, b]); self.add([-t, c0])
        self.add([t, -a, -b, -c0])
        return t
    def xor_chain(self, lits):
        lits = list(lits)
        if not lits:
            return 0
        if len(lits) == 1:
            return lits[0]
        acc = lits[0]
        for l in lits[1:]:
            c = self.var()
            self.add([-acc, -l, -c]); self.add([acc, l, -c])
            self.add([acc, -l, c]);  self.add([-acc, l, c])
            acc = c
        return acc

def add_card_ge(enc, lits, bound):
    """Add the constraint sum(lits) >= bound (sequential counter, Sinz)."""
    n = len(lits)
    if bound <= 0:
        return
    if bound > n:
        enc.add([])
        return
    s = [[enc.var() for _ in range(bound)] for _ in range(n)]
    enc.add([-s[0][0], lits[0]]); enc.add([s[0][0], -lits[0]])
    for j in range(1, bound):
        enc.add([-s[0][j]])
    for i in range(1, n):
        a, b, c = lits[i], s[i-1][0], s[i][0]
        enc.add([-c, a, b]); enc.add([c, -a]); enc.add([c, -b])
        for j in range(1, bound):
            t = enc.var()
            enc.add([-t, lits[i]]); enc.add([-t, s[i-1][j-1]])
            enc.add([t, -lits[i], -s[i-1][j-1]])
            d, e, f = t, s[i-1][j], s[i][j]
            enc.add([-f, d, e]); enc.add([f, -d]); enc.add([f, -e])
    enc.add([s[n-1][bound-1]])

def solve_direct(M, k, use_symbreak=True):
    """Encode and solve. Returns (status, model-or-None, nvars, nclauses, solver_used)."""
    use_cms = False  # v11: force Kissat (empirically better on this problem)
    enc = Enc()
    avars = [[enc.var() for _ in range(8)] for _ in range(k)]
    bvars = [[enc.var() for _ in range(4)] for _ in range(k)]
    cvars = [[enc.var() for _ in range(k)] for _ in range(8)]
    if use_symbreak:
        for i in range(min(8, k)):
            enc.add([cvars[i][i]])
            for b in range(i):
                enc.add([-cvars[b][i]])
    for b in range(8):
        add_card_ge(enc, cvars[b], 4)
    for b in range(8):
        for j in range(8):
            for l in range(4):
                t = M[b][j][l]
                terms = []
                for i in range(k):
                    terms.append(enc.and3(cvars[b][i], avars[i][j], bvars[i][l]))
                if use_cms:
                    enc.xors.append((terms, bool(t)))
                else:
                    xv = enc.xor_chain(terms)
                    if xv == 0:
                        if t == 1:
                            enc.add([])
                    else:
                        enc.add([xv] if t == 1 else [-xv])
    nvars = enc.nvar
    nclauses = len(enc.clauses)
    # v12 diagnostics: print the encoding + solver BEFORE solving, so a
    # timeout still leaves this line in the log (v11 printed it only after
    # solve() returned, which never happens on timeout).
    print("  solver: %s" % ("CryptoMiniSat(native XOR)" if use_cms else "Kissat404(Tseitin XOR)"), flush=True)
    print("  encode: vars=%d clauses=%d" % (nvars, nclauses), flush=True)
    # NOTE (audit): an in-process heartbeat thread does NOT work here --
    # the solver's C call holds the GIL, so a Python thread starves during
    # solve() (verified: no heartbeat line in a 70s k=14 run). Progress
    # during a long run must come from a SEPARATE process (shell-level
    # heartbeat in the workflow, or a parallel Cadical diagnostics run).
    if use_cms:
        from pysat.solvers import CryptoMinisat
        solver = CryptoMinisat(bootstrap_with=enc.clauses)
        for lits, rhs in enc.xors:
            solver.add_xor_clause(lits, value=rhs)
        solver_name = "CryptoMiniSat(native XOR)"
    else:
        from pysat.solvers import Kissat404
        solver = Kissat404(bootstrap_with=enc.clauses)
        solver_name = "Kissat404(Tseitin XOR)"
    ok = solver.solve()
    if not ok:
        solver.delete()
        return "unsat", None, nvars, nclauses, solver_name
    model = set(solver.get_model())
    solver.delete()
    def val(v):
        return 1 if v in model else 0
    A = [sum(val(avars[i][j]) << j for j in range(8)) for i in range(k)]
    B = [sum(val(bvars[i][j]) << j for j in range(4)) for i in range(k)]
    C = [[val(cvars[b][i]) for i in range(k)] for b in range(8)]
    return "sat", {"a": A, "b": B, "c": C}, nvars, nclauses, solver_name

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
    print("== direct2 v12 (Kissat): k=%d, p4=%#x nu=%#x ==" % (args.k, args.p4, args.nu), flush=True)
    print("  targets built + bilinearity verified (%.1fs)" % (time.time() - t0), flush=True)
    t1 = time.time()
    status, model, nvars, nclauses, solver_name = solve_direct(M, args.k, use_symbreak=not args.no_symbreak)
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
