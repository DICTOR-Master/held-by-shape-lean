#!/usr/bin/env python3
"""Write Rec066/AdmiralJoint.lean: the 64 surrounded pieces of the Admiral layer that are not surface pyramids, moving
at once to first order, the other bodies fixed. Computes the face contacts of the pieces, positive multipliers whose
forces and torques cancel on every piece (floating-point linear programme, then an exact solution in Q(sqrt 5) by
p-adic lifting, checked exactly), and checks exactly that the contact conditions have rank 378 of 384 with the six
joint slides of three face pyramids as kernel. Needs the study's Python modules and data; not needed to check the
entry. Usage: gen_joint.py <study dir> <Rec066 dir>"""
import os, sys, pickle, itertools, math
REC, OUT = sys.argv[1], sys.argv[2]
sys.path.insert(0, REC)
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from scipy.linalg import qr
from qphi import Q, vsub, cross, dot, iszero, vf, vsc
from lp_exact import contacts, uniq, faces
from export_lean import zp, zv, intnormal
D = pickle.load(open(os.path.join(REC, 'data', 'exact-bodies.pkl'), 'rb'))
bodies, kinds, sig = D['bodies'], D['kinds'], D['sig']
u = (Q(sig), Q(sig), Q(sig)); nb = len(bodies)
B = [[uniq(list(p)) for p in b] for b in bodies]
allpts = [q for b in B for ps in b for q in ps]
cen = np.array([np.mean(np.vstack([[vf(v) for v in part] for part in b]), 0) for b in bodies])
rad = np.array([max(np.linalg.norm(np.array(vf(v)) - cen[i]) for part in b for v in part) for i, b in enumerate(bodies)])
C = []
for i in range(nb):
    seen = []
    for n, q, j in contacts(bodies, i, rad, cen):
        if (n, q, j) not in seen: seen.append((n, q, j))
    C.append(seen)
def sur(i):
    cs = C[i]; bad = 0; surf = 0
    for ps in B[i]:
        for n, d, F in faces(ps):
            if iszero(cross(n, u)) and all((d - dot(n, q)).sign() >= 0 for q in allpts): surf += 1; continue
            if any(qs is not ps and all(a in qs for a in F) for qs in B[i]): continue
            if any(iszero(cross(p[0], n)) and dot(p[0], n).sign() > 0 and dot(n, p[1]) == d for p in cs): continue
            bad += 1
    return bad, surf
S = [sur(i) for i in range(nb)]
interior = [i for i in range(nb) if S[i][0] == 0]
skin = [i for i in range(nb) if kinds[i] == 'face pyramid' and S[i][1] > 0]
Mv = [i for i in interior if i not in skin]; pos = {i: k for k, i in enumerate(Mv)}; n6 = 6 * len(Mv)
rows = []   # each: (i, j, n, q, dict col -> Q) scaled to Z[phi]
for i in Mv:
    for n, q, j in C[i]:
        if j in pos and j < i: continue
        a = list(n) + list(cross(q, n)); L = 1
        for x in a:
            for f in (x.a, x.b): L = L * f.denominator // math.gcd(L, f.denominator)
        a = [x * L for x in a]; r = {}
        for k in range(6):
            if a[k] != 0:
                r[6 * pos[i] + k] = a[k]
                if j in pos: r[6 * pos[j] + k] = Q(0) - a[k]
        rows.append((i, j, n, q, r))
m = len(rows); print('rows', m, 'unknowns', n6, flush=True)
Af = np.zeros((m, n6))
for c, (_, _, _, _, r) in enumerate(rows):
    for k, x in r.items(): Af[c, k] = x.f()
# float multipliers: max t, A^T lam = 0, t <= lam <= 1
cc = np.zeros(m + 1); cc[-1] = -1
Aeq = np.hstack([Af.T, np.zeros((n6, 1))]); Aub = np.hstack([-np.eye(m), np.ones((m, 1))])
r = linprog(cc, A_ub=Aub, b_ub=np.zeros(m), A_eq=Aeq, b_eq=np.zeros(n6), bounds=[(0, 1)] * m + [(None, None)], method='highs')
lam0 = r.x[:m]; print('float: min multiplier', r.x[-1], 'max', lam0.max(), 'rank', np.linalg.matrix_rank(Af, tol=1e-8), flush=True)
_, Rq, perm = qr(Af.T, pivoting=True, mode='economic')
print('R diag at 377, 378:', abs(Rq[377, 377]), abs(Rq[378, 378]))
piv = sorted(perm[:378]); free = [c for c in range(m) if c not in set(piv)]
SC = 1 << 20
lamfree = {c: int(round(lam0[c] * SC)) for c in free}
# real integer system: unknown (x, y) per pivot multiplier x + y phi; (a + b phi)(x + y phi) = (a x + b y) + (b x + (a + b) y) phi
N = np.zeros((2 * n6, 2 * 378), dtype=np.int64); bvec = [0] * (2 * n6)
pc = {c: k for k, c in enumerate(piv)}
for c, (_, _, _, _, rr) in enumerate(rows):
    for k, x in rr.items():
        a, b = int(x.a), int(x.b); assert x.a.denominator == 1 and x.b.denominator == 1
        if c in pc:
            t = pc[c]
            N[2 * k, 2 * t] = a; N[2 * k, 2 * t + 1] = b; N[2 * k + 1, 2 * t] = b; N[2 * k + 1, 2 * t + 1] = a + b
        else:
            bvec[2 * k] -= a * lamfree[c]; bvec[2 * k + 1] -= b * lamfree[c]
_, _, rperm = qr(N.T.astype(float), pivoting=True, mode='economic')
rsel = sorted(rperm[:756]); S = N[rsel, :]; b0 = np.array([bvec[r_] for r_ in rsel], dtype=object)
p = 33554393  # prime below 2^25
def inv_mod(S, p):
    n = S.shape[0]; M = np.hstack([S % p, np.eye(n, dtype=np.int64)])
    for k in range(n):
        nz = np.nonzero(M[k:, k])[0]; assert len(nz), 'singular mod p'
        r_ = k + nz[0]
        if r_ != k: M[[k, r_]] = M[[r_, k]]
        M[k] = (M[k] * pow(int(M[k, k]), -1, p)) % p
        col = M[:, k].copy(); col[k] = 0
        M = (M - np.outer(col, M[k])) % p
    return M[:, n:]
Ci = inv_mod(S, p); print('inverse mod p done (so the 378 chosen rows are independent: rank >= 378)', flush=True)
STEPS = 1200
x = [0] * 756; pk = 1; res = np.array([int(v) for v in b0], dtype=np.int64)
for step in range(STEPS):
    d = (Ci @ (res % p)) % p
    nr = res - S @ d
    assert not (nr % p).any()
    res = nr // p
    for k in range(756): x[k] += int(d[k]) * pk
    pk *= p
    if not res.any(): print('exact integer solution at step', step); break
print('lifted', STEPS, 'steps; residual max', int(abs(res).max()), flush=True)
def recon(a, M):
    B = math.isqrt(M // 2); r0, r1, s0, s1 = M, a % M, 0, 1
    while r1 > B: qq = r0 // r1; r0, r1, s0, s1 = r1, r0 - qq * r1, s1, s0 - qq * s1
    if s1 == 0 or abs(s1) > B: return None
    return Fr(r1, s1)
sol = [recon(v, pk) for v in x]
assert all(s is not None for s in sol), 'reconstruction failed: lift more'
print('largest denominator bits', max(s.denominator.bit_length() for s in sol), 'modulus bits', pk.bit_length(), flush=True)
lam = [None] * m
for c in free: lam[c] = Q(lamfree[c])
for c in piv: lam[c] = Q(sol[2 * pc[c]], sol[2 * pc[c] + 1])
# exact check of all 384 equations
tot = [Q(0)] * n6
for c, (_, _, _, _, rr) in enumerate(rows):
    for k, xx in rr.items(): tot[k] = tot[k] + lam[c] * xx
print('EXACT: A^T lam = 0:', all(v == 0 for v in tot), '; all multipliers > 0:', all(l.sign() > 0 for l in lam),
      '; min/max (float)', min(l.f() for l in lam) / SC, max(l.f() for l in lam) / SC, flush=True)
# the six slides are exact kernel vectors
trios = [((13, 14, 15), 12), ((24, 25, 26), 27), ((43, 44, 45), 42), ((51, 52, 53), 50), ((54, 55, 56), 57), ((84, 85, 86), 87)]
ok = True
for trio, sk in trios:
    e = {}
    for xx in trio:
        ns = [n for n, q, j in C[xx] if j == sk][0]; nbase = [n for n, q, j in C[xx] if j != sk and j not in trio][0]
        e[xx] = cross(nbase, ns)
    a, b, c3 = trio
    nab = [n for n, q, j in C[a] if j == b][0]; nbc = [n for n, q, j in C[b] if j == c3][0]
    tb = dot(e[a], nab) / dot(e[b], nab); tc = tb * dot(e[b], nbc) / dot(e[c3], nbc)
    v = {a: e[a], b: vsc(tb, e[b]), c3: vsc(tc, e[c3])}
    xv = {6 * pos[i] + k: v[i][k] for i in trio for k in range(3)}
    for (_, _, _, _, rr) in rows:
        s = Q(0)
        for k, xx in rr.items():
            if k in xv: s = s + xx * xv[k]
        if s != 0: ok = False
print('EXACT: the six slides are in the kernel of A:', ok, '(disjoint supports, so independent; with rank >= 378 the kernel is their span)')

# Lean rows: normal n_L = intnormal(n), corner q_L = 80 q, multiplier w with the forces and torques cancelling
NS = 80; LR = []
for c, (i, j, n, q, rr) in enumerate(rows):
    nL = intnormal(n); k0 = [k for k in range(3) if n[k] != 0][0]; kap = nL[k0] / n[k0]
    a = list(n) + list(cross(q, n)); Lr = 1
    for xx in a:
        for f in (xx.a, xx.b): Lr = Lr * f.denominator // math.gcd(Lr, f.denominator)
    LR.append((i, j if j in pos else None, nL, tuple(x_ * NS for x_ in q), lam[c] * Lr / kap))
Dn = 1
for r_ in LR:
    for f in (r_[4].a, r_[4].b): Dn = Dn * f.denominator // math.gcd(Dn, f.denominator)
LR = [(i, j, n, q, w * Dn) for i, j, n, q, w in LR]
F = {i: [Q(0)] * 6 for i in Mv}
for i, j, n, q, w in LR:
    a = list(n) + list(cross(q, n))
    for k in range(6):
        F[i][k] = F[i][k] + w * a[k]
        if j is not None: F[j][k] = F[j][k] - w * a[k]
assert all(v == 0 for i in Mv for v in F[i]) and all(w.sign() > 0 for *_, w in LR)
print('Lean rows checked exactly; largest multiplier bits', max(max(abs(int(w.a)), abs(int(w.b))).bit_length() for *_, w in LR))
HDR = ('module\n\npublic import Rec066.Joint\n\n@[expose] public section\n\n/-! The 64 surrounded pieces of the Admiral layer '
       'that are not surface pyramids, moving at once to first order, the other\nbodies fixed: every first-order motion that '
       'presses into no face contact keeps every face contact tight (`joint_tight`).\nThe rows are the face contacts of '
       'these pieces computed by `gen_joint.py` from the exact data of the study, with\nmultipliers found there; Lean checks '
       'the multipliers, not that the rows are all the face contacts of the layer.\nWritten by `gen_joint.py`. -/\n\n'
       'open DictoHeptahedraProof\n\nnamespace Rec066.Admiral\n')
L = [HDR, '\n/-- The moving pieces. -/\ndef moving : List ℕ :=\n  ' + str(Mv) + '\n']
CH = 12; nch = 0
for k in range(0, len(LR), CH):
    L.append(f'\ndef jointRows{nch} : List JRow :=\n  [' + ',\n   '.join(
        f'jr {i} {"none" if j is None else "(some " + str(j) + ")"} {zv(n)} {zv(q)} {zp(w)}' for i, j, n, q, w in LR[k:k + CH]) + ']\n')
    nch += 1
L.append('\n/-- The face contacts of the moving pieces: `(i, j, n, q, w)`, piece `i`, body `j` (`none`: a fixed body), normal '
         '`n` out of\npiece `i`, contact corner `q`, multiplier `w`. -/\ndef jointRows : List JRow :=\n  ' +
         ' ++ '.join(f'jointRows{k}' for k in range(nch)) + '\n')
L.append(f"""
theorem joint_chk : chkJoint {nb} jointRows = true := by decide +kernel

/-- The rows are {len(LR)} face contacts of the moving pieces with fixed bodies or with other moving pieces. -/
theorem joint_rows : jointRows.length = {len(LR)} ∧ jointRows.all (fun c => moving.contains c.1 &&
    (match c.2.1 with | some j => moving.contains j | none => true)) = true := by decide +kernel

/-- The 64 pieces moving at once, the other bodies fixed: a first-order motion that presses into no face contact keeps
every face contact tight. -/
theorem joint_tight (m : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (hm : ∀ c ∈ jointRows, rowval m c ≤ 0) :
    ∀ c ∈ jointRows, rowval m c = 0 := joint_tight_of_chk joint_chk m hm
""")
L.append('\nend Rec066.Admiral\n')
open(os.path.join(OUT, 'AdmiralJoint.lean'), 'w').write(''.join(L))
