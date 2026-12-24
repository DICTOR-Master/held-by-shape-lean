#!/usr/bin/env python3
"""Write Rec066/AdmiralTrio.lean: the joint slide of the three inner face pyramids 13, 14, 15 of one tetrahedron of the
Admiral layer, which keeps every face contact tight, makes pyramid 13 overlap an icosahedron that it meets only along an
edge, in both directions of the slide. Needs the study's Python modules and data; not needed to check the entry.
Usage: gen_trio.py <study dir> <Rec066 dir>"""
import os, sys, pickle, itertools
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import gen_layer as G
from gen_layer import Q, vsub, cross, dot, iszero, uniq, zp, zv, lcm, den, sc, HDR
from qphi import vadd, vsc, vf
from lp_exact import contacts, solve_exact, faces


def onseg(p, a, b):
    if not iszero(cross(vsub(p, a), vsub(b, a))): return None
    t = dot(vsub(p, a), vsub(b, a)) / dot(vsub(b, a), vsub(b, a))
    return t if t.sign() >= 0 and (Q(1) - t).sign() >= 0 else None


REC, OUT = sys.argv[1], sys.argv[2]
N = 80
D = pickle.load(open(os.path.join(REC, 'data', 'exact-bodies.pkl'), 'rb'))
bodies = D['bodies']; B = [[uniq(list(p)) for p in b] for b in bodies]
cen = np.array([np.mean(np.vstack([[vf(v) for v in part] for part in b]), 0) for b in bodies])
rad = np.array([max(np.linalg.norm(np.array(vf(v)) - cen[i]) for part in b for v in part) for i, b in enumerate(bodies)])
trio, skin = (13, 14, 15), 12
C = {x: contacts(bodies, x, rad, cen) for x in trio}; e = {}
for x in trio:
    ns = [n for n, q, j in C[x] if j == skin][0]; nbase = [n for n, q, j in C[x] if j != skin and j not in trio][0]
    e[x] = cross(nbase, ns)
    assert all(dot(n, e[x]) == Q(0) for n, q, j in C[x] if j not in trio)
a, b, c = trio
nab = [n for n, q, j in C[a] if j == b][0]; nbc = [n for n, q, j in C[b] if j == c][0]
tb = dot(e[a], nab) / dot(e[b], nab); tc = tb * dot(e[b], nbc) / dot(e[c], nbc)
v = {a: e[a], b: vsc(tb, e[b]), c: vsc(tc, e[c])}
assert all(dot(n, vsub(v[x], v[j])) == Q(0) for x in trio for n, q, j in C[x] if j in trio)
P = [sc(p, N) for p in B[13][0]]
sp = float(np.linalg.norm(vf(v[13])))
out = []; names = {}
for sgn, ico in ((1, 58), (-1, 69)):
    I = [sc(p, N) for p in B[ico][0]]
    k = Q(Fraction(sgn * 32, 1)) ; d = vsc(k, v[13])          # the slide, Lean units
    Dn = 1
    for x in d: Dn = lcm(Dn, den(x))
    assert Dn == 1, Dn
    touch = [(q, a_, b_, onseg(q, a_, b_)) for q in I for a_, b_ in itertools.combinations(P, 2) if onseg(q, a_, b_) is not None]
    assert touch, 'no corner of the icosahedron on an edge of the pyramid'
    q0, ea, eb, tt = touch[0]
    assert vadd(vsc(Q(1) - tt, ea), vsc(tt, eb)) == q0
    Pf = np.array([vf(p) for p in P]) + np.array(vf(d)); If = np.array([vf(p) for p in I])
    # float: point deepest inside both
    A = []; bb = []
    for pts in (Pf, If):
        cm = pts.mean(0)
        for i, j, l in itertools.combinations(range(len(pts)), 3):
            n = np.cross(pts[j] - pts[i], pts[l] - pts[i]); ln = np.linalg.norm(n)
            if ln < 1e-9: continue
            n /= ln; s = (pts - pts[i]) @ n
            if s.max() > 1e-7 and s.min() < -1e-7: continue
            if s.max() > 1e-7: n = -n
            A.append(list(n) + [1.0]); bb.append(n @ pts[i])
    r = linprog([0, 0, 0, -1], A_ub=A, b_ub=bb, bounds=[(None, None)] * 3 + [(0, None)]); assert r.status == 0 and r.x[3] > 1e-3, r
    x1f = r.x[:3]
    lam = np.linalg.solve(np.vstack([Pf.T, np.ones(4)]), np.append(x1f, 1))
    L = [Fraction(int(round(l * 64)), 64) for l in lam]; L[0] += 1 - sum(L); assert all(l > 0 for l in L)
    x1 = (Q(0), Q(0), Q(0))
    for l, p in zip(L, P): x1 = vadd(x1, vsc(Q(l), vadd(p, d)))
    best = None
    for T in itertools.combinations(range(len(I)), 4):
        M = [[I[t][r_] for t in T] for r_ in range(3)] + [[Q(1)] * 4]
        if abs(np.linalg.det(np.array([[y.f() for y in row] for row in M]))) < 1e-6: continue
        mu = solve_exact(M, list(x1) + [Q(1)])
        if mu is None or not all(m.sign() > 0 for m in mu): continue
        s = min(m.f() for m in mu)
        if best is None or s > best[0]: best = (s, T, mu)
    assert best; _, T, mu = best
    Dd = 64
    for m in mu: Dd = lcm(Dd, den(m))
    for x in x1: Dd = lcm(Dd, den(x))
    X = vsc(Q(Dd), x1); XK = vsc(Q(Dd), vsub(x1, d))
    t = 'a' if sgn > 0 else 'b'
    out.append(f'''
/-! slide {"forward" if sgn > 0 else "backward"}: face pyramid 13 against icosahedron {ico} -/
def d{t} : ZV := {zv(d)}
def q{t} : ZV := {zv(q0)}
/-- The icosahedron (body {ico}). -/
def I{t} : List ZV := (layer.getD {ico} []).headD []
def X{t} : ZV := {zv(X)}
def XK{t} : ZV := {zv(XK)}
def wP{t} : List ZP := [{', '.join(zp(Q(l * Dd)) for l in L)}]
def cI{t} : List ZV := [{', '.join(zv(I[i]) for i in T)}]
def wI{t} : List ZP := [{', '.join(zp(m * Q(Dd)) for m in mu)}]
theorem chk{t} : chkSlide P13 I{t} d{t} q{t} X{t} XK{t} ({Dd}, 0) P13 wP{t} cI{t} wI{t}
    {zv(ea)} {zv(eb)} {zp(Q(1) - tt)} {zp(tt)} = true := by
  unfold P13 I{t}; rw [layer_eq]; decide +kernel
''')
    names[t] = (ico, Dd, [zv(p) for p in I], float(np.linalg.norm(vf(d))))
    print(t, 'ico', ico, 'D', Dd, 'slide length (Lean units)', names[t][3], 'depth', r.x[3], 'weights', [round(m.f(), 4) for m in mu])
edge = max(np.linalg.norm(np.array(vf(p)) - np.array(vf(q))) for p in P for q in P)
print('longest edge of the pyramid (Lean units)', edge)
assert names['a'][3] == names['b'][3]
L = [HDR.format(imports='public import Rec066.Slide\npublic import Rec066.AdmiralLayer', pre='Admiral',
                doc='The joint slide of the three inner face pyramids 13, 14, 15 of one tetrahedron of the layer keeps every face '
                    'contact\ntight (exact computation, `gen_trio.py`). Here: the slide `da` of pyramid 13, and the opposite slide '
                    '`db`, make it overlap an\nicosahedron that it meets only along an edge, for every part `s • da`, `s • db` of '
                    'the slide, `0 < s ≤ 1`.\nWritten by `gen_trio.py`.')]
L.append('\n/-- The face pyramid 13. -/\ndef P13 : List ZV := (layer.getD 13 []).headD []\n')
L += out
L.append('''
/-- The two slides are opposite. -/
theorem slides_opposite : db = zvNeg da := by decide +kernel

/-- The slide of face pyramid 13 that keeps its face contacts tight is blocked in both directions: moved by any part of
it, the pyramid overlaps an icosahedron in its interior. -/
theorem trio_slide_blocked : ∀ s : ℝ, 0 < s → s ≤ 1 →
    ((fun x => x + s • evV da) '' interior (hull P13) ∩ interior (hull Ia)).Nonempty ∧
    ((fun x => x + s • evV db) '' interior (hull P13) ∩ interior (hull Ib)).Nonempty :=
  fun s h0 h1 => ⟨slide_overlap_of_chk chka s h0 h1, slide_overlap_of_chk chkb s h0 h1⟩
''')
L.append('\nend Rec066.Admiral\n')
open(os.path.join(OUT, 'AdmiralTrio.lean'), 'w').write(''.join(L))
