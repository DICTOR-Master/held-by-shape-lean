#!/usr/bin/env python3
"""The joint slides of the three inner face pyramids of the six tetrahedra in the interior of the Admiral layer.

For each of the six trios: the slide that keeps every face contact of the three pyramids tight (checked exactly), and,
for each of the 18 pyramids and both directions of the slide, the icosahedra whose interior the pyramid enters at once
(exact test on the difference body of the pyramid and the icosahedron: the slide points strictly inside every face of
the difference body through the origin). Prints the table and writes Rec066/AdmiralTrio.lean with an exact overlap
witness for one pyramid of each trio, both directions.
Needs the study's Python modules and data; not needed to check the entry. Usage: gen_trio.py <study dir> <Rec066 dir>"""
import os, sys, pickle, itertools
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import gen_layer as G
from gen_layer import Q, vsub, cross, dot, iszero, uniq, zp, zv, lcm, den, sc, HDR
from qphi import vadd, vsc, vf
from lp_exact import contacts, solve_exact

REC, OUT = sys.argv[1], sys.argv[2]
N = 80
D = pickle.load(open(os.path.join(REC, 'data', 'exact-bodies.pkl'), 'rb'))
bodies, kinds = D['bodies'], D['kinds']; B = [[uniq(list(p)) for p in b] for b in bodies]
cen = np.array([np.mean(np.vstack([[vf(v) for v in part] for part in b]), 0) for b in bodies])
rad = np.array([max(np.linalg.norm(np.array(vf(v)) - cen[i]) for part in b for v in part) for i, b in enumerate(bodies)])
ICOS = [i for i in range(len(B)) if kinds[i] == 'icosahedron']
TRIOS = [((13, 14, 15), 12), ((24, 25, 26), 27), ((43, 44, 45), 42), ((51, 52, 53), 50), ((54, 55, 56), 57), ((84, 85, 86), 87)]


def onseg(p, a, b):
    if not iszero(cross(vsub(p, a), vsub(b, a))): return None
    t = dot(vsub(p, a), vsub(b, a)) / dot(vsub(b, a), vsub(b, a))
    return t if t.sign() >= 0 and (Q(1) - t).sign() >= 0 else None


def planes(P):
    """the supporting planes (n, h) of the hull of P through three of its points, exact (float filter first)"""
    F = np.array([vf(p) for p in P]); out = []; seen = []
    for a, b, c in itertools.combinations(range(len(P)), 3):
        nf = np.cross(F[b] - F[a], F[c] - F[a]); l = np.linalg.norm(nf)
        if l < 1e-9: continue
        s = (F - F[a]) @ (nf / l)
        if s.max() > 1e-7 and s.min() < -1e-7: continue
        n = cross(vsub(P[b], P[a]), vsub(P[c], P[a]))
        if iszero(n): continue
        h = dot(n, P[a]); sg = [(dot(n, p) - h).sign() for p in P]
        if max(sg) > 0 and min(sg) < 0: continue
        if max(sg) > 0: n = vsc(Q(-1), n); h = Q(0) - h
        key = tuple(np.round(np.array(vf(n)) / np.linalg.norm(vf(n)), 7))
        if key in seen: continue
        seen.append(key); out.append((n, h))
    return out


def enters_at_once(A, Bp, d):
    """A + t d meets the interior of Bp in its interior for every small t > 0 (A, Bp convex, touching)"""
    M = uniq([vsub(b, a) for a in A for b in Bp]); touching = False
    for n, h in planes(M):
        if h.sign() < 0: return False
        if h.sign() == 0:
            touching = True
            if dot(n, d).sign() >= 0: return False
    return touching


def slide(trio, skin):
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
    return v, C


def witness(x, ico, d):
    """Lean data: a point inside both the pyramid moved by d and the icosahedron, and a common point of the two"""
    P = [sc(p, N) for p in B[x][0]]; I = [sc(p, N) for p in B[ico][0]]
    touch = [(q, a_, b_, onseg(q, a_, b_)) for q in I for a_, b_ in itertools.combinations(P, 2) if onseg(q, a_, b_) is not None]
    if not touch: return None
    q0, ea, eb, tt = touch[0]
    assert vadd(vsc(Q(1) - tt, ea), vsc(tt, eb)) == q0
    Pf = np.array([vf(p) for p in P]) + np.array(vf(d)); If = np.array([vf(p) for p in I])
    A = []; bb = []
    for pts in (Pf, If):
        for i, j, l in itertools.combinations(range(len(pts)), 3):
            n = np.cross(pts[j] - pts[i], pts[l] - pts[i]); ln = np.linalg.norm(n)
            if ln < 1e-9: continue
            n /= ln; s = (pts - pts[i]) @ n
            if s.max() > 1e-7 and s.min() < -1e-7: continue
            if s.max() > 1e-7: n = -n
            A.append(list(n) + [1.0]); bb.append(n @ pts[i])
    r = linprog([0, 0, 0, -1], A_ub=A, b_ub=bb, bounds=[(None, None)] * 3 + [(0, None)])
    if r.status != 0 or r.x[3] < 1e-3: return None
    lam = np.linalg.solve(np.vstack([Pf.T, np.ones(4)]), np.append(r.x[:3], 1))
    L = [Fraction(int(round(l * 64)), 64) for l in lam]; L[0] += 1 - sum(L)
    if not all(l > 0 for l in L): return None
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
    if not best: return None
    _, T, mu = best; Dd = 64
    for m in mu: Dd = lcm(Dd, den(m))
    for y in x1: Dd = lcm(Dd, den(y))
    return dict(q0=q0, ea=ea, eb=eb, tt=tt, X=vsc(Q(Dd), x1), XK=vsc(Q(Dd), vsub(x1, d)), Dd=Dd, wP=[Q(l * Dd) for l in L],
                cI=[I[i] for i in T], wI=[m * Q(Dd) for m in mu])


out = []; thms = []
for trio, skin in TRIOS:
    v, C = slide(trio, skin); block = {}
    for x in trio:
        face_nb = set(j for n, q, j in C[x])
        for sgn in (1, -1):
            near = [i for i in ICOS if np.linalg.norm(cen[i] - cen[x]) < rad[i] + rad[x] + 1e-6]
            block[x, sgn] = [i for i in near if enters_at_once(B[x][0], B[i][0], vsc(Q(sgn), v[x]))]
            assert block[x, sgn] and not any(i in face_nb for i in block[x, sgn])
    print('trio', trio, 'surface pyramid', skin, ': slide tight on all face contacts; icosahedra entered at once (edge contact only):',
          {f'{x}{"+" if s > 0 else "-"}': block[x, s] for x in trio for s in (1, -1)}, flush=True)
    done = False
    for x in trio:
        Dn = 1
        for y in v[x]: Dn = lcm(Dn, den(y))
        k = Dn
        while np.linalg.norm(vf(vsc(Q(k), v[x]))) < 40: k *= 2
        W = {}
        for sgn in (1, -1):
            d = vsc(Q(sgn * k), v[x])
            for ico in block[x, sgn]:
                w = witness(x, ico, d)
                if w: W[sgn] = (ico, d, w); break
        if len(W) < 2: continue
        P = [sc(p, N) for p in B[x][0]]; tg = f'{x:03d}'
        edge = max(np.linalg.norm(np.array(vf(p)) - np.array(vf(q))) for p in P for q in P)
        out.append(f'\n/-! trio {trio}: face pyramid {x} -/\n/-- The face pyramid {x}. -/\ndef P{tg} : List ZV := (layer.getD {x} []).headD []\n')
        for sgn, t in ((1, 'a'), (-1, 'b')):
            ico, d, w = W[sgn]
            out.append(f'''/-- The slide of pyramid {x}, {"forward" if sgn > 0 else "backward"}, and the icosahedron (body {ico}) that it enters. -/
def d{t}{tg} : ZV := {zv(d)}
def I{t}{tg} : List ZV := (layer.getD {ico} []).headD []
theorem chk{t}{tg} : chkSlide P{tg} I{t}{tg} d{t}{tg} {zv(w['q0'])} {zv(w['X'])}
    {zv(w['XK'])} ({w['Dd']}, 0) P{tg} [{', '.join(zp(y) for y in w['wP'])}]
    [{', '.join(zv(y) for y in w['cI'])}]
    [{', '.join(zp(y) for y in w['wI'])}]
    {zv(w['ea'])} {zv(w['eb'])} {zp(Q(1) - w['tt'])} {zp(w['tt'])} = true := by
  unfold P{tg} I{t}{tg}; rw [layer_eq]; decide +kernel
''')
        out.append(f'''
/-- The slide of face pyramid {x} that keeps its face contacts tight is blocked in both directions: moved by any part of
it, the pyramid overlaps an icosahedron in its interior. -/
theorem slide_blocked_p{tg} : db{tg} = zvNeg da{tg} ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    ((fun x => x + s • evV da{tg}) '' interior (hull P{tg}) ∩ interior (hull Ia{tg})).Nonempty ∧
    ((fun x => x + s • evV db{tg}) '' interior (hull P{tg}) ∩ interior (hull Ib{tg})).Nonempty :=
  ⟨by decide +kernel, fun s h0 h1 => ⟨slide_overlap_of_chk chka{tg} s h0 h1, slide_overlap_of_chk chkb{tg} s h0 h1⟩⟩
''')
        thms.append(tg)
        print('   Lean witness: pyramid', x, 'icosahedra', W[1][0], W[-1][0], 'slide length / longest edge', round(float(np.linalg.norm(vf(W[1][1]))) / edge, 3), flush=True)
        done = True; break
    assert done, trio
L = [HDR.format(imports='public import Rec066.Slide\npublic import Rec066.AdmiralLayer', pre='Admiral',
                doc='The joint slide of the three inner face pyramids of a tetrahedron of the layer keeps every face contact '
                    'tight (exact\ncomputation, `gen_trio.py`). Here, for one pyramid of each of the six trios: the slide `da…` '
                    'and the opposite slide `db…` make\nthe pyramid overlap an icosahedron that it meets only along an edge, for '
                    'every part `s • da…`, `s • db…` of the slide,\n`0 < s ≤ 1`. Written by `gen_trio.py`.')]
L += out
L.append('''
/-- Face pyramid 13: the slide is blocked in both directions. -/
theorem trio_slide_blocked : ∀ s : ℝ, 0 < s → s ≤ 1 →
    ((fun x => x + s • evV da013) '' interior (hull P013) ∩ interior (hull Ia013)).Nonempty ∧
    ((fun x => x + s • evV db013) '' interior (hull P013) ∩ interior (hull Ib013)).Nonempty := slide_blocked_p013.2
''')
L.append('\nend Rec066.Admiral\n')
open(os.path.join(OUT, 'AdmiralTrio.lean'), 'w').write(''.join(L))
print('Lean theorems:', ', '.join(f'slide_blocked_p{t}' for t in thms))
