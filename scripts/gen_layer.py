#!/usr/bin/env python3
"""Write the layer modules: the bodies of each layer, the contact polygons of every tested piece (faces F, G and
polygon C of every touching pair of parts) and, for every other pair of parts, the directions that cut them apart.
The exact arithmetic (qphi), the faces and the clipping (lp_exact), the number format (export_lean) and the result
data (data/<dataset>-result.pkl) are those of the study, in <study dir>. Not needed to check the entry.
Usage: gen_layer.py <study dir> <Rec066 dir> [dataset ...]"""
import os, sys, pickle, itertools, textwrap
REC = sys.argv[1]
sys.path.insert(0, REC)
from qphi import Q, vsub, vadd, cross, dot, vsc, iszero
from lp_exact import faces, clip, uniq
from export_lean import zp, zv, intnormal, lcm, den

OUT = LIB = sys.argv[2]
SETS = {'admiral': ('Admiral', 80, 8, (1, 1, 1)), 'dyskin': ('Dyskin', 1, 21, (0, 0, 1)), 'cubes': ('Cubes', 2, 12, (0, 0, 1))}
LAYER = {'dyskin': '''/-- The layer of Dyskin's blocks: 9 × 9 regular tetrahedra, alternately turned, block `9 (a + 4) + (b + 4)` centred at
`(a − b, a + b, 0)`. -/
def layer : List Body := (List.range 81).map fun k =>
  [[(1, 1, 1), (-1, -1, 1), (1, -1, -1), (-1, 1, -1)].map fun (p : ℤ × ℤ × ℤ) =>
    ((Int.ofNat (k / 9) - Int.ofNat (k % 9) + (if (k / 9 + k % 9) % 2 = 0 then 1 else -1) * p.1, 0),
      (Int.ofNat (k / 9) + Int.ofNat (k % 9) - 8 + p.2.1, 0), (p.2.2, 0))]
''', 'cubes': '''/-- The layer of cubes: 7 × 7 cubes of edge 2, cube `7 (a + 3) + (b + 3)` with least corner `(2a, 2b, 0)`. -/
def layer : List Body := (List.range 49).map fun k =>
  [[(0, 0, 0), (0, 0, 2), (0, 2, 0), (0, 2, 2), (2, 0, 0), (2, 0, 2), (2, 2, 0), (2, 2, 2)].map fun (p : ℤ × ℤ × ℤ) =>
    ((2 * Int.ofNat (k / 7) - 6 + p.1, 0), (2 * Int.ofNat (k % 7) - 6 + p.2.1, 0), (p.2.2, 0))]
'''}


def formula(ds):
    if ds == 'dyskin':
        return [[[(Q(k // 9 - k % 9 + (1 if (k // 9 + k % 9) % 2 == 0 else -1) * x), Q(k // 9 + k % 9 - 8 + y), Q(z))
                  for x, y, z in ((1, 1, 1), (-1, -1, 1), (1, -1, -1), (-1, 1, -1))]] for k in range(81)]
    if ds == 'cubes':
        return [[[(Q(2 * (k // 7) - 6 + x), Q(2 * (k % 7) - 6 + y), Q(z))
                  for x in (0, 2) for y in (0, 2) for z in (0, 2)]] for k in range(49)]


def chk_sur(bodies, u, i, cs):
    """the exact check chkSur, in Python (cs: list of (n, q)); returns the failing faces"""
    bad = []
    allpts = [q for B in bodies for qs in B for q in qs]
    for ps in bodies[i]:
        for a in ps:
            for b in ps:
                for c in ps:
                    n = cross(vsub(b, a), vsub(c, a))
                    if iszero(n): continue
                    da = dot(n, a)
                    if any((dot(n, q) - da).sign() > 0 for q in ps): continue
                    if iszero(cross(n, u)) and all((da - dot(n, q)).sign() >= 0 for q in allpts): continue
                    if any(qs is not ps and a in qs and b in qs and c in qs for qs in bodies[i]): continue
                    if any(iszero(cross(p[0], n)) and dot(p[0], n).sign() > 0 and dot(n, p[1]) == da for p in cs): continue
                    bad.append((a, b, c))
    return bad



def sc(v, N): return tuple(x * N for x in v)


def mx(m, P): return max(dot(m, p) for p in P)


def mn(m, P): return min(dot(m, p) for p in P)


def cut(m, ps, qs):
    a = None
    for p in ps:
        da = dot(m, p)
        if all(dot(m, x) <= da for x in ps) and all(dot(m, x) >= da for x in qs): a = p; break
    if a is None: return None
    da = dot(m, a)
    return [p for p in ps if dot(m, p) == da], [q for q in qs if dot(m, q) == da]


def find_cert(ps, qs, dirs, cands, depth=0):
    """list of indices into dirs (extended when needed) such that lineOK succeeds"""
    if len(ps) <= 2 or len(qs) <= 2: return []
    if depth > 3: return None
    best = None
    for k, m in enumerate(dirs):
        st = cut(m, ps, qs)
        if st is None: continue
        if len(st[0]) <= 2 or len(st[1]) <= 2: return [k]
    for m in cands(ps, qs):
        st = cut(m, ps, qs)
        if st is None: continue
        if len(st[0]) == len(ps) and len(st[1]) == len(qs): continue
        sub = find_cert(st[0], st[1], dirs, cands2(m), depth + 1)
        if sub is not None:
            if m not in dirs: dirs.append(m)
            cert = [dirs.index(m)] + sub
            if best is None or len(cert) < len(best): best = cert
            if len(cert) == 1: break
    return best


def cands(ps, qs):
    out = []
    def add(m):
        if iszero(m): return
        m = intnormal(m)
        for s in (m, vsc(Q(-1), m)):
            if s not in out: out.append(s)
    for P in (ps, qs):
        if len(P) >= 4:
            for n, d, F in faces(P): add(n)
    ea = [vsub(a, b) for a, b in itertools.combinations(ps, 2)]
    eb = [vsub(a, b) for a, b in itertools.combinations(qs, 2)]
    for u in ea:
        for w in eb: add(cross(u, w))
    return out


def cands2(m):
    def f(ps, qs):
        out = []
        pts = ps + qs
        for a, b in itertools.combinations(pts, 2):
            u = cross(m, vsub(a, b))
            if iszero(u): continue
            u = intnormal(u)
            for s in (u, vsc(Q(-1), u)):
                if s not in out: out.append(s)
        return out
    return f


def lst(xs): return '[' + ', '.join(xs) + ']'


def wrap(s): return '\n'.join(textwrap.wrap(s, 116, subsequent_indent='    ', break_long_words=False))


def piece_recs(ds, bodies, BF, dirs, N, i):
    """the contact records of body i and the cutting directions of its other pairs of parts"""
    recs = []; sepc = []
    for pa, part in enumerate(bodies[i]):
        row = []
        for j in range(len(bodies)):
            if j == i: row.append([]); continue
            rj = []
            for pb, partb in enumerate(bodies[j]):
                got = None
                for (na, da, Fa) in BF[i][pa]:
                    for (nb, db, Fb) in BF[j][pb]:
                        if not iszero(cross(na, nb)) or dot(na, nb).sign() >= 0: continue
                        if dot(na, Fb[0]) != da: continue
                        C = clip(Fa, Fb, na)
                        if C: got = (intnormal(na), [sc(v, N) for v in Fa], [sc(v, N) for v in Fb[::-1]], [sc(v, N) for v in C])
                if got:
                    n, F, G, C = got
                    recs.append(f'⟨{pa}, {j}, {pb}, {zv(n)}, {lst(zv(v) for v in F)}, {lst(zv(v) for v in G)}, {lst(zv(v) for v in C)}⟩')
                    rj.append([])
                else:
                    cert = find_cert(part, partb, dirs, cands)
                    assert cert is not None, (ds, i, pa, j, pb)
                    rj.append(cert)
            row.append(rj)
        sepc.append(row)
    return recs, sepc


HDR = ('module\n\n{imports}\n\n@[expose] public section\n\n/-! {doc} -/\n\nnamespace Rec066.{pre}\n\n'
       'open DictoHeptahedraProof Rec066\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')


def emit(ds):
    pre, N, PER, u = SETS[ds]
    u = tuple(Q(x) for x in u)
    R = pickle.load(open(os.path.join(REC, 'data', f'{ds}-result.pkl'), 'rb'))
    res, bodies = R['res'], R['bodies']
    bodies0 = [[uniq(list(part)) for part in b] for b in bodies]
    BF = [[faces(part) for part in b] for b in bodies0]
    bodies = [[[sc(v, N) for v in part] for part in b] for b in bodies0]
    if ds in LAYER: assert formula(ds) == bodies, ds
    lib = open(os.path.join(LIB, f'{pre}.lean')).read()
    dirs = []
    for s in ((1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
        v = tuple(Q(x) for x in s); dirs += [v, vsc(Q(-1), v)]
    ndirs = len(dirs)
    tags = [(r['i'], f"p{r['i']:03d}") for r in res]
    L = [HDR.format(imports=f'public import Rec066.HeldLayer\npublic import Rec066.{pre}', pre=pre,
                    doc='The bodies of the layer (written by `gen_layer.py` from the exact data of the study).')]
    if ds in LAYER:
        L.append('\n' + LAYER[ds])
    else:
        V = []
        for b in bodies:
            for part in b:
                for v in part:
                    if v not in V: V.append(v)
        L.append('\n/-- The corners of the layer. -/\ndef verts : List ZV :=\n  [' + ', '.join(zv(v) for v in V) + ']\n')
        L.append('\n/-- The bodies of the layer by the numbers of their corners: each body a list of convex parts. -/\n'
                 'def idx : List (List (List ℕ)) :=\n  ' +
                 str([[[V.index(v) for v in part] for part in b] for b in bodies]).replace(' ', '') + '\n')
        L.append('\n/-- The layer: 68 face pyramids, 48 Admiral Caps (two convex parts each) and 8 icosahedra. -/\n'
                 'def layer : List Body := idx.map fun B => B.map fun P => P.map fun k => verts.getD k default\n')
    CH = 10
    chunks = [bodies[k:k + CH] for k in range(0, len(bodies), CH)]
    for k, ch in enumerate(chunks):
        L.append(f'\n/-- Bodies {k * CH} to {k * CH + len(ch) - 1} of the layer. -/\ndef layer{k} : List Body :=\n  [' +
                 ',\n   '.join(lst(lst(zv(v) for v in part) for part in b) for b in ch) + ']\n')
    L.append('\n/-- The bodies of the layer, written out: each a list of convex parts, each part a list of corners. -/\n'
             'def layerLit : List Body :=\n  ' + ' ++ '.join(f'layer{k}' for k in range(len(chunks))) + '\n')
    L.append('\ntheorem layer_eq : layer = layerLit := by decide +kernel\n')
    L.append('\n/-- The direction across the layer. -/\ndef u : ZV := ' + zv(u) + '\n')
    L.append('\n/-- The tested pieces: the number of the body and its contact corners. -/\n'
             'def tested : List (ℕ × List Contact) :=\n  [' + ', '.join(f'({i}, cs_{tag})' for i, tag in tags) + ']\n')
    P = []
    for r in res:
        i = r['i']; tag = f'p{i:03d}'
        recs, sepc = piece_recs(ds, bodies, BF, dirs, N, i)
        s = (f'\ndef recs_{tag} : List Rec :=\n  [' + ',\n   '.join(recs) + ']\n'
             f'def sep_{tag} : List (List (List (List ℕ))) :=\n  ' + str(sepc).replace(' ', '') + '\n'
             f'theorem {tag}_chk : chkBody layerLit {i} cs_{tag} recs_{tag} dirs sep_{tag} = true := by decide +kernel\n'
             f'theorem {tag}_sur : chkSur layerLit u {i} cs_{tag} = true := by decide +kernel\n')
        P.append(s)
        print(ds, tag, 'recs', len(recs), 'dirs', len(dirs), flush=True)
    assert len(dirs) == ndirs, 'new directions'
    L.append('\n/-- The directions of the planes that cut apart the pairs of parts that do not meet in a polygon. -/\n'
             'def dirs : List ZV :=\n  [' + ',\n   '.join(zv(m) for m in dirs) + ']\n')
    L.append(f'\nend Rec066.{pre}\n')
    open(os.path.join(OUT, f'{pre}Layer.lean'), 'w').write(''.join(L))
    mods = []
    for k in range(0, len(P), PER):
        name = f'{pre}Pieces{k // PER + 1}'; mods.append(name)
        open(os.path.join(OUT, name + '.lean'), 'w').write(
            HDR.format(imports=f'public import Rec066.{pre}Layer', pre=pre,
                       doc='The contact polygons of tested pieces (faces `F`, `G` and polygon `C` of every touching pair of '
                           'parts), the directions\nthat cut apart every other pair, and the kernel checks of the contact data '
                           '(`chkBody`) and of the faces (`chkSur`).\nWritten by `gen_layer.py`.') +
            ''.join(P[k:k + PER]) + f'\nend Rec066.{pre}\n')
    locked = [(i, tag) for i, tag in tags if f'theorem {tag}_locked' in lib]
    low = pre.lower()
    A = [HDR.format(imports='\n'.join(f'public import Rec066.{m}' for m in mods), pre=pre,
                    doc='The contact data of the tested pieces are right, every face of a tested piece is on the surface '
                        'of the layer\nor carries a contact, and no locked piece can make a small rigid motion. Written by '
                        '`gen_layer.py`.')]
    def cases(f):
        return ('  intro p hp\n  simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at hp\n' +
                wrap('  rcases hp with ' + ' | '.join('rfl' for _ in tags)) + '\n' +
                ''.join(f'  · exact {f(tag)}\n' for i, tag in tags))
    A.append(f'\n/-- The contact corners of every tested piece are the corners of the polygons in which its parts meet the '
             f'parts of\nother bodies. -/\ntheorem {low}_contacts : ∀ p ∈ tested, ContactData layer p.1 p.2 := by\n'
             '  rw [layer_eq]\n' + cases(lambda tag: f'(contactData_of_chk {tag}_chk).1'))
    A.append(f'\n/-- Every face of every tested piece is on the surface of the layer, or inside its own body, or carries a '
             f'contact. -/\ntheorem {low}_interior : ∀ p ∈ tested, Surrounded layer u p.1 p.2 := by\n'
             '  rw [layer_eq]\n' + cases(lambda tag: f'surrounded_of_chk {tag}_sur'))
    if locked:
        A.append(f'\n/-- No locked piece can make a small rigid motion, the other bodies fixed. -/\n' +
                 wrap(f'theorem {low}_held : ∀ i ∈ [' + ', '.join(str(i) for i, tag in locked) + '], HeldIn layer i := by') +
                 '\n  rw [layer_eq]\n  intro i hi\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi\n' +
                 wrap('  rcases hi with ' + ' | '.join('rfl' for _ in locked)) + '\n' +
                 ''.join(f'  · exact heldIn_of_chk {tag}_chk (by decide) {tag}_locked\n' for i, tag in locked))
    free = [(i, tag) for i, tag in tags if f'theorem {tag}_slideFree_allFaces' in lib]
    if free:
        nm, base = ('face_pyramids_base', 'base_{}') if ds == 'admiral' else (f'{low}_base', 'bottom faces_{}')
        A.append(f'\n/-- The base of every free piece lies on the surface of the layer. -/\n' +
                 wrap(f'theorem {nm} : ∀ p ∈ ([' + ', '.join(f'({i}, {base.format(tag)})' for i, tag in free) +
                      '] : List (ℕ × Face)), OnSurface layer u p.1 p.2 := by') +
                 '\n  rw [layer_eq]\n  exact onSurface_of_chk (by decide +kernel)\n')
    A.append(f'\nend Rec066.{pre}\n')
    open(os.path.join(OUT, f'{pre}Held.lean'), 'w').write(''.join(A))
    pickle.dump({'bodies': bodies, 'tags': tags, 'N': N, 'mods': mods, 'locked': locked}, open(os.path.join(OUT, f'{ds}-layer.pkl'), 'wb'))


if __name__ == '__main__':
    for ds in sys.argv[3:] or list(SETS):
        emit(ds)
