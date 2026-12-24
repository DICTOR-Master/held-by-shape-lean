#!/usr/bin/env python3
"""Write the modules for the pieces of the Admiral layer outside the study's tested set: the 5 other icosahedra and
the 27 other Admiral Caps. For each: its exact contact corners in the layer (the study's `analyse`), a locking
certificate when it has one, its contact records for `chkBody`, and for a cap either the check `chkSur` (every face on
the surface, inside the body or in contact) or a face that is not (`chkNotSur`).
Needs the study's Python modules and data, as gen_layer.py does; not needed to check the entry.
Usage: gen_more.py <study dir> <Rec066 dir>"""
import os, sys, pickle, io, contextlib
import gen_layer as G
from gen_layer import Q, vsub, cross, dot, iszero, faces, uniq, zp, zv, intnormal, lcm, den, lst, wrap, sc, HDR
from lp_exact import analyse, solve_exact
from export_lean import row, target

REC, OUT = sys.argv[1], sys.argv[2]
N, PER = 80, 8
D = pickle.load(open(os.path.join(REC, 'data', 'exact-bodies.pkl'), 'rb'))
kinds, ids, sig = D['kinds'], D['ids'], D['sig']
u = (Q(1), Q(1), Q(1))
bodies0 = [[uniq(list(part)) for part in b] for b in D['bodies']]
BF = [[faces(part) for part in b] for b in bodies0]
bodies = [[[sc(v, N) for v in part] for part in b] for b in bodies0]
allpts = [q for b in bodies0 for ps in b for q in ps]
which = [i for i in range(len(bodies0)) if kinds[i] != 'face pyramid' and i not in ids]
with contextlib.redirect_stdout(io.StringIO()):
    res = analyse(D['bodies'], kinds, which, surface_normal=(Q(sig), Q(sig), Q(sig)), tag='more')


def open_face(i, cs):
    """a face of body i that is not on the surface of the layer, not inside the body and without a contact"""
    for ps in bodies0[i]:
        for n, d, F in faces(ps):
            if iszero(cross(n, u)) and all((d - dot(n, q)).sign() >= 0 for q in allpts): continue
            if any(qs is not ps and all(a in qs for a in F) for qs in bodies0[i]): continue
            if any(iszero(cross(p[0], n)) and dot(p[0], n).sign() > 0 and dot(n, p[1]) == d for p in cs): continue
            return ps, F[:3]
    return None


dirs = []
for s in ((1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
    v = tuple(Q(x) for x in s); dirs += [v, G.vsc(Q(-1), v)]
ndirs = len(dirs)
Dt = [HDR.format(imports='public import Rec066.Admiral', pre='Admiral',
                 doc='The icosahedra and Admiral Caps of the layer outside the tested set of the study: exact contact '
                     'corners in the\nlayer, and locking certificates where they exist. Written by `gen_more.py`.')]
P = []; icos, capsin, capsrim, locked = [], [], [], []
for r in res:
    i = r['i']; tag = f'p{i:03d}'
    c = tuple(x * N for x in r['c'])
    cs = [(intnormal(n), tuple(x * N for x in qq)) for n, qq, j in r['contacts']]
    Dt.append(f"\n/-! piece {i}: {r['kind']}, {len(cs)} contact corners with {len(r['nb'])} neighbours -/\n")
    Dt.append(f'def c_{tag} : ZV := {zv(c)}\n')
    Dt.append(f'def cs_{tag} : List Contact :=\n  [' + ',\n   '.join(f'({zv(n)}, {zv(qq)})' for n, qq in cs) + ']\n')
    if r['status'] == 'locked':
        rows = [row(c, n, qq) for n, qq in cs]; cert = []
        for t, comb in enumerate(r['cert']):
            S = [k for lam, k in comb]
            y = solve_exact([[rows[k][jj] for k in S] for jj in range(6)], target(t))
            assert y is not None and all(v.sign() >= 0 for v in y)
            Dn = 1
            for v in y: Dn = lcm(Dn, den(v))
            lam = [v * Dn for v in y]
            cert.append((Dn, [(lam[a], S[a]) for a in range(len(S)) if lam[a] != 0]))
        cstr = '[' + ',\n   '.join(f'({Dn}, [' + ', '.join(f'({zp(l)}, cs_{tag}.getD {k} default)' for l, k in comb) + '])'
                                  for Dn, comb in cert) + ']'
        Dt.append(f'def cert_{tag} : List (ℕ × List (ZP × Contact)) :=\n  {cstr}\n')
        Dt.append(f'theorem {tag}_locked : Locked c_{tag} cs_{tag} :=\n  locked_of_chk c_{tag} cs_{tag} cert_{tag} (by decide +kernel)\n')
        locked.append(i)
    recs, sepc = G.piece_recs('admiral', bodies, BF, dirs, N, i)
    s = (f'\ndef recs_{tag} : List Rec :=\n  [' + ',\n   '.join(recs) + ']\n'
         f'def sep_{tag} : List (List (List (List ℕ))) :=\n  ' + str(sepc).replace(' ', '') + '\n'
         f'theorem {tag}_chk : chkBody layerLit {i} cs_{tag} recs_{tag} dirs sep_{tag} = true := by decide +kernel\n')
    if r['kind'] == 'icosahedron':
        assert r['status'] == 'locked'; icos.append(i)
    else:
        of = open_face(i, [(n, q) for n, q, j in r['contacts']])
        if of is None:
            assert r['status'] == 'locked'; capsin.append(i)
            s += f'theorem {tag}_sur : chkSur layerLit u {i} cs_{tag} = true := by decide +kernel\n'
        else:
            capsrim.append(i); ps, (a, b, cc) = of
            s += (f'theorem {tag}_nsur : chkNotSur layerLit u {i} cs_{tag} {lst(zv(sc(v, N)) for v in ps)}\n    '
                  f'{zv(sc(a, N))} {zv(sc(b, N))} {zv(sc(cc, N))} = true := by decide +kernel\n')
    P.append(s)
    print(tag, r['kind'], r['status'], 'recs', len(recs), flush=True)
assert len(dirs) == ndirs
Dt.append('\nend Rec066.Admiral\n')
open(os.path.join(OUT, 'AdmiralMore.lean'), 'w').write(''.join(Dt))
mods = []
for k in range(0, len(P), PER):
    name = f'AdmiralMorePieces{k // PER + 1}'; mods.append(name)
    open(os.path.join(OUT, name + '.lean'), 'w').write(
        HDR.format(imports='public import Rec066.AdmiralLayer\npublic import Rec066.AdmiralMore', pre='Admiral',
                   doc='The contact polygons of icosahedra and Admiral Caps outside the tested set, and the kernel checks of '
                       'their contact data\n(`chkBody`) and of their faces (`chkSur`, or `chkNotSur` with a face that is not '
                       'surrounded). Written by `gen_more.py`.') + ''.join(P[k:k + PER]) + '\nend Rec066.Admiral\n')
lib = open(os.path.join(OUT, 'Admiral.lean')).read()
tested = [r['i'] for r in pickle.load(open(os.path.join(REC, 'data', 'admiral-result.pkl'), 'rb'))['res']]
icos_all = sorted(icos + [i for i in tested if kinds[i] == 'icosahedron'])
capsin_all = sorted(capsin + [i for i in tested if kinds[i] == 'Admiral Cap'])
assert all(f'theorem p{i:03d}_locked' in lib for i in tested if kinds[i] != 'face pyramid')
assert sorted(icos_all + capsin_all + capsrim) == [i for i in range(len(kinds)) if kinds[i] != 'face pyramid']


def cases(name, L, f):
    return (f'  intro i hi\n  simp only [{name}, List.mem_cons, List.not_mem_nil, or_false] at hi\n' +
            wrap('  rcases hi with ' + ' | '.join('rfl' for _ in L)) + '\n' + ''.join(f'  · exact {f(i)}\n' for i in L))


def t(i): return f'p{i:03d}'


A = [HDR.format(imports='public import Rec066.AdmiralHeld\n' + '\n'.join(f'public import Rec066.{m}' for m in mods),
                pre='Admiral', doc='Every icosahedron of the layer is locked and held; every Admiral Cap is surrounded, '
                                   'locked and held, or has a face that\nis not surrounded (the rim of the layer). Written '
                                   'by `gen_more.py`.')]
A.append('\n/-- The icosahedra of the layer. -/\ndef icos : List ℕ := ' + str(icos_all) + '\n')
A.append('\n/-- The surrounded Admiral Caps of the layer. -/\ndef capsIn : List ℕ :=\n' + wrap('  ' + str(capsin_all)) + '\n')
A.append('\n/-- The Admiral Caps on the rim of the layer. -/\ndef capsRim : List ℕ :=\n' + wrap('  ' + str(capsrim)) + '\n')
A.append(f'''
/-- The bodies of two parts (the Admiral Caps) are those of `capsIn` and `capsRim`, the bodies of one part with 12
corners (the icosahedra) those of `icos`. -/
theorem kinds_listed : layer.length = {len(kinds)} ∧ ∀ i < {len(kinds)}, ((layer.getD i []).length = 2 ↔ i ∈ capsIn ++ capsRim) ∧
    ((layer.getD i []).map List.length = [12] ↔ i ∈ icos) := by
  rw [layer_eq]; decide +kernel

/-- Every icosahedron of the layer is locked on its contact corners and held. -/
theorem icosahedra_all_locked : ∀ i ∈ icos, (∃ c cs, ContactData layer i cs ∧ Locked c cs) ∧ HeldIn layer i := by
  rw [layer_eq]
''' + cases('icos', icos_all, lambda i: f'⟨⟨c_{t(i)}, cs_{t(i)}, (contactData_of_chk {t(i)}_chk).1, {t(i)}_locked⟩,\n      heldIn_of_chk {t(i)}_chk (by decide) {t(i)}_locked⟩'))
A.append('''
/-- Every surrounded Admiral Cap is locked on its contact corners and held. -/
theorem interior_caps_locked : ∀ i ∈ capsIn,
    (∃ c cs, ContactData layer i cs ∧ Surrounded layer u i cs ∧ Locked c cs) ∧ HeldIn layer i := by
  rw [layer_eq]
''' + cases('capsIn', capsin_all, lambda i: f'⟨⟨c_{t(i)}, cs_{t(i)}, (contactData_of_chk {t(i)}_chk).1, surrounded_of_chk {t(i)}_sur, {t(i)}_locked⟩,\n      heldIn_of_chk {t(i)}_chk (by decide) {t(i)}_locked⟩'))
A.append('''
/-- Every other Admiral Cap has a face that is not surrounded (the rim of the layer). -/
theorem rim_caps : ∀ i ∈ capsRim, ∃ cs, ContactData layer i cs ∧ ¬ Surrounded layer u i cs := by
  rw [layer_eq]
''' + cases('capsRim', capsrim, lambda i: f'⟨cs_{t(i)}, (contactData_of_chk {t(i)}_chk).1, not_surrounded_of_chk {t(i)}_nsur⟩'))
A.append('\nend Rec066.Admiral\n')
open(os.path.join(OUT, 'AdmiralAll.lean'), 'w').write(''.join(A))
print('icosahedra', icos_all, '\ncapsIn', len(capsin_all), capsin_all, '\ncapsRim', len(capsrim), capsrim, '\nlocked', locked, mods)
