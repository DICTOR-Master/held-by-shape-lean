# Held by Shape Alone, Propositions 1 and 2: the octet's mixed layer and the Admiral layer (Lean 4 + Mathlib)

A Lean 4 / Mathlib formalisation of **Propositions 1 and 2 of DICTO's paper *Held by Shape Alone: the Octet's Mixed
Layer and the Admiral Layer*** (paper #101, Zenodo, version 1, DICTO DOI: 10.5281/zenodo.24030329), with the two
calibrations of Proposition 2.

Version 2 (22 December 2026) adds Proposition 1 (in one (111) layer of the octet every octahedron is locked and every
tetrahedron lifts straight out through its face on the layer's surface), states that each free piece leaves along the
outward normal of its base (`face_pyramids_exit`, `cubes_exit`), and states that scaling the data by positive factors
leaves `Locked`, `SlideLocked`, `Free` and `SlideFree` unchanged (`locked_scale`, `slideLocked_scale`, `free_scale`,
`slideFree_scale`). The 24 theorems of version 1 (registered as PALOMAR-2026-12-21-000076) are unchanged.

Author and maintainer: DICTO. The Lean code was written with Claude (Anthropic); see `formalization.yaml`, section
`automation`.

## The theorems

A piece of a layer, with reference point `c`, touches neighbours that are held fixed. Each contact corner is a pair
`(n, q)`: the outward normal `n` of the piece's face and one corner `q` of the contact polygon (the exact overlap of the
two touching faces). A first-order motion, velocity `v` and turning rate `ω` in ℝ³, is admissible (`Admissible c cs v ω`)
when `(v + ω × (q − c)) · n ≤ 0` at every contact corner. Then

- `Locked c cs`: only `v = ω = 0` is admissible (locked against all small slides and twists);
- `SlideLocked c cs`: only `v = 0` is admissible with `ω = 0`;
- `Free c cs`: some nonzero `(v, ω)` is admissible; `SlideFree c cs`: some nonzero slide `v` (with `ω = 0`) is;
- `IsFace c ps f`: `f` (outward normal `f.1`, corners `f.2`) is a face of the convex piece with corners `ps` and centre
  `c`: at least three corners of the piece on one plane perpendicular to `f.1`, every corner on its inner side, the
  centre strictly inside (the definition does not require the listed corners to be distinct or to be all the piece's
  corners on that plane; the faces used are written out in `Challenge.lean`, where this is seen by inspection);
- `LiftsOut c fs b`: `b` is a face of the piece and the slide along its outward normal `b.1` is admissible at every
  listed corner `fs` (the piece lifts straight out through `b`).

All data are exact in ℤ[φ], φ the golden ratio (`(a, b)` is `a + bφ`). The compared theorems (namespace `HeldByShape`):

| Lean | statement |
|---|---|
| `Octet.octet_octahedra_locked` | Proposition 1: every octahedron of the octet's (111) layer (every translate by `lv a b`) is `Locked` |
| `Octet.octet_tetrahedra_lift` | Proposition 1: every tetrahedron of the layer (both kinds, every translate) `LiftsOut` through its face on the layer's surface, and `u · m < 0` for that face's outward normal `u` and every side normal `m` |
| `Octet.octet_faces`, `Octet.octet_layer`, `Octet.octet_shared` | the layer: every listed face of the octahedron and of the two tetrahedra is a face with outward normal; all corners lie between the planes `x + y + z = ±2`, every surface face on one of them; every side face is a whole face of a neighbouring piece of the layer with the opposite normal, so the contact polygons are the whole side faces (stated for the octahedron and the two tetrahedra at the origin; for their translates by `lv a b` it follows by translating the layer, by hand) |
| `Admiral.admiral_caps_locked` | the 21 interior Admiral Caps of the Admiral layer of #47 are `Locked` |
| `Admiral.icosahedra_locked` | its 3 icosahedra are `Locked` |
| `Admiral.face_pyramids_locked` | 18 of its face pyramids are `Locked` |
| `Admiral.face_pyramids_free` | the other 4 tested face pyramids are `SlideFree` |
| `Admiral.p012_slideFree_allFaces`, `p042_…`, `p050_…`, `p057_…` | each free pyramid has a nonzero slide admissible at every corner of every face except its base |
| `Admiral.face_pyramids_exit` | each of the 4 free pyramids `LiftsOut` through its base (`base_p…`), and `u · m < 0` for the base's outward normal `u` and every other face normal `m`; its contact corners are among those faces' corners |
| `Dyskin.dyskin_tetrahedra_locked` | calibration: the 21 interior blocks of the tetrahedron layer of Dyskin et al. are `Locked` |
| `Cubes.cubes_free` | calibration: the 12 tested upright cubes are `SlideFree` |
| `Cubes.p009_slideFree_allFaces`, … (12) | each tested cube has a nonzero slide admissible at every corner of every face except its bottom face (z = 0, outward normal −e₃; the face at z = 2 is included), so the checks describe a slide toward the bottom face in these coordinates |
| `Cubes.cubes_exit` | each of the 12 cubes `LiftsOut` through its bottom face (`bottom`: outward normal −e₃, the corners at z = 0); its contact corners are among the corners of its other faces |
| `slideLocked_of_locked`, `free_of_slideFree`, `slideFree_of_liftsOut` | `Locked → SlideLocked`, `SlideFree → Free` and `LiftsOut → SlideFree`: slides alone and slides with twists give the same counts |
| `locked_scale`, `slideLocked_scale`, `free_scale`, `slideFree_scale` | scaling the corners and the centre by `k` with `ev k > 0` and the normals by `m` with `ev m > 0` (`scaleData`) leaves `Locked`, `SlideLocked`, `Free` and `SlideFree` unchanged (`slideLocked_scale` and `slideFree_scale` assume only `ev m > 0`) |

Each aggregate theorem reads `∀ p ∈ [(c_p029, cs_p029), …], Locked p.1 p.2` (or `SlideFree`), the list naming every
piece, and every `c_p…` and `cs_p…` is written out in `Challenge.lean`. The Admiral data are 80 times the exact frame of
the study, the cubes 2 times, the Dyskin layer 1 time; the scaling theorems show that `Locked`, `SlideLocked`, `Free`
and `SlideFree` do not change when the data are scaled by positive factors in ℤ[φ]; `LiftsOut`, `IsFace` and the signs
`u · m < 0` have no scaling statement (they are homogeneous in the data, seen by inspection, not compared). The study's frame itself, with coordinates in ℚ(φ), is not a Lean object. The octet layer is written 2 times the octet whose octahedron has the corners `±eᵢ`: the
octahedron `oc` with corners `±2eᵢ`, the tetrahedron `tu` with a face on the plane `x + y + z = 2` and its opposite
corner on `x + y + z = −2`, `td = −tu`, and their translates by `lv a b = a (2, −2, 0) + b (0, 2, −2)`. That `oc` is a
regular octahedron and `tu`, `td` regular tetrahedra of the same edge √8 is read off the coordinates; it is not a
compared statement.

## Correspondence with the paper

| Paper #101 | Lean (`Challenge.lean`, namespace `HeldByShape`) |
|---|---|
| Proposition 1: in a single (111) layer of the octet every octahedron is locked, against slides and twists alike | `Octet.octet_octahedra_locked` (with `slideLocked_of_locked`), on the layer of `octet_faces`, `octet_layer`, `octet_shared` |
| Proposition 1: every tetrahedron is free: it can be lifted straight out through its face on the layer's surface (`u · m = −1/3 < 0` in the paper's proof) | `Octet.octet_tetrahedra_lift` (with `slideFree_of_liftsOut`, `free_of_slideFree`) |
| Proposition 2: every interior Admiral Cap locked against all small slides and twists | `Admiral.admiral_caps_locked` |
| Proposition 2: every icosahedron locked | `Admiral.icosahedra_locked` |
| Proposition 2: of the face pyramids tested, 18 locked and 4 free | `Admiral.face_pyramids_locked`, `Admiral.face_pyramids_free`, the four `…_slideFree_allFaces` |
| Section 3 and Figure 3: a face pyramid whose base lies on the layer's surface is lifted straight out along the normal of its base (`u · m < 0`) | `Admiral.face_pyramids_exit` |
| Calibration: Dyskin's tetrahedron layer, all 21 interior blocks locked | `Dyskin.dyskin_tetrahedra_locked` |
| Calibration: a layer of upright cubes, every cube free and lifts straight out | `Cubes.cubes_free`, the twelve `…_slideFree_allFaces`, `Cubes.cubes_exit` |
| Slides alone and slides with twists give the same counts | `slideLocked_of_locked`, `free_of_slideFree` |

Not formalised: that the exact data of Proposition 2 are the contact corners of the Admiral layer of #47, of Dyskin's
layer and of the cube layer (they were computed in exact ℚ(φ) arithmetic by the study's Python code, with
Sutherland–Hodgman clipping of every pair of touching faces, and enter Lean as definitions); which pieces of a layer are
interior and tested (the outer ring is not tested); that `base_p…` is the base of the face pyramid and lies on the
layer's surface (it is given as data: Lean proves it is a face of the piece's listed corners and that every contact
corner lies on another face); that the translates of `oc`, `tu` and `td` fill the octet's (111)
slab without overlap (the octet itself, from #47 and #92; Lean proves that every side face is a whole face of a
neighbour, not that the pieces tile the slab); the conclusion that the layer holds itself together, a first-order
statement about one piece at a time, as in the paper. `Locked` and `LiftsOut` use the face contacts only: pieces that
meet only along an edge or at a corner give no condition, and a finite collision-free path out of the layer is not a
compared statement. The cube calibration covers the 12 cubes of the Lean data; the
caption of the paper's Figure 4 says nine.

## Proof account

`Rec066/Lock.lean` turns exact certificates into the two kinds of statement. **Locked** (`locked_of_chk`): for each of
the twelve targets `±eᵢ` in ℝ⁶ = (v, ω), a list of nonnegative ℤ[φ] multipliers `λₖ` on contact corners and a positive
integer `D` with `Σ λₖ (nₖ, (qₖ − c) × nₖ) = D · target` exactly; every admissible motion then has every coordinate
`≤ 0` and `≥ 0`, so it is zero. This is the easy direction of Farkas' lemma (J. Farkas, 1902): the certificates are
checked, not searched, in Lean. **Free** (`slideFree_of_chk`): an exact translation `u ≠ 0` with `u · n ≤ 0` at every
contact corner. Every check is a decision on ℤ[φ] pairs, decided by the kernel (`decide +kernel`); positivity of
`a + bφ` is decided exactly through the norm `a² + ab − b²` (`DictoHeptahedra/ZPhi.lean`, `ev_pos`). The certificates
(`cert_p…`, `u_p…`) were found by exact linear programming in the study and are rechecked in full by Lean.

**Proposition 1** (`Rec066/Octet.lean`). The octahedron's twelve certificates (`cert_oc`) are the paper's argument in
exact form: the three rows of one face add up to `(3m, 0)`, so two faces give `±eᵢ` for `v`; the rows of a corner `r` of
the face `m` and of the corner `−r` of the face `−m` add up to `(0, 2 r × m)`, and two such pairs give `±eᵢ` for `ω`.
`locked_shift` carries the octahedron at `0` to every translate. Each tetrahedron's surface normal `u` has `u · m < 0`
for its three side normals `m`, checked exactly; `liftsOut_shift` carries this to every translate. `octet_faces`,
`octet_layer` and `octet_shared` are decided by the kernel: the bounded search over `a, b ∈ {−1, 0, 1}` finds, for each
side face, the neighbour that has it as a whole face. **Exits** (`face_pyramids_exit`, `cubes_exit`): `IsFace` of the
base and the sign of `u · n` at every listed corner, checked exactly (`chkExit`, `chkExitW`). **Scaling**
(`locked_scale`, …): a motion `(v, ω)` is admissible for the scaled data exactly when `(v, k ω)` is admissible for the
data (the normal factor `m > 0` does not change a sign).

## Files

| file | content |
|---|---|
| `Challenge.lean` | the definitions and the 36 statements, every proof `sorry`; imports only Mathlib |
| `Solution.lean` | the same text, each proof taken from the library |
| `Rec066/Lock.lean` | admissible motions, locked and free pieces, the certificate checks and their soundness; scaling and translation; faces and lifting out |
| `Rec066/Octet.lean` | Proposition 1: the octet's (111) layer, the octahedron's certificate, the tetrahedra's exits |
| `Rec066/Admiral.lean` | the Admiral layer: exact data and certificates of 46 pieces, the bases of the 4 free pyramids |
| `Rec066/Dyskin.lean`, `Rec066/Cubes.lean` | the two calibration layers |
| `DictoHeptahedra/ZPhi.lean` | exact arithmetic in ℤ[φ] and its evaluation in ℝ |
| `scripts/mk_challenge.py` | writes `Challenge.lean` and `Solution.lean` from the library text |

The `Rec066` and `DictoHeptahedra` modules are those of DICTO's Lean library, unchanged except for the module header
(`module`, `public import`, `@[expose] public section`); the Python generators named in their comments
(`export_lean.py`, `lp_exact.py`) stay in the library and are not needed to check the entry. `Challenge.lean` copies their definitions and statements
character for character, the exact data written on one line each with the spaces inside their values removed, to fit
Palomar's caps of 1,000 lines and 100 KiB. `DictoHeptahedra/ZPhi.lean` is the same file as in DICTO's registered entries for papers #126
(https://github.com/DICTOR-Master/heptahedra-carbon-cages-lean, Palomar PALOMAR-2026-12-04-000069) and #136
(https://github.com/DICTOR-Master/dicto-heptahedra-networks-lean, Palomar PALOMAR-2026-12-18-000123 v1).

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The 36 theorems depend only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. Neither `sorry` (outside `Challenge.lean`) nor `native_decide` is used. Every Lean
file uses the module system.

## How to check

```
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```

`scripts/check-lean-sources.py`, `scripts/verify-comparator.sh` and `scripts/validate-formalization.rb` come from
Palomar's entry template (PalomarRegistry). `verify-comparator.sh` runs `lake comparator` with Lean's kernel and the
toolchain's independent kernels NanoDa and con-ron, as Palomar does (`CON_RON_JOBS=1` runs con-ron with one job, for
smaller machines). The entry is submitted through Palomar's form, https://submit.palomar-registry.org/.

## Credits

Topological interlocking, the interlocking tetrahedron layer used as the calibration, and the interlocking layers of
the Platonic solids are those of A. V. Dyskin, Y. Estrin, A. J. Kanel-Belov and E. Pasternak (Scripta Materialia 44,
2001; Phil. Mag. Lett. 83, 2003). The locking certificates use the easy direction of Farkas' lemma (J. Farkas, J. reine
angew. Math. 124, 1902). The contact polygons were computed with Sutherland–Hodgman clipping. Pacioli's icosahedron in
the octahedron is from *Divina proportione* (1509). The Admiral Caps (Kaleidohedra finding F21) and the Admiral layer
(#47) are DICTO's, with their names. The tetrahedron and octahedron interlockings inside the tetrahedral–octahedral
honeycomb are those of R. Akpanya, T. Goertzen and A. C. Niemeyer (2024, arXiv:2405.01944); the locking of a layer of
octahedra is known (Dyskin et al.). New in Proposition 1 is the mixed (111) layer with its split.

## Papers

- DICTO, *Held by Shape Alone: the Octet's Mixed Layer and the Admiral Layer* (paper #101), Zenodo, version 1, DICTO
  DOI: 10.5281/zenodo.24030329.
- DICTO, *Every Mix of the Platonic Solids Fills Space* (#47), Zenodo, DICTO DOI: 10.5281/zenodo.23551326.

## Licence

Apache-2.0 (see `LICENSE`). Copyright 2026 DICTO.

## Other work by DICTO

- ORCID (all works): https://orcid.org/0009-0001-2620-2036
- Website: https://dictospheres.com
