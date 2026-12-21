# Held by Shape Alone, Proposition 2: the Admiral layer locks (Lean 4 + Mathlib)

A Lean 4 / Mathlib formalisation of **Proposition 2 of DICTO's paper *Held by Shape Alone: the Octet's Mixed Layer and
the Admiral Layer*** (paper #101, Zenodo, version 1, DICTO DOI: 10.5281/zenodo.24030329), with its two calibrations.

Author and maintainer: DICTO. The Lean code was written with Claude (Anthropic); see `formalization.yaml`, section
`automation`.

## The theorems

A piece of a layer, with reference point `c`, touches neighbours that are held fixed. Each contact corner is a pair
`(n, q)`: the outward normal `n` of the piece's face and one corner `q` of the contact polygon (the exact overlap of the
two touching faces). A first-order motion, velocity `v` and turning rate `ω` in ℝ³, is admissible (`Admissible c cs v ω`)
when `(v + ω × (q − c)) · n ≤ 0` at every contact corner. Then

- `Locked c cs`: only `v = ω = 0` is admissible (locked against all small slides and twists);
- `SlideLocked c cs`: only `v = 0` is admissible with `ω = 0`;
- `Free c cs`: some nonzero `(v, ω)` is admissible; `SlideFree c cs`: some nonzero slide `v` (with `ω = 0`) is.

All data are exact in ℤ[φ], φ the golden ratio (`(a, b)` is `a + bφ`). The compared theorems (namespace `HeldByShape`):

| Lean | statement |
|---|---|
| `Admiral.admiral_caps_locked` | the 21 interior Admiral Caps of the Admiral layer of #47 are `Locked` |
| `Admiral.icosahedra_locked` | its 3 icosahedra are `Locked` |
| `Admiral.face_pyramids_locked` | 18 of its face pyramids are `Locked` |
| `Admiral.face_pyramids_free` | the other 4 tested face pyramids are `SlideFree` |
| `Admiral.p012_slideFree_allFaces`, `p042_…`, `p050_…`, `p057_…` | each free pyramid has a nonzero slide admissible at every corner of every face except its base |
| `Dyskin.dyskin_tetrahedra_locked` | calibration: the 21 interior blocks of the tetrahedron layer of Dyskin et al. are `Locked` |
| `Cubes.cubes_free` | calibration: the 12 tested upright cubes are `SlideFree` |
| `Cubes.p009_slideFree_allFaces`, … (12) | each tested cube has a nonzero slide admissible at every corner of every face except its bottom face (z = 0, outward normal −e₃; the face at z = 2 is included), so the checks describe a slide toward the bottom face in these coordinates |
| `slideLocked_of_locked`, `free_of_slideFree` | `Locked → SlideLocked` and `SlideFree → Free`: slides alone and slides with twists give the same counts |

Each aggregate theorem reads `∀ p ∈ [(c_p029, cs_p029), …], Locked p.1 p.2` (or `SlideFree`), the list naming every
piece, and every `c_p…` and `cs_p…` is written out in `Challenge.lean`. The Admiral data are 80 times the exact frame of
the study, the cubes 2 times, the Dyskin layer 1 time.

## Correspondence with the paper

| Paper #101 | Lean (`Challenge.lean`, namespace `HeldByShape`) |
|---|---|
| Proposition 2: every interior Admiral Cap locked against all small slides and twists | `Admiral.admiral_caps_locked` |
| Proposition 2: every icosahedron locked | `Admiral.icosahedra_locked` |
| Proposition 2: of the face pyramids tested, 18 locked and 4 free | `Admiral.face_pyramids_locked`, `Admiral.face_pyramids_free`, the four `…_slideFree_allFaces` |
| Calibration: Dyskin's tetrahedron layer, all 21 interior blocks locked | `Dyskin.dyskin_tetrahedra_locked` |
| Calibration: a layer of upright cubes, every cube free | `Cubes.cubes_free`, the twelve `…_slideFree_allFaces` |
| Slides alone and slides with twists give the same counts | `slideLocked_of_locked`, `free_of_slideFree` |

Not formalised: Proposition 1 (the octet's mixed (111) layer: every octahedron locked, every tetrahedron free), whose
proof in the paper is a general argument and is not in Lean; that the exact data are the contact corners of the
Admiral layer of #47, of Dyskin's layer and of the cube layer (they were computed in exact ℚ(φ) arithmetic by the study's
Python code, with Sutherland–Hodgman clipping of every pair of touching faces, and enter Lean as definitions); which
pieces of a layer are interior and tested (the outer ring is not tested); that a free piece leaves along the normal of
its base (the statements say that a nonzero admissible slide exists; the witness, along the base normal, is in the
proof); that locking is unchanged by scaling the data; the conclusion that the layer holds itself together, a
first-order statement about one piece at a time, as in the paper. The cube calibration covers the 12 cubes of the
Lean data; the caption of the paper's Figure 4 says nine.

## Proof account

`Rec066/Lock.lean` turns exact certificates into the two kinds of statement. **Locked** (`locked_of_chk`): for each of
the twelve targets `±eᵢ` in ℝ⁶ = (v, ω), a list of nonnegative ℤ[φ] multipliers `λₖ` on contact corners and a positive
integer `D` with `Σ λₖ (nₖ, (qₖ − c) × nₖ) = D · target` exactly; every admissible motion then has every coordinate
`≤ 0` and `≥ 0`, so it is zero. This is the easy direction of Farkas' lemma (J. Farkas, 1902): the certificates are
checked, not searched, in Lean. **Free** (`slideFree_of_chk`): an exact translation `u ≠ 0` with `u · n ≤ 0` at every
contact corner. Every check is a decision on ℤ[φ] pairs, decided by the kernel (`decide +kernel`); positivity of
`a + bφ` is decided exactly through the norm `a² + ab − b²` (`DictoHeptahedra/ZPhi.lean`, `ev_pos`). The certificates
(`cert_p…`, `u_p…`) were found by exact linear programming in the study and are rechecked in full by Lean.

## Files

| file | content |
|---|---|
| `Challenge.lean` | the definitions and the 24 statements, every proof `sorry`; imports only Mathlib |
| `Solution.lean` | the same text, each proof taken from the library |
| `Rec066/Lock.lean` | admissible motions, locked and free pieces, the certificate checks and their soundness |
| `Rec066/Admiral.lean` | the Admiral layer: exact data and certificates of 46 pieces |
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

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The 24 theorems depend only on the axioms `propext`,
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
(#47) are DICTO's, with their names.

## Papers

- DICTO, *Held by Shape Alone: the Octet's Mixed Layer and the Admiral Layer* (paper #101), Zenodo, version 1, DICTO
  DOI: 10.5281/zenodo.24030329.
- DICTO, *Every Mix of the Platonic Solids Fills Space* (#47), Zenodo, DICTO DOI: 10.5281/zenodo.23551326.

## Licence

Apache-2.0 (see `LICENSE`). Copyright 2026 DICTO.

## Other work by DICTO

- ORCID (all works): https://orcid.org/0009-0001-2620-2036
- Website: https://dictospheres.com
