# Held by Shape Alone, Propositions 1 and 2: the octet's mixed layer and the Admiral layer (Lean 4 + Mathlib)

A Lean 4 / Mathlib formalisation of **Propositions 1 and 2 of DICTO's paper *Held by Shape Alone: the Octet's Mixed
Layer and the Admiral Layer*** (paper #101, Zenodo, version 1, DICTO DOI: 10.5281/zenodo.24030329), with the two
calibrations of Proposition 2.

Version 2 (24 December 2026) adds Proposition 1 (in one (111) layer of the octet every octahedron is locked and every
tetrahedron lifts straight out through its face on the layer's surface), states that for each free piece the motion along the
outward normal of its base is admissible at first order (`face_pyramids_exit`, `cubes_exit`), and states that scaling the data by positive factors
leaves `Locked`, `SlideLocked`, `Free` and `SlideFree` unchanged (`locked_scale`, `slideLocked_scale`, `free_scale`,
`slideFree_scale`). It also proves three things that were read from the data before: the layer of Proposition 1 fills
its slab without overlap (`octet_slab_tiling`); the exact data of Proposition 2 and of the calibrations are the contact
corners of the layers, whose bodies are now Lean objects (`admiral_contacts`, `dyskin_contacts`, `cubes_contacts`, with
`…_interior` and `…_base`); and a locked piece cannot make any small rigid motion, beyond first order
(`held_of_locked`, `admiral_held`, `dyskin_held`, `octet_octahedra_held`). And it proves Proposition 2 for every
icosahedron of the Lean layer (`icosahedra_all_locked`, all 8) and for every surrounded Admiral Cap
(`interior_caps_locked`, 25; `rim_caps`: the other 23 have a face that is not surrounded). The 24 theorems of version 1 (registered as
PALOMAR-2026-12-21-000076) are unchanged.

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

A layer is a list of bodies (`Body`: a list of convex parts, each a list of corners; `hull ps` is the convex hull of a
part). For body `i` of a layer `L`:

- `ContactData L i cs`: every part of body `i` and every part of another body meet in a set that lies in a line, or in
  the convex hull of corners `C` that are all listed in `cs` with one normal `n` separating the two parts (`Sep`); and
  every entry `(n, q)` of `cs` has `n ≠ 0` separating a part of body `i` from a part of another body, the two parts
  meeting in a set that does not lie in a line and has `q` as an extreme point. So `cs` lists exactly the corners of
  the contact polygons of body `i`, each with the normal of its face;
- `Surrounded L u i cs`: every face of every part of body `i` is on the surface of the layer (its normal along `u`,
  the whole layer on its inner side), or is shared with another part of the same body, or carries a contact corner of
  `cs` (the condition is on the face's plane: it holds three corners of another part of the body, or a listed contact
  corner whose normal is parallel to the face's outward normal; it does not say that the face is covered by its
  contacts);
- `OnSurface L u i b`: the face `b` has its normal along `u`, its corners are corners of body `i`, and the whole layer
  lies on its inner side;
- `Held Ks Ns`: there is `ε > 0` such that every rigid motion `x ↦ A x + t` (`Aᵀ A = 1`), other than the identity,
  with every entry of `A − 1` and of `t` below `ε` in absolute value, carries the interior of one of the parts `Ks`
  onto a set that meets the interior of one of the fixed neighbours `Ns`; `HeldIn L i` is `Held` for the parts of
  body `i` against the parts of all other bodies of `L`;
- `Touch K N n q`: a face contact of the convex part `K` with the convex neighbour `N` at the corner `q` across the
  normal `n` (the plane separates them, both have interior points, `q` lies in a convex part of `K` in the plane, and
  the neighbour's face is given by finitely many lines, each with a point of that part strictly inside).

All data are exact in ℤ[φ], φ the golden ratio (`(a, b)` is `a + bφ`). The compared theorems (namespace `HeldByShape`):

| Lean | statement |
|---|---|
| `Octet.octet_octahedra_locked` | Proposition 1: every octahedron of the octet's (111) layer (every translate by `lv a b`) is `Locked` |
| `Octet.octet_tetrahedra_lift` | Proposition 1: every tetrahedron of the layer (both kinds, every translate) `LiftsOut` through its face on the layer's surface, and `u · m < 0` for that face's outward normal `u` and every side normal `m` |
| `Octet.octet_faces`, `Octet.octet_layer`, `Octet.octet_shared` | the layer: every listed face of the octahedron and of the two tetrahedra is a face with outward normal; all corners lie between the planes `x + y + z = ±2`, every surface face on one of them; every side face is a whole face of a neighbouring piece of the layer with the opposite normal, so the contact polygons are the whole side faces (stated for the octahedron and the two tetrahedra at the origin; for their translates by `lv a b` it follows by translating the layer, by hand) |
| `Octet.octet_slab_tiling` | Proposition 1, the layer: a point lies between the planes `x + y + z = ±2` exactly when it lies in the solid (`Piece.solid`, the convex hull of the corners) of a translate by `lv a b` of the octahedron or of one of the two tetrahedra; and two such solids whose interiors meet are the same piece with the same `a`, `b` |
| `held_of_locked` | a piece (parts `Ks`, fixed neighbours `Ns`) whose contact corners each lie on a face contact (`Touch`) and admit only the zero first-order motion is `Held`: no small rigid motion without its interior overlapping a neighbour's |
| `Octet.octet_octahedra_held` | every octahedron of the octet's layer (every translate) is `Held` against the tetrahedra of the layer |
| `Admiral.admiral_contacts`, `Dyskin.dyskin_contacts`, `Cubes.cubes_contacts` | the contact corners `cs_p…` of every tested piece (46, 21, 12; listed in `tested` with the number of the body) are `ContactData` of the layer `layer` |
| `Admiral.admiral_interior`, `Dyskin.dyskin_interior`, `Cubes.cubes_interior` | every tested piece is `Surrounded`: each of its faces is on the layer's surface, inside its own body, or carries a contact |
| `Admiral.face_pyramids_base`, `Cubes.cubes_base` | the base `base_p…` of each of the 4 free pyramids, and the bottom face of each of the 12 cubes, is `OnSurface` |
| `Admiral.admiral_held`, `Dyskin.dyskin_held` | each of the 42 tested pieces proved `Locked` in `Admiral.layer` (21 caps, 3 icosahedra, 18 pyramids) and each of the 21 tested blocks of `Dyskin.layer` is `HeldIn` its layer |
| `Admiral.icosahedra_all_locked` | every icosahedron of `Admiral.layer` (all 8, the list `icos`) is `Locked` on contact corners that are `ContactData` of the layer, and is `HeldIn` the layer |
| `Admiral.interior_caps_locked` | every surrounded Admiral Cap (the 25 of `capsIn`) has contact corners that are `ContactData`, is `Surrounded`, `Locked` and `HeldIn` the layer |
| `Admiral.rim_caps` | each of the other 23 Admiral Caps (`capsRim`) has contact corners that are `ContactData` and is not `Surrounded` |
| `Admiral.kinds_listed` | the layer has 124 bodies; the bodies of two parts (the Admiral Caps) are exactly those of `capsIn` and `capsRim`, the bodies of one part with 12 corners (the icosahedra) exactly those of `icos` |
| `Admiral.admiral_caps_locked` | the 21 tested Admiral Caps of `Admiral.layer` (of its 48) are `Locked` |
| `Admiral.icosahedra_locked` | the 3 tested icosahedra (of its 8) are `Locked` |
| `Admiral.face_pyramids_locked` | 18 of the 22 tested face pyramids (of its 68) are `Locked` |
| `Admiral.face_pyramids_free` | the other 4 tested face pyramids are `SlideFree` |
| `Admiral.p012_slideFree_allFaces`, `p042_…`, `p050_…`, `p057_…` | each free pyramid has a nonzero slide admissible at every corner of every face except its base |
| `Admiral.face_pyramids_exit` | each of the 4 free pyramids `LiftsOut` through its base (`base_p…`), and `u · m < 0` for the base's outward normal `u` and every other face normal `m`; its contact corners are among those faces' corners |
| `Dyskin.dyskin_tetrahedra_locked` | calibration: the 21 tested blocks of `Dyskin.layer` (of its 81) are `Locked` |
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

The layers of Proposition 2 are Lean objects. `Admiral.layer` has 124 bodies (68 face pyramids, 48 Admiral Caps of two
convex parts each, 8 icosahedra), written as the list `verts` of its 145 corners and the numbers `idx` of the corners
of each part; `Dyskin.layer` (9 × 9 tetrahedra) and `Cubes.layer` (7 × 7 cubes) are given by formulas. The number of a
body in its layer is the number in the names `c_p…`, `cs_p…`.

## Correspondence with the paper

| Paper #101 | Lean (`Challenge.lean`, namespace `HeldByShape`) |
|---|---|
| Proposition 1: in a single (111) layer of the octet every octahedron is locked, against slides and twists alike | `Octet.octet_octahedra_locked` (with `slideLocked_of_locked`), on the layer of `octet_faces`, `octet_layer`, `octet_shared` |
| Proposition 1: every tetrahedron is free: it can be lifted straight out through its face on the layer's surface (`u · m = −1/3 < 0` in the paper's proof) | `Octet.octet_tetrahedra_lift` (with `slideFree_of_liftsOut`, `free_of_slideFree`) |
| Proposition 1: the layer (octahedra and tetrahedra of the octet between two neighbouring (111) planes) | `Octet.octet_slab_tiling` |
| Section 1: a locked piece, its neighbours fixed, has no small rigid motion (proved here beyond the first-order test; the paper's sentence on the layer as a whole is not formalised, see below) | `held_of_locked`, `Octet.octet_octahedra_held`, `Admiral.admiral_held`, `Dyskin.dyskin_held` |
| Proposition 2: the contact polygons (the exact overlap of every pair of touching faces) and the interior pieces | `Admiral.admiral_contacts`, `Admiral.admiral_interior`, `Dyskin.dyskin_contacts`, `Dyskin.dyskin_interior`, `Cubes.cubes_contacts`, `Cubes.cubes_interior` |
| Section 3: the base of a free pyramid lies on the layer's surface | `Admiral.face_pyramids_base` (and `Cubes.cubes_base`) |
| Proposition 2: every interior Admiral Cap locked against all small slides and twists | `Admiral.interior_caps_locked` (the 25 surrounded caps of the Lean layer), `Admiral.rim_caps`, `Admiral.kinds_listed`; `Admiral.admiral_caps_locked` (the 21 tested) |
| Proposition 2: every icosahedron locked | `Admiral.icosahedra_all_locked` (all 8 of the Lean layer); `Admiral.icosahedra_locked` (the 3 tested) |
| Proposition 2: of the face pyramids tested, 18 locked and 4 free | `Admiral.face_pyramids_locked`, `Admiral.face_pyramids_free`, the four `…_slideFree_allFaces` |
| Section 3 and Figure 3: a face pyramid whose base lies on the layer's surface is lifted straight out along the normal of its base (`u · m < 0`) | `Admiral.face_pyramids_exit` |
| Calibration: Dyskin's tetrahedron layer, all 21 interior blocks locked | `Dyskin.dyskin_tetrahedra_locked` |
| Calibration: a layer of upright cubes, every cube free and lifts straight out | `Cubes.cubes_free`, the twelve `…_slideFree_allFaces`, `Cubes.cubes_exit` |
| Slides alone and slides with twists give the same counts | `slideLocked_of_locked`, `free_of_slideFree` |

Not formalised: that `Admiral.layer` is the Admiral layer of #47, `Dyskin.layer` the layer of Dyskin et al. and
`Cubes.layer` the cube layer (the bodies enter Lean by their exact coordinates, a finite patch of each layer; Lean
proves that the contact data are those of these bodies, not that the bodies are the construction of #47); which pieces
are tested (the study tests the pieces away from the rim of the patch; `…_interior` proves that every face of a tested
piece is on the layer's surface, inside its own body or in contact, and does not say that no other piece has this
property); the motion of several pieces at once. The paper's concluding sentence, "So the Admiral layer holds itself
together by shape alone, apart from a skin of face pyramids on its two surfaces" (abstract and Section 3), read with
the opening paragraph ("each piece is held by its neighbours so that it cannot be slid or twisted out") and Section 1
("it rules out every small motion of one piece at a time"), says that every piece other than the surface pyramids is
locked with its neighbours fixed; as a statement about the layer as a whole and about all its pieces it is not
formalised, and no statement is made for the layer with the free pyramids taken away. A joint first-order certificate
for the face contacts alone does not exist: in each tetrahedron of the layer the three inner face pyramids have a
joint slide, each along one edge of the base of the surface pyramid, for which every face-contact condition is an
equality (exact computation for the 6 tetrahedra in the interior of the patch; not a Lean statement). This slide is
not a motion: moved by any part of it, in either direction, each of the three pyramids overlaps in its interior an
icosahedron that it meets only along an edge (exact computation by `scripts/gen_trio.py` for all 18 pyramids of the 6
tetrahedra, whose output lists the icosahedra; for one pyramid of each of the six trios, the pyramids 13, 24, 43, 51,
54 and 84, it is a library theorem, `Rec066.Admiral.trio_slide_blocked` for pyramid 13 and
`Rec066.Admiral.slide_blocked_p024`, `…_p043`, `…_p051`, `…_p054`, `…_p084`, not compared: for every 0 < s ≤ 1 the
pyramid moved by s times the slide, of length 0.45 of its longest edge, or by s times the opposite slide, overlaps an
icosahedron). So the three pyramids are held by edge contacts, which `Locked` and `Held` do not use. For the 64
surrounded pieces that are not surface pyramids moving at once, the rim and the surface pyramids fixed, the result at
first order is exact, in three steps. (i) A first-order motion of the 64 pieces that presses into none of their 828
face-contact corners keeps every one of them tight: library theorem `Rec066.Admiral.joint_tight`, not compared
(positive multipliers in Z[φ] whose forces and torques cancel on every piece; Lean checks the multipliers on the rows
written by `scripts/gen_joint.py` and does not prove that these rows are the face contacts of `Admiral.layer`; the 64
pieces, 3 icosahedra, 25 Admiral Caps and 36 face pyramids, are chosen by the same script, and for 18 of the 36
pyramids that they are surrounded is not a Lean statement). (ii) The motions that keep every face contact tight are
the combinations of the six slides: exact computation (the contact conditions have rank 378 of 384, by a minor of that
size that is not zero modulo a prime, and the six slides lie in their kernel); not a Lean statement. (iii) Each of the
six slides is blocked on an edge, as above (`scripts/gen_trio.py`, and the six library theorems). So the 64 pieces
have no joint first-order motion once the edge contacts count, which supports the paper's sentence; the sentence
itself stays not formalised, since a Lean statement for finite joint motions (a joint `Held`) is not given: an edge
contact gives a condition with two alternatives, which is not one row of a certificate, and the step from first order
to finite motions is proved here for one piece only. The paper's "every icosahedron" is `icosahedra_all_locked`, for
all 8 icosahedra of `Admiral.layer`. Its "every interior Admiral Cap" is `interior_caps_locked`, for the 25 caps of
the layer that are `Surrounded` (the 21 tested by the study and the caps 34, 39, 94 and 119), with `rim_caps` for the
other 23, each of which has a face that is not surrounded (they lie on the rim of the patch); of these 23, the caps
111 and 113 are locked in the patch all the same (library theorems, not compared) and the other 21 are not locked by
the study's exact linear programs (not a Lean statement), the patch lacking their outer neighbours, and nothing is
stated about them in a larger layer. Of the 68 face pyramids 22 are tested; of the 81 blocks 21; of the 49 cubes 12.
`Held` moves one piece with all the others fixed. A layer with a free rim is not rigid (the 4 free pyramids and the
cubes leave it). `Held` holds for the motions within some `ε > 0` of the identity; `ε` is not given. `Locked`
and `LiftsOut` use the face contacts only: pieces that meet only along an edge or at a corner give no condition.
`Held` itself tests every fixed neighbour in its input for interior overlap, including neighbours touching only along an
edge or at a corner; the restriction to face contacts is in the certificates and in the sufficient criterion
`held_of_locked`, whose `Touch` hypotheses come from the checked contact polygons. Also, and a finite collision-free path out of the layer is not a compared statement. The cube calibration covers
the 12 cubes of the Lean data; the caption of the paper's Figure 4 says nine.

## Proof account

`Rec066/Lock.lean` turns exact certificates into the two kinds of statement. **Locked** (`locked_of_chk`): for each of
the twelve targets `±eᵢ` in ℝ⁶ = (v, ω), a list of nonnegative ℤ[φ] multipliers `λₖ` on contact corners and a positive
integer `D` with `Σ λₖ (nₖ, (qₖ − c) × nₖ) = D · target` exactly; every admissible motion then has every coordinate
`≤ 0` and `≥ 0`, so it is zero. This is the easy direction of Farkas' lemma (J. Farkas, 1902): the certificates are
checked, not searched, in Lean. **Free** (`slideFree_of_chk`): an exact translation `u ≠ 0` with `u · n ≤ 0` at every
contact corner. Every check is a decision on ℤ[φ] pairs, decided by the kernel (`decide +kernel`); positivity of
`a + bφ` is decided exactly through the norm `a² + ab − b²` (`DictoHeptahedra/ZPhi.lean`, `ev_pos`). The certificates
(`cert_p…`, `u_p…`) were found by exact linear programming in the study and are rechecked in full by Lean.

**Proposition 1** (`Rec066/Octet.lean`). The octahedron's twelve certificates (`cert_oc`) are
nonnegative combinations of contact rows, written by the generator and checked by Lean to give `±eᵢ` for `v` and for `ω`;
the stored combinations are the generator's and are not the following construction. The paper's argument is a separate
proof of the same fact: the three rows of one face add up to `(3m, 0)`, so two faces give `±eᵢ` for `v`; the rows of a
corner `r` of the face `m` and of the corner `−r` of the face `−m` add up to `(0, 2 r × m)`, and two such pairs give `±eᵢ`
for `ω`.
`locked_shift` carries the octahedron at `0` to every translate. Each tetrahedron's surface normal `u` has `u · m < 0`
for its three side normals `m`, checked exactly; `liftsOut_shift` carries this to every translate. `octet_faces`,
`octet_layer` and `octet_shared` are decided by the kernel: the bounded search over `a, b ∈ {−1, 0, 1}` finds, for each
side face, the neighbour that has it as a whole face. **Exits** (`face_pyramids_exit`, `cubes_exit`): `IsFace` of the
base and the sign of `u · n` at every listed corner, checked exactly (`chkExit`, `chkExitW`). **Scaling**
(`locked_scale`, …): a motion `(v, ω)` is admissible for the scaled data exactly when `(v, k ω)` is admissible for the
data (the normal factor `m > 0` does not change a sign).

**The slab** (`Rec066/OctetTiling.lean`, `octet_slab_tiling`). The forms `l₁ = x + y − z`, `l₂ = x − y + z`,
`l₃ = −x + y + z` are cut at the values `4k − 2`. With `kᵢ = ⌊(lᵢ + 2)/4⌋` a point of the slab has `k₁ + k₂ + k₃` equal
to `0` (it lies in the octahedron at `lv (−k₃) k₁`), `±1` (a tetrahedron) or `2` (the upper tetrahedron of the next
cell); the three solids are the sets cut out by their face planes, and a point in the interior of a piece satisfies its
inequalities strictly, which fixes the `kᵢ` and so the piece. The cover by the floors of coordinates follows DICTO's
entry for #126 (`Fill.cover_of_htOk`), the tiling statement that for space of his entry for #122 (`octet_tiling`).

**The contact data** (`Rec066/Geom.lean`, `Rec066/Contact.lean`, the `…Layer`, `…Pieces` and `…Held` modules). For
every pair of parts that touch in a polygon the modules list the face `F` of the piece, the face `G` of the neighbour
and the polygon `C` (`Rec`). `chkRec` checks exactly: the normal separates the two parts, with only `F` and `G` on the
plane; `F`, `G` and `C` are convex polygons turning the same way (a fan of positive triangles); every corner of `C`
lies inside `F` and `G`, is listed in `cs` and is an extreme corner of `C`; every edge of `C` has `F` or `G` on its
inner side; every edge of `G` has a corner of `C` strictly on its inner side; and determinant witnesses (`chkSolid`)
show that both parts have non-empty interior. Then `hull ps ∩ hull qs = hull C` (`recOK_of_chk`): a point of both parts lies on the plane, so in `hull F`
and `hull G` (`hull_top`), so inside every edge of `C`, so in `hull C` (`poly_mem`, by the fan). Every other pair of
parts is cut apart by a few planes (`lineOK`, directions from `dirs`) down to a set in a line. `chkSur` checks
`Surrounded` over all triples of corners of a part; `chkNotSur` checks one face that is not surrounded. Each check is one kernel decision per piece. The records were
written by `scripts/gen_layer.py` from the study's exact data and are rechecked in full by Lean, so the
Sutherland–Hodgman clipping of the study is not trusted.

**Beyond first order** (`Rec066/Held.lean`, `held_of_locked`). The largest first-order penetration over the contact
corners is at least `δ (‖v‖ + ‖ω‖)` for some `δ > 0` (the unit sphere of motions is compact and a locked piece has no
admissible motion on it). For an orthogonal `A` with skew part `S` (turning vector `ω`) and `E = A − 1`,
`E = S − ½ EᵀE`, so `(A y − y) · n = (ω × y) · n − ½ (E y) · (E n)` and every entry of `E` is at most `2‖ω‖` once all
are at most `1/3`: a rigid motion differs from its first-order part by a term of second order. At the contact corner
with the largest penetration a nearby point of the contact polygon strictly inside the neighbour's face is therefore
carried strictly across the contact plane, into the interior of the neighbour, and nearby interior points of the piece
with it. `heldIn_of_chk` joins this to the checked contact polygons: `Touch` follows from `RecOK` because, besides the polygon
equality, a corner of `C` lies strictly inside each edge of the neighbour's face `G` and both parts have non-empty interior,
which turn a first-order penetration into an interior overlap; the octahedron of the octet
is checked on a patch with its six tetrahedra and carried to every translate (`Held.vadd`).

## Files

| file | content |
|---|---|
| `Challenge.lean` | the definitions and the 53 statements, every proof `sorry`; imports only Mathlib |
| `Solution.lean` | the same text, each proof taken from the library |
| `Rec066/Lock.lean` | admissible motions, locked and free pieces, the certificate checks and their soundness; scaling and translation; faces and lifting out |
| `Rec066/Octet.lean` | Proposition 1: the octet's (111) layer, the octahedron's certificate, the tetrahedra's exits |
| `Rec066/OctetTiling.lean` | the slab of Proposition 1 filled without overlap |
| `Rec066/Admiral.lean` | the Admiral layer: exact data and certificates of 46 pieces, the bases of the 4 free pyramids |
| `Rec066/Dyskin.lean`, `Rec066/Cubes.lean` | the two calibration layers |
| `Rec066/Geom.lean` | convex hulls of corner lists, supporting planes, convex polygons as fans |
| `Rec066/Contact.lean` | `ContactData`, `Surrounded`, `OnSurface`, their exact checks and soundness |
| `Rec066/Held.lean` | `Held`, `Touch`, `held_of_locked` |
| `Rec066/HeldLayer.lean` | `HeldIn`; a locked body with checked contact data is held; more neighbours and translations |
| `Rec066/OctetHeld.lean` | the octahedra of the octet's layer are held |
| `Rec066/AdmiralLayer.lean`, `DyskinLayer.lean`, `CubesLayer.lean` | the bodies of the three layers |
| `Rec066/AdmiralPieces1.lean` … `6`, `DyskinPieces1.lean`, `CubesPieces1.lean` | the contact polygons of the tested pieces and their kernel checks |
| `Rec066/AdmiralHeld.lean`, `DyskinHeld.lean`, `CubesHeld.lean` | the statements on the layers |
| `Rec066/AdmiralMore.lean`, `AdmiralMorePieces1.lean` … `4` | the 5 other icosahedra and 27 other Admiral Caps: contact corners, certificates, contact polygons and checks |
| `Rec066/AdmiralAll.lean` | every icosahedron, every surrounded cap, the caps of the rim |
| `Rec066/Joint.lean`, `Rec066/AdmiralJoint.lean` | not compared: several pieces moving at once to first order (`joint_tight_of_chk`), and the 64 surrounded pieces of the Admiral layer that are not surface pyramids (`joint_tight`) |
| `Rec066/Slide.lean`, `Rec066/AdmiralTrio.lean` | not compared: a slide that makes two touching convex bodies overlap (`slide_overlap_of_chk`), and the joint slides of three face pyramids blocked by an icosahedron on an edge, one pyramid of each of the six trios (`trio_slide_blocked`, `slide_blocked_p024` … `slide_blocked_p084`) |
| `DictoHeptahedra/ZPhi.lean` | exact arithmetic in ℤ[φ] and its evaluation in ℝ |
| `scripts/mk_challenge.py` | writes `Challenge.lean` and `Solution.lean` from the library text |
| `scripts/gen_layer.py`, `scripts/gen_more.py`, `scripts/gen_trio.py`, `scripts/gen_joint.py` | wrote the layer modules from the study's exact data (it needs the study's Python modules; not needed to check the entry) |

The `Rec066` and `DictoHeptahedra` modules are those of DICTO's Lean library, unchanged except for the module header
(`module`, `public import`, `@[expose] public section`); the Python generators named in their comments
(`export_lean.py`, `lp_exact.py`) stay in the library and are not needed to check the entry. `Challenge.lean` copies their definitions and statements
character for character, the exact data written on one line each with the spaces inside their values removed and each
normal of the contact data written by a name (`n0`, `n1`, …, defined at the head of its namespace with the same value),
to fit Palomar's caps of 1,000 lines and 100 KiB. `DictoHeptahedra/ZPhi.lean` is the same file as in DICTO's registered entries for papers #126
(https://github.com/DICTOR-Master/heptahedra-carbon-cages-lean, Palomar PALOMAR-2026-12-04-000069) and #136
(https://github.com/DICTOR-Master/dicto-heptahedra-networks-lean, Palomar PALOMAR-2026-12-18-000123 v1).

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The 53 theorems depend only on the axioms `propext`,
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
octahedra is known (Dyskin et al.). Proposition 1 differs from these works in its object: the mixed (111) layer of octahedra and tetrahedra, in which the octahedra are locked and the tetrahedra lift out; whether this split appears elsewhere in the literature is left open. The octet (the
tetrahedral–octahedral honeycomb) and its layers are classical; the proof that the layer fills its slab uses the floors
of three coordinates, as in DICTO's entries for #126 and #122 (see related_formalizations in formalization.yaml). The step from first-order locking to no finite
motion is a standard one in rigidity theory; the proof here is written out for convex parts with polygonal contacts.

## Papers

- DICTO, *Held by Shape Alone: the Octet's Mixed Layer and the Admiral Layer* (paper #101), Zenodo, version 1, DICTO
  DOI: 10.5281/zenodo.24030329.
- DICTO, *Every Mix of the Platonic Solids Fills Space* (#47), Zenodo, DICTO DOI: 10.5281/zenodo.23551326.

## Licence

Apache-2.0 (see `LICENSE`). Copyright 2026 DICTO.

## Other work by DICTO

- ORCID (all works): https://orcid.org/0009-0001-2620-2036
- Website: https://dictospheres.com
