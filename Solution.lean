module

public import Mathlib
public import Rec066.OctetHeld
public import Rec066.AdmiralAll
public import Rec066.DyskinHeld
public import Rec066.CubesHeld

@[expose] public section

/-!
# Held by Shape Alone, Propositions 1 and 2: the octet's mixed (111) layer and the Admiral layer

**Informal statement.** A piece with centre `c` touches fixed neighbours; a contact corner `(n, q)` is the outward
normal `n` of its face and a corner `q` of the contact polygon. A motion `(v, ω)` is admissible when
`(v + ω × (q − c)) · n ≤ 0` at every contact corner; `Locked`: only zero is admissible; `SlideFree`: a nonzero slide is;
`LiftsOut`: the slide along the outward normal of a face `b` is admissible. Coordinates are exact in `ℤ[φ]`.

1. Proposition 1 (`Octet`): `octet_slab_tiling` (the translates of an octahedron and two tetrahedra fill the slab
   `|x + y + z| ≤ 2`, interiors disjoint), `octet_shared`, `octet_octahedra_locked`, `octet_tetrahedra_lift`.
2. Proposition 2 (Admiral layer of #47, `layer`): `icosahedra_all_locked` (all 8), `interior_caps_locked` (the 25
   `Surrounded` caps; `rim_caps`: the other 23 are not), `kinds_listed`; `admiral_contacts` (`ContactData`: the corners
   of the polygons in which the parts of a piece meet other bodies), `admiral_interior`, `admiral_caps_locked` (21),
   `icosahedra_locked` (3), `face_pyramids_locked` (18), `face_pyramids_free` (4), `face_pyramids_exit`,
   `face_pyramids_base` (`OnSurface`).
3. Calibration: Dyskin's blocks (`dyskin_contacts`, `dyskin_interior`, `dyskin_tetrahedra_locked`) and cubes
   (`cubes_contacts`, `cubes_interior`, `cubes_free`, `cubes_exit`, `cubes_base`).
4. Beyond first order (`Held`): `held_of_locked`, a locked piece with face contacts (`Touch`) has no small rigid
   motion that avoids its neighbours; `admiral_held` (42), `dyskin_held` (21), `octet_octahedra_held`.
5. Slides alone and with twists: same counts; scaling by `k, m > 0` keeps the four predicates (`locked_scale`, …).

Data: Admiral 80 times the study's frame, cubes and octet 2 times, Dyskin 1 time.

**Sources.** DICTO, *Held by Shape Alone* (paper #101), Zenodo, version 1, doi:10.5281/zenodo.24030329. Interlocking
and the tetrahedron layer: Dyskin, Estrin, Kanel-Belov and Pasternak (2001, 2003); Admiral Caps and layer: DICTO (#47).
Text copied from the library by `scripts/mk_challenge.py` (data on one line, spaces removed, normals named).
The Lean code was written with Claude (Anthropic).
-/

namespace HeldByShape

-- from ZPhi.lean

/-- `a + b φ`. -/
abbrev ZP := ℤ × ℤ

/-- A vector with entries in `ℤ[φ]`. -/
abbrev ZV := ZP × ZP × ZP

def zpAdd (x y : ZP) : ZP := (x.1 + y.1, x.2 + y.2)

def zpNeg (x : ZP) : ZP := (-x.1, -x.2)

def zpMul (x y : ZP) : ZP := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def zvAdd (u v : ZV) : ZV := (zpAdd u.1 v.1, zpAdd u.2.1 v.2.1, zpAdd u.2.2 v.2.2)

def zvNeg (u : ZV) : ZV := (zpNeg u.1, zpNeg u.2.1, zpNeg u.2.2)

def zvSmul (c : ZP) (u : ZV) : ZV := (zpMul c u.1, zpMul c u.2.1, zpMul c u.2.2)

/-- The golden ratio. -/
noncomputable def gold : ℝ := (1 + Real.sqrt 5) / 2

/-- The real number `a + b φ`. -/
noncomputable def ev (x : ZP) : ℝ := x.1 + x.2 * gold

/-- The real vector of a `ℤ[φ]` vector. -/
noncomputable def evV (u : ZV) : Fin 3 → ℝ := ![ev u.1, ev u.2.1, ev u.2.2]

-- from Lock.lean
section
open Matrix

/-- A contact corner: (outward normal `n` of the moving piece's face, corner `q` of the contact polygon). -/
abbrev Contact := ZV × ZV

/-- First-order non-penetration at every contact corner: `(v + ω × (q − c)) · n ≤ 0`. -/
def Admissible (c : ZV) (cs : List Contact) (v ω : Fin 3 → ℝ) : Prop :=
  ∀ p ∈ cs, (v + ω ⨯₃ (evV p.2 - evV c)) ⬝ᵥ evV p.1 ≤ 0

/-- Locked against all small slides and twists (first order, neighbours fixed). -/
def Locked (c : ZV) (cs : List Contact) : Prop := ∀ v ω, Admissible c cs v ω → v = 0 ∧ ω = 0

/-- Locked against all small slides (first order, neighbours fixed). -/
def SlideLocked (c : ZV) (cs : List Contact) : Prop := ∀ v, Admissible c cs v 0 → v = 0

/-- Some nonzero first-order motion is admissible. -/
def Free (c : ZV) (cs : List Contact) : Prop := ∃ v ω, (v ≠ 0 ∨ ω ≠ 0) ∧ Admissible c cs v ω

/-- Some nonzero slide (no twist) is admissible. -/
def SlideFree (c : ZV) (cs : List Contact) : Prop := ∃ v, v ≠ 0 ∧ Admissible c cs v 0

lemma slideLocked_of_locked {c : ZV} {cs : List Contact} (h : Locked c cs) : SlideLocked c cs := by
  exact Rec066.slideLocked_of_locked h

lemma free_of_slideFree {c : ZV} {cs : List Contact} (h : SlideFree c cs) : Free c cs := by
  exact Rec066.free_of_slideFree h

/-- The data scaled: every contact corner by `k`, every normal by `m` (the centre is scaled by `k` too). -/
def scaleData (k m : ZP) (cs : List Contact) : List Contact := cs.map (fun p => (zvSmul m p.1, zvSmul k p.2))

/-- Locking is unchanged when the corners and the centre are scaled by `k > 0` and the normals by `m > 0` (`k`, `m`
in `ℤ[φ]`). -/
theorem locked_scale {k m : ZP} (hk : 0 < ev k) (hm : 0 < ev m) (c : ZV) (cs : List Contact) :
    Locked (zvSmul k c) (scaleData k m cs) ↔ Locked c cs := by
  exact Rec066.locked_scale hk hm c cs

/-- Slide-locking is unchanged by the same scaling. -/
theorem slideLocked_scale {k m : ZP} (hm : 0 < ev m) (c : ZV) (cs : List Contact) :
    SlideLocked (zvSmul k c) (scaleData k m cs) ↔ SlideLocked c cs := by
  exact Rec066.slideLocked_scale hm c cs

/-- Freedom is unchanged by the same scaling. -/
theorem free_scale {k m : ZP} (hk : 0 < ev k) (hm : 0 < ev m) (c : ZV) (cs : List Contact) :
    Free (zvSmul k c) (scaleData k m cs) ↔ Free c cs := by
  exact Rec066.free_scale hk hm c cs

/-- A nonzero admissible slide survives the same scaling. -/
theorem slideFree_scale {k m : ZP} (hm : 0 < ev m) (c : ZV) (cs : List Contact) :
    SlideFree (zvSmul k c) (scaleData k m cs) ↔ SlideFree c cs := by
  exact Rec066.slideFree_scale hm c cs

/-- A face: its outward normal and its corners. -/
abbrev Face := ZV × List ZV

/-- The contact corners of whole faces: every corner of every face, with the face's normal. -/
def contacts (fs : List Face) : List Contact := fs.flatMap (fun f => f.2.map (fun q => (f.1, q)))

/-- `f` is a face of the convex piece with corners `ps` and centre `c`, outward normal `f.1`: at least 3 corners of
the piece on one plane perpendicular to `f.1`, every corner on its inner side, the centre strictly inside. -/
def IsFace (c : ZV) (ps : List ZV) (f : Face) : Prop :=
  3 ≤ f.2.length ∧ ∀ a ∈ f.2, a ∈ ps ∧ evV f.1 ⬝ᵥ evV c < evV f.1 ⬝ᵥ evV a ∧
    (∀ b ∈ f.2, evV f.1 ⬝ᵥ evV b = evV f.1 ⬝ᵥ evV a) ∧ ∀ q ∈ ps, evV f.1 ⬝ᵥ evV q ≤ evV f.1 ⬝ᵥ evV a

/-- The piece lifts out through its face `b` (the corners: those of `b` and of `fs`): the slide along the outward
normal of `b` is admissible at every listed contact corner. -/
def LiftsOut (c : ZV) (fs : List Contact) (b : Face) : Prop :=
  IsFace c (b.2 ++ fs.map Prod.snd) b ∧ Admissible c fs (evV b.1) 0

/-- A face translated by `t`. -/
def shiftF (t : ZV) (f : Face) : Face := (f.1, f.2.map (fun q => zvAdd q t))

/-- A piece that lifts out is slide-free. -/
theorem slideFree_of_liftsOut {c : ZV} {fs : List Contact} {b : Face} (h : LiftsOut c fs b) : SlideFree c fs := by
  exact Rec066.slideFree_of_liftsOut h

-- from Geom.lean

/-- The convex hull of a list of corners. -/
def hull (ps : List ZV) : Set (Fin 3 → ℝ) := convexHull ℝ {x | ∃ q ∈ ps, x = evV q}

/-- A set lies in a line. -/
def InLine (S : Set (Fin 3 → ℝ)) : Prop := ∃ a d : Fin 3 → ℝ, ∀ x ∈ S, ∃ t : ℝ, x = a + t • d

-- from Contact.lean

/-- A body of a layer: its convex parts, each a list of corners. -/
abbrev Body := List (List ZV)

/-- The normal `n` separates the parts `ps` and `qs` at the point `q`: `ps` on its inner side, `qs` on its outer. -/
def Sep (n q : ZV) (ps qs : List ZV) : Prop :=
  (∀ a ∈ ps, evV n ⬝ᵥ evV a ≤ evV n ⬝ᵥ evV q) ∧ ∀ a ∈ qs, evV n ⬝ᵥ evV q ≤ evV n ⬝ᵥ evV a

/-- `cs` is the list of contact corners of body `i` of the layer `L`: every part of body `i` meets every part of
another body in a set that lies in a line, or in the convex hull of corners `C` listed in `cs` with one normal `n`
that separates the two parts; every entry `(n, q)` of `cs` has `n ≠ 0` separating a part of body `i` from a part of
another body, the two meeting in a set that does not lie in a line and has `q` as an extreme point. -/
def ContactData (L : List Body) (i : ℕ) (cs : List Contact) : Prop :=
  (∀ ps ∈ L.getD i [], ∀ j, j ≠ i → ∀ qs ∈ L.getD j [], InLine (hull ps ∩ hull qs) ∨
    ∃ n C, (∀ q ∈ C, (n, q) ∈ cs ∧ Sep n q ps qs) ∧ hull ps ∩ hull qs = hull C) ∧
  ∀ p ∈ cs, evV p.1 ≠ 0 ∧ ∃ ps ∈ L.getD i [], ∃ j, j ≠ i ∧ ∃ qs ∈ L.getD j [], Sep p.1 p.2 ps qs ∧
    evV p.2 ∈ (hull ps ∩ hull qs).extremePoints ℝ ∧ ¬ InLine (hull ps ∩ hull qs)

/-- Every face of body `i` lies on the surface of the layer (a plane across `u` with the whole layer on one side), or
is shared with another part of the same body, or carries a contact corner. The faces of a part `ps` are given by
three of its corners `a`, `b`, `c` whose plane, with the normal `(b − a) × (c − a) ≠ 0`, has all of `ps` on its inner
side. -/
def Surrounded (L : List Body) (u : ZV) (i : ℕ) (cs : List Contact) : Prop :=
  ∀ ps ∈ L.getD i [], ∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, ∀ n : Fin 3 → ℝ, n = (evV b - evV a) ⨯₃ (evV c - evV a) → n ≠ 0 →
    (∀ q ∈ ps, n ⬝ᵥ evV q ≤ n ⬝ᵥ evV a) →
    (n ⨯₃ evV u = 0 ∧ ∀ B ∈ L, ∀ qs ∈ B, ∀ q ∈ qs, n ⬝ᵥ evV q ≤ n ⬝ᵥ evV a) ∨
    (∃ qs ∈ L.getD i [], qs ≠ ps ∧ a ∈ qs ∧ b ∈ qs ∧ c ∈ qs) ∨
    ∃ p ∈ cs, evV p.1 ⨯₃ n = 0 ∧ 0 < evV p.1 ⬝ᵥ n ∧ n ⬝ᵥ evV p.2 = n ⬝ᵥ evV a

/-- The face `b` of body `i` lies on the surface of the layer: its normal is along `u`, its corners are corners of
body `i`, and the whole layer lies on its inner side. -/
def OnSurface (L : List Body) (u : ZV) (i : ℕ) (b : Face) : Prop :=
  evV b.1 ⨯₃ evV u = 0 ∧ (∀ q ∈ b.2, ∃ ps ∈ L.getD i [], q ∈ ps) ∧
    ∀ q ∈ b.2, ∀ B ∈ L, ∀ qs ∈ B, ∀ a ∈ qs, evV b.1 ⬝ᵥ evV a ≤ evV b.1 ⬝ᵥ evV q

-- from Held.lean and HeldLayer.lean

/-- No small rigid motion: every rigid motion `x ↦ A x + t` other than the identity and within `ε` of it makes the
interior of a part `K` of the piece overlap the interior of a neighbour `N`. -/
def Held (Ks : List (Set (Fin 3 → ℝ))) (Ns : Set (Set (Fin 3 → ℝ))) : Prop :=
  ∃ ε > 0, ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ), Aᵀ * A = 1 → (A ≠ 1 ∨ t ≠ 0) →
    (∀ i j, |A i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < ε) → (∀ i, |t i| < ε) →
    ∃ K ∈ Ks, ∃ N ∈ Ns, ((fun x => A *ᵥ x + t) '' interior K ∩ interior N).Nonempty

/-- A face contact of the part `K` with the neighbour `N` at the corner `q`, across the normal `n`: the plane through
`q` across `n` separates them; `q` lies in a convex part `Kc` of `K` in that plane; the points of the plane on the
inner side of finitely many lines `fs` lie in `N`, and each of these lines has a point of `Kc` strictly inside. -/
def Touch (K N : Set (Fin 3 → ℝ)) (n q : Fin 3 → ℝ) : Prop :=
  n ≠ 0 ∧ Convex ℝ K ∧ Convex ℝ N ∧ (∀ x ∈ K, n ⬝ᵥ x ≤ n ⬝ᵥ q) ∧ (∀ x ∈ N, n ⬝ᵥ q ≤ n ⬝ᵥ x) ∧
  (interior K).Nonempty ∧ (interior N).Nonempty ∧
  ∃ Kc : Set (Fin 3 → ℝ), Convex ℝ Kc ∧ q ∈ Kc ∧ Kc ⊆ K ∧ (∀ x ∈ Kc, n ⬝ᵥ x = n ⬝ᵥ q) ∧
    ∃ fs : List ((Fin 3 → ℝ) × ℝ), (∀ y, n ⬝ᵥ y = n ⬝ᵥ q → (∀ f ∈ fs, 0 ≤ f.1 ⬝ᵥ y + f.2) → y ∈ N) ∧
      ∀ f ∈ fs, (∀ x ∈ Kc, 0 ≤ f.1 ⬝ᵥ x + f.2) ∧ ∃ c ∈ Kc, 0 < f.1 ⬝ᵥ c + f.2

/-- The first-order penetration of the motion `(v, ω)` about `c` at the contact corner `p = (n, q)`. -/
noncomputable def pen (c : Fin 3 → ℝ) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (v ω : Fin 3 → ℝ) : ℝ :=
  (v + ω ⨯₃ (p.2 - c)) ⬝ᵥ p.1

/-- A piece whose contact corners (each on a face contact with a fixed neighbour) admit only the zero first-order
motion cannot make any small rigid motion: every rigid motion near the identity, other than the identity, makes
its interior overlap the interior of a neighbour. -/
theorem held_of_locked (Ks : List (Set (Fin 3 → ℝ))) (Ns : Set (Set (Fin 3 → ℝ))) (c : Fin 3 → ℝ)
    (cts : List ((Fin 3 → ℝ) × (Fin 3 → ℝ))) (hne : cts ≠ [])
    (htouch : ∀ p ∈ cts, ∃ K ∈ Ks, ∃ N ∈ Ns, Touch K N p.1 p.2)
    (hlock : ∀ v ω : Fin 3 → ℝ, (∀ p ∈ cts, pen c p v ω ≤ 0) → v = 0 ∧ ω = 0) : Held Ks Ns := by
  exact Rec066.held_of_locked Ks Ns c cts hne htouch hlock

/-- Body `i` of the layer `L`, the other bodies fixed, cannot make any small rigid motion. -/
def HeldIn (L : List Body) (i : ℕ) : Prop :=
  Held ((L.getD i []).map hull) {N | ∃ j, j ≠ i ∧ ∃ qs ∈ L.getD j [], N = hull qs}

end

end HeldByShape

-- from Octet.lean, OctetTiling.lean and OctetHeld.lean
namespace HeldByShape.Octet

open Matrix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A piece of the layer: its centre `c`, its side faces `side` and its faces on the layer's surface `surf`. -/
abbrev Piece := ZV × List Face × List Face

/-- The centre of a piece. -/
def Piece.c (P : Piece) : ZV := P.1

/-- The side faces of a piece. -/
def Piece.side (P : Piece) : List Face := P.2.1

/-- The faces of a piece on the layer's surface. -/
def Piece.surf (P : Piece) : List Face := P.2.2

/-- The corners of a piece (with repetitions): the corners of its faces. -/
def Piece.corners (P : Piece) : List ZV := (P.side ++ P.surf).flatMap Prod.snd

/-- The piece translated by `t`. -/
def Piece.shift (t : ZV) (P : Piece) : Piece := ⟨zvAdd P.c t, P.side.map (shiftF t), P.surf.map (shiftF t)⟩

/-- The translations of the layer: `a (2, -2, 0) + b (0, 2, -2)`. -/
def lv (a b : ℤ) : ZV := ((2 * a, 0), (2 * b - 2 * a, 0), (-2 * b, 0))

/-- The normal `(1, 1, 1)` of the layer's planes. -/
def s111 : ZV := ((1, 0), (1, 0), (1, 0))

/-- The octahedron: six side faces, and its faces on the planes `x + y + z = 2` and `x + y + z = -2`. -/
def oc : Piece := ⟨((0,0),(0,0),(0,0)),[(((1,0),(1,0),(-1,0)),[((2,0),(0,0),(0,0)),((0,0),(2,0),(0,0)),((0,0),(0,0),(-2,0))]),(((1,0),(-1,0),(1,0)),[((2,0),(0,0),(0,0)),((0,0),(-2,0),(0,0)),((0,0),(0,0),(2,0))]),(((1,0),(-1,0),(-1,0)),[((2,0),(0,0),(0,0)),((0,0),(-2,0),(0,0)),((0,0),(0,0),(-2,0))]),(((-1,0),(1,0),(1,0)),[((-2,0),(0,0),(0,0)),((0,0),(2,0),(0,0)),((0,0),(0,0),(2,0))]),(((-1,0),(1,0),(-1,0)),[((-2,0),(0,0),(0,0)),((0,0),(2,0),(0,0)),((0,0),(0,0),(-2,0))]),(((-1,0),(-1,0),(1,0)),[((-2,0),(0,0),(0,0)),((0,0),(-2,0),(0,0)),((0,0),(0,0),(2,0))])],[(((1,0),(1,0),(1,0)),[((2,0),(0,0),(0,0)),((0,0),(2,0),(0,0)),((0,0),(0,0),(2,0))]),(((-1,0),(-1,0),(-1,0)),[((-2,0),(0,0),(0,0)),((0,0),(-2,0),(0,0)),((0,0),(0,0),(-2,0))])]⟩

/-- The tetrahedron with a face on the upper plane and the opposite corner on the lower. -/
def tu : Piece := ⟨((1,0),(1,0),(-1,0)),[(((-1,0),(-1,0),(1,0)),[((2,0),(0,0),(0,0)),((0,0),(2,0),(0,0)),((0,0),(0,0),(-2,0))]),(((1,0),(-1,0),(-1,0)),[((2,0),(0,0),(0,0)),((2,0),(2,0),(-2,0)),((0,0),(0,0),(-2,0))]),(((-1,0),(1,0),(-1,0)),[((0,0),(2,0),(0,0)),((2,0),(2,0),(-2,0)),((0,0),(0,0),(-2,0))])],[(((1,0),(1,0),(1,0)),[((2,0),(0,0),(0,0)),((0,0),(2,0),(0,0)),((2,0),(2,0),(-2,0))])]⟩

/-- The tetrahedron with a face on the lower plane and the opposite corner on the upper. -/
def td : Piece := ⟨((-1,0),(-1,0),(1,0)),[(((1,0),(1,0),(-1,0)),[((-2,0),(0,0),(0,0)),((0,0),(-2,0),(0,0)),((0,0),(0,0),(2,0))]),(((-1,0),(1,0),(1,0)),[((-2,0),(0,0),(0,0)),((-2,0),(-2,0),(2,0)),((0,0),(0,0),(2,0))]),(((1,0),(-1,0),(1,0)),[((0,0),(-2,0),(0,0)),((-2,0),(-2,0),(2,0)),((0,0),(0,0),(2,0))])],[(((-1,0),(-1,0),(-1,0)),[((-2,0),(0,0),(0,0)),((0,0),(-2,0),(0,0)),((-2,0),(-2,0),(2,0))])]⟩

/-- The three pieces whose translates by `lv a b` make the layer. -/
def cell : List Piece := [oc, tu, td]

/-- The solid of a piece: the convex hull of its corners. -/
def Piece.solid (P : Piece) : Set (Fin 3 → ℝ) := convexHull ℝ {x | ∃ q ∈ P.corners, x = evV q}

/-- Every listed face of every piece is a face of the piece, with outward normal. -/
theorem octet_faces : ∀ P ∈ cell, ∀ f ∈ P.side ++ P.surf, IsFace P.c P.corners f := by
  exact Rec066.Octet.octet_faces

/-- A single (111) layer: every corner of every piece lies between the planes `x + y + z = ±2`, every surface face lies
on one of them, and the translations keep the planes. -/
theorem octet_layer : (∀ P ∈ cell, (∀ q ∈ P.corners, -2 ≤ evV s111 ⬝ᵥ evV q ∧ evV s111 ⬝ᵥ evV q ≤ 2) ∧
    ∀ f ∈ P.surf, (∀ q ∈ f.2, evV s111 ⬝ᵥ evV q = 2) ∨ (∀ q ∈ f.2, evV s111 ⬝ᵥ evV q = -2)) ∧
    ∀ a b : ℤ, evV s111 ⬝ᵥ evV (lv a b) = 0 := by
  exact Rec066.Octet.octet_layer

/-- Every side face of every piece is a whole face of a neighbouring piece of the layer (a translate of a piece of the
cell), with the opposite normal and the same corners. -/
theorem octet_shared : ∀ P ∈ cell, ∀ f ∈ P.side, ∃ a ∈ [-1, 0, 1], ∃ b ∈ [-1, 0, 1], ∃ Q ∈ cell,
    ∃ g ∈ (Q.shift (lv a b)).side, g.1 = zvNeg f.1 ∧ (∀ q ∈ g.2, q ∈ f.2) ∧ ∀ q ∈ f.2, q ∈ g.2 := by
  exact Rec066.Octet.octet_shared

/-- Proposition 1: every octahedron of the layer is locked against slides and twists. -/
theorem octet_octahedra_locked : ∀ a b : ℤ, Locked (oc.shift (lv a b)).c (contacts (oc.shift (lv a b)).side) := by
  exact Rec066.Octet.octet_octahedra_locked

/-- Proposition 1: every tetrahedron lifts straight out through its face on the layer's surface, moving strictly away
from every neighbour (`u · m < 0`). -/
theorem octet_tetrahedra_lift : ∀ P ∈ [tu, td], ∀ a b : ℤ, ∀ f ∈ (P.shift (lv a b)).surf,
    LiftsOut (P.shift (lv a b)).c (contacts (P.shift (lv a b)).side) f ∧
    ∀ p ∈ contacts (P.shift (lv a b)).side, evV f.1 ⬝ᵥ evV p.1 < 0 := by
  exact Rec066.Octet.octet_tetrahedra_lift

/-- The layer of Proposition 1 fills its slab without overlap: a point lies between the planes `x + y + z = ±2`
exactly when it lies in the solid of a piece of the layer (a translate by `lv a b` of the octahedron or of one of the
two tetrahedra), and two pieces whose interiors meet are the same piece. -/
theorem octet_slab_tiling :
    (∀ x : Fin 3 → ℝ, (-2 ≤ evV s111 ⬝ᵥ x ∧ evV s111 ⬝ᵥ x ≤ 2) ↔
      ∃ P ∈ cell, ∃ a b : ℤ, x ∈ (P.shift (lv a b)).solid) ∧
    ∀ P ∈ cell, ∀ Q ∈ cell, ∀ a b a' b' : ℤ,
      (interior (P.shift (lv a b)).solid ∩ interior (Q.shift (lv a' b')).solid).Nonempty →
        P = Q ∧ a = a' ∧ b = b' := by
  exact Rec066.Octet.octet_slab_tiling

/-- No octahedron of the octet layer can make a small rigid motion, the tetrahedra of the layer fixed: every rigid
motion near the identity, other than the identity, makes its interior overlap the interior of a tetrahedron. -/
theorem octet_octahedra_held : ∀ a b : ℤ,
    Held [(oc.shift (lv a b)).solid] {N | ∃ P ∈ [tu, td], ∃ a' b' : ℤ, N = (P.shift (lv a' b')).solid} := by
  exact Rec066.Octet.octet_octahedra_held

end HeldByShape.Octet

-- from Admiral.lean, AdmiralLayer.lean and AdmiralHeld.lean
namespace HeldByShape.Admiral

open Matrix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- the normals of the contact data
def n0 : ZV := ((0,0),(2,3),(2,3))
def n1 : ZV := ((2,3),(0,0),(2,3))
def n2 : ZV := ((2,3),(2,3),(0,0))
def n3 : ZV := ((0,0),(-2,-3),(-2,-3))
def n4 : ZV := ((2,3),(-2,-3),(0,0))
def n5 : ZV := ((2,3),(0,0),(-2,-3))
def n6 : ZV := ((-2,-3),(2,3),(2,3))
def n7 : ZV := ((-2,-3),(0,0),(-2,-3))
def n8 : ZV := ((-2,-3),(2,3),(0,0))
def n9 : ZV := ((0,0),(2,3),(-2,-3))
def n10 : ZV := ((2,3),(-2,-3),(2,3))
def n11 : ZV := ((-2,-3),(-2,-3),(0,0))
def n12 : ZV := ((-2,-3),(0,0),(2,3))
def n13 : ZV := ((0,0),(-2,-3),(2,3))
def n14 : ZV := ((2,3),(2,3),(-2,-3))
def n15 : ZV := ((2,3),(-2,-3),(-2,-3))
def n16 : ZV := ((0,1),(0,-1),(0,-1))
def n17 : ZV := ((0,1),(0,-1),(0,1))
def n18 : ZV := ((0,1),(0,1),(0,-1))
def n19 : ZV := ((0,-1),(1,-1),(0,0))
def n20 : ZV := ((0,-1),(-1,1),(0,0))
def n21 : ZV := ((-2,-3),(2,3),(-2,-3))
def n22 : ZV := ((-2,-3),(-2,-3),(2,3))
def n23 : ZV := ((-1,0),(-1,0),(1,0))
def n24 : ZV := ((-1,0),(1,0),(-1,0))
def n25 : ZV := ((-1,0),(1,0),(1,0))
def n26 : ZV := ((1,0),(-1,0),(-1,0))
def n27 : ZV := ((1,0),(-1,0),(1,0))
def n28 : ZV := ((1,0),(1,0),(-1,0))
def n29 : ZV := ((0,1),(-1,1),(0,0))
def n30 : ZV := ((0,1),(1,-1),(0,0))
def n31 : ZV := ((0,0),(0,1),(-1,1))
def n32 : ZV := ((0,0),(0,1),(1,-1))
def n33 : ZV := ((0,0),(0,-1),(-1,1))
def n34 : ZV := ((0,0),(0,-1),(1,-1))
def n35 : ZV := ((-1,1),(0,0),(0,1))
def n36 : ZV := ((1,-1),(0,0),(0,1))
def n37 : ZV := ((-1,1),(0,0),(0,-1))
def n38 : ZV := ((1,-1),(0,0),(0,-1))
def n39 : ZV := ((0,-1),(0,-1),(0,1))
def n40 : ZV := ((0,-1),(0,1),(0,-1))
def n41 : ZV := ((0,-1),(0,1),(0,1))

def c_p012 : ZV := ((55,55),(-25,-25),(-25,-25))
def cs_p012 : List Contact := [(n0,((40,40),(0,0),(-40,-40))),(n0,((40,40),(-40,-40),(0,0))),(n0,((60,60),(-20,-20),(-20,-20))),(n1,((60,60),(-20,-20),(-20,-20))),(n1,((40,40),(-40,-40),(0,0))),(n1,((80,80),(-40,-40),(-40,-40))),(n2,((80,80),(-40,-40),(-40,-40))),(n2,((40,40),(0,0),(-40,-40))),(n2,((60,60),(-20,-20),(-20,-20)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p012 : List Contact := [(((0,0),(2,3),(2,3)),((40,40),(0,0),(-40,-40))),(((0,0),(2,3),(2,3)),((40,40),(-40,-40),(0,0))),(((0,0),(2,3),(2,3)),((60,60),(-20,-20),(-20,-20))),(((2,3),(0,0),(2,3)),((60,60),(-20,-20),(-20,-20))),(((2,3),(0,0),(2,3)),((40,40),(-40,-40),(0,0))),(((2,3),(0,0),(2,3)),((80,80),(-40,-40),(-40,-40))),(((2,3),(2,3),(0,0)),((80,80),(-40,-40),(-40,-40))),(((2,3),(2,3),(0,0)),((40,40),(0,0),(-40,-40))),(((2,3),(2,3),(0,0)),((60,60),(-20,-20),(-20,-20)))]
-- piece 012: its base (outward normal, corners)
def base_p012 : Face := (((-2,-3),(-2,-3),(-2,-3)),[((40,40),(0,0),(-40,-40)),((40,40),(-40,-40),(0,0)),((80,80),(-40,-40),(-40,-40))])

def c_p013 : ZV := ((55,55),(-15,-15),(-15,-15))
def cs_p013 : List Contact := [(n3,((60,60),(-20,-20),(-20,-20))),(n3,((40,40),(-40,-40),(0,0))),(n3,((40,40),(0,0),(-40,-40))),(n4,((80,80),(0,0),(0,0))),(n4,((40,40),(-40,-40),(0,0))),(n4,((60,60),(-20,-20),(-20,-20))),(n5,((60,60),(-20,-20),(-20,-20))),(n5,((40,40),(0,0),(-40,-40))),(n5,((80,80),(0,0),(0,0))),(n6,((40,80),(0,0),(-40,0))),(n6,((40,40),(-40,0),(0,-40))),(n6,((80,40),(0,-40),(0,0))),(n6,((80,80),(0,0),(0,0))),(n6,((40,40),(-40,-40),(0,0))),(n6,((40,40),(0,0),(-40,-40)))]

def c_p014 : ZV := ((65,65),(-25,-25),(-15,-15))
def cs_p014 : List Contact := [(n7,((80,80),(-40,-40),(-40,-40))),(n7,((40,40),(-40,-40),(0,0))),(n7,((60,60),(-20,-20),(-20,-20))),(n8,((60,60),(-20,-20),(-20,-20))),(n8,((40,40),(-40,-40),(0,0))),(n8,((80,80),(0,0),(0,0))),(n9,((80,80),(-40,-40),(-40,-40))),(n9,((60,60),(-20,-20),(-20,-20))),(n9,((80,80),(0,0),(0,0))),(n10,((80,80),(0,-40),(0,-40))),(n10,((40,80),(-40,0),(0,0))),(n10,((80,40),(-40,-40),(-40,0))),(n10,((40,40),(-40,-40),(0,0))),(n10,((80,80),(0,0),(0,0))),(n10,((80,80),(-40,-40),(-40,-40)))]

def c_p015 : ZV := ((65,65),(-15,-15),(-25,-25))
def cs_p015 : List Contact := [(n11,((60,60),(-20,-20),(-20,-20))),(n11,((40,40),(0,0),(-40,-40))),(n11,((80,80),(-40,-40),(-40,-40))),(n12,((80,80),(0,0),(0,0))),(n12,((40,40),(0,0),(-40,-40))),(n12,((60,60),(-20,-20),(-20,-20))),(n13,((80,80),(0,0),(0,0))),(n13,((60,60),(-20,-20),(-20,-20))),(n13,((80,80),(-40,-40),(-40,-40))),(n14,((80,80),(-40,0),(-40,0))),(n14,((40,80),(0,-40),(-40,-40))),(n14,((80,40),(0,0),(0,-40))),(n14,((40,40),(0,0),(-40,-40))),(n14,((80,80),(-40,-40),(-40,-40))),(n14,((80,80),(0,0),(0,0)))]

def c_p018 : ZV := ((65,65),(-25,-25),(15,15))
def cs_p018 : List Contact := [(n12,((60,60),(-20,-20),(20,20))),(n12,((40,40),(-40,-40),(0,0))),(n12,((80,80),(-40,-40),(40,40))),(n8,((80,80),(0,0),(0,0))),(n8,((40,40),(-40,-40),(0,0))),(n8,((60,60),(-20,-20),(20,20))),(n0,((80,80),(0,0),(0,0))),(n0,((60,60),(-20,-20),(20,20))),(n0,((80,80),(-40,-40),(40,40))),(n15,((80,80),(0,-40),(0,40))),(n15,((80,40),(-40,-40),(40,0))),(n15,((40,80),(-40,0),(0,0))),(n15,((40,40),(-40,-40),(0,0))),(n15,((80,80),(0,0),(0,0))),(n15,((80,80),(-40,-40),(40,40)))]

def c_p026 : ZV := ((65,65),(15,15),(-25,-25))
def cs_p026 : List Contact := [(n12,((60,60),(20,20),(-20,-20))),(n12,((40,40),(0,0),(-40,-40))),(n12,((80,80),(0,0),(0,0))),(n8,((80,80),(40,40),(-40,-40))),(n8,((40,40),(0,0),(-40,-40))),(n8,((60,60),(20,20),(-20,-20))),(n0,((80,80),(40,40),(-40,-40))),(n0,((60,60),(20,20),(-20,-20))),(n0,((80,80),(0,0),(0,0))),(n15,((80,80),(40,0),(-40,0))),(n15,((80,40),(0,0),(0,-40))),(n15,((40,80),(0,40),(-40,-40))),(n15,((40,40),(0,0),(-40,-40))),(n15,((80,80),(40,40),(-40,-40))),(n15,((80,80),(0,0),(0,0)))]

def c_p029 : ZV := ((64,64),(0,0),(0,0))
def cs_p029 : List Contact := [(n16,((40,80),(0,0),(-40,0))),(n16,((80,80),(0,0),(0,0))),(n16,((80,40),(0,-40),(0,0))),(n17,((80,40),(0,-40),(0,0))),(n17,((80,80),(0,0),(0,0))),(n17,((40,80),(0,0),(40,0))),(n18,((80,40),(0,40),(0,0))),(n18,((80,80),(0,0),(0,0))),(n18,((40,80),(0,0),(-40,0))),(n19,((80,40),(0,40),(0,0))),(n19,((40,80),(0,0),(-40,0))),(n19,((40,80),(0,0),(40,0))),(n20,((40,80),(0,0),(40,0))),(n20,((40,80),(0,0),(-40,0))),(n20,((80,40),(0,-40),(0,0)))]

def c_p042 : ZV := ((95,95),(-65,-65),(-25,-25))
def cs_p042 : List Contact := [(n0,((80,80),(-40,-40),(-40,-40))),(n0,((80,80),(-80,-80),(0,0))),(n0,((100,100),(-60,-60),(-20,-20))),(n1,((100,100),(-60,-60),(-20,-20))),(n1,((80,80),(-80,-80),(0,0))),(n1,((120,120),(-80,-80),(-40,-40))),(n2,((120,120),(-80,-80),(-40,-40))),(n2,((80,80),(-40,-40),(-40,-40))),(n2,((100,100),(-60,-60),(-20,-20)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p042 : List Contact := [(((0,0),(2,3),(2,3)),((80,80),(-40,-40),(-40,-40))),(((0,0),(2,3),(2,3)),((80,80),(-80,-80),(0,0))),(((0,0),(2,3),(2,3)),((100,100),(-60,-60),(-20,-20))),(((2,3),(0,0),(2,3)),((100,100),(-60,-60),(-20,-20))),(((2,3),(0,0),(2,3)),((80,80),(-80,-80),(0,0))),(((2,3),(0,0),(2,3)),((120,120),(-80,-80),(-40,-40))),(((2,3),(2,3),(0,0)),((120,120),(-80,-80),(-40,-40))),(((2,3),(2,3),(0,0)),((80,80),(-40,-40),(-40,-40))),(((2,3),(2,3),(0,0)),((100,100),(-60,-60),(-20,-20)))]
-- piece 042: its base (outward normal, corners)
def base_p042 : Face := (((-2,-3),(-2,-3),(-2,-3)),[((80,80),(-40,-40),(-40,-40)),((80,80),(-80,-80),(0,0)),((120,120),(-80,-80),(-40,-40))])

def c_p043 : ZV := ((95,95),(-55,-55),(-15,-15))
def cs_p043 : List Contact := [(n3,((100,100),(-60,-60),(-20,-20))),(n3,((80,80),(-80,-80),(0,0))),(n3,((80,80),(-40,-40),(-40,-40))),(n4,((120,120),(-40,-40),(0,0))),(n4,((80,80),(-80,-80),(0,0))),(n4,((100,100),(-60,-60),(-20,-20))),(n5,((100,100),(-60,-60),(-20,-20))),(n5,((80,80),(-40,-40),(-40,-40))),(n5,((120,120),(-40,-40),(0,0))),(n6,((80,120),(-40,-40),(-40,0))),(n6,((80,80),(-80,-40),(0,-40))),(n6,((120,80),(-40,-80),(0,0))),(n6,((120,120),(-40,-40),(0,0))),(n6,((80,80),(-80,-80),(0,0))),(n6,((80,80),(-40,-40),(-40,-40)))]

def c_p044 : ZV := ((105,105),(-65,-65),(-15,-15))
def cs_p044 : List Contact := [(n7,((120,120),(-80,-80),(-40,-40))),(n7,((80,80),(-80,-80),(0,0))),(n7,((100,100),(-60,-60),(-20,-20))),(n8,((100,100),(-60,-60),(-20,-20))),(n8,((80,80),(-80,-80),(0,0))),(n8,((120,120),(-40,-40),(0,0))),(n9,((120,120),(-80,-80),(-40,-40))),(n9,((100,100),(-60,-60),(-20,-20))),(n9,((120,120),(-40,-40),(0,0))),(n10,((120,120),(-40,-80),(0,-40))),(n10,((80,120),(-80,-40),(0,0))),(n10,((120,80),(-80,-80),(-40,0))),(n10,((80,80),(-80,-80),(0,0))),(n10,((120,120),(-40,-40),(0,0))),(n10,((120,120),(-80,-80),(-40,-40)))]

def c_p045 : ZV := ((105,105),(-55,-55),(-25,-25))
def cs_p045 : List Contact := [(n11,((100,100),(-60,-60),(-20,-20))),(n11,((80,80),(-40,-40),(-40,-40))),(n11,((120,120),(-80,-80),(-40,-40))),(n12,((120,120),(-40,-40),(0,0))),(n12,((80,80),(-40,-40),(-40,-40))),(n12,((100,100),(-60,-60),(-20,-20))),(n13,((120,120),(-40,-40),(0,0))),(n13,((100,100),(-60,-60),(-20,-20))),(n13,((120,120),(-80,-80),(-40,-40))),(n14,((120,120),(-80,-40),(-40,0))),(n14,((80,120),(-40,-80),(-40,-40))),(n14,((120,80),(-40,-40),(0,-40))),(n14,((80,80),(-40,-40),(-40,-40))),(n14,((120,120),(-80,-80),(-40,-40))),(n14,((120,120),(-40,-40),(0,0)))]

def c_p047 : ZV := ((95,95),(-55,-55),(15,15))
def cs_p047 : List Contact := [(n13,((100,100),(-60,-60),(20,20))),(n13,((80,80),(-40,-40),(40,40))),(n13,((80,80),(-80,-80),(0,0))),(n4,((100,100),(-60,-60),(20,20))),(n4,((80,80),(-80,-80),(0,0))),(n4,((120,120),(-40,-40),(0,0))),(n1,((120,120),(-40,-40),(0,0))),(n1,((80,80),(-40,-40),(40,40))),(n1,((100,100),(-60,-60),(20,20))),(n21,((120,80),(-40,-80),(0,0))),(n21,((80,80),(-80,-40),(0,40))),(n21,((80,120),(-40,-40),(40,0))),(n21,((120,120),(-40,-40),(0,0))),(n21,((80,80),(-80,-80),(0,0))),(n21,((80,80),(-40,-40),(40,40)))]

def c_p050 : ZV := ((95,95),(-25,-25),(-65,-65))
def cs_p050 : List Contact := [(n0,((80,80),(0,0),(-80,-80))),(n0,((80,80),(-40,-40),(-40,-40))),(n0,((100,100),(-20,-20),(-60,-60))),(n1,((100,100),(-20,-20),(-60,-60))),(n1,((80,80),(-40,-40),(-40,-40))),(n1,((120,120),(-40,-40),(-80,-80))),(n2,((120,120),(-40,-40),(-80,-80))),(n2,((80,80),(0,0),(-80,-80))),(n2,((100,100),(-20,-20),(-60,-60)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p050 : List Contact := [(((0,0),(2,3),(2,3)),((80,80),(0,0),(-80,-80))),(((0,0),(2,3),(2,3)),((80,80),(-40,-40),(-40,-40))),(((0,0),(2,3),(2,3)),((100,100),(-20,-20),(-60,-60))),(((2,3),(0,0),(2,3)),((100,100),(-20,-20),(-60,-60))),(((2,3),(0,0),(2,3)),((80,80),(-40,-40),(-40,-40))),(((2,3),(0,0),(2,3)),((120,120),(-40,-40),(-80,-80))),(((2,3),(2,3),(0,0)),((120,120),(-40,-40),(-80,-80))),(((2,3),(2,3),(0,0)),((80,80),(0,0),(-80,-80))),(((2,3),(2,3),(0,0)),((100,100),(-20,-20),(-60,-60)))]
-- piece 050: its base (outward normal, corners)
def base_p050 : Face := (((-2,-3),(-2,-3),(-2,-3)),[((80,80),(0,0),(-80,-80)),((80,80),(-40,-40),(-40,-40)),((120,120),(-40,-40),(-80,-80))])

def c_p051 : ZV := ((95,95),(-15,-15),(-55,-55))
def cs_p051 : List Contact := [(n3,((100,100),(-20,-20),(-60,-60))),(n3,((80,80),(-40,-40),(-40,-40))),(n3,((80,80),(0,0),(-80,-80))),(n4,((120,120),(0,0),(-40,-40))),(n4,((80,80),(-40,-40),(-40,-40))),(n4,((100,100),(-20,-20),(-60,-60))),(n5,((100,100),(-20,-20),(-60,-60))),(n5,((80,80),(0,0),(-80,-80))),(n5,((120,120),(0,0),(-40,-40))),(n6,((80,120),(0,0),(-80,-40))),(n6,((80,80),(-40,0),(-40,-80))),(n6,((120,80),(0,-40),(-40,-40))),(n6,((120,120),(0,0),(-40,-40))),(n6,((80,80),(-40,-40),(-40,-40))),(n6,((80,80),(0,0),(-80,-80)))]

def c_p052 : ZV := ((105,105),(-25,-25),(-55,-55))
def cs_p052 : List Contact := [(n7,((120,120),(-40,-40),(-80,-80))),(n7,((80,80),(-40,-40),(-40,-40))),(n7,((100,100),(-20,-20),(-60,-60))),(n8,((100,100),(-20,-20),(-60,-60))),(n8,((80,80),(-40,-40),(-40,-40))),(n8,((120,120),(0,0),(-40,-40))),(n9,((120,120),(-40,-40),(-80,-80))),(n9,((100,100),(-20,-20),(-60,-60))),(n9,((120,120),(0,0),(-40,-40))),(n10,((120,120),(0,-40),(-40,-80))),(n10,((80,120),(-40,0),(-40,-40))),(n10,((120,80),(-40,-40),(-80,-40))),(n10,((80,80),(-40,-40),(-40,-40))),(n10,((120,120),(0,0),(-40,-40))),(n10,((120,120),(-40,-40),(-80,-80)))]

def c_p053 : ZV := ((105,105),(-15,-15),(-65,-65))
def cs_p053 : List Contact := [(n11,((100,100),(-20,-20),(-60,-60))),(n11,((80,80),(0,0),(-80,-80))),(n11,((120,120),(-40,-40),(-80,-80))),(n12,((120,120),(0,0),(-40,-40))),(n12,((80,80),(0,0),(-80,-80))),(n12,((100,100),(-20,-20),(-60,-60))),(n13,((120,120),(0,0),(-40,-40))),(n13,((100,100),(-20,-20),(-60,-60))),(n13,((120,120),(-40,-40),(-80,-80))),(n14,((120,120),(-40,0),(-80,-40))),(n14,((80,120),(0,-40),(-80,-80))),(n14,((120,80),(0,0),(-40,-80))),(n14,((80,80),(0,0),(-80,-80))),(n14,((120,120),(-40,-40),(-80,-80))),(n14,((120,120),(0,0),(-40,-40)))]

def c_p054 : ZV := ((95,95),(-25,-25),(-15,-15))
def cs_p054 : List Contact := [(n9,((80,80),(-40,-40),(-40,-40))),(n9,((80,80),(0,0),(0,0))),(n9,((100,100),(-20,-20),(-20,-20))),(n5,((120,120),(-40,-40),(0,0))),(n5,((80,80),(-40,-40),(-40,-40))),(n5,((100,100),(-20,-20),(-20,-20))),(n2,((100,100),(-20,-20),(-20,-20))),(n2,((80,80),(0,0),(0,0))),(n2,((120,120),(-40,-40),(0,0))),(n22,((80,120),(-40,-40),(-40,0))),(n22,((120,80),(-40,0),(0,0))),(n22,((80,80),(0,-40),(0,-40))),(n22,((120,120),(-40,-40),(0,0))),(n22,((80,80),(0,0),(0,0))),(n22,((80,80),(-40,-40),(-40,-40)))]

def c_p055 : ZV := ((95,95),(-15,-15),(-25,-25))
def cs_p055 : List Contact := [(n13,((100,100),(-20,-20),(-20,-20))),(n13,((80,80),(0,0),(0,0))),(n13,((80,80),(-40,-40),(-40,-40))),(n4,((100,100),(-20,-20),(-20,-20))),(n4,((80,80),(-40,-40),(-40,-40))),(n4,((120,120),(0,0),(-40,-40))),(n1,((120,120),(0,0),(-40,-40))),(n1,((80,80),(0,0),(0,0))),(n1,((100,100),(-20,-20),(-20,-20))),(n21,((120,80),(0,-40),(-40,-40))),(n21,((80,80),(-40,0),(-40,0))),(n21,((80,120),(0,0),(0,-40))),(n21,((120,120),(0,0),(-40,-40))),(n21,((80,80),(-40,-40),(-40,-40))),(n21,((80,80),(0,0),(0,0)))]

def c_p056 : ZV := ((105,105),(-25,-25),(-25,-25))
def cs_p056 : List Contact := [(n12,((100,100),(-20,-20),(-20,-20))),(n12,((80,80),(-40,-40),(-40,-40))),(n12,((120,120),(-40,-40),(0,0))),(n8,((120,120),(0,0),(-40,-40))),(n8,((80,80),(-40,-40),(-40,-40))),(n8,((100,100),(-20,-20),(-20,-20))),(n0,((120,120),(0,0),(-40,-40))),(n0,((100,100),(-20,-20),(-20,-20))),(n0,((120,120),(-40,-40),(0,0))),(n15,((120,120),(0,-40),(-40,0))),(n15,((120,80),(-40,-40),(0,-40))),(n15,((80,120),(-40,0),(-40,-40))),(n15,((80,80),(-40,-40),(-40,-40))),(n15,((120,120),(0,0),(-40,-40))),(n15,((120,120),(-40,-40),(0,0)))]

def c_p057 : ZV := ((105,105),(-15,-15),(-15,-15))
def cs_p057 : List Contact := [(n11,((120,120),(-40,-40),(0,0))),(n11,((80,80),(0,0),(0,0))),(n11,((100,100),(-20,-20),(-20,-20))),(n7,((100,100),(-20,-20),(-20,-20))),(n7,((80,80),(0,0),(0,0))),(n7,((120,120),(0,0),(-40,-40))),(n3,((120,120),(-40,-40),(0,0))),(n3,((100,100),(-20,-20),(-20,-20))),(n3,((120,120),(0,0),(-40,-40)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p057 : List Contact := [(((-2,-3),(-2,-3),(0,0)),((120,120),(-40,-40),(0,0))),(((-2,-3),(-2,-3),(0,0)),((80,80),(0,0),(0,0))),(((-2,-3),(-2,-3),(0,0)),((100,100),(-20,-20),(-20,-20))),(((-2,-3),(0,0),(-2,-3)),((100,100),(-20,-20),(-20,-20))),(((-2,-3),(0,0),(-2,-3)),((80,80),(0,0),(0,0))),(((-2,-3),(0,0),(-2,-3)),((120,120),(0,0),(-40,-40))),(((0,0),(-2,-3),(-2,-3)),((120,120),(-40,-40),(0,0))),(((0,0),(-2,-3),(-2,-3)),((100,100),(-20,-20),(-20,-20))),(((0,0),(-2,-3),(-2,-3)),((120,120),(0,0),(-40,-40)))]
-- piece 057: its base (outward normal, corners)
def base_p057 : Face := (((2,3),(2,3),(2,3)),[((120,120),(-40,-40),(0,0)),((80,80),(0,0),(0,0)),((120,120),(0,0),(-40,-40))])

def c_p058 : ZV := ((80,80),(-40,-40),(0,0))
def cs_p058 : List Contact := [(n23,((80,80),(-80,-40),(0,40))),(n23,((80,40),(-40,-40),(40,0))),(n23,((40,80),(-40,-80),(0,0))),(n24,((80,40),(-40,-40),(-40,0))),(n24,((40,80),(-40,0),(0,0))),(n24,((80,80),(0,-40),(0,-40))),(n25,((40,80),(-40,0),(0,0))),(n25,((80,40),(-40,-40),(40,0))),(n25,((80,80),(0,-40),(0,40))),(n26,((80,120),(-40,-40),(-40,0))),(n26,((120,80),(-40,-80),(0,0))),(n26,((80,80),(-80,-40),(0,-40))),(n27,((80,120),(-40,-40),(40,0))),(n27,((80,80),(-80,-40),(0,40))),(n27,((120,80),(-40,-80),(0,0))),(n28,((80,80),(0,-40),(0,-40))),(n28,((120,80),(-40,0),(0,0))),(n28,((80,120),(-40,-40),(-40,0))),(n29,((80,120),(-40,-40),(-40,0))),(n29,((120,80),(-40,0),(0,0))),(n29,((80,120),(-40,-40),(40,0))),(n30,((80,120),(-40,-40),(-40,0))),(n30,((80,120),(-40,-40),(40,0))),(n30,((120,80),(-40,-80),(0,0))),(n20,((80,40),(-40,-40),(-40,0))),(n20,((80,40),(-40,-40),(40,0))),(n20,((40,80),(-40,0),(0,0))),(n19,((40,80),(-40,-80),(0,0))),(n19,((80,40),(-40,-40),(40,0))),(n19,((80,40),(-40,-40),(-40,0))),(n31,((40,80),(-40,0),(0,0))),(n31,((80,80),(0,-40),(0,40))),(n31,((120,80),(-40,0),(0,0))),(n32,((80,80),(0,-40),(0,-40))),(n32,((40,80),(-40,0),(0,0))),(n32,((120,80),(-40,0),(0,0))),(n33,((120,80),(-40,-80),(0,0))),(n33,((80,80),(-80,-40),(0,40))),(n33,((40,80),(-40,-80),(0,0))),(n34,((120,80),(-40,-80),(0,0))),(n34,((40,80),(-40,-80),(0,0))),(n34,((80,80),(-80,-40),(0,-40))),(n35,((80,120),(-40,-40),(40,0))),(n35,((80,80),(0,-40),(0,40))),(n35,((80,80),(-80,-40),(0,40))),(n36,((80,80),(0,-40),(0,40))),(n36,((80,40),(-40,-40),(40,0))),(n36,((80,80),(-80,-40),(0,40))),(n37,((80,80),(-80,-40),(0,-40))),(n37,((80,80),(0,-40),(0,-40))),(n37,((80,120),(-40,-40),(-40,0))),(n38,((80,80),(-80,-40),(0,-40))),(n38,((80,40),(-40,-40),(-40,0))),(n38,((80,80),(0,-40),(0,-40)))]

def c_p059 : ZV := ((104,104),(-40,-40),(0,0))
def cs_p059 : List Contact := [(n16,((80,120),(-40,-40),(-40,0))),(n16,((120,120),(-40,-40),(0,0))),(n16,((120,80),(-40,-80),(0,0))),(n17,((120,80),(-40,-80),(0,0))),(n17,((120,120),(-40,-40),(0,0))),(n17,((80,120),(-40,-40),(40,0))),(n18,((120,80),(-40,0),(0,0))),(n18,((120,120),(-40,-40),(0,0))),(n18,((80,120),(-40,-40),(-40,0))),(n19,((120,80),(-40,0),(0,0))),(n19,((80,120),(-40,-40),(-40,0))),(n19,((80,120),(-40,-40),(40,0))),(n20,((80,120),(-40,-40),(40,0))),(n20,((80,120),(-40,-40),(-40,0))),(n20,((120,80),(-40,-80),(0,0)))]

def c_p060 : ZV := ((56,56),(-40,-40),(0,0))
def cs_p060 : List Contact := [(n39,((80,40),(-40,-40),(40,0))),(n39,((40,40),(-40,-40),(0,0))),(n39,((40,80),(-40,-80),(0,0))),(n40,((80,40),(-40,-40),(-40,0))),(n40,((40,40),(-40,-40),(0,0))),(n40,((40,80),(-40,0),(0,0))),(n41,((40,80),(-40,0),(0,0))),(n41,((40,40),(-40,-40),(0,0))),(n41,((80,40),(-40,-40),(40,0))),(n30,((40,80),(-40,0),(0,0))),(n30,((80,40),(-40,-40),(40,0))),(n30,((80,40),(-40,-40),(-40,0))),(n29,((80,40),(-40,-40),(-40,0))),(n29,((80,40),(-40,-40),(40,0))),(n29,((40,80),(-40,-80),(0,0)))]

def c_p061 : ZV := ((80,80),(-16,-16),(0,0))
def cs_p061 : List Contact := [(n40,((40,80),(-40,0),(0,0))),(n40,((80,80),(0,0),(0,0))),(n40,((80,80),(0,-40),(0,-40))),(n41,((80,80),(0,-40),(0,40))),(n41,((80,80),(0,0),(0,0))),(n41,((40,80),(-40,0),(0,0))),(n18,((80,80),(0,-40),(0,-40))),(n18,((80,80),(0,0),(0,0))),(n18,((120,80),(-40,0),(0,0))),(n34,((80,80),(0,-40),(0,40))),(n34,((40,80),(-40,0),(0,0))),(n34,((120,80),(-40,0),(0,0))),(n33,((120,80),(-40,0),(0,0))),(n33,((40,80),(-40,0),(0,0))),(n33,((80,80),(0,-40),(0,-40)))]

def c_p062 : ZV := ((80,80),(-64,-64),(0,0))
def cs_p062 : List Contact := [(n39,((40,80),(-40,-80),(0,0))),(n39,((80,80),(-80,-80),(0,0))),(n39,((80,80),(-80,-40),(0,40))),(n16,((120,80),(-40,-80),(0,0))),(n16,((80,80),(-80,-80),(0,0))),(n16,((80,80),(-80,-40),(0,-40))),(n17,((80,80),(-80,-40),(0,40))),(n17,((80,80),(-80,-80),(0,0))),(n17,((120,80),(-40,-80),(0,0))),(n32,((80,80),(-80,-40),(0,40))),(n32,((120,80),(-40,-80),(0,0))),(n32,((40,80),(-40,-80),(0,0))),(n31,((40,80),(-40,-80),(0,0))),(n31,((120,80),(-40,-80),(0,0))),(n31,((80,80),(-80,-40),(0,-40)))]

def c_p063 : ZV := ((80,80),(-40,-40),(24,24))
def cs_p063 : List Contact := [(n39,((80,80),(-80,-40),(0,40))),(n39,((80,80),(-40,-40),(40,40))),(n39,((80,40),(-40,-40),(40,0))),(n41,((80,40),(-40,-40),(40,0))),(n41,((80,80),(-40,-40),(40,40))),(n41,((80,80),(0,-40),(0,40))),(n17,((80,120),(-40,-40),(40,0))),(n17,((80,80),(-40,-40),(40,40))),(n17,((80,80),(-80,-40),(0,40))),(n37,((80,40),(-40,-40),(40,0))),(n37,((80,80),(0,-40),(0,40))),(n37,((80,80),(-80,-40),(0,40))),(n38,((80,80),(-80,-40),(0,40))),(n38,((80,80),(0,-40),(0,40))),(n38,((80,120),(-40,-40),(40,0)))]

def c_p064 : ZV := ((80,80),(-40,-40),(-24,-24))
def cs_p064 : List Contact := [(n40,((80,80),(0,-40),(0,-40))),(n40,((80,80),(-40,-40),(-40,-40))),(n40,((80,40),(-40,-40),(-40,0))),(n16,((80,80),(-80,-40),(0,-40))),(n16,((80,80),(-40,-40),(-40,-40))),(n16,((80,120),(-40,-40),(-40,0))),(n18,((80,120),(-40,-40),(-40,0))),(n18,((80,80),(-40,-40),(-40,-40))),(n18,((80,80),(0,-40),(0,-40))),(n35,((80,40),(-40,-40),(-40,0))),(n35,((80,80),(-80,-40),(0,-40))),(n35,((80,80),(0,-40),(0,-40))),(n36,((80,80),(0,-40),(0,-40))),(n36,((80,80),(-80,-40),(0,-40))),(n36,((80,120),(-40,-40),(-40,0)))]

def c_p065 : ZV := ((95,95),(15,15),(-55,-55))
def cs_p065 : List Contact := [(n9,((80,80),(0,0),(-80,-80))),(n9,((80,80),(40,40),(-40,-40))),(n9,((100,100),(20,20),(-60,-60))),(n5,((120,120),(0,0),(-40,-40))),(n5,((80,80),(0,0),(-80,-80))),(n5,((100,100),(20,20),(-60,-60))),(n2,((100,100),(20,20),(-60,-60))),(n2,((80,80),(40,40),(-40,-40))),(n2,((120,120),(0,0),(-40,-40))),(n22,((80,120),(0,0),(-80,-40))),(n22,((120,80),(0,40),(-40,-40))),(n22,((80,80),(40,0),(-40,-80))),(n22,((120,120),(0,0),(-40,-40))),(n22,((80,80),(40,40),(-40,-40))),(n22,((80,80),(0,0),(-80,-80)))]

def c_p069 : ZV := ((80,80),(0,0),(-40,-40))
def cs_p069 : List Contact := [(n23,((80,80),(-40,0),(-40,0))),(n23,((80,40),(0,0),(0,-40))),(n23,((40,80),(0,-40),(-40,-40))),(n24,((80,40),(0,0),(-80,-40))),(n24,((40,80),(0,40),(-40,-40))),(n24,((80,80),(40,0),(-40,-80))),(n25,((40,80),(0,40),(-40,-40))),(n25,((80,40),(0,0),(0,-40))),(n25,((80,80),(40,0),(-40,0))),(n26,((80,120),(0,0),(-80,-40))),(n26,((120,80),(0,-40),(-40,-40))),(n26,((80,80),(-40,0),(-40,-80))),(n27,((80,120),(0,0),(0,-40))),(n27,((80,80),(-40,0),(-40,0))),(n27,((120,80),(0,-40),(-40,-40))),(n28,((80,80),(40,0),(-40,-80))),(n28,((120,80),(0,40),(-40,-40))),(n28,((80,120),(0,0),(-80,-40))),(n29,((80,120),(0,0),(-80,-40))),(n29,((120,80),(0,40),(-40,-40))),(n29,((80,120),(0,0),(0,-40))),(n30,((80,120),(0,0),(-80,-40))),(n30,((80,120),(0,0),(0,-40))),(n30,((120,80),(0,-40),(-40,-40))),(n20,((80,40),(0,0),(-80,-40))),(n20,((80,40),(0,0),(0,-40))),(n20,((40,80),(0,40),(-40,-40))),(n19,((40,80),(0,-40),(-40,-40))),(n19,((80,40),(0,0),(0,-40))),(n19,((80,40),(0,0),(-80,-40))),(n31,((40,80),(0,40),(-40,-40))),(n31,((80,80),(40,0),(-40,0))),(n31,((120,80),(0,40),(-40,-40))),(n32,((80,80),(40,0),(-40,-80))),(n32,((40,80),(0,40),(-40,-40))),(n32,((120,80),(0,40),(-40,-40))),(n33,((120,80),(0,-40),(-40,-40))),(n33,((80,80),(-40,0),(-40,0))),(n33,((40,80),(0,-40),(-40,-40))),(n34,((120,80),(0,-40),(-40,-40))),(n34,((40,80),(0,-40),(-40,-40))),(n34,((80,80),(-40,0),(-40,-80))),(n35,((80,120),(0,0),(0,-40))),(n35,((80,80),(40,0),(-40,0))),(n35,((80,80),(-40,0),(-40,0))),(n36,((80,80),(40,0),(-40,0))),(n36,((80,40),(0,0),(0,-40))),(n36,((80,80),(-40,0),(-40,0))),(n37,((80,80),(-40,0),(-40,-80))),(n37,((80,80),(40,0),(-40,-80))),(n37,((80,120),(0,0),(-80,-40))),(n38,((80,80),(-40,0),(-40,-80))),(n38,((80,40),(0,0),(-80,-40))),(n38,((80,80),(40,0),(-40,-80)))]

def c_p070 : ZV := ((104,104),(0,0),(-40,-40))
def cs_p070 : List Contact := [(n16,((80,120),(0,0),(-80,-40))),(n16,((120,120),(0,0),(-40,-40))),(n16,((120,80),(0,-40),(-40,-40))),(n17,((120,80),(0,-40),(-40,-40))),(n17,((120,120),(0,0),(-40,-40))),(n17,((80,120),(0,0),(0,-40))),(n18,((120,80),(0,40),(-40,-40))),(n18,((120,120),(0,0),(-40,-40))),(n18,((80,120),(0,0),(-80,-40))),(n19,((120,80),(0,40),(-40,-40))),(n19,((80,120),(0,0),(-80,-40))),(n19,((80,120),(0,0),(0,-40))),(n20,((80,120),(0,0),(0,-40))),(n20,((80,120),(0,0),(-80,-40))),(n20,((120,80),(0,-40),(-40,-40)))]

def c_p071 : ZV := ((56,56),(0,0),(-40,-40))
def cs_p071 : List Contact := [(n39,((80,40),(0,0),(0,-40))),(n39,((40,40),(0,0),(-40,-40))),(n39,((40,80),(0,-40),(-40,-40))),(n40,((80,40),(0,0),(-80,-40))),(n40,((40,40),(0,0),(-40,-40))),(n40,((40,80),(0,40),(-40,-40))),(n41,((40,80),(0,40),(-40,-40))),(n41,((40,40),(0,0),(-40,-40))),(n41,((80,40),(0,0),(0,-40))),(n30,((40,80),(0,40),(-40,-40))),(n30,((80,40),(0,0),(0,-40))),(n30,((80,40),(0,0),(-80,-40))),(n29,((80,40),(0,0),(-80,-40))),(n29,((80,40),(0,0),(0,-40))),(n29,((40,80),(0,-40),(-40,-40)))]

def c_p072 : ZV := ((80,80),(24,24),(-40,-40))
def cs_p072 : List Contact := [(n40,((40,80),(0,40),(-40,-40))),(n40,((80,80),(40,40),(-40,-40))),(n40,((80,80),(40,0),(-40,-80))),(n41,((80,80),(40,0),(-40,0))),(n41,((80,80),(40,40),(-40,-40))),(n41,((40,80),(0,40),(-40,-40))),(n18,((80,80),(40,0),(-40,-80))),(n18,((80,80),(40,40),(-40,-40))),(n18,((120,80),(0,40),(-40,-40))),(n34,((80,80),(40,0),(-40,0))),(n34,((40,80),(0,40),(-40,-40))),(n34,((120,80),(0,40),(-40,-40))),(n33,((120,80),(0,40),(-40,-40))),(n33,((40,80),(0,40),(-40,-40))),(n33,((80,80),(40,0),(-40,-80)))]

def c_p073 : ZV := ((80,80),(-24,-24),(-40,-40))
def cs_p073 : List Contact := [(n39,((40,80),(0,-40),(-40,-40))),(n39,((80,80),(-40,-40),(-40,-40))),(n39,((80,80),(-40,0),(-40,0))),(n16,((120,80),(0,-40),(-40,-40))),(n16,((80,80),(-40,-40),(-40,-40))),(n16,((80,80),(-40,0),(-40,-80))),(n17,((80,80),(-40,0),(-40,0))),(n17,((80,80),(-40,-40),(-40,-40))),(n17,((120,80),(0,-40),(-40,-40))),(n32,((80,80),(-40,0),(-40,0))),(n32,((120,80),(0,-40),(-40,-40))),(n32,((40,80),(0,-40),(-40,-40))),(n31,((40,80),(0,-40),(-40,-40))),(n31,((120,80),(0,-40),(-40,-40))),(n31,((80,80),(-40,0),(-40,-80)))]

def c_p074 : ZV := ((80,80),(0,0),(-16,-16))
def cs_p074 : List Contact := [(n39,((80,80),(-40,0),(-40,0))),(n39,((80,80),(0,0),(0,0))),(n39,((80,40),(0,0),(0,-40))),(n41,((80,40),(0,0),(0,-40))),(n41,((80,80),(0,0),(0,0))),(n41,((80,80),(40,0),(-40,0))),(n17,((80,120),(0,0),(0,-40))),(n17,((80,80),(0,0),(0,0))),(n17,((80,80),(-40,0),(-40,0))),(n37,((80,40),(0,0),(0,-40))),(n37,((80,80),(40,0),(-40,0))),(n37,((80,80),(-40,0),(-40,0))),(n38,((80,80),(-40,0),(-40,0))),(n38,((80,80),(40,0),(-40,0))),(n38,((80,120),(0,0),(0,-40)))]

def c_p075 : ZV := ((80,80),(0,0),(-64,-64))
def cs_p075 : List Contact := [(n40,((80,80),(40,0),(-40,-80))),(n40,((80,80),(0,0),(-80,-80))),(n40,((80,40),(0,0),(-80,-40))),(n16,((80,80),(-40,0),(-40,-80))),(n16,((80,80),(0,0),(-80,-80))),(n16,((80,120),(0,0),(-80,-40))),(n18,((80,120),(0,0),(-80,-40))),(n18,((80,80),(0,0),(-80,-80))),(n18,((80,80),(40,0),(-40,-80))),(n35,((80,40),(0,0),(-80,-40))),(n35,((80,80),(-40,0),(-40,-80))),(n35,((80,80),(40,0),(-40,-80))),(n36,((80,80),(40,0),(-40,-80))),(n36,((80,80),(-40,0),(-40,-80))),(n36,((80,120),(0,0),(-80,-40)))]

def c_p085 : ZV := ((135,135),(-55,-55),(-25,-25))
def cs_p085 : List Contact := [(n13,((140,140),(-60,-60),(-20,-20))),(n13,((120,120),(-40,-40),(0,0))),(n13,((120,120),(-80,-80),(-40,-40))),(n4,((140,140),(-60,-60),(-20,-20))),(n4,((120,120),(-80,-80),(-40,-40))),(n4,((160,160),(-40,-40),(-40,-40))),(n1,((160,160),(-40,-40),(-40,-40))),(n1,((120,120),(-40,-40),(0,0))),(n1,((140,140),(-60,-60),(-20,-20))),(n21,((160,120),(-40,-80),(-40,-40))),(n21,((120,120),(-80,-40),(-40,0))),(n21,((120,160),(-40,-40),(0,-40))),(n21,((160,160),(-40,-40),(-40,-40))),(n21,((120,120),(-80,-80),(-40,-40))),(n21,((120,120),(-40,-40),(0,0)))]

def c_p091 : ZV := ((120,120),(-56,-56),(0,0))
def cs_p091 : List Contact := [(n40,((80,120),(-80,-40),(0,0))),(n40,((120,120),(-40,-40),(0,0))),(n40,((120,120),(-40,-80),(0,-40))),(n41,((120,120),(-40,-80),(0,40))),(n41,((120,120),(-40,-40),(0,0))),(n41,((80,120),(-80,-40),(0,0))),(n18,((120,120),(-40,-80),(0,-40))),(n18,((120,120),(-40,-40),(0,0))),(n18,((160,120),(-80,-40),(0,0))),(n34,((120,120),(-40,-80),(0,40))),(n34,((80,120),(-80,-40),(0,0))),(n34,((160,120),(-80,-40),(0,0))),(n33,((160,120),(-80,-40),(0,0))),(n33,((80,120),(-80,-40),(0,0))),(n33,((120,120),(-40,-80),(0,-40)))]

def c_p095 : ZV := ((135,135),(-25,-25),(-55,-55))
def cs_p095 : List Contact := [(n9,((120,120),(-40,-40),(-80,-80))),(n9,((120,120),(0,0),(-40,-40))),(n9,((140,140),(-20,-20),(-60,-60))),(n5,((160,160),(-40,-40),(-40,-40))),(n5,((120,120),(-40,-40),(-80,-80))),(n5,((140,140),(-20,-20),(-60,-60))),(n2,((140,140),(-20,-20),(-60,-60))),(n2,((120,120),(0,0),(-40,-40))),(n2,((160,160),(-40,-40),(-40,-40))),(n22,((120,160),(-40,-40),(-80,-40))),(n22,((160,120),(-40,0),(-40,-40))),(n22,((120,120),(0,-40),(-40,-80))),(n22,((160,160),(-40,-40),(-40,-40))),(n22,((120,120),(0,0),(-40,-40))),(n22,((120,120),(-40,-40),(-80,-80)))]

def c_p099 : ZV := ((120,120),(-40,-40),(-40,-40))
def cs_p099 : List Contact := [(n23,((120,120),(-80,-40),(-40,0))),(n23,((120,80),(-40,-40),(0,-40))),(n23,((80,120),(-40,-80),(-40,-40))),(n24,((120,80),(-40,-40),(-80,-40))),(n24,((80,120),(-40,0),(-40,-40))),(n24,((120,120),(0,-40),(-40,-80))),(n25,((80,120),(-40,0),(-40,-40))),(n25,((120,80),(-40,-40),(0,-40))),(n25,((120,120),(0,-40),(-40,0))),(n26,((120,160),(-40,-40),(-80,-40))),(n26,((160,120),(-40,-80),(-40,-40))),(n26,((120,120),(-80,-40),(-40,-80))),(n27,((120,160),(-40,-40),(0,-40))),(n27,((120,120),(-80,-40),(-40,0))),(n27,((160,120),(-40,-80),(-40,-40))),(n28,((120,120),(0,-40),(-40,-80))),(n28,((160,120),(-40,0),(-40,-40))),(n28,((120,160),(-40,-40),(-80,-40))),(n29,((120,160),(-40,-40),(-80,-40))),(n29,((160,120),(-40,0),(-40,-40))),(n29,((120,160),(-40,-40),(0,-40))),(n30,((120,160),(-40,-40),(-80,-40))),(n30,((120,160),(-40,-40),(0,-40))),(n30,((160,120),(-40,-80),(-40,-40))),(n20,((120,80),(-40,-40),(-80,-40))),(n20,((120,80),(-40,-40),(0,-40))),(n20,((80,120),(-40,0),(-40,-40))),(n19,((80,120),(-40,-80),(-40,-40))),(n19,((120,80),(-40,-40),(0,-40))),(n19,((120,80),(-40,-40),(-80,-40))),(n31,((80,120),(-40,0),(-40,-40))),(n31,((120,120),(0,-40),(-40,0))),(n31,((160,120),(-40,0),(-40,-40))),(n32,((120,120),(0,-40),(-40,-80))),(n32,((80,120),(-40,0),(-40,-40))),(n32,((160,120),(-40,0),(-40,-40))),(n33,((160,120),(-40,-80),(-40,-40))),(n33,((120,120),(-80,-40),(-40,0))),(n33,((80,120),(-40,-80),(-40,-40))),(n34,((160,120),(-40,-80),(-40,-40))),(n34,((80,120),(-40,-80),(-40,-40))),(n34,((120,120),(-80,-40),(-40,-80))),(n35,((120,160),(-40,-40),(0,-40))),(n35,((120,120),(0,-40),(-40,0))),(n35,((120,120),(-80,-40),(-40,0))),(n36,((120,120),(0,-40),(-40,0))),(n36,((120,80),(-40,-40),(0,-40))),(n36,((120,120),(-80,-40),(-40,0))),(n37,((120,120),(-80,-40),(-40,-80))),(n37,((120,120),(0,-40),(-40,-80))),(n37,((120,160),(-40,-40),(-80,-40))),(n38,((120,120),(-80,-40),(-40,-80))),(n38,((120,80),(-40,-40),(-80,-40))),(n38,((120,120),(0,-40),(-40,-80)))]

def c_p100 : ZV := ((144,144),(-40,-40),(-40,-40))
def cs_p100 : List Contact := [(n16,((120,160),(-40,-40),(-80,-40))),(n16,((160,160),(-40,-40),(-40,-40))),(n16,((160,120),(-40,-80),(-40,-40))),(n17,((160,120),(-40,-80),(-40,-40))),(n17,((160,160),(-40,-40),(-40,-40))),(n17,((120,160),(-40,-40),(0,-40))),(n18,((160,120),(-40,0),(-40,-40))),(n18,((160,160),(-40,-40),(-40,-40))),(n18,((120,160),(-40,-40),(-80,-40))),(n19,((160,120),(-40,0),(-40,-40))),(n19,((120,160),(-40,-40),(-80,-40))),(n19,((120,160),(-40,-40),(0,-40))),(n20,((120,160),(-40,-40),(0,-40))),(n20,((120,160),(-40,-40),(-80,-40))),(n20,((160,120),(-40,-80),(-40,-40)))]

def c_p101 : ZV := ((96,96),(-40,-40),(-40,-40))
def cs_p101 : List Contact := [(n39,((120,80),(-40,-40),(0,-40))),(n39,((80,80),(-40,-40),(-40,-40))),(n39,((80,120),(-40,-80),(-40,-40))),(n40,((120,80),(-40,-40),(-80,-40))),(n40,((80,80),(-40,-40),(-40,-40))),(n40,((80,120),(-40,0),(-40,-40))),(n41,((80,120),(-40,0),(-40,-40))),(n41,((80,80),(-40,-40),(-40,-40))),(n41,((120,80),(-40,-40),(0,-40))),(n30,((120,80),(-40,-40),(0,-40))),(n30,((120,80),(-40,-40),(-80,-40))),(n30,((80,120),(-40,0),(-40,-40))),(n29,((80,120),(-40,-80),(-40,-40))),(n29,((120,80),(-40,-40),(-80,-40))),(n29,((120,80),(-40,-40),(0,-40)))]

def c_p102 : ZV := ((120,120),(-16,-16),(-40,-40))
def cs_p102 : List Contact := [(n40,((80,120),(-40,0),(-40,-40))),(n40,((120,120),(0,0),(-40,-40))),(n40,((120,120),(0,-40),(-40,-80))),(n41,((120,120),(0,-40),(-40,0))),(n41,((120,120),(0,0),(-40,-40))),(n41,((80,120),(-40,0),(-40,-40))),(n18,((120,120),(0,-40),(-40,-80))),(n18,((120,120),(0,0),(-40,-40))),(n18,((160,120),(-40,0),(-40,-40))),(n34,((80,120),(-40,0),(-40,-40))),(n34,((160,120),(-40,0),(-40,-40))),(n34,((120,120),(0,-40),(-40,0))),(n33,((120,120),(0,-40),(-40,-80))),(n33,((160,120),(-40,0),(-40,-40))),(n33,((80,120),(-40,0),(-40,-40)))]

def c_p103 : ZV := ((120,120),(-64,-64),(-40,-40))
def cs_p103 : List Contact := [(n39,((80,120),(-40,-80),(-40,-40))),(n39,((120,120),(-80,-80),(-40,-40))),(n39,((120,120),(-80,-40),(-40,0))),(n16,((160,120),(-40,-80),(-40,-40))),(n16,((120,120),(-80,-80),(-40,-40))),(n16,((120,120),(-80,-40),(-40,-80))),(n17,((120,120),(-80,-40),(-40,0))),(n17,((120,120),(-80,-80),(-40,-40))),(n17,((160,120),(-40,-80),(-40,-40))),(n32,((120,120),(-80,-40),(-40,0))),(n32,((160,120),(-40,-80),(-40,-40))),(n32,((80,120),(-40,-80),(-40,-40))),(n31,((80,120),(-40,-80),(-40,-40))),(n31,((160,120),(-40,-80),(-40,-40))),(n31,((120,120),(-80,-40),(-40,-80)))]

def c_p104 : ZV := ((120,120),(-40,-40),(-16,-16))
def cs_p104 : List Contact := [(n39,((120,120),(-80,-40),(-40,0))),(n39,((120,120),(-40,-40),(0,0))),(n39,((120,80),(-40,-40),(0,-40))),(n41,((120,80),(-40,-40),(0,-40))),(n41,((120,120),(-40,-40),(0,0))),(n41,((120,120),(0,-40),(-40,0))),(n17,((120,160),(-40,-40),(0,-40))),(n17,((120,120),(-40,-40),(0,0))),(n17,((120,120),(-80,-40),(-40,0))),(n37,((120,120),(0,-40),(-40,0))),(n37,((120,120),(-80,-40),(-40,0))),(n37,((120,80),(-40,-40),(0,-40))),(n38,((120,160),(-40,-40),(0,-40))),(n38,((120,120),(-80,-40),(-40,0))),(n38,((120,120),(0,-40),(-40,0)))]

def c_p105 : ZV := ((120,120),(-40,-40),(-64,-64))
def cs_p105 : List Contact := [(n40,((120,120),(0,-40),(-40,-80))),(n40,((120,120),(-40,-40),(-80,-80))),(n40,((120,80),(-40,-40),(-80,-40))),(n16,((120,120),(-80,-40),(-40,-80))),(n16,((120,120),(-40,-40),(-80,-80))),(n16,((120,160),(-40,-40),(-80,-40))),(n18,((120,160),(-40,-40),(-80,-40))),(n18,((120,120),(-40,-40),(-80,-80))),(n18,((120,120),(0,-40),(-40,-80))),(n35,((120,80),(-40,-40),(-80,-40))),(n35,((120,120),(-80,-40),(-40,-80))),(n35,((120,120),(0,-40),(-40,-80))),(n36,((120,120),(0,-40),(-40,-80))),(n36,((120,120),(-80,-40),(-40,-80))),(n36,((120,160),(-40,-40),(-80,-40)))]

def c_p115 : ZV := ((120,120),(0,0),(-56,-56))
def cs_p115 : List Contact := [(n39,((120,120),(-40,0),(-80,-40))),(n39,((120,120),(0,0),(-40,-40))),(n39,((120,80),(0,0),(-40,-80))),(n41,((120,80),(0,0),(-40,-80))),(n41,((120,120),(0,0),(-40,-40))),(n41,((120,120),(40,0),(-80,-40))),(n17,((120,160),(0,0),(-40,-80))),(n17,((120,120),(0,0),(-40,-40))),(n17,((120,120),(-40,0),(-80,-40))),(n37,((120,120),(40,0),(-80,-40))),(n37,((120,120),(-40,0),(-80,-40))),(n37,((120,80),(0,0),(-40,-80))),(n38,((120,160),(0,0),(-40,-80))),(n38,((120,120),(-40,0),(-80,-40))),(n38,((120,120),(40,0),(-80,-40)))]

/-- 21 tested pieces of kind Admiral Cap: locked. -/
theorem admiral_caps_locked : ∀ p ∈ ([(c_p029, cs_p029), (c_p059, cs_p059), (c_p060, cs_p060), (c_p061, cs_p061), (c_p062, cs_p062), (c_p063, cs_p063), (c_p064, cs_p064), (c_p070, cs_p070), (c_p071, cs_p071), (c_p072, cs_p072), (c_p073, cs_p073), (c_p074, cs_p074), (c_p075, cs_p075), (c_p091, cs_p091), (c_p100, cs_p100), (c_p101, cs_p101), (c_p102, cs_p102), (c_p103, cs_p103), (c_p104, cs_p104), (c_p105, cs_p105), (c_p115, cs_p115)] : List (ZV × List Contact)), Locked p.1 p.2 := by
  exact Rec066.Admiral.admiral_caps_locked

/-- 3 tested pieces of kind icosahedron: locked. -/
theorem icosahedra_locked : ∀ p ∈ ([(c_p058, cs_p058), (c_p069, cs_p069), (c_p099, cs_p099)] : List (ZV × List Contact)), Locked p.1 p.2 := by
  exact Rec066.Admiral.icosahedra_locked

/-- 18 tested pieces of kind face pyramid: locked. -/
theorem face_pyramids_locked : ∀ p ∈ ([(c_p013, cs_p013), (c_p014, cs_p014), (c_p015, cs_p015), (c_p018, cs_p018), (c_p026, cs_p026), (c_p043, cs_p043), (c_p044, cs_p044), (c_p045, cs_p045), (c_p047, cs_p047), (c_p051, cs_p051), (c_p052, cs_p052), (c_p053, cs_p053), (c_p054, cs_p054), (c_p055, cs_p055), (c_p056, cs_p056), (c_p065, cs_p065), (c_p085, cs_p085), (c_p095, cs_p095)] : List (ZV × List Contact)), Locked p.1 p.2 := by
  exact Rec066.Admiral.face_pyramids_locked

/-- 4 tested pieces of kind face pyramid: free. -/
theorem face_pyramids_free : ∀ p ∈ ([(c_p012, cs_p012), (c_p042, cs_p042), (c_p050, cs_p050), (c_p057, cs_p057)] : List (ZV × List Contact)), SlideFree p.1 p.2 := by
  exact Rec066.Admiral.face_pyramids_free

theorem p012_slideFree_allFaces : SlideFree c_p012 faces_p012 := by
  exact Rec066.Admiral.p012_slideFree_allFaces

theorem p042_slideFree_allFaces : SlideFree c_p042 faces_p042 := by
  exact Rec066.Admiral.p042_slideFree_allFaces

theorem p050_slideFree_allFaces : SlideFree c_p050 faces_p050 := by
  exact Rec066.Admiral.p050_slideFree_allFaces

theorem p057_slideFree_allFaces : SlideFree c_p057 faces_p057 := by
  exact Rec066.Admiral.p057_slideFree_allFaces

/-- The 4 free face pyramids: the outward normal of their base is admissible at first order, strictly away from every other face; the
contact corners are among the corners of those faces. -/
theorem face_pyramids_exit : ∀ p ∈ ([(c_p012, cs_p012, faces_p012, base_p012), (c_p042, cs_p042, faces_p042, base_p042), (c_p050, cs_p050, faces_p050, base_p050), (c_p057, cs_p057, faces_p057, base_p057)] : List (ZV × List Contact × List Contact × Face)), (∀ q ∈ p.2.1, q ∈ p.2.2.1) ∧ LiftsOut p.1 p.2.2.1 p.2.2.2 ∧ ∀ q ∈ p.2.2.1, evV p.2.2.2.1 ⬝ᵥ evV q.1 < 0 := by
  exact Rec066.Admiral.face_pyramids_exit

/-- The corners of the layer. -/
def verts : List ZV := [((0,0),(0,0),(0,0)),((0,0),(40,40),(-40,-40)),((20,20),(20,20),(-20,-20)),((40,40),(0,0),(-40,-40)),((40,40),(40,40),(0,0)),((40,40),(-80,-80),(40,40)),((40,40),(-40,-40),(0,0)),((60,60),(-60,-60),(20,20)),((80,80),(-80,-80),(0,0)),((80,80),(-40,-40),(40,40)),((40,40),(-40,-40),(80,80)),((60,60),(-60,-60),(60,60)),((80,80),(-80,-80),(80,80)),((60,60),(-20,-20),(-20,-20)),((80,80),(-40,-40),(-40,-40)),((80,80),(0,0),(0,0)),((40,40),(0,0),(40,40)),((60,60),(-20,-20),(20,20)),((40,40),(40,40),(-80,-80)),((60,60),(20,20),(-60,-60)),((80,80),(0,0),(-80,-80)),((80,80),(40,40),(-40,-40)),((60,60),(20,20),(-20,-20)),((40,0),(0,0),(40,0)),((40,40),(40,0),(0,40)),((0,40),(0,40),(0,0)),((40,40),(-40,0),(0,40)),((40,0),(0,0),(-40,0)),((0,40),(0,-40),(0,0)),((80,40),(0,40),(0,0)),((40,80),(0,0),(40,0)),((40,40),(40,0),(0,-40)),((80,40),(0,-40),(0,0)),((40,40),(-40,0),(0,-40)),((40,80),(0,0),(-40,0)),((40,0),(40,40),(0,-40)),((40,40),(80,40),(-40,0)),((0,40),(40,80),(-40,-40)),((40,40),(0,40),(-40,0)),((40,0),(40,40),(-80,-40)),((0,40),(40,0),(-40,-40)),((80,40),(40,80),(-40,-40)),((40,80),(40,40),(0,-40)),((40,40),(80,40),(-40,-80)),((80,40),(40,0),(-40,-40)),((40,40),(0,40),(-40,-80)),((40,80),(40,40),(-80,-40)),((40,40),(80,80),(-40,-40)),((100,100),(-60,-60),(-20,-20)),((120,120),(-80,-80),(-40,-40)),((120,120),(-40,-40),(0,0)),((100,100),(-60,-60),(20,20)),((120,120),(-80,-80),(40,40)),((100,100),(-20,-20),(-60,-60)),((120,120),(-40,-40),(-80,-80)),((120,120),(0,0),(-40,-40)),((100,100),(-20,-20),(-20,-20)),((80,40),(-40,-40),(40,0)),((80,80),(0,-40),(0,40)),((40,80),(-40,0),(0,0)),((80,80),(-80,-40),(0,40)),((80,40),(-40,-40),(-40,0)),((40,80),(-40,-80),(0,0)),((120,80),(-40,0),(0,0)),((80,120),(-40,-40),(40,0)),((80,80),(0,-40),(0,-40)),((120,80),(-40,-80),(0,0)),((80,80),(-80,-40),(0,-40)),((80,120),(-40,-40),(-40,0)),((100,100),(20,20),(-60,-60)),((120,120),(40,40),(-80,-80)),((80,40),(0,0),(0,-40)),((80,80),(40,0),(-40,0)),((40,80),(0,40),(-40,-40)),((80,80),(-40,0),(-40,0)),((80,40),(0,0),(-80,-40)),((40,80),(0,-40),(-40,-40)),((120,80),(0,40),(-40,-40)),((80,120),(0,0),(0,-40)),((80,80),(40,0),(-40,-80)),((120,80),(0,-40),(-40,-40)),((80,80),(-40,0),(-40,-80)),((80,120),(0,0),(-80,-40)),((120,120),(-120,-120),(0,0)),((140,140),(-100,-100),(-20,-20)),((160,160),(-120,-120),(-40,-40)),((160,160),(-80,-80),(0,0)),((140,140),(-60,-60),(-60,-60)),((160,160),(-80,-80),(-80,-80)),((160,160),(-40,-40),(-40,-40)),((140,140),(-60,-60),(-20,-20)),((120,80),(-80,-80),(40,0)),((120,120),(-40,-80),(0,40)),((80,120),(-80,-40),(0,0)),((120,120),(-120,-80),(0,40)),((120,80),(-80,-80),(-40,0)),((80,120),(-80,-120),(0,0)),((160,120),(-80,-40),(0,0)),((120,160),(-80,-80),(40,0)),((120,120),(-40,-80),(0,-40)),((160,120),(-80,-120),(0,0)),((120,120),(-120,-80),(0,-40)),((120,160),(-80,-80),(-40,0)),((140,140),(-20,-20),(-60,-60)),((160,160),(0,0),(-80,-80)),((120,80),(-40,-40),(0,-40)),((120,120),(0,-40),(-40,0)),((80,120),(-40,0),(-40,-40)),((120,120),(-80,-40),(-40,0)),((120,80),(-40,-40),(-80,-40)),((80,120),(-40,-80),(-40,-40)),((160,120),(-40,0),(-40,-40)),((120,160),(-40,-40),(0,-40)),((120,120),(0,-40),(-40,-80)),((160,120),(-40,-80),(-40,-40)),((120,120),(-80,-40),(-40,-80)),((120,160),(-40,-40),(-80,-40)),((120,120),(0,0),(-120,-120)),((140,140),(20,20),(-100,-100)),((160,160),(40,40),(-120,-120)),((120,80),(0,0),(-40,-80)),((120,120),(40,0),(-80,-40)),((80,120),(0,40),(-80,-80)),((120,120),(-40,0),(-80,-40)),((120,80),(0,0),(-120,-80)),((80,120),(0,-40),(-80,-80)),((160,120),(0,40),(-80,-80)),((120,160),(0,0),(-40,-80)),((120,120),(40,0),(-80,-120)),((160,120),(0,-40),(-80,-80)),((120,120),(-40,0),(-80,-120)),((120,160),(0,0),(-120,-80)),((160,120),(-80,-80),(0,-40)),((160,160),(-40,-80),(-40,0)),((120,160),(-80,-40),(-40,-40)),((160,160),(-120,-80),(-40,0)),((160,120),(-80,-80),(-80,-40)),((120,160),(-80,-120),(-40,-40)),((200,160),(-80,-40),(-40,-40)),((160,200),(-80,-80),(0,-40)),((160,160),(-40,-80),(-40,-80)),((200,160),(-80,-120),(-40,-40)),((160,160),(-120,-80),(-40,-80)),((160,200),(-80,-80),(-80,-40)),((200,200),(-80,-80),(-40,-40))]

/-- The bodies of the layer by the numbers of their corners: each body a list of convex parts. -/
def idx : List (List (List ℕ)) := [[[0,1,2,3]],[[0,1,2,4]],[[0,2,4,3]],[[1,2,4,3]],[[5,6,7,8]],[[5,6,7,9]],[[5,7,9,8]],[[6,7,9,8]],[[10,5,11,12]],[[10,5,11,9]],[[5,11,12,9]],[[10,11,12,9]],[[6,3,13,14]],[[6,3,13,15]],[[6,13,15,14]],[[3,13,15,14]],[[16,6,17,9]],[[16,6,17,15]],[[6,17,9,15]],[[16,17,9,15]],[[3,18,19,20]],[[3,18,19,21]],[[3,19,21,20]],[[18,19,21,20]],[[4,3,22,15]],[[4,3,22,21]],[[3,22,15,21]],[[4,22,15,21]],[[23,24,25,26,27,28,29,30,31,32,33,34]],[[15,34,30,29],[15,34,30,32]],[[0,27,23,25],[0,27,23,28]],[[4,29,25,24],[4,29,25,31]],[[6,28,32,26],[6,28,32,33]],[[16,24,26,30],[16,24,26,23]],[[3,33,31,34],[3,33,31,27]],[[35,36,37,38,39,40,41,42,43,44,45,46]],[[21,42,46,41],[21,42,46,44]],[[1,39,35,37],[1,39,35,40]],[[47,41,37,36],[47,41,37,43]],[[3,44,40,38],[3,44,40,45]],[[4,38,36,42],[4,38,36,35]],[[18,43,45,46],[18,43,45,39]],[[8,14,48,49]],[[8,14,48,50]],[[8,48,50,49]],[[14,48,50,49]],[[9,8,51,52]],[[9,8,51,50]],[[8,51,52,50]],[[9,51,52,50]],[[14,20,53,54]],[[14,20,53,55]],[[14,53,55,54]],[[20,53,55,54]],[[15,14,56,50]],[[15,14,56,55]],[[14,56,50,55]],[[15,56,50,55]],[[57,58,59,60,61,62,63,64,65,66,67,68]],[[50,68,64,63],[50,68,64,66]],[[6,57,61,59],[6,57,61,62]],[[15,59,63,58],[15,59,63,65]],[[8,66,62,60],[8,66,62,67]],[[9,58,60,64],[9,58,60,57]],[[14,67,65,68],[14,67,65,61]],[[21,20,69,55]],[[21,20,69,70]],[[20,69,55,70]],[[21,69,55,70]],[[71,72,73,74,75,76,77,78,79,80,81,82]],[[55,82,78,77],[55,82,78,80]],[[3,71,75,73],[3,71,75,76]],[[21,73,77,72],[21,73,77,79]],[[14,80,76,74],[14,80,76,81]],[[15,72,74,78],[15,72,74,71]],[[20,81,79,82],[20,81,79,75]],[[83,49,84,85]],[[83,49,84,86]],[[83,84,86,85]],[[49,84,86,85]],[[49,54,87,88]],[[49,54,87,89]],[[49,87,89,88]],[[54,87,89,88]],[[50,49,90,86]],[[50,49,90,89]],[[49,90,86,89]],[[50,90,86,89]],[[91,92,93,94,95,96,97,98,99,100,101,102]],[[86,102,98,97],[86,102,98,100]],[[8,91,95,93],[8,91,95,96]],[[50,93,97,92],[50,93,97,99]],[[83,96,100,94],[83,96,100,101]],[[52,94,92,98],[52,94,92,91]],[[49,101,99,102],[49,101,99,95]],[[55,54,103,89]],[[55,54,103,104]],[[54,103,89,104]],[[55,103,89,104]],[[105,106,107,108,109,110,111,112,113,114,115,116]],[[89,116,112,111],[89,116,112,114]],[[14,109,105,107],[14,109,105,110]],[[55,111,107,106],[55,111,107,113]],[[49,114,110,108],[49,114,110,115]],[[50,108,106,112],[50,108,106,105]],[[54,115,113,116],[54,115,113,109]],[[70,117,118,104]],[[70,117,118,119]],[[117,118,104,119]],[[70,118,104,119]],[[120,121,122,123,124,125,126,127,128,129,130,131]],[[104,127,131,126],[104,127,131,129]],[[20,120,124,122],[20,120,124,125]],[[70,122,126,121],[70,122,126,128]],[[54,125,129,123],[54,125,129,130]],[[55,123,121,127],[55,123,121,120]],[[117,130,128,131],[117,130,128,124]],[[132,133,134,135,136,137,138,139,140,141,142,143]],[[144,139,143,138],[144,139,143,141]],[[49,132,136,134],[49,132,136,137]],[[89,138,134,133],[89,138,134,140]],[[85,141,137,135],[85,141,137,142]],[[86,135,133,139],[86,135,133,132]],[[88,142,140,143],[88,142,140,136]]]

/-- The layer: 68 face pyramids, 48 Admiral Caps (two convex parts each) and 8 icosahedra. -/
def layer : List Body := idx.map fun B => B.map fun P => P.map fun k => verts.getD k default

/-- The direction across the layer. -/
def u : ZV := ((1, 0), (1, 0), (1, 0))

/-- The tested pieces: the number of the body and its contact corners. -/
def tested : List (ℕ × List Contact) :=
  [(12, cs_p012), (13, cs_p013), (14, cs_p014), (15, cs_p015), (18, cs_p018), (26, cs_p026), (29, cs_p029), (42, cs_p042), (43, cs_p043), (44, cs_p044), (45, cs_p045), (47, cs_p047), (50, cs_p050), (51, cs_p051), (52, cs_p052), (53, cs_p053), (54, cs_p054), (55, cs_p055), (56, cs_p056), (57, cs_p057), (58, cs_p058), (59, cs_p059), (60, cs_p060), (61, cs_p061), (62, cs_p062), (63, cs_p063), (64, cs_p064), (65, cs_p065), (69, cs_p069), (70, cs_p070), (71, cs_p071), (72, cs_p072), (73, cs_p073), (74, cs_p074), (75, cs_p075), (85, cs_p085), (91, cs_p091), (95, cs_p095), (99, cs_p099), (100, cs_p100), (101, cs_p101), (102, cs_p102), (103, cs_p103), (104, cs_p104), (105, cs_p105), (115, cs_p115)]

/-- The contact corners of every tested piece are the corners of the polygons in which its parts meet the parts of
other bodies. -/
theorem admiral_contacts : ∀ p ∈ tested, ContactData layer p.1 p.2 := by
  exact Rec066.Admiral.admiral_contacts

/-- Every face of every tested piece is on the surface of the layer, or inside its own body, or carries a contact. -/
theorem admiral_interior : ∀ p ∈ tested, Surrounded layer u p.1 p.2 := by
  exact Rec066.Admiral.admiral_interior

/-- The base of every free piece lies on the surface of the layer. -/
theorem face_pyramids_base : ∀ p ∈ ([(12, base_p012), (42, base_p042), (50, base_p050), (57, base_p057)] : List (ℕ ×
    Face)), OnSurface layer u p.1 p.2 := by
  exact Rec066.Admiral.face_pyramids_base

/-- No locked piece can make a small rigid motion, the other bodies fixed. -/
theorem admiral_held : ∀ i ∈ [13, 14, 15, 18, 26, 29, 43, 44, 45, 47, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62,
    63, 64, 65, 69, 70, 71, 72, 73, 74, 75, 85, 91, 95, 99, 100, 101, 102, 103, 104, 105, 115], HeldIn layer i := by
  exact Rec066.Admiral.admiral_held

/-- The icosahedra of the layer. -/
def icos : List ℕ := [28, 35, 58, 69, 88, 99, 110, 117]

/-- The surrounded Admiral Caps of the layer. -/
def capsIn : List ℕ :=
  [29, 34, 39, 59, 60, 61, 62, 63, 64, 70, 71, 72, 73, 74, 75, 91, 94, 100, 101, 102, 103, 104, 105, 115, 119]

/-- The Admiral Caps on the rim of the layer. -/
def capsRim : List ℕ :=
  [30, 31, 32, 33, 36, 37, 38, 40, 41, 89, 90, 92, 93, 111, 112, 113, 114, 116, 118, 120, 121, 122, 123]

/-- The bodies of two parts (the Admiral Caps) are those of `capsIn` and `capsRim`, the bodies of one part with 12
corners (the icosahedra) those of `icos`. -/
theorem kinds_listed : layer.length = 124 ∧ ∀ i < 124, ((layer.getD i []).length = 2 ↔ i ∈ capsIn ++ capsRim) ∧
    ((layer.getD i []).map List.length = [12] ↔ i ∈ icos) := by
  exact Rec066.Admiral.kinds_listed

/-- Every icosahedron of the layer is locked on its contact corners and held. -/
theorem icosahedra_all_locked : ∀ i ∈ icos, (∃ c cs, ContactData layer i cs ∧ Locked c cs) ∧ HeldIn layer i := by
  exact Rec066.Admiral.icosahedra_all_locked

/-- Every surrounded Admiral Cap is locked on its contact corners and held. -/
theorem interior_caps_locked : ∀ i ∈ capsIn,
    (∃ c cs, ContactData layer i cs ∧ Surrounded layer u i cs ∧ Locked c cs) ∧ HeldIn layer i := by
  exact Rec066.Admiral.interior_caps_locked

/-- Every other Admiral Cap has a face that is not surrounded (the rim of the layer). -/
theorem rim_caps : ∀ i ∈ capsRim, ∃ cs, ContactData layer i cs ∧ ¬ Surrounded layer u i cs := by
  exact Rec066.Admiral.rim_caps

end HeldByShape.Admiral

-- from Dyskin.lean, DyskinLayer.lean and DyskinHeld.lean
namespace HeldByShape.Dyskin

open Matrix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- the normals of the contact data
def n0 : ZV := ((-4,0),(-4,0),(4,0))
def n1 : ZV := ((4,0),(-4,0),(-4,0))
def n2 : ZV := ((-4,0),(4,0),(-4,0))
def n3 : ZV := ((4,0),(4,0),(4,0))
def n4 : ZV := ((-4,0),(-4,0),(-4,0))
def n5 : ZV := ((4,0),(-4,0),(4,0))
def n6 : ZV := ((-4,0),(4,0),(4,0))
def n7 : ZV := ((4,0),(4,0),(-4,0))

def c_p021 : ZV := ((-1,0),(-3,0),(0,0))
def cs_p021 : List Contact := [(n0,((-2,0),(-4,0),(-1,0))),(n0,((-1,0),(-4,0),(0,0))),(n0,((-1,0),(-3,0),(1,0))),(n0,((-2,0),(-3,0),(0,0))),(n1,((-1,0),(-4,0),(0,0))),(n1,((-1,0),(-3,0),(-1,0))),(n1,((0,0),(-3,0),(0,0))),(n1,((0,0),(-4,0),(1,0))),(n2,((-1,0),(-3,0),(-1,0))),(n2,((-2,0),(-3,0),(0,0))),(n2,((-2,0),(-2,0),(1,0))),(n2,((-1,0),(-2,0),(0,0))),(n3,((0,0),(-3,0),(0,0))),(n3,((0,0),(-2,0),(-1,0))),(n3,((-1,0),(-2,0),(0,0))),(n3,((-1,0),(-3,0),(1,0)))]

def c_p022 : ZV := ((-2,0),(-2,0),(0,0))
def cs_p022 : List Contact := [(n4,((-2,0),(-2,0),(-1,0))),(n4,((-2,0),(-3,0),(0,0))),(n4,((-3,0),(-3,0),(1,0))),(n4,((-3,0),(-2,0),(0,0))),(n5,((-2,0),(-3,0),(0,0))),(n5,((-1,0),(-3,0),(-1,0))),(n5,((-1,0),(-2,0),(0,0))),(n5,((-2,0),(-2,0),(1,0))),(n6,((-3,0),(-1,0),(-1,0))),(n6,((-3,0),(-2,0),(0,0))),(n6,((-2,0),(-2,0),(1,0))),(n6,((-2,0),(-1,0),(0,0))),(n7,((-1,0),(-2,0),(0,0))),(n7,((-2,0),(-2,0),(-1,0))),(n7,((-2,0),(-1,0),(0,0))),(n7,((-1,0),(-1,0),(1,0)))]

def c_p023 : ZV := ((-3,0),(-1,0),(0,0))
def cs_p023 : List Contact := [(n0,((-4,0),(-2,0),(-1,0))),(n0,((-3,0),(-2,0),(0,0))),(n0,((-3,0),(-1,0),(1,0))),(n0,((-4,0),(-1,0),(0,0))),(n1,((-3,0),(-2,0),(0,0))),(n1,((-3,0),(-1,0),(-1,0))),(n1,((-2,0),(-1,0),(0,0))),(n1,((-2,0),(-2,0),(1,0))),(n2,((-3,0),(-1,0),(-1,0))),(n2,((-4,0),(-1,0),(0,0))),(n2,((-4,0),(0,0),(1,0))),(n2,((-3,0),(0,0),(0,0))),(n3,((-2,0),(-1,0),(0,0))),(n3,((-2,0),(0,0),(-1,0))),(n3,((-3,0),(0,0),(0,0))),(n3,((-3,0),(-1,0),(1,0)))]

def c_p029 : ZV := ((1,0),(-3,0),(0,0))
def cs_p029 : List Contact := [(n0,((0,0),(-4,0),(-1,0))),(n0,((1,0),(-4,0),(0,0))),(n0,((1,0),(-3,0),(1,0))),(n0,((0,0),(-3,0),(0,0))),(n1,((1,0),(-4,0),(0,0))),(n1,((1,0),(-3,0),(-1,0))),(n1,((2,0),(-3,0),(0,0))),(n1,((2,0),(-4,0),(1,0))),(n2,((1,0),(-3,0),(-1,0))),(n2,((0,0),(-3,0),(0,0))),(n2,((0,0),(-2,0),(1,0))),(n2,((1,0),(-2,0),(0,0))),(n3,((2,0),(-3,0),(0,0))),(n3,((2,0),(-2,0),(-1,0))),(n3,((1,0),(-2,0),(0,0))),(n3,((1,0),(-3,0),(1,0)))]

def c_p030 : ZV := ((0,0),(-2,0),(0,0))
def cs_p030 : List Contact := [(n4,((0,0),(-2,0),(-1,0))),(n4,((0,0),(-3,0),(0,0))),(n4,((-1,0),(-3,0),(1,0))),(n4,((-1,0),(-2,0),(0,0))),(n5,((0,0),(-3,0),(0,0))),(n5,((1,0),(-3,0),(-1,0))),(n5,((1,0),(-2,0),(0,0))),(n5,((0,0),(-2,0),(1,0))),(n6,((-1,0),(-1,0),(-1,0))),(n6,((-1,0),(-2,0),(0,0))),(n6,((0,0),(-2,0),(1,0))),(n6,((0,0),(-1,0),(0,0))),(n7,((1,0),(-2,0),(0,0))),(n7,((0,0),(-2,0),(-1,0))),(n7,((0,0),(-1,0),(0,0))),(n7,((1,0),(-1,0),(1,0)))]

def c_p031 : ZV := ((-1,0),(-1,0),(0,0))
def cs_p031 : List Contact := [(n0,((-2,0),(-2,0),(-1,0))),(n0,((-1,0),(-2,0),(0,0))),(n0,((-1,0),(-1,0),(1,0))),(n0,((-2,0),(-1,0),(0,0))),(n1,((-1,0),(-2,0),(0,0))),(n1,((-1,0),(-1,0),(-1,0))),(n1,((0,0),(-1,0),(0,0))),(n1,((0,0),(-2,0),(1,0))),(n2,((-1,0),(-1,0),(-1,0))),(n2,((-2,0),(-1,0),(0,0))),(n2,((-2,0),(0,0),(1,0))),(n2,((-1,0),(0,0),(0,0))),(n3,((0,0),(-1,0),(0,0))),(n3,((0,0),(0,0),(-1,0))),(n3,((-1,0),(0,0),(0,0))),(n3,((-1,0),(-1,0),(1,0)))]

def c_p032 : ZV := ((-2,0),(0,0),(0,0))
def cs_p032 : List Contact := [(n4,((-2,0),(0,0),(-1,0))),(n4,((-2,0),(-1,0),(0,0))),(n4,((-3,0),(-1,0),(1,0))),(n4,((-3,0),(0,0),(0,0))),(n5,((-2,0),(-1,0),(0,0))),(n5,((-1,0),(-1,0),(-1,0))),(n5,((-1,0),(0,0),(0,0))),(n5,((-2,0),(0,0),(1,0))),(n6,((-3,0),(1,0),(-1,0))),(n6,((-3,0),(0,0),(0,0))),(n6,((-2,0),(0,0),(1,0))),(n6,((-2,0),(1,0),(0,0))),(n7,((-1,0),(0,0),(0,0))),(n7,((-2,0),(0,0),(-1,0))),(n7,((-2,0),(1,0),(0,0))),(n7,((-1,0),(1,0),(1,0)))]

def c_p033 : ZV := ((-3,0),(1,0),(0,0))
def cs_p033 : List Contact := [(n0,((-4,0),(0,0),(-1,0))),(n0,((-3,0),(0,0),(0,0))),(n0,((-3,0),(1,0),(1,0))),(n0,((-4,0),(1,0),(0,0))),(n1,((-3,0),(0,0),(0,0))),(n1,((-3,0),(1,0),(-1,0))),(n1,((-2,0),(1,0),(0,0))),(n1,((-2,0),(0,0),(1,0))),(n2,((-3,0),(1,0),(-1,0))),(n2,((-4,0),(1,0),(0,0))),(n2,((-4,0),(2,0),(1,0))),(n2,((-3,0),(2,0),(0,0))),(n3,((-2,0),(1,0),(0,0))),(n3,((-2,0),(2,0),(-1,0))),(n3,((-3,0),(2,0),(0,0))),(n3,((-3,0),(1,0),(1,0)))]

def c_p038 : ZV := ((2,0),(-2,0),(0,0))
def cs_p038 : List Contact := [(n4,((2,0),(-2,0),(-1,0))),(n4,((2,0),(-3,0),(0,0))),(n4,((1,0),(-3,0),(1,0))),(n4,((1,0),(-2,0),(0,0))),(n5,((2,0),(-3,0),(0,0))),(n5,((3,0),(-3,0),(-1,0))),(n5,((3,0),(-2,0),(0,0))),(n5,((2,0),(-2,0),(1,0))),(n6,((1,0),(-1,0),(-1,0))),(n6,((1,0),(-2,0),(0,0))),(n6,((2,0),(-2,0),(1,0))),(n6,((2,0),(-1,0),(0,0))),(n7,((3,0),(-2,0),(0,0))),(n7,((2,0),(-2,0),(-1,0))),(n7,((2,0),(-1,0),(0,0))),(n7,((3,0),(-1,0),(1,0)))]

def c_p039 : ZV := ((1,0),(-1,0),(0,0))
def cs_p039 : List Contact := [(n0,((0,0),(-2,0),(-1,0))),(n0,((1,0),(-2,0),(0,0))),(n0,((1,0),(-1,0),(1,0))),(n0,((0,0),(-1,0),(0,0))),(n1,((1,0),(-2,0),(0,0))),(n1,((1,0),(-1,0),(-1,0))),(n1,((2,0),(-1,0),(0,0))),(n1,((2,0),(-2,0),(1,0))),(n2,((1,0),(-1,0),(-1,0))),(n2,((0,0),(-1,0),(0,0))),(n2,((0,0),(0,0),(1,0))),(n2,((1,0),(0,0),(0,0))),(n3,((2,0),(-1,0),(0,0))),(n3,((2,0),(0,0),(-1,0))),(n3,((1,0),(0,0),(0,0))),(n3,((1,0),(-1,0),(1,0)))]

def c_p040 : ZV := ((0,0),(0,0),(0,0))
def cs_p040 : List Contact := [(n4,((0,0),(0,0),(-1,0))),(n4,((0,0),(-1,0),(0,0))),(n4,((-1,0),(-1,0),(1,0))),(n4,((-1,0),(0,0),(0,0))),(n5,((0,0),(-1,0),(0,0))),(n5,((1,0),(-1,0),(-1,0))),(n5,((1,0),(0,0),(0,0))),(n5,((0,0),(0,0),(1,0))),(n6,((-1,0),(1,0),(-1,0))),(n6,((-1,0),(0,0),(0,0))),(n6,((0,0),(0,0),(1,0))),(n6,((0,0),(1,0),(0,0))),(n7,((1,0),(0,0),(0,0))),(n7,((0,0),(0,0),(-1,0))),(n7,((0,0),(1,0),(0,0))),(n7,((1,0),(1,0),(1,0)))]

def c_p041 : ZV := ((-1,0),(1,0),(0,0))
def cs_p041 : List Contact := [(n0,((-2,0),(0,0),(-1,0))),(n0,((-1,0),(0,0),(0,0))),(n0,((-1,0),(1,0),(1,0))),(n0,((-2,0),(1,0),(0,0))),(n1,((-1,0),(0,0),(0,0))),(n1,((-1,0),(1,0),(-1,0))),(n1,((0,0),(1,0),(0,0))),(n1,((0,0),(0,0),(1,0))),(n2,((-1,0),(1,0),(-1,0))),(n2,((-2,0),(1,0),(0,0))),(n2,((-2,0),(2,0),(1,0))),(n2,((-1,0),(2,0),(0,0))),(n3,((0,0),(1,0),(0,0))),(n3,((0,0),(2,0),(-1,0))),(n3,((-1,0),(2,0),(0,0))),(n3,((-1,0),(1,0),(1,0)))]

def c_p042 : ZV := ((-2,0),(2,0),(0,0))
def cs_p042 : List Contact := [(n4,((-2,0),(2,0),(-1,0))),(n4,((-2,0),(1,0),(0,0))),(n4,((-3,0),(1,0),(1,0))),(n4,((-3,0),(2,0),(0,0))),(n5,((-2,0),(1,0),(0,0))),(n5,((-1,0),(1,0),(-1,0))),(n5,((-1,0),(2,0),(0,0))),(n5,((-2,0),(2,0),(1,0))),(n6,((-3,0),(3,0),(-1,0))),(n6,((-3,0),(2,0),(0,0))),(n6,((-2,0),(2,0),(1,0))),(n6,((-2,0),(3,0),(0,0))),(n7,((-1,0),(2,0),(0,0))),(n7,((-2,0),(2,0),(-1,0))),(n7,((-2,0),(3,0),(0,0))),(n7,((-1,0),(3,0),(1,0)))]

def c_p047 : ZV := ((3,0),(-1,0),(0,0))
def cs_p047 : List Contact := [(n0,((2,0),(-2,0),(-1,0))),(n0,((3,0),(-2,0),(0,0))),(n0,((3,0),(-1,0),(1,0))),(n0,((2,0),(-1,0),(0,0))),(n1,((3,0),(-2,0),(0,0))),(n1,((3,0),(-1,0),(-1,0))),(n1,((4,0),(-1,0),(0,0))),(n1,((4,0),(-2,0),(1,0))),(n2,((3,0),(-1,0),(-1,0))),(n2,((2,0),(-1,0),(0,0))),(n2,((2,0),(0,0),(1,0))),(n2,((3,0),(0,0),(0,0))),(n3,((4,0),(-1,0),(0,0))),(n3,((4,0),(0,0),(-1,0))),(n3,((3,0),(0,0),(0,0))),(n3,((3,0),(-1,0),(1,0)))]

def c_p048 : ZV := ((2,0),(0,0),(0,0))
def cs_p048 : List Contact := [(n4,((2,0),(0,0),(-1,0))),(n4,((2,0),(-1,0),(0,0))),(n4,((1,0),(-1,0),(1,0))),(n4,((1,0),(0,0),(0,0))),(n5,((2,0),(-1,0),(0,0))),(n5,((3,0),(-1,0),(-1,0))),(n5,((3,0),(0,0),(0,0))),(n5,((2,0),(0,0),(1,0))),(n6,((1,0),(1,0),(-1,0))),(n6,((1,0),(0,0),(0,0))),(n6,((2,0),(0,0),(1,0))),(n6,((2,0),(1,0),(0,0))),(n7,((3,0),(0,0),(0,0))),(n7,((2,0),(0,0),(-1,0))),(n7,((2,0),(1,0),(0,0))),(n7,((3,0),(1,0),(1,0)))]

def c_p049 : ZV := ((1,0),(1,0),(0,0))
def cs_p049 : List Contact := [(n0,((0,0),(0,0),(-1,0))),(n0,((1,0),(0,0),(0,0))),(n0,((1,0),(1,0),(1,0))),(n0,((0,0),(1,0),(0,0))),(n1,((1,0),(0,0),(0,0))),(n1,((1,0),(1,0),(-1,0))),(n1,((2,0),(1,0),(0,0))),(n1,((2,0),(0,0),(1,0))),(n2,((1,0),(1,0),(-1,0))),(n2,((0,0),(1,0),(0,0))),(n2,((0,0),(2,0),(1,0))),(n2,((1,0),(2,0),(0,0))),(n3,((2,0),(1,0),(0,0))),(n3,((2,0),(2,0),(-1,0))),(n3,((1,0),(2,0),(0,0))),(n3,((1,0),(1,0),(1,0)))]

def c_p050 : ZV := ((0,0),(2,0),(0,0))
def cs_p050 : List Contact := [(n4,((0,0),(2,0),(-1,0))),(n4,((0,0),(1,0),(0,0))),(n4,((-1,0),(1,0),(1,0))),(n4,((-1,0),(2,0),(0,0))),(n5,((0,0),(1,0),(0,0))),(n5,((1,0),(1,0),(-1,0))),(n5,((1,0),(2,0),(0,0))),(n5,((0,0),(2,0),(1,0))),(n6,((-1,0),(3,0),(-1,0))),(n6,((-1,0),(2,0),(0,0))),(n6,((0,0),(2,0),(1,0))),(n6,((0,0),(3,0),(0,0))),(n7,((1,0),(2,0),(0,0))),(n7,((0,0),(2,0),(-1,0))),(n7,((0,0),(3,0),(0,0))),(n7,((1,0),(3,0),(1,0)))]

def c_p051 : ZV := ((-1,0),(3,0),(0,0))
def cs_p051 : List Contact := [(n0,((-2,0),(2,0),(-1,0))),(n0,((-1,0),(2,0),(0,0))),(n0,((-1,0),(3,0),(1,0))),(n0,((-2,0),(3,0),(0,0))),(n1,((-1,0),(2,0),(0,0))),(n1,((-1,0),(3,0),(-1,0))),(n1,((0,0),(3,0),(0,0))),(n1,((0,0),(2,0),(1,0))),(n2,((-1,0),(3,0),(-1,0))),(n2,((-2,0),(3,0),(0,0))),(n2,((-2,0),(4,0),(1,0))),(n2,((-1,0),(4,0),(0,0))),(n3,((0,0),(3,0),(0,0))),(n3,((0,0),(4,0),(-1,0))),(n3,((-1,0),(4,0),(0,0))),(n3,((-1,0),(3,0),(1,0)))]

def c_p057 : ZV := ((3,0),(1,0),(0,0))
def cs_p057 : List Contact := [(n0,((2,0),(0,0),(-1,0))),(n0,((3,0),(0,0),(0,0))),(n0,((3,0),(1,0),(1,0))),(n0,((2,0),(1,0),(0,0))),(n1,((3,0),(0,0),(0,0))),(n1,((3,0),(1,0),(-1,0))),(n1,((4,0),(1,0),(0,0))),(n1,((4,0),(0,0),(1,0))),(n2,((3,0),(1,0),(-1,0))),(n2,((2,0),(1,0),(0,0))),(n2,((2,0),(2,0),(1,0))),(n2,((3,0),(2,0),(0,0))),(n3,((4,0),(1,0),(0,0))),(n3,((4,0),(2,0),(-1,0))),(n3,((3,0),(2,0),(0,0))),(n3,((3,0),(1,0),(1,0)))]

def c_p058 : ZV := ((2,0),(2,0),(0,0))
def cs_p058 : List Contact := [(n4,((2,0),(2,0),(-1,0))),(n4,((2,0),(1,0),(0,0))),(n4,((1,0),(1,0),(1,0))),(n4,((1,0),(2,0),(0,0))),(n5,((2,0),(1,0),(0,0))),(n5,((3,0),(1,0),(-1,0))),(n5,((3,0),(2,0),(0,0))),(n5,((2,0),(2,0),(1,0))),(n6,((1,0),(3,0),(-1,0))),(n6,((1,0),(2,0),(0,0))),(n6,((2,0),(2,0),(1,0))),(n6,((2,0),(3,0),(0,0))),(n7,((3,0),(2,0),(0,0))),(n7,((2,0),(2,0),(-1,0))),(n7,((2,0),(3,0),(0,0))),(n7,((3,0),(3,0),(1,0)))]

def c_p059 : ZV := ((1,0),(3,0),(0,0))
def cs_p059 : List Contact := [(n0,((0,0),(2,0),(-1,0))),(n0,((1,0),(2,0),(0,0))),(n0,((1,0),(3,0),(1,0))),(n0,((0,0),(3,0),(0,0))),(n1,((1,0),(2,0),(0,0))),(n1,((1,0),(3,0),(-1,0))),(n1,((2,0),(3,0),(0,0))),(n1,((2,0),(2,0),(1,0))),(n2,((1,0),(3,0),(-1,0))),(n2,((0,0),(3,0),(0,0))),(n2,((0,0),(4,0),(1,0))),(n2,((1,0),(4,0),(0,0))),(n3,((2,0),(3,0),(0,0))),(n3,((2,0),(4,0),(-1,0))),(n3,((1,0),(4,0),(0,0))),(n3,((1,0),(3,0),(1,0)))]

/-- 21 tested pieces of kind Dyskin tetrahedron: locked. -/
theorem dyskin_tetrahedra_locked : ∀ p ∈ ([(c_p021, cs_p021), (c_p022, cs_p022), (c_p023, cs_p023), (c_p029, cs_p029), (c_p030, cs_p030), (c_p031, cs_p031), (c_p032, cs_p032), (c_p033, cs_p033), (c_p038, cs_p038), (c_p039, cs_p039), (c_p040, cs_p040), (c_p041, cs_p041), (c_p042, cs_p042), (c_p047, cs_p047), (c_p048, cs_p048), (c_p049, cs_p049), (c_p050, cs_p050), (c_p051, cs_p051), (c_p057, cs_p057), (c_p058, cs_p058), (c_p059, cs_p059)] : List (ZV × List Contact)), Locked p.1 p.2 := by
  exact Rec066.Dyskin.dyskin_tetrahedra_locked

/-- The layer of Dyskin's blocks: 9 × 9 regular tetrahedra, alternately turned, block `9 (a + 4) + (b + 4)` centred at
`(a − b, a + b, 0)`. -/
def layer : List Body := (List.range 81).map fun k =>
  [[(1, 1, 1), (-1, -1, 1), (1, -1, -1), (-1, 1, -1)].map fun (p : ℤ × ℤ × ℤ) =>
    ((Int.ofNat (k / 9) - Int.ofNat (k % 9) + (if (k / 9 + k % 9) % 2 = 0 then 1 else -1) * p.1, 0),
      (Int.ofNat (k / 9) + Int.ofNat (k % 9) - 8 + p.2.1, 0), (p.2.2, 0))]

/-- The direction across the layer. -/
def u : ZV := ((0, 0), (0, 0), (1, 0))

/-- The tested pieces: the number of the body and its contact corners. -/
def tested : List (ℕ × List Contact) :=
  [(21, cs_p021), (22, cs_p022), (23, cs_p023), (29, cs_p029), (30, cs_p030), (31, cs_p031), (32, cs_p032), (33, cs_p033), (38, cs_p038), (39, cs_p039), (40, cs_p040), (41, cs_p041), (42, cs_p042), (47, cs_p047), (48, cs_p048), (49, cs_p049), (50, cs_p050), (51, cs_p051), (57, cs_p057), (58, cs_p058), (59, cs_p059)]

/-- The contact corners of every tested piece are the corners of the polygons in which its parts meet the parts of
other bodies. -/
theorem dyskin_contacts : ∀ p ∈ tested, ContactData layer p.1 p.2 := by
  exact Rec066.Dyskin.dyskin_contacts

/-- Every face of every tested piece is on the surface of the layer, or inside its own body, or carries a contact. -/
theorem dyskin_interior : ∀ p ∈ tested, Surrounded layer u p.1 p.2 := by
  exact Rec066.Dyskin.dyskin_interior

/-- No locked piece can make a small rigid motion, the other bodies fixed. -/
theorem dyskin_held : ∀ i ∈ [21, 22, 23, 29, 30, 31, 32, 33, 38, 39, 40, 41, 42, 47, 48, 49, 50, 51, 57, 58, 59],
    HeldIn layer i := by
  exact Rec066.Dyskin.dyskin_held

end HeldByShape.Dyskin

-- from Cubes.lean, CubesLayer.lean and CubesHeld.lean
namespace HeldByShape.Cubes

open Matrix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- the normals of the contact data
def n0 : ZV := ((-1,0),(0,0),(0,0))
def n1 : ZV := ((0,0),(-1,0),(0,0))
def n2 : ZV := ((0,0),(1,0),(0,0))
def n3 : ZV := ((1,0),(0,0),(0,0))

def c_p009 : ZV := ((-3,0),(-1,0),(1,0))
def cs_p009 : List Contact := [(n0,((-4,0),(0,0),(0,0))),(n0,((-4,0),(-2,0),(0,0))),(n0,((-4,0),(-2,0),(2,0))),(n0,((-4,0),(0,0),(2,0))),(n1,((-4,0),(-2,0),(2,0))),(n1,((-4,0),(-2,0),(0,0))),(n1,((-2,0),(-2,0),(0,0))),(n1,((-2,0),(-2,0),(2,0))),(n2,((-2,0),(0,0),(0,0))),(n2,((-4,0),(0,0),(0,0))),(n2,((-4,0),(0,0),(2,0))),(n2,((-2,0),(0,0),(2,0))),(n3,((-2,0),(-2,0),(2,0))),(n3,((-2,0),(-2,0),(0,0))),(n3,((-2,0),(0,0),(0,0))),(n3,((-2,0),(0,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p009 : List Contact := [(((-1,0),(0,0),(0,0)),((-4,0),(0,0),(0,0))),(((-1,0),(0,0),(0,0)),((-4,0),(-2,0),(0,0))),(((-1,0),(0,0),(0,0)),((-4,0),(-2,0),(2,0))),(((-1,0),(0,0),(0,0)),((-4,0),(0,0),(2,0))),(((0,0),(-1,0),(0,0)),((-4,0),(-2,0),(2,0))),(((0,0),(-1,0),(0,0)),((-4,0),(-2,0),(0,0))),(((0,0),(-1,0),(0,0)),((-2,0),(-2,0),(0,0))),(((0,0),(-1,0),(0,0)),((-2,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((-4,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((-4,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(0,0),(2,0))),(((0,0),(1,0),(0,0)),((-2,0),(0,0),(0,0))),(((0,0),(1,0),(0,0)),((-4,0),(0,0),(0,0))),(((0,0),(1,0),(0,0)),((-4,0),(0,0),(2,0))),(((0,0),(1,0),(0,0)),((-2,0),(0,0),(2,0))),(((1,0),(0,0),(0,0)),((-2,0),(-2,0),(2,0))),(((1,0),(0,0),(0,0)),((-2,0),(-2,0),(0,0))),(((1,0),(0,0),(0,0)),((-2,0),(0,0),(0,0))),(((1,0),(0,0),(0,0)),((-2,0),(0,0),(2,0)))]

def c_p010 : ZV := ((-3,0),(1,0),(1,0))
def cs_p010 : List Contact := [(n0,((-4,0),(2,0),(0,0))),(n0,((-4,0),(0,0),(0,0))),(n0,((-4,0),(0,0),(2,0))),(n0,((-4,0),(2,0),(2,0))),(n1,((-4,0),(0,0),(2,0))),(n1,((-4,0),(0,0),(0,0))),(n1,((-2,0),(0,0),(0,0))),(n1,((-2,0),(0,0),(2,0))),(n2,((-2,0),(2,0),(0,0))),(n2,((-4,0),(2,0),(0,0))),(n2,((-4,0),(2,0),(2,0))),(n2,((-2,0),(2,0),(2,0))),(n3,((-2,0),(0,0),(2,0))),(n3,((-2,0),(0,0),(0,0))),(n3,((-2,0),(2,0),(0,0))),(n3,((-2,0),(2,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p010 : List Contact := [(((-1,0),(0,0),(0,0)),((-4,0),(2,0),(0,0))),(((-1,0),(0,0),(0,0)),((-4,0),(0,0),(0,0))),(((-1,0),(0,0),(0,0)),((-4,0),(0,0),(2,0))),(((-1,0),(0,0),(0,0)),((-4,0),(2,0),(2,0))),(((0,0),(-1,0),(0,0)),((-4,0),(0,0),(2,0))),(((0,0),(-1,0),(0,0)),((-4,0),(0,0),(0,0))),(((0,0),(-1,0),(0,0)),((-2,0),(0,0),(0,0))),(((0,0),(-1,0),(0,0)),((-2,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((-4,0),(2,0),(2,0))),(((0,0),(0,0),(1,0)),((-4,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(2,0),(2,0))),(((0,0),(1,0),(0,0)),((-2,0),(2,0),(0,0))),(((0,0),(1,0),(0,0)),((-4,0),(2,0),(0,0))),(((0,0),(1,0),(0,0)),((-4,0),(2,0),(2,0))),(((0,0),(1,0),(0,0)),((-2,0),(2,0),(2,0))),(((1,0),(0,0),(0,0)),((-2,0),(0,0),(2,0))),(((1,0),(0,0),(0,0)),((-2,0),(0,0),(0,0))),(((1,0),(0,0),(0,0)),((-2,0),(2,0),(0,0))),(((1,0),(0,0),(0,0)),((-2,0),(2,0),(2,0)))]

def c_p015 : ZV := ((-1,0),(-3,0),(1,0))
def cs_p015 : List Contact := [(n0,((-2,0),(-2,0),(0,0))),(n0,((-2,0),(-4,0),(0,0))),(n0,((-2,0),(-4,0),(2,0))),(n0,((-2,0),(-2,0),(2,0))),(n1,((-2,0),(-4,0),(2,0))),(n1,((-2,0),(-4,0),(0,0))),(n1,((0,0),(-4,0),(0,0))),(n1,((0,0),(-4,0),(2,0))),(n2,((0,0),(-2,0),(0,0))),(n2,((-2,0),(-2,0),(0,0))),(n2,((-2,0),(-2,0),(2,0))),(n2,((0,0),(-2,0),(2,0))),(n3,((0,0),(-4,0),(2,0))),(n3,((0,0),(-4,0),(0,0))),(n3,((0,0),(-2,0),(0,0))),(n3,((0,0),(-2,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p015 : List Contact := [(((-1,0),(0,0),(0,0)),((-2,0),(-2,0),(0,0))),(((-1,0),(0,0),(0,0)),((-2,0),(-4,0),(0,0))),(((-1,0),(0,0),(0,0)),((-2,0),(-4,0),(2,0))),(((-1,0),(0,0),(0,0)),((-2,0),(-2,0),(2,0))),(((0,0),(-1,0),(0,0)),((-2,0),(-4,0),(2,0))),(((0,0),(-1,0),(0,0)),((-2,0),(-4,0),(0,0))),(((0,0),(-1,0),(0,0)),((0,0),(-4,0),(0,0))),(((0,0),(-1,0),(0,0)),((0,0),(-4,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(-4,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(-4,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(-2,0),(2,0))),(((0,0),(1,0),(0,0)),((0,0),(-2,0),(0,0))),(((0,0),(1,0),(0,0)),((-2,0),(-2,0),(0,0))),(((0,0),(1,0),(0,0)),((-2,0),(-2,0),(2,0))),(((0,0),(1,0),(0,0)),((0,0),(-2,0),(2,0))),(((1,0),(0,0),(0,0)),((0,0),(-4,0),(2,0))),(((1,0),(0,0),(0,0)),((0,0),(-4,0),(0,0))),(((1,0),(0,0),(0,0)),((0,0),(-2,0),(0,0))),(((1,0),(0,0),(0,0)),((0,0),(-2,0),(2,0)))]

def c_p016 : ZV := ((-1,0),(-1,0),(1,0))
def cs_p016 : List Contact := [(n0,((-2,0),(0,0),(0,0))),(n0,((-2,0),(-2,0),(0,0))),(n0,((-2,0),(-2,0),(2,0))),(n0,((-2,0),(0,0),(2,0))),(n1,((-2,0),(-2,0),(2,0))),(n1,((-2,0),(-2,0),(0,0))),(n1,((0,0),(-2,0),(0,0))),(n1,((0,0),(-2,0),(2,0))),(n2,((0,0),(0,0),(0,0))),(n2,((-2,0),(0,0),(0,0))),(n2,((-2,0),(0,0),(2,0))),(n2,((0,0),(0,0),(2,0))),(n3,((0,0),(-2,0),(2,0))),(n3,((0,0),(-2,0),(0,0))),(n3,((0,0),(0,0),(0,0))),(n3,((0,0),(0,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p016 : List Contact := [(((-1,0),(0,0),(0,0)),((-2,0),(0,0),(0,0))),(((-1,0),(0,0),(0,0)),((-2,0),(-2,0),(0,0))),(((-1,0),(0,0),(0,0)),((-2,0),(-2,0),(2,0))),(((-1,0),(0,0),(0,0)),((-2,0),(0,0),(2,0))),(((0,0),(-1,0),(0,0)),((-2,0),(-2,0),(2,0))),(((0,0),(-1,0),(0,0)),((-2,0),(-2,0),(0,0))),(((0,0),(-1,0),(0,0)),((0,0),(-2,0),(0,0))),(((0,0),(-1,0),(0,0)),((0,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(0,0),(2,0))),(((0,0),(1,0),(0,0)),((0,0),(0,0),(0,0))),(((0,0),(1,0),(0,0)),((-2,0),(0,0),(0,0))),(((0,0),(1,0),(0,0)),((-2,0),(0,0),(2,0))),(((0,0),(1,0),(0,0)),((0,0),(0,0),(2,0))),(((1,0),(0,0),(0,0)),((0,0),(-2,0),(2,0))),(((1,0),(0,0),(0,0)),((0,0),(-2,0),(0,0))),(((1,0),(0,0),(0,0)),((0,0),(0,0),(0,0))),(((1,0),(0,0),(0,0)),((0,0),(0,0),(2,0)))]

def c_p017 : ZV := ((-1,0),(1,0),(1,0))
def cs_p017 : List Contact := [(n0,((-2,0),(2,0),(0,0))),(n0,((-2,0),(0,0),(0,0))),(n0,((-2,0),(0,0),(2,0))),(n0,((-2,0),(2,0),(2,0))),(n1,((-2,0),(0,0),(2,0))),(n1,((-2,0),(0,0),(0,0))),(n1,((0,0),(0,0),(0,0))),(n1,((0,0),(0,0),(2,0))),(n2,((0,0),(2,0),(0,0))),(n2,((-2,0),(2,0),(0,0))),(n2,((-2,0),(2,0),(2,0))),(n2,((0,0),(2,0),(2,0))),(n3,((0,0),(0,0),(2,0))),(n3,((0,0),(0,0),(0,0))),(n3,((0,0),(2,0),(0,0))),(n3,((0,0),(2,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p017 : List Contact := [(((-1,0),(0,0),(0,0)),((-2,0),(2,0),(0,0))),(((-1,0),(0,0),(0,0)),((-2,0),(0,0),(0,0))),(((-1,0),(0,0),(0,0)),((-2,0),(0,0),(2,0))),(((-1,0),(0,0),(0,0)),((-2,0),(2,0),(2,0))),(((0,0),(-1,0),(0,0)),((-2,0),(0,0),(2,0))),(((0,0),(-1,0),(0,0)),((-2,0),(0,0),(0,0))),(((0,0),(-1,0),(0,0)),((0,0),(0,0),(0,0))),(((0,0),(-1,0),(0,0)),((0,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(2,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(2,0),(2,0))),(((0,0),(1,0),(0,0)),((0,0),(2,0),(0,0))),(((0,0),(1,0),(0,0)),((-2,0),(2,0),(0,0))),(((0,0),(1,0),(0,0)),((-2,0),(2,0),(2,0))),(((0,0),(1,0),(0,0)),((0,0),(2,0),(2,0))),(((1,0),(0,0),(0,0)),((0,0),(0,0),(2,0))),(((1,0),(0,0),(0,0)),((0,0),(0,0),(0,0))),(((1,0),(0,0),(0,0)),((0,0),(2,0),(0,0))),(((1,0),(0,0),(0,0)),((0,0),(2,0),(2,0)))]

def c_p018 : ZV := ((-1,0),(3,0),(1,0))
def cs_p018 : List Contact := [(n0,((-2,0),(4,0),(0,0))),(n0,((-2,0),(2,0),(0,0))),(n0,((-2,0),(2,0),(2,0))),(n0,((-2,0),(4,0),(2,0))),(n1,((-2,0),(2,0),(2,0))),(n1,((-2,0),(2,0),(0,0))),(n1,((0,0),(2,0),(0,0))),(n1,((0,0),(2,0),(2,0))),(n2,((0,0),(4,0),(0,0))),(n2,((-2,0),(4,0),(0,0))),(n2,((-2,0),(4,0),(2,0))),(n2,((0,0),(4,0),(2,0))),(n3,((0,0),(2,0),(2,0))),(n3,((0,0),(2,0),(0,0))),(n3,((0,0),(4,0),(0,0))),(n3,((0,0),(4,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p018 : List Contact := [(((-1,0),(0,0),(0,0)),((-2,0),(4,0),(0,0))),(((-1,0),(0,0),(0,0)),((-2,0),(2,0),(0,0))),(((-1,0),(0,0),(0,0)),((-2,0),(2,0),(2,0))),(((-1,0),(0,0),(0,0)),((-2,0),(4,0),(2,0))),(((0,0),(-1,0),(0,0)),((-2,0),(2,0),(2,0))),(((0,0),(-1,0),(0,0)),((-2,0),(2,0),(0,0))),(((0,0),(-1,0),(0,0)),((0,0),(2,0),(0,0))),(((0,0),(-1,0),(0,0)),((0,0),(2,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(4,0),(2,0))),(((0,0),(0,0),(1,0)),((-2,0),(2,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(2,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(4,0),(2,0))),(((0,0),(1,0),(0,0)),((0,0),(4,0),(0,0))),(((0,0),(1,0),(0,0)),((-2,0),(4,0),(0,0))),(((0,0),(1,0),(0,0)),((-2,0),(4,0),(2,0))),(((0,0),(1,0),(0,0)),((0,0),(4,0),(2,0))),(((1,0),(0,0),(0,0)),((0,0),(2,0),(2,0))),(((1,0),(0,0),(0,0)),((0,0),(2,0),(0,0))),(((1,0),(0,0),(0,0)),((0,0),(4,0),(0,0))),(((1,0),(0,0),(0,0)),((0,0),(4,0),(2,0)))]

def c_p022 : ZV := ((1,0),(-3,0),(1,0))
def cs_p022 : List Contact := [(n0,((0,0),(-2,0),(0,0))),(n0,((0,0),(-4,0),(0,0))),(n0,((0,0),(-4,0),(2,0))),(n0,((0,0),(-2,0),(2,0))),(n1,((0,0),(-4,0),(2,0))),(n1,((0,0),(-4,0),(0,0))),(n1,((2,0),(-4,0),(0,0))),(n1,((2,0),(-4,0),(2,0))),(n2,((2,0),(-2,0),(0,0))),(n2,((0,0),(-2,0),(0,0))),(n2,((0,0),(-2,0),(2,0))),(n2,((2,0),(-2,0),(2,0))),(n3,((2,0),(-4,0),(2,0))),(n3,((2,0),(-4,0),(0,0))),(n3,((2,0),(-2,0),(0,0))),(n3,((2,0),(-2,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p022 : List Contact := [(((-1,0),(0,0),(0,0)),((0,0),(-2,0),(0,0))),(((-1,0),(0,0),(0,0)),((0,0),(-4,0),(0,0))),(((-1,0),(0,0),(0,0)),((0,0),(-4,0),(2,0))),(((-1,0),(0,0),(0,0)),((0,0),(-2,0),(2,0))),(((0,0),(-1,0),(0,0)),((0,0),(-4,0),(2,0))),(((0,0),(-1,0),(0,0)),((0,0),(-4,0),(0,0))),(((0,0),(-1,0),(0,0)),((2,0),(-4,0),(0,0))),(((0,0),(-1,0),(0,0)),((2,0),(-4,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(-4,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(-4,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(-2,0),(2,0))),(((0,0),(1,0),(0,0)),((2,0),(-2,0),(0,0))),(((0,0),(1,0),(0,0)),((0,0),(-2,0),(0,0))),(((0,0),(1,0),(0,0)),((0,0),(-2,0),(2,0))),(((0,0),(1,0),(0,0)),((2,0),(-2,0),(2,0))),(((1,0),(0,0),(0,0)),((2,0),(-4,0),(2,0))),(((1,0),(0,0),(0,0)),((2,0),(-4,0),(0,0))),(((1,0),(0,0),(0,0)),((2,0),(-2,0),(0,0))),(((1,0),(0,0),(0,0)),((2,0),(-2,0),(2,0)))]

def c_p023 : ZV := ((1,0),(-1,0),(1,0))
def cs_p023 : List Contact := [(n0,((0,0),(0,0),(0,0))),(n0,((0,0),(-2,0),(0,0))),(n0,((0,0),(-2,0),(2,0))),(n0,((0,0),(0,0),(2,0))),(n1,((0,0),(-2,0),(2,0))),(n1,((0,0),(-2,0),(0,0))),(n1,((2,0),(-2,0),(0,0))),(n1,((2,0),(-2,0),(2,0))),(n2,((2,0),(0,0),(0,0))),(n2,((0,0),(0,0),(0,0))),(n2,((0,0),(0,0),(2,0))),(n2,((2,0),(0,0),(2,0))),(n3,((2,0),(-2,0),(2,0))),(n3,((2,0),(-2,0),(0,0))),(n3,((2,0),(0,0),(0,0))),(n3,((2,0),(0,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p023 : List Contact := [(((-1,0),(0,0),(0,0)),((0,0),(0,0),(0,0))),(((-1,0),(0,0),(0,0)),((0,0),(-2,0),(0,0))),(((-1,0),(0,0),(0,0)),((0,0),(-2,0),(2,0))),(((-1,0),(0,0),(0,0)),((0,0),(0,0),(2,0))),(((0,0),(-1,0),(0,0)),((0,0),(-2,0),(2,0))),(((0,0),(-1,0),(0,0)),((0,0),(-2,0),(0,0))),(((0,0),(-1,0),(0,0)),((2,0),(-2,0),(0,0))),(((0,0),(-1,0),(0,0)),((2,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(0,0),(2,0))),(((0,0),(1,0),(0,0)),((2,0),(0,0),(0,0))),(((0,0),(1,0),(0,0)),((0,0),(0,0),(0,0))),(((0,0),(1,0),(0,0)),((0,0),(0,0),(2,0))),(((0,0),(1,0),(0,0)),((2,0),(0,0),(2,0))),(((1,0),(0,0),(0,0)),((2,0),(-2,0),(2,0))),(((1,0),(0,0),(0,0)),((2,0),(-2,0),(0,0))),(((1,0),(0,0),(0,0)),((2,0),(0,0),(0,0))),(((1,0),(0,0),(0,0)),((2,0),(0,0),(2,0)))]

def c_p024 : ZV := ((1,0),(1,0),(1,0))
def cs_p024 : List Contact := [(n0,((0,0),(2,0),(0,0))),(n0,((0,0),(0,0),(0,0))),(n0,((0,0),(0,0),(2,0))),(n0,((0,0),(2,0),(2,0))),(n1,((0,0),(0,0),(2,0))),(n1,((0,0),(0,0),(0,0))),(n1,((2,0),(0,0),(0,0))),(n1,((2,0),(0,0),(2,0))),(n2,((2,0),(2,0),(0,0))),(n2,((0,0),(2,0),(0,0))),(n2,((0,0),(2,0),(2,0))),(n2,((2,0),(2,0),(2,0))),(n3,((2,0),(0,0),(2,0))),(n3,((2,0),(0,0),(0,0))),(n3,((2,0),(2,0),(0,0))),(n3,((2,0),(2,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p024 : List Contact := [(((-1,0),(0,0),(0,0)),((0,0),(2,0),(0,0))),(((-1,0),(0,0),(0,0)),((0,0),(0,0),(0,0))),(((-1,0),(0,0),(0,0)),((0,0),(0,0),(2,0))),(((-1,0),(0,0),(0,0)),((0,0),(2,0),(2,0))),(((0,0),(-1,0),(0,0)),((0,0),(0,0),(2,0))),(((0,0),(-1,0),(0,0)),((0,0),(0,0),(0,0))),(((0,0),(-1,0),(0,0)),((2,0),(0,0),(0,0))),(((0,0),(-1,0),(0,0)),((2,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(2,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(2,0),(2,0))),(((0,0),(1,0),(0,0)),((2,0),(2,0),(0,0))),(((0,0),(1,0),(0,0)),((0,0),(2,0),(0,0))),(((0,0),(1,0),(0,0)),((0,0),(2,0),(2,0))),(((0,0),(1,0),(0,0)),((2,0),(2,0),(2,0))),(((1,0),(0,0),(0,0)),((2,0),(0,0),(2,0))),(((1,0),(0,0),(0,0)),((2,0),(0,0),(0,0))),(((1,0),(0,0),(0,0)),((2,0),(2,0),(0,0))),(((1,0),(0,0),(0,0)),((2,0),(2,0),(2,0)))]

def c_p025 : ZV := ((1,0),(3,0),(1,0))
def cs_p025 : List Contact := [(n0,((0,0),(4,0),(0,0))),(n0,((0,0),(2,0),(0,0))),(n0,((0,0),(2,0),(2,0))),(n0,((0,0),(4,0),(2,0))),(n1,((0,0),(2,0),(2,0))),(n1,((0,0),(2,0),(0,0))),(n1,((2,0),(2,0),(0,0))),(n1,((2,0),(2,0),(2,0))),(n2,((2,0),(4,0),(0,0))),(n2,((0,0),(4,0),(0,0))),(n2,((0,0),(4,0),(2,0))),(n2,((2,0),(4,0),(2,0))),(n3,((2,0),(2,0),(2,0))),(n3,((2,0),(2,0),(0,0))),(n3,((2,0),(4,0),(0,0))),(n3,((2,0),(4,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p025 : List Contact := [(((-1,0),(0,0),(0,0)),((0,0),(4,0),(0,0))),(((-1,0),(0,0),(0,0)),((0,0),(2,0),(0,0))),(((-1,0),(0,0),(0,0)),((0,0),(2,0),(2,0))),(((-1,0),(0,0),(0,0)),((0,0),(4,0),(2,0))),(((0,0),(-1,0),(0,0)),((0,0),(2,0),(2,0))),(((0,0),(-1,0),(0,0)),((0,0),(2,0),(0,0))),(((0,0),(-1,0),(0,0)),((2,0),(2,0),(0,0))),(((0,0),(-1,0),(0,0)),((2,0),(2,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(4,0),(2,0))),(((0,0),(0,0),(1,0)),((0,0),(2,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(2,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(4,0),(2,0))),(((0,0),(1,0),(0,0)),((2,0),(4,0),(0,0))),(((0,0),(1,0),(0,0)),((0,0),(4,0),(0,0))),(((0,0),(1,0),(0,0)),((0,0),(4,0),(2,0))),(((0,0),(1,0),(0,0)),((2,0),(4,0),(2,0))),(((1,0),(0,0),(0,0)),((2,0),(2,0),(2,0))),(((1,0),(0,0),(0,0)),((2,0),(2,0),(0,0))),(((1,0),(0,0),(0,0)),((2,0),(4,0),(0,0))),(((1,0),(0,0),(0,0)),((2,0),(4,0),(2,0)))]

def c_p030 : ZV := ((3,0),(-1,0),(1,0))
def cs_p030 : List Contact := [(n0,((2,0),(0,0),(0,0))),(n0,((2,0),(-2,0),(0,0))),(n0,((2,0),(-2,0),(2,0))),(n0,((2,0),(0,0),(2,0))),(n1,((2,0),(-2,0),(2,0))),(n1,((2,0),(-2,0),(0,0))),(n1,((4,0),(-2,0),(0,0))),(n1,((4,0),(-2,0),(2,0))),(n2,((4,0),(0,0),(0,0))),(n2,((2,0),(0,0),(0,0))),(n2,((2,0),(0,0),(2,0))),(n2,((4,0),(0,0),(2,0))),(n3,((4,0),(-2,0),(2,0))),(n3,((4,0),(-2,0),(0,0))),(n3,((4,0),(0,0),(0,0))),(n3,((4,0),(0,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p030 : List Contact := [(((-1,0),(0,0),(0,0)),((2,0),(0,0),(0,0))),(((-1,0),(0,0),(0,0)),((2,0),(-2,0),(0,0))),(((-1,0),(0,0),(0,0)),((2,0),(-2,0),(2,0))),(((-1,0),(0,0),(0,0)),((2,0),(0,0),(2,0))),(((0,0),(-1,0),(0,0)),((2,0),(-2,0),(2,0))),(((0,0),(-1,0),(0,0)),((2,0),(-2,0),(0,0))),(((0,0),(-1,0),(0,0)),((4,0),(-2,0),(0,0))),(((0,0),(-1,0),(0,0)),((4,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((4,0),(-2,0),(2,0))),(((0,0),(0,0),(1,0)),((4,0),(0,0),(2,0))),(((0,0),(1,0),(0,0)),((4,0),(0,0),(0,0))),(((0,0),(1,0),(0,0)),((2,0),(0,0),(0,0))),(((0,0),(1,0),(0,0)),((2,0),(0,0),(2,0))),(((0,0),(1,0),(0,0)),((4,0),(0,0),(2,0))),(((1,0),(0,0),(0,0)),((4,0),(-2,0),(2,0))),(((1,0),(0,0),(0,0)),((4,0),(-2,0),(0,0))),(((1,0),(0,0),(0,0)),((4,0),(0,0),(0,0))),(((1,0),(0,0),(0,0)),((4,0),(0,0),(2,0)))]

def c_p031 : ZV := ((3,0),(1,0),(1,0))
def cs_p031 : List Contact := [(n0,((2,0),(2,0),(0,0))),(n0,((2,0),(0,0),(0,0))),(n0,((2,0),(0,0),(2,0))),(n0,((2,0),(2,0),(2,0))),(n1,((2,0),(0,0),(2,0))),(n1,((2,0),(0,0),(0,0))),(n1,((4,0),(0,0),(0,0))),(n1,((4,0),(0,0),(2,0))),(n2,((4,0),(2,0),(0,0))),(n2,((2,0),(2,0),(0,0))),(n2,((2,0),(2,0),(2,0))),(n2,((4,0),(2,0),(2,0))),(n3,((4,0),(0,0),(2,0))),(n3,((4,0),(0,0),(0,0))),(n3,((4,0),(2,0),(0,0))),(n3,((4,0),(2,0),(2,0)))]
/-- every corner of every face of the piece except its face on the layer surface -/
def faces_p031 : List Contact := [(((-1,0),(0,0),(0,0)),((2,0),(2,0),(0,0))),(((-1,0),(0,0),(0,0)),((2,0),(0,0),(0,0))),(((-1,0),(0,0),(0,0)),((2,0),(0,0),(2,0))),(((-1,0),(0,0),(0,0)),((2,0),(2,0),(2,0))),(((0,0),(-1,0),(0,0)),((2,0),(0,0),(2,0))),(((0,0),(-1,0),(0,0)),((2,0),(0,0),(0,0))),(((0,0),(-1,0),(0,0)),((4,0),(0,0),(0,0))),(((0,0),(-1,0),(0,0)),((4,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(2,0),(2,0))),(((0,0),(0,0),(1,0)),((2,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((4,0),(0,0),(2,0))),(((0,0),(0,0),(1,0)),((4,0),(2,0),(2,0))),(((0,0),(1,0),(0,0)),((4,0),(2,0),(0,0))),(((0,0),(1,0),(0,0)),((2,0),(2,0),(0,0))),(((0,0),(1,0),(0,0)),((2,0),(2,0),(2,0))),(((0,0),(1,0),(0,0)),((4,0),(2,0),(2,0))),(((1,0),(0,0),(0,0)),((4,0),(0,0),(2,0))),(((1,0),(0,0),(0,0)),((4,0),(0,0),(0,0))),(((1,0),(0,0),(0,0)),((4,0),(2,0),(0,0))),(((1,0),(0,0),(0,0)),((4,0),(2,0),(2,0)))]

/-- 12 tested pieces of kind cube: free. -/
theorem cubes_free : ∀ p ∈ ([(c_p009, cs_p009), (c_p010, cs_p010), (c_p015, cs_p015), (c_p016, cs_p016), (c_p017, cs_p017), (c_p018, cs_p018), (c_p022, cs_p022), (c_p023, cs_p023), (c_p024, cs_p024), (c_p025, cs_p025), (c_p030, cs_p030), (c_p031, cs_p031)] : List (ZV × List Contact)), SlideFree p.1 p.2 := by
  exact Rec066.Cubes.cubes_free

theorem p009_slideFree_allFaces : SlideFree c_p009 faces_p009 := by
  exact Rec066.Cubes.p009_slideFree_allFaces

theorem p010_slideFree_allFaces : SlideFree c_p010 faces_p010 := by
  exact Rec066.Cubes.p010_slideFree_allFaces

theorem p015_slideFree_allFaces : SlideFree c_p015 faces_p015 := by
  exact Rec066.Cubes.p015_slideFree_allFaces

theorem p016_slideFree_allFaces : SlideFree c_p016 faces_p016 := by
  exact Rec066.Cubes.p016_slideFree_allFaces

theorem p017_slideFree_allFaces : SlideFree c_p017 faces_p017 := by
  exact Rec066.Cubes.p017_slideFree_allFaces

theorem p018_slideFree_allFaces : SlideFree c_p018 faces_p018 := by
  exact Rec066.Cubes.p018_slideFree_allFaces

theorem p022_slideFree_allFaces : SlideFree c_p022 faces_p022 := by
  exact Rec066.Cubes.p022_slideFree_allFaces

theorem p023_slideFree_allFaces : SlideFree c_p023 faces_p023 := by
  exact Rec066.Cubes.p023_slideFree_allFaces

theorem p024_slideFree_allFaces : SlideFree c_p024 faces_p024 := by
  exact Rec066.Cubes.p024_slideFree_allFaces

theorem p025_slideFree_allFaces : SlideFree c_p025 faces_p025 := by
  exact Rec066.Cubes.p025_slideFree_allFaces

theorem p030_slideFree_allFaces : SlideFree c_p030 faces_p030 := by
  exact Rec066.Cubes.p030_slideFree_allFaces

theorem p031_slideFree_allFaces : SlideFree c_p031 faces_p031 := by
  exact Rec066.Cubes.p031_slideFree_allFaces

/-- The bottom face of a cube: outward normal `-e₃`, its corners those of the listed face corners at height `z = 0`. -/
def bottom (fs : List Contact) : Face := (((0, 0), (0, 0), (-1, 0)), ((fs.map Prod.snd).filter (fun q => q.2.2 = (0, 0))).dedup)

/-- The 12 tested cubes: the outward normal of their bottom face is admissible at first order; the contact corners are among the corners
of the other faces. -/
theorem cubes_exit : ∀ p ∈ ([(c_p009, cs_p009, faces_p009, bottom faces_p009), (c_p010, cs_p010, faces_p010, bottom faces_p010), (c_p015, cs_p015, faces_p015, bottom faces_p015), (c_p016, cs_p016, faces_p016, bottom faces_p016), (c_p017, cs_p017, faces_p017, bottom faces_p017), (c_p018, cs_p018, faces_p018, bottom faces_p018), (c_p022, cs_p022, faces_p022, bottom faces_p022), (c_p023, cs_p023, faces_p023, bottom faces_p023), (c_p024, cs_p024, faces_p024, bottom faces_p024), (c_p025, cs_p025, faces_p025, bottom faces_p025), (c_p030, cs_p030, faces_p030, bottom faces_p030), (c_p031, cs_p031, faces_p031, bottom faces_p031)] : List (ZV × List Contact × List Contact × Face)), (∀ q ∈ p.2.1, q ∈ p.2.2.1) ∧ LiftsOut p.1 p.2.2.1 p.2.2.2 := by
  exact Rec066.Cubes.cubes_exit

/-- The layer of cubes: 7 × 7 cubes of edge 2, cube `7 (a + 3) + (b + 3)` with least corner `(2a, 2b, 0)`. -/
def layer : List Body := (List.range 49).map fun k =>
  [[(0, 0, 0), (0, 0, 2), (0, 2, 0), (0, 2, 2), (2, 0, 0), (2, 0, 2), (2, 2, 0), (2, 2, 2)].map fun (p : ℤ × ℤ × ℤ) =>
    ((2 * Int.ofNat (k / 7) - 6 + p.1, 0), (2 * Int.ofNat (k % 7) - 6 + p.2.1, 0), (p.2.2, 0))]

/-- The direction across the layer. -/
def u : ZV := ((0, 0), (0, 0), (1, 0))

/-- The tested pieces: the number of the body and its contact corners. -/
def tested : List (ℕ × List Contact) :=
  [(9, cs_p009), (10, cs_p010), (15, cs_p015), (16, cs_p016), (17, cs_p017), (18, cs_p018), (22, cs_p022), (23, cs_p023), (24, cs_p024), (25, cs_p025), (30, cs_p030), (31, cs_p031)]

/-- The contact corners of every tested piece are the corners of the polygons in which its parts meet the parts of
other bodies. -/
theorem cubes_contacts : ∀ p ∈ tested, ContactData layer p.1 p.2 := by
  exact Rec066.Cubes.cubes_contacts

/-- Every face of every tested piece is on the surface of the layer, or inside its own body, or carries a contact. -/
theorem cubes_interior : ∀ p ∈ tested, Surrounded layer u p.1 p.2 := by
  exact Rec066.Cubes.cubes_interior

/-- The base of every free piece lies on the surface of the layer. -/
theorem cubes_base : ∀ p ∈ ([(9, bottom faces_p009), (10, bottom faces_p010), (15, bottom faces_p015), (16, bottom
    faces_p016), (17, bottom faces_p017), (18, bottom faces_p018), (22, bottom faces_p022), (23, bottom faces_p023),
    (24, bottom faces_p024), (25, bottom faces_p025), (30, bottom faces_p030), (31, bottom faces_p031)] : List (ℕ ×
    Face)), OnSurface layer u p.1 p.2 := by
  exact Rec066.Cubes.cubes_base

end HeldByShape.Cubes
