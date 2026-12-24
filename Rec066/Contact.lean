module

public import Rec066.Geom

@[expose] public section

/-! The contact data of a layer, checked exactly.

A layer is a list of bodies, each a list of convex parts, each part a list of corners. `ContactData L i cs`: the
contact corners `cs` of body `i` are the corners of its contact polygons: for every part of body `i` and every part of
another body, the two convex hulls meet in a set that lies in a line or is the hull of corners listed in `cs`, with a
normal that separates the two parts; and every entry of `cs` is a corner (an extreme point) of such a polygon.
`contactData_of_chk` proves it from exact checks on `ℤ[φ]` (`chkBody`). -/

open DictoHeptahedraProof Matrix

namespace Rec066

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

lemma evV_cross (u v : ZV) : evV (zvCross u v) = evV u ⨯₃ evV v := by
  funext i
  fin_cases i <;> simp [evV, zvCross, cross_apply]

lemma evV_zero : evV ((0, 0), (0, 0), (0, 0)) = 0 := by
  funext i; fin_cases i <;> simp [evV, ev]

/-- The exact edge form. -/
def eF (n p q x : ZV) : ZP := zvDot (zvCross n (zvSub q p)) (zvSub x p)

lemma ev_eF (n p q x : ZV) : ev (eF n p q x) = Er (evV n) (evV p) (evV q) (evV x) := by
  rw [eF, ← dot_ev, evV_cross, evV_sub, evV_sub, Er]

/-- The edges of a chain `r₁ → r₂ → … → rₖ → c0`. -/
def chainE (c0 : ZV) : List ZV → List (ZV × ZV)
  | [] => []
  | [r] => [(r, c0)]
  | r :: s :: t => (r, s) :: chainE c0 (s :: t)

/-- The edges of a polygon, in order. -/
def edges : List ZV → List (ZV × ZV)
  | c0 :: r :: rest => (c0, r) :: chainE c0 (r :: rest)
  | _ => []

/-- The fan of a polygon from its first corner: every triangle turns the same way about `n`, in a plane across `n`. -/
def chkFan (n c0 : ZV) : List ZV → Bool
  | r :: s :: t => decide (zvCross (zvCross (zvSub r c0) (zvSub s c0)) n = ((0, 0), (0, 0), (0, 0))) &&
      zpPos (zvDot (zvCross (zvSub r c0) (zvSub s c0)) n) && chkFan n c0 (s :: t)
  | _ => true

/-- A polygon with at least three corners and a positive fan about `n`. -/
def chkPoly (n : ZV) : List ZV → Bool
  | c0 :: r :: s :: t => chkFan n c0 (r :: s :: t)
  | _ => false

lemma fan_step {n c0 r s : ZV} {t : List ZV} (h : chkFan n c0 (r :: s :: t) = true) :
    ((evV r - evV c0) ⨯₃ (evV s - evV c0)) ⨯₃ evV n = 0 ∧ 0 < ((evV r - evV c0) ⨯₃ (evV s - evV c0)) ⬝ᵥ evV n ∧
      chkFan n c0 (s :: t) = true := by
  simp only [chkFan, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, h3⟩
  · have := congrArg evV h1
    rwa [evV_cross, evV_cross, evV_sub, evV_sub, evV_zero] at this
  · have := ev_pos h2
    rwa [← dot_ev, evV_cross, evV_sub, evV_sub] at this

lemma fan_mem {n c0 : ZV} {x : Fin 3 → ℝ} (hx : evV n ⬝ᵥ x = evV n ⬝ᵥ evV c0) :
    ∀ (r : ZV) (rest : List ZV), rest ≠ [] → chkFan n c0 (r :: rest) = true → 0 ≤ Er (evV n) (evV c0) (evV r) x →
      (∀ e ∈ chainE c0 (r :: rest), 0 ≤ Er (evV n) (evV e.1) (evV e.2) x) → x ∈ hull (c0 :: r :: rest)
  | r, [], h, _, _, _ => absurd rfl h
  | r, [s], _, hf, h0, hc => by
    obtain ⟨hpar, hpos, -⟩ := fan_step hf
    have := tri_mem hpar hpos hx h0 (hc (r, s) (by simp [chainE])) (hc (s, c0) (by simp [chainE]))
    rw [hull_eq]; simpa using this
  | r, s :: s' :: t, _, hf, h0, hc => by
    obtain ⟨hpar, hpos, hf'⟩ := fan_step hf
    rcases le_or_gt 0 (Er (evV n) (evV c0) (evV s) x) with h | h
    · have := fan_mem hx s (s' :: t) (by simp) hf' h (fun e he => hc e (by
        simp only [chainE, List.mem_cons] at he ⊢; exact Or.inr he))
      exact hull_mono (by intro q hq; simp only [List.mem_cons] at hq ⊢; tauto) this
    · have h' : 0 ≤ Er (evV n) (evV s) (evV c0) x := by rw [Er_swap]; linarith
      have := tri_mem hpar hpos hx h0 (hc (r, s) (by simp [chainE])) h'
      have h2 : x ∈ hull [c0, r, s] := by rw [hull_eq]; simpa using this
      exact hull_mono (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto) h2

/-- A point of the plane of a polygon on the inner side of every edge lies in the hull of its corners. -/
lemma poly_mem {n : ZV} {P : List ZV} {x : Fin 3 → ℝ} (hP : chkPoly n P = true)
    (hx : evV n ⬝ᵥ x = evV n ⬝ᵥ evV (P.headD default))
    (he : ∀ e ∈ edges P, 0 ≤ Er (evV n) (evV e.1) (evV e.2) x) : x ∈ hull P := by
  match P, hP with
  | c0 :: r :: s :: t, hP =>
    exact fan_mem hx r (s :: t) (by simp) hP (he (c0, r) (by simp [edges]))
      (fun e h => he e (by simp only [edges, List.mem_cons]; exact Or.inr h))

/-- Three corners of a checked polygon are not on one line. -/
lemma not_inLine {n : ZV} {P : List ZV} (hP : chkPoly n P = true) {S : Set (Fin 3 → ℝ)}
    (hS : ∀ q ∈ P, evV q ∈ S) : ¬ InLine S := by
  match P, hP with
  | c0 :: r :: s :: t, hP =>
    obtain ⟨-, hpos, -⟩ := fan_step hP
    rintro ⟨a, d, hl⟩
    obtain ⟨t0, e0⟩ := hl _ (hS c0 (by simp))
    obtain ⟨t1, e1⟩ := hl _ (hS r (by simp))
    obtain ⟨t2, e2⟩ := hl _ (hS s (by simp))
    have : (evV r - evV c0) ⨯₃ (evV s - evV c0) = 0 := by
      rw [e0, e1, e2]
      have ea : a + t1 • d - (a + t0 • d) = (t1 - t0) • d := by module
      have eb : a + t2 • d - (a + t0 • d) = (t2 - t0) • d := by module
      rw [ea, eb, LinearMap.map_smul, LinearMap.map_smul₂, cross_self, smul_zero, smul_zero]
    rw [this, zero_dotProduct] at hpos
    exact lt_irrefl _ hpos

/-- A corner that is the strict maximum of a linear form over the corners is an extreme point of the hull. -/
lemma extreme_of_max {C : List ZV} {c u : ZV} (hc : c ∈ C)
    (h : ∀ c' ∈ C, c' = c ∨ zpPos (zpSub (zvDot u c) (zvDot u c')) = true) :
    evV c ∈ (hull C).extremePoints ℝ := by
  have hle : ∀ q ∈ C, evV u ⬝ᵥ evV q ≤ evV u ⬝ᵥ evV c := by
    intro q hq
    rcases h q hq with rfl | hp
    · exact le_rfl
    · have := ev_pos hp; rw [ev_sub, ← dot_ev, ← dot_ev] at this; linarith
  have htop : ∀ x ∈ hull C, evV u ⬝ᵥ x = evV u ⬝ᵥ evV c → x = evV c := by
    intro x hx e
    have := hull_top (S := [c]) hle (fun q hq e' => by
      rcases h q hq with rfl | hp
      · simp
      · have := ev_pos hp; rw [ev_sub, ← dot_ev, ← dot_ev] at this; linarith) x hx e
    have hs : hull [c] = {evV c} := by
      unfold hull
      have : {x | ∃ q ∈ [c], x = evV q} = {evV c} := by ext y; simp
      rw [this, convexHull_singleton]
    rw [hs] at this; exact this
  refine mem_extremePoints.mpr ⟨mem_hull hc, ?_⟩
  rintro x1 h1 x2 h2 ⟨a, b, ha, hb, hab, e⟩
  have l1 := hull_le hle x1 h1
  have l2 := hull_le hle x2 h2
  have e' : a * (evV u ⬝ᵥ x1) + b * (evV u ⬝ᵥ x2) = evV u ⬝ᵥ evV c := by
    rw [← e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hc' : a * (evV u ⬝ᵥ evV c) + b * (evV u ⬝ᵥ evV c) = evV u ⬝ᵥ evV c := by rw [← add_mul, hab, one_mul]
  have a1 := mul_nonneg ha.le (sub_nonneg.mpr l1)
  have a2 := mul_nonneg hb.le (sub_nonneg.mpr l2)
  have z1 : a * (evV u ⬝ᵥ evV c - evV u ⬝ᵥ x1) = 0 := by nlinarith
  have z2 : b * (evV u ⬝ᵥ evV c - evV u ⬝ᵥ x2) = 0 := by nlinarith
  exact ⟨htop x1 h1 (by linarith [(mul_eq_zero.mp z1).resolve_left ha.ne']),
    htop x2 h2 (by linarith [(mul_eq_zero.mp z2).resolve_left hb.ne'])⟩

/-! ## Parts that do not meet in a polygon -/

/-- A plane across `m` through a corner `a` of `ps` with `ps` on one side and `qs` on the other: the corners of each
that are not strictly off the plane. -/
def cut (m : ZV) (ps qs : List ZV) : Option (List ZV × List ZV) :=
  match ps.find? (fun a => ps.all (fun p => zpNonneg (zpSub (zvDot m a) (zvDot m p))) &&
      qs.all (fun q => zpNonneg (zpSub (zvDot m q) (zvDot m a)))) with
  | some a => some (ps.filter (fun p => !zpPos (zpSub (zvDot m a) (zvDot m p))),
      qs.filter (fun q => !zpPos (zpSub (zvDot m q) (zvDot m a))))
  | none => none

lemma cut_sound {m : ZV} {ps qs S T : List ZV} (h : cut m ps qs = some (S, T)) :
    hull ps ∩ hull qs ⊆ hull S ∩ hull T := by
  unfold cut at h
  split at h
  · rename_i a ha
    have hp := List.find?_some ha
    simp only [Bool.and_eq_true, List.all_eq_true] at hp
    obtain ⟨h1, h2⟩ := hp
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have l1 : ∀ p ∈ ps, evV m ⬝ᵥ evV p ≤ evV m ⬝ᵥ evV a := fun p hp => by
      have := ev_nonneg (h1 p hp); rw [ev_sub, ← dot_ev, ← dot_ev] at this; linarith
    have l2 : ∀ q ∈ qs, evV m ⬝ᵥ evV a ≤ evV m ⬝ᵥ evV q := fun q hq => by
      have := ev_nonneg (h2 q hq); rw [ev_sub, ← dot_ev, ← dot_ev] at this; linarith
    rintro x ⟨hx1, hx2⟩
    have e : evV m ⬝ᵥ x = evV m ⬝ᵥ evV a := le_antisymm (hull_le l1 x hx1) (hull_ge l2 x hx2)
    refine ⟨hull_top l1 (fun p hp e' => ?_) x hx1 e, ?_⟩
    · simp only [List.mem_filter, hp, true_and, Bool.not_eq_true']
      by_contra hc
      have := ev_pos (Bool.eq_true_of_not_eq_false hc); rw [ev_sub, ← dot_ev, ← dot_ev] at this; linarith
    · have l2' : ∀ q ∈ qs, (-evV m) ⬝ᵥ evV q ≤ (-evV m) ⬝ᵥ evV a := fun q hq => by
        simp only [neg_dotProduct]; linarith [l2 q hq]
      refine hull_top l2' (fun q hq e' => ?_) x hx2 (by simp only [neg_dotProduct]; linarith)
      simp only [List.mem_filter, hq, true_and, Bool.not_eq_true']
      by_contra hc
      have := ev_pos (Bool.eq_true_of_not_eq_false hc); rw [ev_sub, ← dot_ev, ← dot_ev] at this
      simp only [neg_dotProduct] at e'; linarith
  · exact absurd h (by simp)

/-- Successive cuts leave at most two corners of one part: the parts meet in a set that lies in a line. -/
def lineOK : List ZV → List ZV → List ZV → Bool
  | [], ps, qs => decide (ps.length ≤ 2) || decide (qs.length ≤ 2)
  | m :: ms, ps, qs => decide (ps.length ≤ 2) || decide (qs.length ≤ 2) ||
      (match cut m ps qs with
        | some st => lineOK ms st.1 st.2
        | none => false)

lemma short_sound {ps qs : List ZV} (h : (decide (ps.length ≤ 2) || decide (qs.length ≤ 2)) = true) :
    InLine (hull ps ∩ hull qs) := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact (inLine_hull h).mono Set.inter_subset_left
  · exact (inLine_hull h).mono Set.inter_subset_right

lemma line_sound : ∀ (ms ps qs : List ZV), lineOK ms ps qs = true → InLine (hull ps ∩ hull qs)
  | [], ps, qs, h => short_sound h
  | m :: ms, ps, qs, h => by
    simp only [lineOK, Bool.or_eq_true] at h
    rcases h with h | h
    · exact short_sound (by simpa only [Bool.or_eq_true] using h)
    · split at h
      · rename_i st hst
        exact (line_sound ms st.1 st.2 h).mono (cut_sound (S := st.1) (T := st.2) hst)
      · exact absurd h (by simp)

/-! ## The contact polygons of one body -/

/-- One contact polygon: part `pa` of the body meets part `pb` of body `j` across the normal `n`; `F` and `G` are
the faces of the two parts in the common plane and `C` the contact polygon, all three in the order that turns
positively about `n`. -/
structure Rec where
  pa : ℕ
  j : ℕ
  pb : ℕ
  n : ZV
  F : List ZV
  G : List ZV
  C : List ZV

/-- The part of the body. -/
def Rec.ps (r : Rec) (L : List Body) (i : ℕ) : List ZV := (L.getD i []).getD r.pa []

/-- The part of the neighbour. -/
def Rec.qs (r : Rec) (L : List Body) : List ZV := (L.getD r.j []).getD r.pb []

/-- The height of the contact plane along `n`. -/
def Rec.h (r : Rec) : ZP := zvDot r.n (r.C.headD default)

/-- Three corners of `C` and a corner of `ps` with nonzero determinant. -/
def chkSolid (C ps : List ZV) : Bool :=
  match C with
  | c0 :: c1 :: c2 :: _ => ps.any fun a =>
      zpPos (zvDet (zvSub c1 c0) (zvSub c2 c0) (zvSub a c0)) || zpPos (zpNeg (zvDet (zvSub c1 c0) (zvSub c2 c0) (zvSub a c0)))
  | _ => false

lemma solid_of_chk {C ps : List ZV} (h : chkSolid C ps = true) (hC : ∀ q ∈ C, evV q ∈ hull ps) :
    (interior (hull ps)).Nonempty := by
  match C, h, hC with
  | c0 :: c1 :: c2 :: _, h, hC =>
    simp only [chkSolid, List.any_eq_true, Bool.or_eq_true] at h
    obtain ⟨a, ha, hd⟩ := h
    refine interior_of_det (convex_hull _) (hC c0 (by simp)) (hC c1 (by simp)) (hC c2 (by simp)) (mem_hull ha) ?_
    rcases hd with hd | hd
    · exact (ev_pos hd).ne'
    · have := ev_pos hd; rw [ev_neg] at this; exact fun h0 => by rw [h0] at this; simp at this

/-- The exact check of one contact polygon. -/
def chkRec (L : List Body) (i : ℕ) (cs : List Contact) (r : Rec) : Bool :=
  decide (r.j ≠ i) && decide (r.pa < (L.getD i []).length) && decide (r.pb < (L.getD r.j []).length) &&
  (r.ps L i).all (fun a => zpNonneg (zpSub r.h (zvDot r.n a)) &&
    (zpPos (zpSub r.h (zvDot r.n a)) || r.F.contains a)) &&
  (r.qs L).all (fun a => zpNonneg (zpSub (zvDot r.n a) r.h) &&
    (zpPos (zpSub (zvDot r.n a) r.h) || r.G.contains a)) &&
  r.F.all (fun a => (r.ps L i).contains a && decide (zvDot r.n a = r.h)) &&
  r.G.all (fun a => (r.qs L).contains a && decide (zvDot r.n a = r.h)) &&
  chkPoly r.n r.F && chkPoly r.n r.G && chkPoly r.n r.C &&
  r.C.all (fun c => decide (zvDot r.n c = r.h) && cs.contains (r.n, c) &&
    (edges r.F).all (fun e => zpNonneg (eF r.n e.1 e.2 c)) && (edges r.G).all (fun e => zpNonneg (eF r.n e.1 e.2 c)) &&
    r.C.any (fun a => r.C.any (fun b => r.C.all (fun c' => decide (c' = c) ||
      zpPos (zpSub (zvDot (zvCross (zvSub b a) r.n) c) (zvDot (zvCross (zvSub b a) r.n) c')))))) &&
  (edges r.C).all (fun e => r.F.all (fun v => zpNonneg (eF r.n e.1 e.2 v)) ||
    r.G.all (fun v => zpNonneg (eF r.n e.1 e.2 v))) &&
  (edges r.G).all (fun e => r.C.any (fun c => zpPos (eF r.n e.1 e.2 c))) &&
  chkSolid r.C (r.ps L i) && chkSolid r.C (r.qs L)

/-- What the check of one contact polygon proves. -/
structure RecOK (L : List Body) (i : ℕ) (cs : List Contact) (r : Rec) : Prop where
  hj : r.j ≠ i
  hps : r.ps L i ∈ L.getD i []
  hqs : r.qs L ∈ L.getD r.j []
  sep : ∀ q ∈ r.C, Sep r.n q (r.ps L i) (r.qs L)
  mem : ∀ q ∈ r.C, (r.n, q) ∈ cs
  inter : hull (r.ps L i) ∩ hull (r.qs L) = hull r.C
  ext : ∀ q ∈ r.C, evV q ∈ (hull r.C).extremePoints ℝ
  two : ¬ InLine (hull r.C)
  nz : evV r.n ≠ 0
  plane : ∀ q ∈ r.C, evV r.n ⬝ᵥ evV q = ev r.h
  gin : ∀ y, evV r.n ⬝ᵥ y = ev r.h → (∀ e ∈ edges r.G, 0 ≤ Er (evV r.n) (evV e.1) (evV e.2) y) → y ∈ hull (r.qs L)
  gpos : ∀ e ∈ edges r.G, (∀ x ∈ hull r.C, 0 ≤ Er (evV r.n) (evV e.1) (evV e.2) x) ∧
    ∃ c ∈ r.C, 0 < Er (evV r.n) (evV e.1) (evV e.2) (evV c)
  intP : (interior (hull (r.ps L i))).Nonempty
  intQ : (interior (hull (r.qs L))).Nonempty

lemma head_mem {n : ZV} {P : List ZV} (hP : chkPoly n P = true) : P.headD default ∈ P := by
  match P, hP with
  | c0 :: r :: s :: t, _ => simp

lemma getD_mem {α : Type} {l : List α} {k : ℕ} {d : α} (h : k < l.length) : l.getD k d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem recOK_of_chk {L : List Body} {i : ℕ} {cs : List Contact} {r : Rec} (h : chkRec L i cs r = true) :
    RecOK L i cs r := by
  simp only [chkRec, Bool.and_eq_true, and_assoc, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨hj, hpa, hpb, hP, hQ, hF, hG, pF, pG, pC, hC, hCe, hGs, sP, sQ⟩ := h
  have hh : ev r.h = evV r.n ⬝ᵥ evV (r.C.headD default) := by rw [Rec.h, dot_ev]
  have sepP : ∀ a ∈ r.ps L i, evV r.n ⬝ᵥ evV a ≤ ev r.h := fun a ha => by
    have := ev_nonneg (hP a ha).1; rw [ev_sub, ← dot_ev] at this; linarith
  have sepQ : ∀ a ∈ r.qs L, ev r.h ≤ evV r.n ⬝ᵥ evV a := fun a ha => by
    have := ev_nonneg (hQ a ha).1; rw [ev_sub, ← dot_ev] at this; linarith
  have plane : ∀ q ∈ r.C, evV r.n ⬝ᵥ evV q = ev r.h := fun q hq => by rw [dot_ev, (hC q hq).1]
  have planeF : ∀ q ∈ r.F, evV r.n ⬝ᵥ evV q = ev r.h := fun q hq => by rw [dot_ev, (hF q hq).2]
  have planeG : ∀ q ∈ r.G, evV r.n ⬝ᵥ evV q = ev r.h := fun q hq => by rw [dot_ev, (hG q hq).2]
  have subF : hull r.F ⊆ hull (r.ps L i) := hull_mono fun q hq => (hF q hq).1
  have subG : hull r.G ⊆ hull (r.qs L) := hull_mono fun q hq => (hG q hq).1
  have cF : ∀ c ∈ r.C, evV c ∈ hull r.F := fun c hc => by
    refine poly_mem pF ?_ (fun e he => ?_)
    · rw [plane c hc, planeF _ (head_mem pF)]
    · have := ev_nonneg ((hC c hc).2.2.1 e he); rwa [ev_eF] at this
  have cG : ∀ c ∈ r.C, evV c ∈ hull r.G := fun c hc => by
    refine poly_mem pG ?_ (fun e he => ?_)
    · rw [plane c hc, planeG _ (head_mem pG)]
    · have := ev_nonneg ((hC c hc).2.2.2.1 e he); rwa [ev_eF] at this
  have inter : hull (r.ps L i) ∩ hull (r.qs L) = hull r.C := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx1, hx2⟩
      have e : evV r.n ⬝ᵥ x = ev r.h := le_antisymm (hull_le sepP x hx1) (hull_ge sepQ x hx2)
      have xF : x ∈ hull r.F := hull_top sepP (fun a ha e' => by
        rcases (hP a ha).2 with hp | hp
        · have := ev_pos hp; rw [ev_sub, ← dot_ev] at this; linarith
        · exact hp) x hx1 e
      have sepQ' : ∀ a ∈ r.qs L, (-evV r.n) ⬝ᵥ evV a ≤ -ev r.h := fun a ha => by
        simp only [neg_dotProduct]; linarith [sepQ a ha]
      have xG : x ∈ hull r.G := hull_top sepQ' (fun a ha e' => by
        rcases (hQ a ha).2 with hp | hp
        · have := ev_pos hp; rw [ev_sub, ← dot_ev] at this
          simp only [neg_dotProduct] at e'; linarith
        · exact hp) x hx2 (by simp only [neg_dotProduct]; linarith)
      refine poly_mem pC (by rw [e, hh]) (fun ed he => ?_)
      rcases hCe ed he with hv | hv
      · exact Er_hull (fun a ha => by have := ev_nonneg (hv a ha); rwa [ev_eF] at this) x xF
      · exact Er_hull (fun a ha => by have := ev_nonneg (hv a ha); rwa [ev_eF] at this) x xG
    · refine convexHull_min ?_ ((convex_hull _).inter (convex_hull _))
      rintro x ⟨c, hc, rfl⟩
      exact ⟨subF (cF c hc), subG (cG c hc)⟩
  refine ⟨hj, getD_mem hpa, getD_mem hpb, fun q hq => ⟨fun a ha => ?_, fun a ha => ?_⟩, fun q hq => (hC q hq).2.1,
    inter, fun q hq => ?_, not_inLine pC (fun q hq => mem_hull hq), ?_, plane, fun y hy he => ?_, fun e he => ⟨?_, ?_⟩,
    solid_of_chk sP (fun q hq => (inter ▸ mem_hull hq : evV q ∈ hull (r.ps L i) ∩ hull (r.qs L)).1),
    solid_of_chk sQ (fun q hq => (inter ▸ mem_hull hq : evV q ∈ hull (r.ps L i) ∩ hull (r.qs L)).2)⟩
  · rw [plane q hq]; exact sepP a ha
  · rw [plane q hq]; exact sepQ a ha
  · obtain ⟨a, -, b, -, hab⟩ := by
      have := (hC q hq).2.2.2.2
      simpa only [List.any_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] using this
    exact extreme_of_max hq hab
  · match r.C, pC with
    | c0 :: r1 :: s :: t, pC =>
      obtain ⟨-, hpos, -⟩ := fan_step pC
      intro h0; rw [h0, dotProduct_zero] at hpos; exact lt_irrefl _ hpos
  · exact subG (poly_mem pG (by rw [hy, planeG _ (head_mem pG)]) he)
  · exact Er_hull (fun c hc => by have := ev_nonneg ((hC c hc).2.2.2.1 e he); rwa [ev_eF] at this)
  · obtain ⟨c, hc, hp⟩ := by simpa only [List.any_eq_true] using hGs e he
    exact ⟨c, hc, by have := ev_pos hp; rwa [ev_eF] at this⟩

/-- The exact check of the contact data of body `i`: every listed polygon is checked, every contact corner belongs
to one, and every other pair of parts is cut apart (`sepc` names the directions, from `dirs`). -/
def chkBody (L : List Body) (i : ℕ) (cs : List Contact) (recs : List Rec) (dirs : List ZV)
    (sepc : List (List (List (List ℕ)))) : Bool :=
  recs.all (chkRec L i cs) &&
  cs.all (fun p => recs.any (fun r => decide (r.n = p.1) && r.C.contains p.2)) &&
  (List.range (L.getD i []).length).all (fun pa => (List.range L.length).all (fun j => decide (j = i) ||
    (List.range (L.getD j []).length).all (fun pb =>
      recs.any (fun r => decide (r.pa = pa) && decide (r.j = j) && decide (r.pb = pb)) ||
      lineOK ((((sepc.getD pa []).getD j []).getD pb []).map (fun k => dirs.getD k default))
        ((L.getD i []).getD pa []) ((L.getD j []).getD pb []))))

lemma exists_getD {α : Type} {l : List α} {x : α} {d : α} (h : x ∈ l) : ∃ k, k < l.length ∧ l.getD k d = x := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk]; exact e⟩

theorem contactData_of_chk {L : List Body} {i : ℕ} {cs : List Contact} {recs : List Rec} {dirs : List ZV}
    {sepc : List (List (List (List ℕ)))} (h : chkBody L i cs recs dirs sepc = true) :
    ContactData L i cs ∧ ∀ r ∈ recs, RecOK L i cs r := by
  simp only [chkBody, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_range, List.contains_iff_mem] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have ok : ∀ r ∈ recs, RecOK L i cs r := fun r hr => recOK_of_chk (h1 r hr)
  refine ⟨⟨fun ps hps j hj qs hqs => ?_, fun p hp => ?_⟩, ok⟩
  · obtain ⟨pa, hpa, rfl⟩ := exists_getD (d := []) hps
    have hjL : j < L.length := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by omega)] at hqs
      exact absurd hqs (by simp)
    obtain ⟨pb, hpb, rfl⟩ := exists_getD (d := []) hqs
    rcases h3 pa hpa j hjL with hji | hpbs
    · exact absurd hji hj
    · rcases hpbs pb hpb with ⟨r, hr, ⟨e1, e2⟩, e3⟩ | hl
      · have o := ok r hr
        subst e1 e2 e3
        exact Or.inr ⟨r.n, r.C, fun q hq => ⟨o.mem q hq, o.sep q hq⟩, o.inter⟩
      · exact Or.inl (line_sound _ _ _ hl)
  · obtain ⟨r, hr, e1, e2⟩ := h2 p hp
    have o := ok r hr
    obtain ⟨n, q⟩ := p
    simp only at e1 e2
    subst e1
    refine ⟨o.nz, r.ps L i, o.hps, r.j, o.hj, r.qs L, o.hqs, o.sep q e2, ?_, ?_⟩
    · rw [o.inter]; exact o.ext q e2
    · rw [o.inter]; exact o.two

/-! ## Interior pieces -/

/-- Evaluate a natural number before it is used. -/
def nf {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

@[simp] lemma nf_eq {α : Type} (n : ℕ) (f : ℕ → α) : nf n f = f n := by cases n <;> rfl

/-- Evaluate a whole number before it is used. -/
def zf {α : Type} (z : ℤ) (f : ℤ → α) : α :=
  match z with
  | Int.ofNat n => nf n fun m => f (Int.ofNat m)
  | Int.negSucc n => nf n fun m => f (Int.negSucc m)

@[simp] lemma zf_eq {α : Type} (z : ℤ) (f : ℤ → α) : zf z f = f z := by cases z <;> simp [zf]

/-- Evaluate a vector before it is used. -/
def vf {α : Type} (v : ZV) (f : ZV → α) : α :=
  zf v.1.1 fun a => zf v.1.2 fun b => zf v.2.1.1 fun c => zf v.2.1.2 fun d => zf v.2.2.1 fun e => zf v.2.2.2 fun g =>
    f ((a, b), (c, d), (e, g))

@[simp] lemma vf_eq {α : Type} (v : ZV) (f : ZV → α) : vf v f = f v := by simp [vf]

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

/-- The exact check of `Surrounded`. -/
def chkSur (L : List Body) (u : ZV) (i : ℕ) (cs : List Contact) : Bool :=
  (L.getD i []).all fun ps => ps.all fun a => ps.all fun b => ps.all fun c =>
    vf (zvCross (zvSub b a) (zvSub c a)) fun n =>
      decide (n = ((0, 0), (0, 0), (0, 0))) || ps.any (fun q => zpPos (zpSub (zvDot n q) (zvDot n a))) ||
      (decide (zvCross n u = ((0, 0), (0, 0), (0, 0))) &&
        L.all (fun B => B.all (fun qs => qs.all (fun q => zpNonneg (zpSub (zvDot n a) (zvDot n q)))))) ||
      (L.getD i []).any (fun qs => decide (qs ≠ ps) && qs.contains a && qs.contains b && qs.contains c) ||
      cs.any (fun p => decide (zvCross p.1 n = ((0, 0), (0, 0), (0, 0))) && zpPos (zvDot p.1 n) &&
        decide (zvDot n p.2 = zvDot n a))

theorem surrounded_of_chk {L : List Body} {u : ZV} {i : ℕ} {cs : List Contact} (h : chkSur L u i cs = true) :
    Surrounded L u i cs := by
  simp only [chkSur, vf_eq, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  intro ps hps a ha b hb c hc n hn hn0 hin
  have en : evV (zvCross (zvSub b a) (zvSub c a)) = n := by rw [evV_cross, evV_sub, evV_sub, hn]
  rcases h ps hps a ha b hb c hc with (((h0 | ⟨q, hq, hv⟩) | ⟨hu, hall⟩) | ⟨qs, hqs, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩) | ⟨p, hp, ⟨h1, h2⟩, h3⟩
  · rw [h0, evV_zero] at en; exact absurd en.symm hn0
  · have := ev_pos hv; rw [ev_sub, ← dot_ev, ← dot_ev, en] at this
    linarith [hin q hq]
  · refine Or.inl ⟨?_, fun B hB qs hqs q hq => ?_⟩
    · have := congrArg evV hu; rwa [evV_cross, evV_zero, en] at this
    · have := ev_nonneg (hall B hB qs hqs q hq); rw [ev_sub, ← dot_ev, ← dot_ev, en] at this; linarith
  · exact Or.inr (Or.inl ⟨qs, hqs, h1, h2, h3, h4⟩)
  · refine Or.inr (Or.inr ⟨p, hp, ?_, ?_, ?_⟩)
    · have := congrArg evV h1; rwa [evV_cross, evV_zero, en] at this
    · have := ev_pos h2; rwa [← dot_ev, en] at this
    · have := congrArg ev h3; rwa [← dot_ev, ← dot_ev, en] at this

/-- The exact check that body `i` is not `Surrounded`: the plane through the corners `a`, `b`, `c` of its part `ps` has
`ps` on its inner side, is not on the surface of the layer, holds no three such corners of another part and no listed
contact corner with a parallel normal. -/
def chkNotSur (L : List Body) (u : ZV) (i : ℕ) (cs : List Contact) (ps : List ZV) (a b c : ZV) : Bool :=
  (L.getD i []).contains ps && ps.contains a && ps.contains b && ps.contains c &&
  vf (zvCross (zvSub b a) (zvSub c a)) fun n =>
    zpPos (zvDot n n) && ps.all (fun q => zpNonneg (zpSub (zvDot n a) (zvDot n q))) &&
    (zpPos (zvDot (zvCross n u) (zvCross n u)) ||
      L.any (fun B => B.any (fun qs => qs.any (fun q => zpPos (zpSub (zvDot n q) (zvDot n a)))))) &&
    (L.getD i []).all (fun qs => decide (qs = ps) || !(qs.contains a && qs.contains b && qs.contains c)) &&
    cs.all (fun p => zpPos (zvDot (zvCross p.1 n) (zvCross p.1 n)) || zpNonneg (zpNeg (zvDot p.1 n)) ||
      zpPos (zpSub (zvDot n p.2) (zvDot n a)) || zpPos (zpSub (zvDot n a) (zvDot n p.2)))

lemma ne_zero_of_sq {w : ZV} (h : zpPos (zvDot w w) = true) : evV w ≠ 0 := by
  intro h0
  have := ev_pos h
  rw [← dot_ev, h0, dotProduct_zero] at this
  exact lt_irrefl _ this

theorem not_surrounded_of_chk {L : List Body} {u : ZV} {i : ℕ} {cs : List Contact} {ps : List ZV} {a b c : ZV}
    (h : chkNotSur L u i cs ps a b c = true) : ¬ Surrounded L u i cs := by
  simp only [chkNotSur, vf_eq, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.contains_iff_mem, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hps, ha⟩, hb⟩, hc⟩, ⟨⟨⟨hnn, hin⟩, hsurf⟩, hsib⟩, hcs⟩ := h
  intro hS
  have en : evV (zvCross (zvSub b a) (zvSub c a)) = (evV b - evV a) ⨯₃ (evV c - evV a) := by
    rw [evV_cross, evV_sub, evV_sub]
  have hn0 := ne_zero_of_sq hnn
  have hin' : ∀ q ∈ ps, evV (zvCross (zvSub b a) (zvSub c a)) ⬝ᵥ evV q ≤
      evV (zvCross (zvSub b a) (zvSub c a)) ⬝ᵥ evV a := fun q hq => by
    have := ev_nonneg (hin q hq); rw [ev_sub, ← dot_ev, ← dot_ev] at this; linarith
  rcases hS ps hps a ha b hb c hc _ en hn0 hin' with ⟨h1, h2⟩ | ⟨qs, hqs, hne, h1, h2, h3⟩ | ⟨p, hp, h1, h2, h3⟩
  · rcases hsurf with h | ⟨B, hB, qs, hqs, q, hq, hv⟩
    · exact ne_zero_of_sq h (by rw [evV_cross]; exact h1)
    · have := ev_pos hv; rw [ev_sub, ← dot_ev, ← dot_ev] at this
      linarith [h2 B hB qs hqs q hq]
  · rcases hsib qs hqs with h | h
    · exact hne h
    · have : (qs.contains a && qs.contains b && qs.contains c) = true := by
        simp only [Bool.and_eq_true, List.contains_iff_mem]; exact ⟨⟨h1, h2⟩, h3⟩
      rw [this] at h; exact Bool.noConfusion h
  · rcases hcs p hp with ((h | h) | h) | h
    · exact ne_zero_of_sq h (by rw [evV_cross]; exact h1)
    · have := ev_nonneg h; rw [ev_neg, ← dot_ev] at this; linarith
    · have := ev_pos h; rw [ev_sub, ← dot_ev, ← dot_ev] at this; linarith
    · have := ev_pos h; rw [ev_sub, ← dot_ev, ← dot_ev] at this; linarith

/-- The face `b` of body `i` lies on the surface of the layer: its normal is along `u`, its corners are corners of
body `i`, and the whole layer lies on its inner side. -/
def OnSurface (L : List Body) (u : ZV) (i : ℕ) (b : Face) : Prop :=
  evV b.1 ⨯₃ evV u = 0 ∧ (∀ q ∈ b.2, ∃ ps ∈ L.getD i [], q ∈ ps) ∧
    ∀ q ∈ b.2, ∀ B ∈ L, ∀ qs ∈ B, ∀ a ∈ qs, evV b.1 ⬝ᵥ evV a ≤ evV b.1 ⬝ᵥ evV q

/-- The exact check of `OnSurface`. -/
def chkOnSurface (L : List Body) (u : ZV) (i : ℕ) (b : Face) : Bool :=
  decide (zvCross b.1 u = ((0, 0), (0, 0), (0, 0))) && b.2.all (fun q => (L.getD i []).any (fun ps => ps.contains q)) &&
  b.2.all (fun q => L.all (fun B => B.all (fun qs => qs.all (fun a => zpNonneg (zpSub (zvDot b.1 q) (zvDot b.1 a))))))

theorem onSurface_of_chk {L : List Body} {u : ZV} {l : List (ℕ × Face)}
    (h : l.all (fun p => chkOnSurface L u p.1 p.2) = true) : ∀ p ∈ l, OnSurface L u p.1 p.2 := by
  intro p hp
  have h' := List.all_eq_true.mp h p hp
  simp only [chkOnSurface, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  refine ⟨?_, h2, fun q hq B hB qs hqs a ha => ?_⟩
  · have := congrArg evV h1; rwa [evV_cross, evV_zero] at this
  · have := ev_nonneg (h3 q hq B hB qs hqs a ha); rw [ev_sub, ← dot_ev, ← dot_ev] at this; linarith

end Rec066
