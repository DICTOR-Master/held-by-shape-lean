module

public import Rec066.Octet
public import Rec066.Geom

@[expose] public section

/-! The layer of Proposition 1 fills its slab: the translates of the octahedron `oc` and the tetrahedra `tu`, `td` by
`lv a b` cover the slab `-2 ≤ x + y + z ≤ 2` and have pairwise disjoint interiors (`octet_slab_tiling`). The solid of a
piece is the convex hull of its corners. Proof: the three forms `x + y - z`, `x - y + z`, `-x + y + z` are cut at the
values `4k - 2`; the three whole numbers `k` of a point name its piece (their sum is `0` for an octahedron, `1` and `-1`
for the two kinds of tetrahedron). -/

namespace Rec066.Octet

open DictoHeptahedraProof Rec066 Matrix Pointwise

/-- The solid of a piece: the convex hull of its corners. -/
def Piece.solid (P : Piece) : Set (Fin 3 → ℝ) := convexHull ℝ {x | ∃ q ∈ P.corners, x = evV q}

lemma corners_shift (t : ZV) (P : Piece) : (P.shift t).corners = P.corners.map (fun q => zvAdd q t) := by
  simp [Piece.corners, Piece.shift, Piece.side, Piece.surf, shiftF, List.map_flatMap, List.flatMap_map,
    List.flatMap_append]

lemma solid_shift (t : ZV) (P : Piece) (x : Fin 3 → ℝ) : x ∈ (P.shift t).solid ↔ x - evV t ∈ P.solid := by
  have e : {x | ∃ q ∈ (P.shift t).corners, x = evV q} = evV t +ᵥ {x | ∃ q ∈ P.corners, x = evV q} := by
    ext y
    simp only [corners_shift, List.mem_map, Set.mem_setOf_eq, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨q, ⟨q0, h0, rfl⟩, rfl⟩
      exact ⟨evV q0, ⟨q0, h0, rfl⟩, by rw [evV_add, add_comm]⟩
    · rintro ⟨_, ⟨q0, h0, rfl⟩, rfl⟩
      exact ⟨zvAdd q0 t, ⟨q0, h0, rfl⟩, by rw [evV_add, add_comm]⟩
  rw [Piece.solid, e, convexHull_vadd, Set.mem_vadd_set]
  simp only [Piece.solid, vadd_eq_add]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨_, h, by simp⟩

lemma interior_shift (t : ZV) (P : Piece) (x : Fin 3 → ℝ) (hx : x ∈ interior (P.shift t).solid) :
    x - evV t ∈ interior P.solid := by
  have hc : Continuous (fun y : Fin 3 → ℝ => y + evV t) := by fun_prop
  have ho : IsOpen ((fun y : Fin 3 → ℝ => y + evV t) ⁻¹' interior (P.shift t).solid) :=
    isOpen_interior.preimage hc
  have hm : x - evV t ∈ (fun y : Fin 3 → ℝ => y + evV t) ⁻¹' interior (P.shift t).solid := by
    simpa using hx
  refine interior_maximal ?_ ho hm
  intro z hz
  have := interior_subset hz
  rw [solid_shift] at this
  simpa using this

/-- The octahedron `oc` in coordinates. -/
def InOc (x : Fin 3 → ℝ) : Prop :=
  x 0 + x 1 + x 2 ≤ 2 ∧ -2 ≤ x 0 + x 1 + x 2 ∧ x 0 + x 1 - x 2 ≤ 2 ∧ -2 ≤ x 0 + x 1 - x 2 ∧
    x 0 - x 1 + x 2 ≤ 2 ∧ -2 ≤ x 0 - x 1 + x 2 ∧ -x 0 + x 1 + x 2 ≤ 2 ∧ -2 ≤ -x 0 + x 1 + x 2

/-- The tetrahedron `tu` in coordinates. -/
def InTu (x : Fin 3 → ℝ) : Prop :=
  x 0 + x 1 + x 2 ≤ 2 ∧ 2 ≤ x 0 + x 1 - x 2 ∧ -2 ≤ x 0 - x 1 + x 2 ∧ -2 ≤ -x 0 + x 1 + x 2

/-- The tetrahedron `td` in coordinates. -/
def InTd (x : Fin 3 → ℝ) : Prop :=
  -2 ≤ x 0 + x 1 + x 2 ∧ x 0 + x 1 - x 2 ≤ -2 ∧ x 0 - x 1 + x 2 ≤ 2 ∧ -x 0 + x 1 + x 2 ≤ 2

/-- A whole-number corner in real coordinates. -/
lemma evV_int (q : ZV) (h : q.1.2 = 0 ∧ q.2.1.2 = 0 ∧ q.2.2.2 = 0) :
    evV q 0 = q.1.1 ∧ evV q 1 = q.2.1.1 ∧ evV q 2 = q.2.2.1 := by
  obtain ⟨h0, h1, h2⟩ := h
  simp [evV, ev, h0, h1, h2]

lemma mem_of_int (q : ZV) (a b c : ℤ) (h : q = ((a, 0), (b, 0), (c, 0))) : evV q = ![(a : ℝ), b, c] := by
  subst h; funext i; fin_cases i <;> simp [evV, ev]

lemma oc_sub : oc.solid ⊆ {x | InOc x} := by
  refine convexHull_min ?_ ?_
  · have h : ∀ q ∈ oc.corners, q.1.2 = 0 ∧ q.2.1.2 = 0 ∧ q.2.2.2 = 0 ∧ q.1.1 + q.2.1.1 + q.2.2.1 ≤ 2 ∧
        -2 ≤ q.1.1 + q.2.1.1 + q.2.2.1 ∧ q.1.1 + q.2.1.1 - q.2.2.1 ≤ 2 ∧ -2 ≤ q.1.1 + q.2.1.1 - q.2.2.1 ∧
        q.1.1 - q.2.1.1 + q.2.2.1 ≤ 2 ∧ -2 ≤ q.1.1 - q.2.1.1 + q.2.2.1 ∧ -q.1.1 + q.2.1.1 + q.2.2.1 ≤ 2 ∧
        -2 ≤ -q.1.1 + q.2.1.1 + q.2.2.1 := by decide
    rintro x ⟨q, hq, rfl⟩
    obtain ⟨z0, z1, z2, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h q hq
    obtain ⟨e0, e1, e2⟩ := evV_int q ⟨z0, z1, z2⟩
    simp only [Set.mem_setOf_eq, InOc, e0, e1, e2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4,
      by exact_mod_cast h5, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8⟩
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, InOc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := hx
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hy
    have hb' : b = 1 - a := by linarith
    subst hb'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma tu_sub : tu.solid ⊆ {x | InTu x} := by
  refine convexHull_min ?_ ?_
  · have h : ∀ q ∈ tu.corners, q.1.2 = 0 ∧ q.2.1.2 = 0 ∧ q.2.2.2 = 0 ∧ q.1.1 + q.2.1.1 + q.2.2.1 ≤ 2 ∧
        2 ≤ q.1.1 + q.2.1.1 - q.2.2.1 ∧ -2 ≤ q.1.1 - q.2.1.1 + q.2.2.1 ∧ -2 ≤ -q.1.1 + q.2.1.1 + q.2.2.1 := by
      decide
    rintro x ⟨q, hq, rfl⟩
    obtain ⟨z0, z1, z2, h1, h2, h3, h4⟩ := h q hq
    obtain ⟨e0, e1, e2⟩ := evV_int q ⟨z0, z1, z2⟩
    simp only [Set.mem_setOf_eq, InTu, e0, e1, e2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, InTu, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    obtain ⟨x1, x2, x3, x4⟩ := hx
    obtain ⟨y1, y2, y3, y4⟩ := hy
    have hb' : b = 1 - a := by linarith
    subst hb'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma td_sub : td.solid ⊆ {x | InTd x} := by
  refine convexHull_min ?_ ?_
  · have h : ∀ q ∈ td.corners, q.1.2 = 0 ∧ q.2.1.2 = 0 ∧ q.2.2.2 = 0 ∧ -2 ≤ q.1.1 + q.2.1.1 + q.2.2.1 ∧
        q.1.1 + q.2.1.1 - q.2.2.1 ≤ -2 ∧ q.1.1 - q.2.1.1 + q.2.2.1 ≤ 2 ∧ -q.1.1 + q.2.1.1 + q.2.2.1 ≤ 2 := by
      decide
    rintro x ⟨q, hq, rfl⟩
    obtain ⟨z0, z1, z2, h1, h2, h3, h4⟩ := h q hq
    obtain ⟨e0, e1, e2⟩ := evV_int q ⟨z0, z1, z2⟩
    simp only [Set.mem_setOf_eq, InTd, e0, e1, e2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, InTd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    obtain ⟨x1, x2, x3, x4⟩ := hx
    obtain ⟨y1, y2, y3, y4⟩ := hy
    have hb' : b = 1 - a := by linarith
    subst hb'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- A corner of a piece, given by whole numbers, lies in its solid. -/
lemma corner_mem (P : Piece) (a b c : ℤ) (h : ((a, 0), (b, 0), (c, 0)) ∈ P.corners) :
    ![(a : ℝ), b, c] ∈ P.solid :=
  subset_convexHull ℝ _ ⟨_, h, (mem_of_int _ a b c rfl).symm⟩

lemma comb {S : Set (Fin 3 → ℝ)} (hc : Convex ℝ S) {n : ℕ} (w : Fin n → ℝ) (p : Fin n → Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hp : ∀ i, p i ∈ S) : ∑ i, w i • p i ∈ S :=
  hc.sum_mem (fun i _ => hw i) hs (fun i _ => hp i)

lemma tu_sup (x : Fin 3 → ℝ) (h : InTu x) : x ∈ tu.solid := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : x = ∑ i : Fin 4, ![(x 0 - x 1 + x 2 + 2) / 4, (-x 0 + x 1 + x 2 + 2) / 4, (2 - (x 0 + x 1 + x 2)) / 4,
      (x 0 + x 1 - x 2 - 2) / 4] i • ![![((2 : ℤ) : ℝ), (0 : ℤ), (0 : ℤ)], ![((0 : ℤ) : ℝ), (2 : ℤ), (0 : ℤ)],
      ![((0 : ℤ) : ℝ), (0 : ℤ), (-2 : ℤ)], ![((2 : ℤ) : ℝ), (2 : ℤ), (-2 : ℤ)]] i := by
    funext i; fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  rw [e]
  refine comb (convex_convexHull ℝ _) _ _ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_four]; ring
  · intro i; fin_cases i
    · exact corner_mem tu 2 0 0 (by decide)
    · exact corner_mem tu 0 2 0 (by decide)
    · exact corner_mem tu 0 0 (-2) (by decide)
    · exact corner_mem tu 2 2 (-2) (by decide)

lemma td_sup (x : Fin 3 → ℝ) (h : InTd x) : x ∈ td.solid := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : x = ∑ i : Fin 4, ![(2 - (x 0 - x 1 + x 2)) / 4, (2 - (-x 0 + x 1 + x 2)) / 4, (2 + (x 0 + x 1 + x 2)) / 4,
      (-2 - (x 0 + x 1 - x 2)) / 4] i • ![![((-2 : ℤ) : ℝ), (0 : ℤ), (0 : ℤ)], ![((0 : ℤ) : ℝ), (-2 : ℤ), (0 : ℤ)],
      ![((0 : ℤ) : ℝ), (0 : ℤ), (2 : ℤ)], ![((-2 : ℤ) : ℝ), (-2 : ℤ), (2 : ℤ)]] i := by
    funext i; fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  rw [e]
  refine comb (convex_convexHull ℝ _) _ _ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_four]; ring
  · intro i; fin_cases i
    · exact corner_mem td (-2) 0 0 (by decide)
    · exact corner_mem td 0 (-2) 0 (by decide)
    · exact corner_mem td 0 0 2 (by decide)
    · exact corner_mem td (-2) (-2) 2 (by decide)

lemma oc_sup (x : Fin 3 → ℝ) (h : InOc x) : x ∈ oc.solid := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have p0 : 0 ≤ max (x 0) 0 := le_max_right _ _
  have p1 : 0 ≤ max (x 1) 0 := le_max_right _ _
  have p2 : 0 ≤ max (x 2) 0 := le_max_right _ _
  have m0 : 0 ≤ max (-x 0) 0 := le_max_right _ _
  have m1 : 0 ≤ max (-x 1) 0 := le_max_right _ _
  have m2 : 0 ≤ max (-x 2) 0 := le_max_right _ _
  have d0 : max (x 0) 0 - max (-x 0) 0 = x 0 := by
    rcases le_total 0 (x 0) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have d1 : max (x 1) 0 - max (-x 1) 0 = x 1 := by
    rcases le_total 0 (x 1) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have d2 : max (x 2) 0 - max (-x 2) 0 = x 2 := by
    rcases le_total 0 (x 2) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hr : max (x 0) 0 + max (-x 0) 0 + max (x 1) 0 + max (-x 1) 0 + max (x 2) 0 + max (-x 2) 0 ≤ 2 := by
    rcases le_total 0 (x 0) with a0 | a0 <;> rcases le_total 0 (x 1) with a1 | a1 <;>
      rcases le_total 0 (x 2) with a2 | a2 <;>
      simp only [max_eq_left, max_eq_right, a0, a1, a2, neg_nonneg, neg_nonpos, Left.neg_nonpos_iff,
        Left.nonneg_neg_iff] <;> linarith
  generalize max (x 0) 0 = P0 at *
  generalize max (x 1) 0 = P1 at *
  generalize max (x 2) 0 = P2 at *
  generalize max (-x 0) 0 = M0 at *
  generalize max (-x 1) 0 = M1 at *
  generalize max (-x 2) 0 = M2 at *
  have e : x = ∑ i : Fin 6, ![P0 / 2 + (2 - (P0 + M0 + P1 + M1 + P2 + M2)) / 12,
      M0 / 2 + (2 - (P0 + M0 + P1 + M1 + P2 + M2)) / 12, P1 / 2 + (2 - (P0 + M0 + P1 + M1 + P2 + M2)) / 12,
      M1 / 2 + (2 - (P0 + M0 + P1 + M1 + P2 + M2)) / 12, P2 / 2 + (2 - (P0 + M0 + P1 + M1 + P2 + M2)) / 12,
      M2 / 2 + (2 - (P0 + M0 + P1 + M1 + P2 + M2)) / 12] i •
      ![![((2 : ℤ) : ℝ), (0 : ℤ), (0 : ℤ)], ![((-2 : ℤ) : ℝ), (0 : ℤ), (0 : ℤ)], ![((0 : ℤ) : ℝ), (2 : ℤ), (0 : ℤ)],
        ![((0 : ℤ) : ℝ), (-2 : ℤ), (0 : ℤ)], ![((0 : ℤ) : ℝ), (0 : ℤ), (2 : ℤ)], ![((0 : ℤ) : ℝ), (0 : ℤ), (-2 : ℤ)]] i := by
    funext i; fin_cases i <;> simp [Fin.sum_univ_six] <;> linarith
  rw [e]
  refine comb (convex_convexHull ℝ _) _ _ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_six]; ring
  · intro i; fin_cases i
    · exact corner_mem oc 2 0 0 (by decide)
    · exact corner_mem oc (-2) 0 0 (by decide)
    · exact corner_mem oc 0 2 0 (by decide)
    · exact corner_mem oc 0 (-2) 0 (by decide)
    · exact corner_mem oc 0 0 2 (by decide)
    · exact corner_mem oc 0 0 (-2) (by decide)

lemma lv0 (a b : ℤ) : evV (lv a b) 0 = 2 * a := by simp [lv, evV, ev]
lemma lv1 (a b : ℤ) : evV (lv a b) 1 = 2 * b - 2 * a := by simp [lv, evV, ev]
lemma lv2 (a b : ℤ) : evV (lv a b) 2 = -(2 * b) := by simp [lv, evV, ev]
lemma s111_dot (x : Fin 3 → ℝ) : evV s111 ⬝ᵥ x = x 0 + x 1 + x 2 := by
  simp [s111, evV, ev, dotProduct, Fin.sum_univ_three]

/-- Strictness in the interior, in coordinates. -/
lemma strict {S : Set (Fin 3 → ℝ)} (a b c d : ℝ) (ha : a ≠ 0) (h : ∀ x ∈ S, a * x 0 + b * x 1 + c * x 2 ≤ d) :
    ∀ x ∈ interior S, a * x 0 + b * x 1 + c * x 2 < d := by
  have hf : (![a, b, c] : Fin 3 → ℝ) ≠ 0 := fun h0 => ha (by simpa using congrFun h0 0)
  intro x hx
  have := interior_lt hf (c := d) (fun y hy => by
    simpa [dotProduct, Fin.sum_univ_three] using h y hy) x hx
  simpa [dotProduct, Fin.sum_univ_three] using this

/-- The three whole numbers of a point in the interior of a piece of the layer. -/
lemma key {P : Piece} (hP : P ∈ cell) (a b : ℤ) (x : Fin 3 → ℝ) (hx : x ∈ interior (P.shift (lv a b)).solid) :
    ∃ s : ℤ, (s = 0 ∧ P = oc ∨ s = 1 ∧ P = tu ∨ s = -1 ∧ P = td) ∧
      4 * ((b : ℝ) + s) - 2 < x 0 + x 1 - x 2 ∧ x 0 + x 1 - x 2 < 4 * ((b : ℝ) + s) + 2 ∧
      4 * ((a : ℝ) - b) - 2 < x 0 - x 1 + x 2 ∧ x 0 - x 1 + x 2 < 4 * ((a : ℝ) - b) + 2 ∧
      -4 * (a : ℝ) - 2 < -x 0 + x 1 + x 2 ∧ -x 0 + x 1 + x 2 < -4 * (a : ℝ) + 2 := by
  have hy := interior_shift _ _ _ hx
  generalize hyd : x - evV (lv a b) = y at hy
  have y0 : y 0 = x 0 - 2 * a := by rw [← hyd, Pi.sub_apply, lv0]
  have y1 : y 1 = x 1 - (2 * b - 2 * a) := by rw [← hyd, Pi.sub_apply, lv1]
  have y2 : y 2 = x 2 + 2 * b := by rw [← hyd, Pi.sub_apply, lv2]; ring
  simp only [cell, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · refine ⟨0, Or.inl ⟨rfl, rfl⟩, ?_⟩
    have g3 := strict 1 1 (-1) 2 one_ne_zero (fun z hz => by have := oc_sub hz; simp only [Set.mem_setOf_eq, InOc] at this; linarith [this.2.2.1]) y hy
    have g4 := strict (-1) (-1) 1 2 (by norm_num) (fun z hz => by have := oc_sub hz; simp only [Set.mem_setOf_eq, InOc] at this; linarith [this.2.2.2.1]) y hy
    have g5 := strict 1 (-1) 1 2 one_ne_zero (fun z hz => by have := oc_sub hz; simp only [Set.mem_setOf_eq, InOc] at this; linarith [this.2.2.2.2.1]) y hy
    have g6 := strict (-1) 1 (-1) 2 (by norm_num) (fun z hz => by have := oc_sub hz; simp only [Set.mem_setOf_eq, InOc] at this; linarith [this.2.2.2.2.2.1]) y hy
    have g7 := strict (-1) 1 1 2 (by norm_num) (fun z hz => by have := oc_sub hz; simp only [Set.mem_setOf_eq, InOc] at this; linarith [this.2.2.2.2.2.2.1]) y hy
    have g8 := strict 1 (-1) (-1) 2 one_ne_zero (fun z hz => by have := oc_sub hz; simp only [Set.mem_setOf_eq, InOc] at this; linarith [this.2.2.2.2.2.2.2]) y hy
    rw [y0, y1, y2] at g3 g4 g5 g6 g7 g8
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    have g1 := strict 1 1 1 2 one_ne_zero (fun z hz => by have := tu_sub hz; simp only [Set.mem_setOf_eq, InTu] at this; linarith [this.1]) y hy
    have g2 := strict (-1) (-1) 1 (-2) (by norm_num) (fun z hz => by have := tu_sub hz; simp only [Set.mem_setOf_eq, InTu] at this; linarith [this.2.1]) y hy
    have g3 := strict (-1) 1 (-1) 2 (by norm_num) (fun z hz => by have := tu_sub hz; simp only [Set.mem_setOf_eq, InTu] at this; linarith [this.2.2.1]) y hy
    have g4 := strict 1 (-1) (-1) 2 one_ne_zero (fun z hz => by have := tu_sub hz; simp only [Set.mem_setOf_eq, InTu] at this; linarith [this.2.2.2]) y hy
    rw [y0, y1, y2] at g1 g2 g3 g4
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨-1, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    have g1 := strict (-1) (-1) (-1) 2 (by norm_num) (fun z hz => by have := td_sub hz; simp only [Set.mem_setOf_eq, InTd] at this; linarith [this.1]) y hy
    have g2 := strict 1 1 (-1) (-2) one_ne_zero (fun z hz => by have := td_sub hz; simp only [Set.mem_setOf_eq, InTd] at this; linarith [this.2.1]) y hy
    have g3 := strict 1 (-1) 1 2 one_ne_zero (fun z hz => by have := td_sub hz; simp only [Set.mem_setOf_eq, InTd] at this; linarith [this.2.2.1]) y hy
    have g4 := strict (-1) 1 1 2 (by norm_num) (fun z hz => by have := td_sub hz; simp only [Set.mem_setOf_eq, InTd] at this; linarith [this.2.2.2]) y hy
    rw [y0, y1, y2] at g1 g2 g3 g4
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The layer of Proposition 1 fills its slab without overlap: a point lies between the planes `x + y + z = ±2`
exactly when it lies in the solid of a piece of the layer (a translate by `lv a b` of the octahedron or of one of the
two tetrahedra), and two pieces whose interiors meet are the same piece. -/
theorem octet_slab_tiling :
    (∀ x : Fin 3 → ℝ, (-2 ≤ evV s111 ⬝ᵥ x ∧ evV s111 ⬝ᵥ x ≤ 2) ↔
      ∃ P ∈ cell, ∃ a b : ℤ, x ∈ (P.shift (lv a b)).solid) ∧
    ∀ P ∈ cell, ∀ Q ∈ cell, ∀ a b a' b' : ℤ,
      (interior (P.shift (lv a b)).solid ∩ interior (Q.shift (lv a' b')).solid).Nonempty →
        P = Q ∧ a = a' ∧ b = b' := by
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · rw [s111_dot]
    rintro ⟨hl, hu⟩
    have f1 := Int.floor_le ((x 0 + x 1 - x 2 + 2) / 4)
    have f1' := Int.lt_floor_add_one ((x 0 + x 1 - x 2 + 2) / 4)
    have f2 := Int.floor_le ((x 0 - x 1 + x 2 + 2) / 4)
    have f2' := Int.lt_floor_add_one ((x 0 - x 1 + x 2 + 2) / 4)
    have f3 := Int.floor_le ((-x 0 + x 1 + x 2 + 2) / 4)
    have f3' := Int.lt_floor_add_one ((-x 0 + x 1 + x 2 + 2) / 4)
    generalize ⌊(x 0 + x 1 - x 2 + 2) / 4⌋ = k1 at *
    generalize ⌊(x 0 - x 1 + x 2 + 2) / 4⌋ = k2 at *
    generalize ⌊(-x 0 + x 1 + x 2 + 2) / 4⌋ = k3 at *
    have su : ((k1 + k2 + k3 : ℤ) : ℝ) < 3 := by push_cast; linarith
    have sl : (-2 : ℝ) < ((k1 + k2 + k3 : ℤ) : ℝ) := by push_cast; linarith
    have su' : k1 + k2 + k3 < 3 := by exact_mod_cast su
    have sl' : -2 < k1 + k2 + k3 := by exact_mod_cast sl
    have hc : k2 = -k1 - k3 - 1 ∨ k2 = -k1 - k3 ∨ k2 = -k1 - k3 + 1 ∨ k2 = -k1 - k3 + 2 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · refine ⟨td, by simp [cell], -k3, k1 + 1, ?_⟩
      rw [solid_shift]; apply td_sup
      simp only [InTd, Pi.sub_apply, lv0, lv1, lv2]
      push_cast at f2 f2' ⊢
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨oc, by simp [cell], -k3, k1, ?_⟩
      rw [solid_shift]; apply oc_sup
      simp only [InOc, Pi.sub_apply, lv0, lv1, lv2]
      push_cast at f2 f2' ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨tu, by simp [cell], -k3, k1 - 1, ?_⟩
      rw [solid_shift]; apply tu_sup
      simp only [InTu, Pi.sub_apply, lv0, lv1, lv2]
      push_cast at f2 f2' ⊢
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨tu, by simp [cell], 1 - k3, k1 - 1, ?_⟩
      rw [solid_shift]; apply tu_sup
      simp only [InTu, Pi.sub_apply, lv0, lv1, lv2]
      push_cast at f2 f2' ⊢
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨P, hP, a, b, hx⟩
    rw [solid_shift] at hx
    rw [s111_dot]
    generalize hyd : x - evV (lv a b) = y at hx
    have y0 : y 0 = x 0 - 2 * a := by rw [← hyd, Pi.sub_apply, lv0]
    have y1 : y 1 = x 1 - (2 * b - 2 * a) := by rw [← hyd, Pi.sub_apply, lv1]
    have y2 : y 2 = x 2 + 2 * b := by rw [← hyd, Pi.sub_apply, lv2]; ring
    simp only [cell, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · have := oc_sub hx
      simp only [Set.mem_setOf_eq, InOc, y0, y1, y2] at this
      constructor <;> linarith [this.1, this.2.1]
    · have := tu_sub hx
      simp only [Set.mem_setOf_eq, InTu, y0, y1, y2] at this
      obtain ⟨t1, t2, t3, t4⟩ := this
      constructor <;> linarith
    · have := td_sub hx
      simp only [Set.mem_setOf_eq, InTd, y0, y1, y2] at this
      obtain ⟨t1, t2, t3, t4⟩ := this
      constructor <;> linarith
  · rintro P hP Q hQ a b a' b' ⟨x, hx1, hx2⟩
    obtain ⟨s, hs, p1, p2, p3, p4, p5, p6⟩ := key hP a b x hx1
    obtain ⟨s', hs', q1, q2, q3, q4, q5, q6⟩ := key hQ a' b' x hx2
    have ea : a = a' := by
      have u1 : (a : ℝ) < a' + 1 := by linarith
      have u2 : (a' : ℝ) < a + 1 := by linarith
      have v1 : a < a' + 1 := by exact_mod_cast u1
      have v2 : a' < a + 1 := by exact_mod_cast u2
      omega
    subst ea
    have eb : b = b' := by
      have u1 : (b : ℝ) < b' + 1 := by linarith
      have u2 : (b' : ℝ) < b + 1 := by linarith
      have v1 : b < b' + 1 := by exact_mod_cast u1
      have v2 : b' < b + 1 := by exact_mod_cast u2
      omega
    subst eb
    have es : s = s' := by
      have u1 : (s : ℝ) < s' + 1 := by linarith
      have u2 : (s' : ℝ) < s + 1 := by linarith
      have v1 : s < s' + 1 := by exact_mod_cast u1
      have v2 : s' < s + 1 := by exact_mod_cast u2
      omega
    subst es
    refine ⟨?_, rfl, rfl⟩
    rcases hs with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ <;> rcases hs' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      first | rfl | omega

end Rec066.Octet
