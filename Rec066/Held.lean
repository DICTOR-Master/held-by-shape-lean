module

public import Rec066.Geom

@[expose] public section

/-! Beyond the first-order test: a locked piece cannot make any small rigid motion.

`Held Ks Ns`: there is `ε > 0` such that every rigid motion `x ↦ A x + t` (`Aᵀ A = 1`) other than the identity, with
every entry of `A − 1` and of `t` below `ε` in absolute value, carries the interior of one of the parts `Ks` of the
piece onto a set that meets the interior of one of the fixed neighbours `Ns`.

`held_of_locked`: a piece whose contact corners admit only the zero first-order motion, each corner lying on a face
contact (`Touch`), is `Held`. Proof: the largest first-order penetration over the contact corners is at least
`δ (‖v‖ + ‖ω‖)` (compactness of the unit sphere); a rigid motion differs from its first-order part `(v, ω)` by a term of
second order (`A − 1 = S − ½ (A − 1)ᵀ (A − 1)`, `S` the skew part), so near the contact corner a point of the contact
polygon, inside the neighbour's face, is carried strictly across the contact plane, into the neighbour. -/

open Matrix

namespace Rec066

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

/-! ## Bounds in the largest-coordinate norm -/

lemma abs_le_norm (u : Fin 3 → ℝ) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm u i

lemma norm_le_of {u : Fin 3 → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |u i| ≤ c) : ‖u‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).mpr (fun i => by simpa [Real.norm_eq_abs] using h i)

lemma dot_le (u w : Fin 3 → ℝ) : |u ⬝ᵥ w| ≤ 3 * ‖u‖ * ‖w‖ := by
  have h := fun i => mul_le_mul (abs_le_norm u i) (abs_le_norm w i) (abs_nonneg _) (norm_nonneg _)
  simp only [dotProduct, Fin.sum_univ_three]
  calc |u 0 * w 0 + u 1 * w 1 + u 2 * w 2| ≤ |u 0 * w 0| + |u 1 * w 1| + |u 2 * w 2| := abs_add_three _ _ _
    _ = |u 0| * |w 0| + |u 1| * |w 1| + |u 2| * |w 2| := by simp only [abs_mul]
    _ ≤ 3 * ‖u‖ * ‖w‖ := by linarith [h 0, h 1, h 2]

lemma abs_sub_mul_le {a b c d U W : ℝ} (ha : |a| ≤ U) (hb : |b| ≤ W) (hc : |c| ≤ U) (hd : |d| ≤ W) :
    |a * b - c * d| ≤ 2 * U * W := by
  have hU : 0 ≤ U := (abs_nonneg a).trans ha
  have h1 := mul_le_mul ha hb (abs_nonneg _) hU
  have h2 := mul_le_mul hc hd (abs_nonneg _) hU
  calc |a * b - c * d| ≤ |a * b| + |c * d| := abs_sub _ _
    _ = |a| * |b| + |c| * |d| := by simp only [abs_mul]
    _ ≤ 2 * U * W := by linarith

lemma cross_le (u w : Fin 3 → ℝ) : ‖u ⨯₃ w‖ ≤ 2 * ‖u‖ * ‖w‖ := by
  refine norm_le_of (by positivity) (fun i => ?_)
  fin_cases i <;> simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    exact abs_sub_mul_le (abs_le_norm _ _) (abs_le_norm _ _) (abs_le_norm _ _) (abs_le_norm _ _)

lemma mulVec_le (E : Matrix (Fin 3) (Fin 3) ℝ) {m : ℝ} (hm : ∀ i j, |E i j| ≤ m) (y : Fin 3 → ℝ) :
    ‖E *ᵥ y‖ ≤ 3 * m * ‖y‖ := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0)
  refine norm_le_of (by positivity) (fun i => ?_)
  have h := fun k => mul_le_mul (hm i k) (abs_le_norm y k) (abs_nonneg _) hm0
  simp only [mulVec, dotProduct, Fin.sum_univ_three]
  calc |E i 0 * y 0 + E i 1 * y 1 + E i 2 * y 2| ≤ |E i 0 * y 0| + |E i 1 * y 1| + |E i 2 * y 2| := abs_add_three _ _ _
    _ = |E i 0| * |y 0| + |E i 1| * |y 1| + |E i 2| * |y 2| := by simp only [abs_mul]
    _ ≤ 3 * m * ‖y‖ := by linarith [h 0, h 1, h 2]

/-! ## A rigid motion and its first-order part -/

/-- The turning vector of the skew part of `A`. -/
noncomputable def ax (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := ![(A 2 1 - A 1 2) / 2, (A 0 2 - A 2 0) / 2, (A 1 0 - A 0 1) / 2]

lemma orth {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) (i j : Fin 3) :
    A 0 i * A 0 j + A 1 i * A 1 j + A 2 i * A 2 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have := congrFun (congrFun hA i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using this

/-- `A y − y` across `n`: the first-order part and a term of second order. -/
lemma rigid_split {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) (y n : Fin 3 → ℝ) :
    (A *ᵥ y - y) ⬝ᵥ n = (ax A ⨯₃ y) ⬝ᵥ n - (1 / 2) * ((A *ᵥ y - y) ⬝ᵥ (A *ᵥ n - n)) := by
  have o00 := orth hA 0 0
  have o01 := orth hA 0 1
  have o02 := orth hA 0 2
  have o10 := orth hA 1 0
  have o11 := orth hA 1 1
  have o12 := orth hA 1 2
  have o20 := orth hA 2 0
  have o21 := orth hA 2 1
  have o22 := orth hA 2 2
  simp only [Matrix.one_apply_eq, ne_eq, not_false_eq_true, Matrix.one_apply_ne, Fin.reduceEq, Fin.isValue] at o00 o01 o02 o10 o11 o12 o20 o21 o22
  simp only [mulVec, dotProduct, Fin.sum_univ_three, cross_apply, ax, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (1 / 2) * (y 0 * n 0 * o00 + y 0 * n 1 * o01 + y 0 * n 2 * o02 + y 1 * n 0 * o10 +
    y 1 * n 1 * o11 + y 1 * n 2 * o12 + y 2 * n 0 * o20 + y 2 * n 1 * o21 + y 2 * n 2 * o22)

/-- The entries of `A − 1`: the skew part and a term of second order. -/
lemma entry_split {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) (i j : Fin 3) :
    A i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = (A i j - A j i) / 2 -
      (1 / 2) * ((A 0 i - (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 i) * (A 0 j - (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 j) +
        (A 1 i - (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 i) * (A 1 j - (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 j) +
        (A 2 i - (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 i) * (A 2 j - (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 j)) := by
  have o := orth hA i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] at o ⊢ <;> linear_combination (1 / 2) * o

lemma skew_le (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : |(A i j - A j i) / 2| ≤ ‖ax A‖ := by
  have h0 := abs_le_norm (ax A) 0
  have h1 := abs_le_norm (ax A) 1
  have h2 := abs_le_norm (ax A) 2
  simp only [ax, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h0 h1 h2
  have g0 : |(A 1 2 - A 2 1) / 2| = |(A 2 1 - A 1 2) / 2| := by rw [← abs_neg]; congr 1; ring
  have g1 : |(A 2 0 - A 0 2) / 2| = |(A 0 2 - A 2 0) / 2| := by rw [← abs_neg]; congr 1; ring
  have g2 : |(A 0 1 - A 1 0) / 2| = |(A 1 0 - A 0 1) / 2| := by rw [← abs_neg]; congr 1; ring
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sub_self, zero_div, abs_zero, norm_nonneg] <;>
    first | exact h0 | exact h1 | exact h2 | (rw [g0]; exact h0) | (rw [g1]; exact h1) | (rw [g2]; exact h2)

/-! ## Points of the contact polygon strictly inside the neighbour's face -/

lemma strict_point {Kc : Set (Fin 3 → ℝ)} (hK : Convex ℝ Kc) {q : Fin 3 → ℝ} (hq : q ∈ Kc) :
    ∀ fs : List ((Fin 3 → ℝ) × ℝ), (∀ f ∈ fs, (∀ x ∈ Kc, 0 ≤ f.1 ⬝ᵥ x + f.2) ∧ ∃ c ∈ Kc, 0 < f.1 ⬝ᵥ c + f.2) →
      ∀ ρ > 0, ∃ p ∈ Kc, ‖p - q‖ < ρ ∧ ∀ f ∈ fs, 0 < f.1 ⬝ᵥ p + f.2
  | [], _, ρ, hρ => ⟨q, hq, by simpa using hρ, by simp⟩
  | f :: fs, h, ρ, hρ => by
    obtain ⟨p', hp', hd, hpos⟩ := strict_point hK hq fs (fun g hg => h g (by simp [hg])) (ρ / 2) (by linarith)
    obtain ⟨hf0, c, hc, hfc⟩ := h f (by simp)
    set τ := min (1 / 2) (ρ / (2 * (‖c - p'‖ + 1))) with hτ
    have hn : 0 ≤ ‖c - p'‖ := norm_nonneg _
    have τ0 : 0 < τ := lt_min (by norm_num) (by positivity)
    have τ1 : τ ≤ 1 / 2 := min_le_left _ _
    have τ2 : τ * ‖c - p'‖ < ρ / 2 := by
      have : τ ≤ ρ / (2 * (‖c - p'‖ + 1)) := min_le_right _ _
      calc τ * ‖c - p'‖ ≤ ρ / (2 * (‖c - p'‖ + 1)) * ‖c - p'‖ := mul_le_mul_of_nonneg_right this hn
        _ = ρ / 2 * (‖c - p'‖ / (‖c - p'‖ + 1)) := by field_simp
        _ < ρ / 2 * 1 := by
          apply mul_lt_mul_of_pos_left _ (by linarith)
          rw [div_lt_one (by linarith)]; linarith
        _ = ρ / 2 := mul_one _
    refine ⟨p' + τ • (c - p'), hK.add_smul_sub_mem hp' hc ⟨τ0.le, by linarith⟩, ?_, ?_⟩
    · calc ‖p' + τ • (c - p') - q‖ = ‖(p' - q) + τ • (c - p')‖ := by congr 1; abel
        _ ≤ ‖p' - q‖ + ‖τ • (c - p')‖ := norm_add_le _ _
        _ = ‖p' - q‖ + τ * ‖c - p'‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos τ0]
        _ < ρ := by linarith
    · intro g hg
      have e : g.1 ⬝ᵥ (p' + τ • (c - p')) + g.2 = (1 - τ) * (g.1 ⬝ᵥ p' + g.2) + τ * (g.1 ⬝ᵥ c + g.2) := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]; ring
      rw [e]
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · have := hf0 p' hp'
        nlinarith [mul_pos τ0 hfc, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ) this]
      · have h1 := hpos g hg
        have h2 := (h g (by simp [hg])).1 c hc
        nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - τ) h1, mul_nonneg τ0.le h2]

lemma disc_nonneg (p : Fin 3 → ℝ) : ∀ fs : List ((Fin 3 → ℝ) × ℝ), (∀ f ∈ fs, 0 < f.1 ⬝ᵥ p + f.2) →
    ∃ ρ > 0, ∀ y : Fin 3 → ℝ, ‖y - p‖ < ρ → ∀ f ∈ fs, 0 ≤ f.1 ⬝ᵥ y + f.2
  | [], _ => ⟨1, one_pos, by simp⟩
  | f :: fs, h => by
    obtain ⟨ρ', hρ', hd⟩ := disc_nonneg p fs (fun g hg => h g (by simp [hg]))
    have hf := h f (by simp)
    have hn : 0 ≤ ‖f.1‖ := norm_nonneg _
    refine ⟨min ρ' ((f.1 ⬝ᵥ p + f.2) / (3 * ‖f.1‖ + 1)), lt_min hρ' (by positivity), fun y hy g hg => ?_⟩
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · have hy' : ‖y - p‖ < (g.1 ⬝ᵥ p + g.2) / (3 * ‖g.1‖ + 1) := lt_of_lt_of_le hy (min_le_right _ _)
      have e : g.1 ⬝ᵥ y + g.2 = (g.1 ⬝ᵥ p + g.2) + g.1 ⬝ᵥ (y - p) := by rw [dotProduct_sub]; ring
      have b := dot_le g.1 (y - p)
      have b' : -(3 * ‖g.1‖ * ‖y - p‖) ≤ g.1 ⬝ᵥ (y - p) := by linarith [neg_abs_le (g.1 ⬝ᵥ (y - p))]
      have b2 : 3 * ‖g.1‖ * ‖y - p‖ ≤ (3 * ‖g.1‖ + 1) * ‖y - p‖ := by nlinarith [norm_nonneg (y - p)]
      have b3 : (3 * ‖g.1‖ + 1) * ‖y - p‖ < g.1 ⬝ᵥ p + g.2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * ‖g.1‖ + 1)).mp hy'
        linarith
      rw [e]; linarith
    · exact hd y (lt_of_lt_of_le hy (min_le_left _ _)) g hg

/-- Near a point of the neighbour's face with a disc of the face plane around it in `N`, the points strictly across
the plane lie in the interior of `N`. -/
lemma above_interior {N : Set (Fin 3 → ℝ)} (hN : Convex ℝ N) {n z' p : Fin 3 → ℝ} {h ρ : ℝ} (hz' : z' ∈ interior N)
    (hβ : h < n ⬝ᵥ z') (hp : n ⬝ᵥ p = h) (hρ : 0 < ρ) (hdisc : ∀ y, n ⬝ᵥ y = h → ‖y - p‖ < ρ → y ∈ N) :
    ∃ r > 0, ∀ y, h < n ⬝ᵥ y → ‖y - p‖ < r → y ∈ interior N := by
  set β := n ⬝ᵥ z' - h with hβd
  have β0 : 0 < β := by linarith
  have hn : 0 ≤ ‖n‖ := norm_nonneg _
  have hz : 0 ≤ ‖z' - p‖ := norm_nonneg _
  set k := 1 + 3 * ‖n‖ * ‖z' - p‖ / β with hk
  have k0 : 0 < k := by positivity
  refine ⟨min (ρ / (2 * k)) (β / (6 * ‖n‖ + 1)), lt_min (by positivity) (by positivity), fun y hy hd => ?_⟩
  have d1 : ‖y - p‖ < ρ / (2 * k) := lt_of_lt_of_le hd (min_le_left _ _)
  have d2 : ‖y - p‖ < β / (6 * ‖n‖ + 1) := lt_of_lt_of_le hd (min_le_right _ _)
  have hyp : n ⬝ᵥ y - h = n ⬝ᵥ (y - p) := by rw [dotProduct_sub, hp]
  have b := dot_le n (y - p)
  have b1 : n ⬝ᵥ y - h ≤ 3 * ‖n‖ * ‖y - p‖ := by rw [hyp]; exact (le_abs_self _).trans b
  set s := (n ⬝ᵥ y - h) / β with hs
  have s0 : 0 < s := div_pos (by linarith) β0
  have sβ : s * β = n ⬝ᵥ y - h := div_mul_cancel₀ _ β0.ne'
  have s2 : s ≤ 3 * ‖n‖ * ‖y - p‖ / β := div_le_div_of_nonneg_right b1 β0.le
  have s1 : s ≤ 1 / 2 := by
    have d2' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * ‖n‖ + 1)).mp d2
    have : n ⬝ᵥ y - h ≤ β / 2 := by nlinarith [norm_nonneg (y - p)]
    rw [hs, div_le_iff₀ β0]; linarith
  have hs1 : 0 < 1 - s := by linarith
  set p' := (1 - s)⁻¹ • (y - s • z') with hp'
  have np' : n ⬝ᵥ p' = h := by
    rw [hp', dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have : n ⬝ᵥ y - s * (n ⬝ᵥ z') = (1 - s) * h := by
      have : n ⬝ᵥ z' = β + h := by rw [hβd]; ring
      rw [this]; linarith
    rw [this, inv_mul_cancel_left₀ hs1.ne']
  have dp' : ‖p' - p‖ < ρ := by
    have e : p' - p = (1 - s)⁻¹ • ((y - p) - s • (z' - p)) := by
      rw [hp']
      have : p = (1 - s)⁻¹ • ((1 - s) • p) := by rw [smul_smul, inv_mul_cancel₀ hs1.ne', one_smul]
      conv_lhs => rw [this]
      rw [← smul_sub]; congr 1; module
    have i1 : (1 - s)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hs1 (by norm_num)]; linarith
    have i0 : 0 < (1 - s)⁻¹ := inv_pos.mpr hs1
    calc ‖p' - p‖ = (1 - s)⁻¹ * ‖(y - p) - s • (z' - p)‖ := by
          rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos i0]
      _ ≤ 2 * (‖y - p‖ + s * ‖z' - p‖) := by
          have : ‖(y - p) - s • (z' - p)‖ ≤ ‖y - p‖ + s * ‖z' - p‖ := by
            calc ‖(y - p) - s • (z' - p)‖ ≤ ‖y - p‖ + ‖s • (z' - p)‖ := norm_sub_le _ _
              _ = ‖y - p‖ + s * ‖z' - p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos s0]
          have h0 : 0 ≤ ‖y - p‖ + s * ‖z' - p‖ := by positivity
          nlinarith [norm_nonneg ((y - p) - s • (z' - p))]
      _ ≤ 2 * (‖y - p‖ * k) := by
          have : s * ‖z' - p‖ ≤ ‖y - p‖ * (3 * ‖n‖ * ‖z' - p‖ / β) := by
            calc s * ‖z' - p‖ ≤ 3 * ‖n‖ * ‖y - p‖ / β * ‖z' - p‖ := mul_le_mul_of_nonneg_right s2 hz
              _ = ‖y - p‖ * (3 * ‖n‖ * ‖z' - p‖ / β) := by ring
          rw [hk]; linarith
      _ < ρ := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * k)).mp d1
          linarith
  have mN : p' ∈ N := hdisc p' np' dp'
  have ey : y = p' + s • (z' - p') := by
    have : (1 - s) • p' = y - s • z' := by rw [hp', smul_smul, mul_inv_cancel₀ hs1.ne', one_smul]
    calc y = (y - s • z') + s • z' := by abel
      _ = (1 - s) • p' + s • z' := by rw [this]
      _ = p' + s • (z' - p') := by module
  rw [ey]
  exact hN.add_smul_sub_mem_interior mN hz' ⟨s0, by linarith⟩

/-! ## The largest first-order penetration -/

/-- The first-order penetration of the motion `(v, ω)` about `c` at the contact corner `p = (n, q)`. -/
noncomputable def pen (c : Fin 3 → ℝ) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (v ω : Fin 3 → ℝ) : ℝ :=
  (v + ω ⨯₃ (p.2 - c)) ⬝ᵥ p.1

lemma pen_coord (c : Fin 3 → ℝ) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (v ω : Fin 3 → ℝ) :
    pen c p v ω = (v 0 + (ω 1 * (p.2 2 - c 2) - ω 2 * (p.2 1 - c 1))) * p.1 0 +
      (v 1 + (ω 2 * (p.2 0 - c 0) - ω 0 * (p.2 2 - c 2))) * p.1 1 +
      (v 2 + (ω 0 * (p.2 1 - c 1) - ω 1 * (p.2 0 - c 0))) * p.1 2 := by
  simp only [pen, cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

lemma pen_smul (c : Fin 3 → ℝ) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (a : ℝ) (v ω : Fin 3 → ℝ) :
    pen c p (a • v) (a • ω) = a * pen c p v ω := by
  simp only [pen_coord, Pi.smul_apply, smul_eq_mul]; ring

lemma pen_cont (c : Fin 3 → ℝ) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    Continuous (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => pen c p w.1 w.2) := by
  simp only [pen_coord]; fun_prop

lemma exists_max_mem : ∀ l : List ℝ, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, y ≤ x
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: t, _ => by
    obtain ⟨x, hx, hm⟩ := exists_max_mem (b :: t) (by simp)
    rcases le_total a x with h | h
    · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact hm y hy
    · refine ⟨a, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (hm y hy).trans h

lemma exists_delta (c : Fin 3 → ℝ) (cts : List ((Fin 3 → ℝ) × (Fin 3 → ℝ))) (hne : cts ≠ [])
    (hlock : ∀ v ω : Fin 3 → ℝ, (∀ p ∈ cts, pen c p v ω ≤ 0) → v = 0 ∧ ω = 0) :
    ∃ δ > 0, ∀ v ω : Fin 3 → ℝ, ∃ p ∈ cts, δ * (‖v‖ + ‖ω‖) ≤ pen c p v ω := by
  set F : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun w => (cts.map (fun p => max (pen c p w.1 w.2) 0)).sum with hF
  have hcont : Continuous F := continuous_list_sum _ (fun p _ => (pen_cont c p).max continuous_const)
  obtain ⟨w0, hw0, hmin⟩ := (isCompact_sphere (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ)) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
  have hw0n : ‖w0‖ = 1 := by simpa using hw0
  have hnn : ∀ (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)), ∀ x ∈ cts.map (fun p => max (pen c p w.1 w.2) 0), 0 ≤ x := by
    intro w x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact le_max_right _ _
  have hF0 : 0 < F w0 := by
    by_contra hc
    push Not at hc
    have hall : ∀ p ∈ cts, pen c p w0.1 w0.2 ≤ 0 := by
      intro p hp
      by_contra hp'
      push Not at hp'
      have h1 : max (pen c p w0.1 w0.2) 0 ≤ F w0 :=
        List.single_le_sum (hnn w0) _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have := lt_of_lt_of_le hp' (le_max_left _ 0)
      linarith
    obtain ⟨e1, e2⟩ := hlock _ _ hall
    have : w0 = 0 := Prod.ext e1 e2
    rw [this, norm_zero] at hw0n
    exact zero_ne_one hw0n
  have hlen : 0 < (cts.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  refine ⟨F w0 / (2 * cts.length), by positivity, fun v ω => ?_⟩
  by_cases hz : (v, ω) = (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ))
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil cts hne
    simp only [Prod.mk_eq_zero] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨p, hp, by simp [pen_coord]⟩
  · have hlam : 0 < ‖(v, ω)‖ := norm_pos_iff.mpr hz
    have hw1 : ‖(v, ω)‖⁻¹ • (v, ω) ∈ Metric.sphere (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hlam.ne']
    have h1 : F w0 ≤ F (‖(v, ω)‖⁻¹ • (v, ω)) := hmin hw1
    obtain ⟨x, hx, hmax⟩ := exists_max_mem (cts.map (fun p => max (pen c p (‖(v, ω)‖⁻¹ • (v, ω)).1
      (‖(v, ω)‖⁻¹ • (v, ω)).2) 0)) (by simpa using hne)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have h2 : F (‖(v, ω)‖⁻¹ • (v, ω)) ≤ cts.length * max (pen c p (‖(v, ω)‖⁻¹ • (v, ω)).1
        (‖(v, ω)‖⁻¹ • (v, ω)).2) 0 := by
      have := List.sum_le_length_nsmul _ _ hmax
      simpa [hF, nsmul_eq_mul] using this
    have e : pen c p (‖(v, ω)‖⁻¹ • (v, ω)).1 (‖(v, ω)‖⁻¹ • (v, ω)).2 = ‖(v, ω)‖⁻¹ * pen c p v ω := by
      rw [Prod.smul_fst, Prod.smul_snd, pen_smul]
    rw [e] at h2
    have h3 : 0 < max (‖(v, ω)‖⁻¹ * pen c p v ω) 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    have h4 : 0 < ‖(v, ω)‖⁻¹ * pen c p v ω := by
      rcases le_or_gt (‖(v, ω)‖⁻¹ * pen c p v ω) 0 with h | h
      · rw [max_eq_right h] at h3; exact absurd h3 (lt_irrefl _)
      · exact h
    rw [max_eq_left h4.le] at h2
    have hv : ‖v‖ ≤ ‖(v, ω)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hω : ‖ω‖ ≤ ‖(v, ω)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    refine ⟨p, hp, ?_⟩
    have h5 : F w0 * ‖(v, ω)‖ ≤ cts.length * pen c p v ω := by
      have := mul_le_mul_of_nonneg_right (h1.trans h2) hlam.le
      rw [mul_assoc, mul_comm (‖(v, ω)‖⁻¹ * pen c p v ω), ← mul_assoc ‖(v, ω)‖, mul_inv_cancel₀ hlam.ne', one_mul] at this
      exact this
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

lemma common_eps {α : Type} (P : α → ℝ → Prop) (hmono : ∀ a ε ε', 0 < ε' → ε' ≤ ε → P a ε → P a ε') :
    ∀ l : List α, (∀ a ∈ l, ∃ ε > 0, P a ε) → ∃ ε > 0, ∀ a ∈ l, P a ε
  | [], _ => ⟨1, one_pos, by simp⟩
  | a :: l, h => by
    obtain ⟨ε1, h1, hP1⟩ := h a (by simp)
    obtain ⟨ε2, h2, hP2⟩ := common_eps P hmono l (fun b hb => h b (by simp [hb]))
    refine ⟨min ε1 ε2, lt_min h1 h2, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hmono _ _ _ (lt_min h1 h2) (min_le_left _ _) hP1
    · exact hmono _ _ _ (lt_min h1 h2) (min_le_right _ _) (hP2 b hb)

/-! ## The main statement -/

lemma small_entries {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) {m : ℝ}
    (hm : ∀ i j, |A i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ m) (hm3 : m ≤ 1 / 3) (i j : Fin 3) :
    |A i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 2 * ‖ax A‖ := by
  obtain ⟨⟨i0, j0⟩, hmax⟩ := Finite.exists_max
    (fun x : Fin 3 × Fin 3 => |A x.1 x.2 - (1 : Matrix (Fin 3) (Fin 3) ℝ) x.1 x.2|)
  have hmax' : ∀ a b, |A a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b| ≤
      |A i0 j0 - (1 : Matrix (Fin 3) (Fin 3) ℝ) i0 j0| := fun a b => hmax (a, b)
  have hμ0 : 0 ≤ |A i0 j0 - (1 : Matrix (Fin 3) (Fin 3) ℝ) i0 j0| := abs_nonneg _
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0)
  have hk : ∀ k, |(A k i0 - (1 : Matrix (Fin 3) (Fin 3) ℝ) k i0) * (A k j0 - (1 : Matrix (Fin 3) (Fin 3) ℝ) k j0)| ≤
      m * |A i0 j0 - (1 : Matrix (Fin 3) (Fin 3) ℝ) i0 j0| := fun k => by
    rw [abs_mul]; exact mul_le_mul (hm k i0) (hmax' k j0) (abs_nonneg _) hm0
  have e := entry_split hA i0 j0
  have hs := abs_le.mp (skew_le A i0 j0)
  have h0 := abs_le.mp (hk 0)
  have h1 := abs_le.mp (hk 1)
  have h2 := abs_le.mp (hk 2)
  have hb : |A i0 j0 - (1 : Matrix (Fin 3) (Fin 3) ℝ) i0 j0| ≤
      ‖ax A‖ + 3 / 2 * (m * |A i0 j0 - (1 : Matrix (Fin 3) (Fin 3) ℝ) i0 j0|) := by
    conv_lhs => rw [e]
    exact abs_le.mpr ⟨by linarith [hs.1, h0.2, h1.2, h2.2], by linarith [hs.2, h0.1, h1.1, h2.1]⟩
  have hc := mul_le_mul_of_nonneg_right hm3 hμ0
  exact (hmax' i j).trans (by linarith)

lemma sub_one_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : (A - 1) *ᵥ x = A *ᵥ x - x := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]

/-- One face contact: a rigid motion near the identity whose first-order part penetrates at the contact corner
carries the interior of `K` onto a set that meets the interior of `N`. -/
lemma contact_overlap {K N : Set (Fin 3 → ℝ)} {n q : Fin 3 → ℝ} (hT : Touch K N n q) (c : Fin 3 → ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ), Aᵀ * A = 1 →
      (∀ i j, |A i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < ε) → (∀ i, |t i| < ε) →
      0 < ‖A *ᵥ c + t - c‖ + ‖ax A‖ →
      δ * (‖A *ᵥ c + t - c‖ + ‖ax A‖) ≤ pen c (n, q) (A *ᵥ c + t - c) (ax A) →
      ((fun x => A *ᵥ x + t) '' interior K ∩ interior N).Nonempty := by
  obtain ⟨hnz, hconvK, hconvN, hsepK, hsepN, hintK, hintN, Kc, hKc, hqK, hsub, hplane, fs, hfs, hstrict⟩ := hT
  have hn : 0 ≤ ‖n‖ := norm_nonneg _
  obtain ⟨p, hp, hpq, hpos⟩ := strict_point hKc hqK fs hstrict (δ / (72 * (‖n‖ + 1))) (by positivity)
  obtain ⟨ρ, hρ, hdisc⟩ := disc_nonneg p fs hpos
  obtain ⟨z', hz'⟩ := hintN
  obtain ⟨z, hz⟩ := hintK
  have hβ : n ⬝ᵥ q < n ⬝ᵥ z' := by
    have := interior_lt (S := N) (f := -n) (c := -(n ⬝ᵥ q)) (neg_ne_zero.mpr hnz)
      (fun x hx => by rw [neg_dotProduct]; linarith [hsepN x hx]) z' hz'
    rw [neg_dotProduct] at this; linarith
  obtain ⟨r, hr, habove⟩ := above_interior hconvN hz' hβ (hplane p hp) hρ
    (fun y hy hd => hfs y hy (hdisc y hd))
  have hY : 0 ≤ ‖q - c‖ := norm_nonneg _
  have hP : 0 ≤ ‖p‖ := norm_nonneg _
  have hD : 0 ≤ ‖p - q‖ := norm_nonneg _
  have e2pos : 0 < δ / (54 * (‖q - c‖ * ‖n‖ + 1)) := by positivity
  have e3pos : 0 < r / (3 * ‖p‖ + 1) := by positivity
  refine ⟨min (1 / 3) (min (δ / (54 * (‖q - c‖ * ‖n‖ + 1))) (r / (3 * ‖p‖ + 1))),
    lt_min (by norm_num) (lt_min e2pos e3pos), fun A t hA hE ht hpos' hpen => ?_⟩
  set ε := min (1 / 3 : ℝ) (min (δ / (54 * (‖q - c‖ * ‖n‖ + 1))) (r / (3 * ‖p‖ + 1))) with hε
  have ε0 : 0 < ε := lt_min (by norm_num) (lt_min e2pos e3pos)
  have ε1 : ε ≤ 1 / 3 := min_le_left _ _
  have ε2 : ε * (54 * (‖q - c‖ * ‖n‖ + 1)) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have ε3 : ε * (3 * ‖p‖ + 1) ≤ r :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hW : 0 ≤ ‖ax A‖ := norm_nonneg _
  have hEε : ∀ i j, |(A - 1) i j| ≤ ε := fun i j => (hE i j).le
  have hEω : ∀ i j, |(A - 1) i j| ≤ 2 * ‖ax A‖ := fun i j => small_entries hA (fun i j => (hE i j).le) ε1 i j
  -- the moved point lies strictly across the contact plane
  have a1 := mulVec_le (A - 1) hEε (q - c)
  have a2 := mulVec_le (A - 1) hEω n
  have a3 := mulVec_le (A - 1) hEω (p - q)
  have a4 := mulVec_le (A - 1) hEε p
  rw [sub_one_mulVec] at a1 a2 a3 a4
  have b1 : |(A *ᵥ (q - c) - (q - c)) ⬝ᵥ (A *ᵥ n - n)| ≤ δ * ‖ax A‖ := by
    have h1 := dot_le (A *ᵥ (q - c) - (q - c)) (A *ᵥ n - n)
    have h2 : ‖A *ᵥ (q - c) - (q - c)‖ * ‖A *ᵥ n - n‖ ≤ (3 * ε * ‖q - c‖) * (3 * (2 * ‖ax A‖) * ‖n‖) :=
      mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
    have h3 : ε * (54 * (‖q - c‖ * ‖n‖)) ≤ δ := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 hW
    linarith
  have b2 : |(A *ᵥ (p - q) - (p - q)) ⬝ᵥ n| ≤ δ / 4 * ‖ax A‖ := by
    have h1 := dot_le (A *ᵥ (p - q) - (p - q)) n
    have h2 : ‖A *ᵥ (p - q) - (p - q)‖ * ‖n‖ ≤ (3 * (2 * ‖ax A‖) * ‖p - q‖) * ‖n‖ :=
      mul_le_mul_of_nonneg_right a3 hn
    have h3 : ‖p - q‖ * (72 * (‖n‖ + 1)) < δ := (lt_div_iff₀ (by positivity)).mp hpq
    have h3' : ‖p - q‖ * ‖n‖ * 72 ≤ δ := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3' hW
    linarith
  have hsplit := rigid_split hA (q - c) n
  have key : n ⬝ᵥ (A *ᵥ p + t) - n ⬝ᵥ q = pen c (n, q) (A *ᵥ c + t - c) (ax A) -
      1 / 2 * ((A *ᵥ (q - c) - (q - c)) ⬝ᵥ (A *ᵥ n - n)) + (A *ᵥ (p - q) - (p - q)) ⬝ᵥ n := by
    have e1 : A *ᵥ p + t - p = (A *ᵥ c + t - c) + (A *ᵥ (q - c) - (q - c)) + (A *ᵥ (p - q) - (p - q)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; abel
    have e0 : n ⬝ᵥ (A *ᵥ p + t) - n ⬝ᵥ q = (A *ᵥ p + t - p) ⬝ᵥ n := by
      rw [← hplane p hp, ← dotProduct_sub, dotProduct_comm]
    rw [e0, e1, add_dotProduct, add_dotProduct, hsplit]
    simp only [pen, add_dotProduct]
    ring
  have hup : n ⬝ᵥ q < n ⬝ᵥ (A *ᵥ p + t) := by
    have c1 := (abs_le.mp b1).2
    have c2 := (abs_le.mp b2).1
    have hV : 0 ≤ ‖A *ᵥ c + t - c‖ := norm_nonneg _
    have : 0 < δ * ‖A *ᵥ c + t - c‖ + δ / 4 * ‖ax A‖ := by
      rcases hV.lt_or_eq with h | h
      · have := mul_pos hδ h
        have := mul_nonneg hδ.le hW
        linarith
      · rw [← h] at hpos' ⊢
        have : 0 < ‖ax A‖ := by linarith
        have := mul_pos hδ this
        linarith
    nlinarith
  have hnear : ‖A *ᵥ p + t - p‖ < r := by
    have ht' : ‖t‖ < ε := (pi_norm_lt_iff ε0).mpr (fun i => by simpa [Real.norm_eq_abs] using ht i)
    have : A *ᵥ p + t - p = (A *ᵥ p - p) + t := by abel
    rw [this]
    calc ‖(A *ᵥ p - p) + t‖ ≤ ‖A *ᵥ p - p‖ + ‖t‖ := norm_add_le _ _
      _ < 3 * ε * ‖p‖ + ε := by linarith
      _ = ε * (3 * ‖p‖ + 1) := by ring
      _ ≤ r := ε3
  have hin : A *ᵥ p + t ∈ interior N := habove _ hup hnear
  -- a nearby interior point of `K` is carried into the interior of `N` as well
  have hg : Continuous (fun x : Fin 3 → ℝ => A *ᵥ x + t) :=
    (continuous_const.matrix_mulVec continuous_id).add continuous_const
  have hf : Continuous (fun s : ℝ => A *ᵥ (p + s • (z - p)) + t) :=
    hg.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hopen : IsOpen ((fun s : ℝ => A *ᵥ (p + s • (z - p)) + t) ⁻¹' interior N) := isOpen_interior.preimage hf
  have h0 : (0 : ℝ) ∈ (fun s : ℝ => A *ᵥ (p + s • (z - p)) + t) ⁻¹' interior N := by
    simpa using hin
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have s0 : 0 < min (d / 2) 1 := lt_min (by linarith) one_pos
  have s1 : min (d / 2) 1 ≤ 1 := min_le_right _ _
  have sd : min (d / 2) 1 ∈ Metric.ball (0 : ℝ) d := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos s0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact ⟨_, ⟨p + min (d / 2) 1 • (z - p), hconvK.add_smul_sub_mem_interior (hsub hp) hz ⟨s0, s1⟩, rfl⟩, hball sd⟩

/-- A piece whose contact corners (each on a face contact with a fixed neighbour) admit only the zero first-order
motion cannot make any small rigid motion: every rigid motion near the identity, other than the identity, makes
its interior overlap the interior of a neighbour. -/
theorem held_of_locked (Ks : List (Set (Fin 3 → ℝ))) (Ns : Set (Set (Fin 3 → ℝ))) (c : Fin 3 → ℝ)
    (cts : List ((Fin 3 → ℝ) × (Fin 3 → ℝ))) (hne : cts ≠ [])
    (htouch : ∀ p ∈ cts, ∃ K ∈ Ks, ∃ N ∈ Ns, Touch K N p.1 p.2)
    (hlock : ∀ v ω : Fin 3 → ℝ, (∀ p ∈ cts, pen c p v ω ≤ 0) → v = 0 ∧ ω = 0) : Held Ks Ns := by
  obtain ⟨δ, hδ, hpen⟩ := exists_delta c cts hne hlock
  obtain ⟨ε0, hε0, hall⟩ := common_eps
    (fun (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (ε : ℝ) => ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ), Aᵀ * A = 1 →
      (∀ i j, |A i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < ε) → (∀ i, |t i| < ε) →
      0 < ‖A *ᵥ c + t - c‖ + ‖ax A‖ →
      δ * (‖A *ᵥ c + t - c‖ + ‖ax A‖) ≤ pen c p (A *ᵥ c + t - c) (ax A) →
      ∃ K ∈ Ks, ∃ N ∈ Ns, ((fun x => A *ᵥ x + t) '' interior K ∩ interior N).Nonempty)
    (fun p ε ε' _ hle h A t hA hE ht => h A t hA (fun i j => (hE i j).trans_le hle) (fun i => (ht i).trans_le hle))
    cts (fun p hp => by
      obtain ⟨K, hK, N, hN, hT⟩ := htouch p hp
      obtain ⟨ε, hε, h⟩ := contact_overlap hT c hδ
      exact ⟨ε, hε, fun A t hA hE ht h1 h2 => ⟨K, hK, N, hN, h A t hA hE ht h1 h2⟩⟩)
  refine ⟨min ε0 (1 / 3), lt_min hε0 (by norm_num), fun A t hA hne' hE ht => ?_⟩
  have hpos : 0 < ‖A *ᵥ c + t - c‖ + ‖ax A‖ := by
    by_contra hc
    have h1 : ‖A *ᵥ c + t - c‖ = 0 := by linarith [norm_nonneg (A *ᵥ c + t - c), norm_nonneg (ax A)]
    have h2 : ‖ax A‖ = 0 := by linarith [norm_nonneg (A *ᵥ c + t - c), norm_nonneg (ax A)]
    have hA1 : A = 1 := by
      ext i j
      have := small_entries hA (fun i j => ((hE i j).trans_le (min_le_right _ _)).le) le_rfl i j
      rw [h2, mul_zero] at this
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))
    have ht0 : t = 0 := by
      have := norm_eq_zero.mp h1
      rwa [hA1, Matrix.one_mulVec, add_sub_cancel_left] at this
    rcases hne' with h | h
    · exact h hA1
    · exact h ht0
  obtain ⟨p, hp, hle⟩ := hpen (A *ᵥ c + t - c) (ax A)
  exact hall p hp A t hA (fun i j => (hE i j).trans_le (min_le_left _ _)) (fun i => (ht i).trans_le (min_le_left _ _))
    hpos hle

end Rec066
