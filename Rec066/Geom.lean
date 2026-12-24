module

public import Rec066.Lock

@[expose] public section

/-! Convex polygons and convex hulls of corner lists, for the contact polygons of a layer.

`hull ps` is the convex hull of the corners `ps`. `hull_top`: the points of a hull on a supporting plane lie in the hull
of the corners on that plane. `fan_mem`: a point of the plane of a convex polygon on the inner side of every edge lies
in the hull of its corners (the polygon is cut into the triangles of a fan). `Er n p q x` is the edge form
`n · ((q − p) × (x − p))`, nonnegative when `x` lies to the left of the edge `p → q` seen against the normal `n`. -/

open DictoHeptahedraProof Matrix

namespace Rec066

/-- The convex hull of a list of corners. -/
def hull (ps : List ZV) : Set (Fin 3 → ℝ) := convexHull ℝ {x | ∃ q ∈ ps, x = evV q}

/-- The convex hull of a list of real points. -/
def hullR (P : List (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) := convexHull ℝ {x | x ∈ P}

lemma hull_eq (ps : List ZV) : hull ps = hullR (ps.map evV) := by
  unfold hull hullR; congr 1; ext x; simp [eq_comm]

lemma mem_hull {ps : List ZV} {q : ZV} (h : q ∈ ps) : evV q ∈ hull ps := subset_convexHull ℝ _ ⟨q, h, rfl⟩

lemma hull_mono {ps qs : List ZV} (h : ∀ q ∈ ps, q ∈ qs) : hull ps ⊆ hull qs :=
  convexHull_mono (fun _ ⟨q, hq, e⟩ => ⟨q, h q hq, e⟩)

lemma hullR_mono {P Q : List (Fin 3 → ℝ)} (h : ∀ q ∈ P, q ∈ Q) : hullR P ⊆ hullR Q :=
  convexHull_mono (fun x hx => h x hx)

lemma convex_hull (ps : List ZV) : Convex ℝ (hull ps) := convex_convexHull ℝ _

lemma convex_dot_le (f : Fin 3 → ℝ) (c : ℝ) : Convex ℝ {x : Fin 3 → ℝ | f ⬝ᵥ x ≤ c} :=
  convex_halfSpace_le ⟨dotProduct_add f, fun a x => by simp [dotProduct_smul]⟩ c

lemma convex_dot_ge (f : Fin 3 → ℝ) (c : ℝ) : Convex ℝ {x : Fin 3 → ℝ | c ≤ f ⬝ᵥ x} :=
  convex_halfSpace_ge ⟨dotProduct_add f, fun a x => by simp [dotProduct_smul]⟩ c

/-- A linear bound at the corners holds on the hull. -/
lemma hull_le {ps : List ZV} {f : Fin 3 → ℝ} {c : ℝ} (h : ∀ q ∈ ps, f ⬝ᵥ evV q ≤ c) : ∀ x ∈ hull ps, f ⬝ᵥ x ≤ c :=
  convexHull_min (by rintro x ⟨q, hq, rfl⟩; exact h q hq) (convex_dot_le f c)

lemma hull_ge {ps : List ZV} {f : Fin 3 → ℝ} {c : ℝ} (h : ∀ q ∈ ps, c ≤ f ⬝ᵥ evV q) : ∀ x ∈ hull ps, c ≤ f ⬝ᵥ x :=
  convexHull_min (by rintro x ⟨q, hq, rfl⟩; exact h q hq) (convex_dot_ge f c)

/-- The part of a hull on a supporting plane lies in the hull of the corners on that plane. -/
lemma hull_top {ps S : List ZV} {f : Fin 3 → ℝ} {c : ℝ} (h : ∀ q ∈ ps, f ⬝ᵥ evV q ≤ c)
    (hS : ∀ q ∈ ps, f ⬝ᵥ evV q = c → q ∈ S) : ∀ x ∈ hull ps, f ⬝ᵥ x = c → x ∈ hull S := by
  have key : hull ps ⊆ {x | f ⬝ᵥ x ≤ c ∧ (f ⬝ᵥ x = c → x ∈ hull S)} := by
    refine convexHull_min ?_ ?_
    · rintro x ⟨q, hq, rfl⟩
      exact ⟨h q hq, fun e => mem_hull (hS q hq e)⟩
    · intro x hx y hy u v hu hv huv
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      have e : f ⬝ᵥ (u • x + v • y) = u * (f ⬝ᵥ x) + v * (f ⬝ᵥ y) := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have a1 := mul_nonneg hu (sub_nonneg.mpr hx1)
      have a2 := mul_nonneg hv (sub_nonneg.mpr hy1)
      have hc' : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
      refine ⟨by rw [e]; nlinarith, fun he => ?_⟩
      rw [e] at he
      rcases eq_or_lt_of_le hu with hu0 | hu0
      · subst hu0
        have hv1 : v = 1 := by linarith
        subst hv1
        simp only [zero_smul, one_smul, zero_add]
        exact hy2 (by linarith)
      rcases eq_or_lt_of_le hv with hv0 | hv0
      · subst hv0
        have hu1 : u = 1 := by linarith
        subst hu1
        simp only [zero_smul, one_smul, add_zero]
        exact hx2 (by linarith)
      have ex : f ⬝ᵥ x = c := by
        have : u * (c - f ⬝ᵥ x) = 0 := by nlinarith
        linarith [(mul_eq_zero.mp this).resolve_left hu0.ne']
      have ey : f ⬝ᵥ y = c := by
        have : v * (c - f ⬝ᵥ y) = 0 := by nlinarith
        linarith [(mul_eq_zero.mp this).resolve_left hv0.ne']
      exact convex_hull S (hx2 ex) (hy2 ey) hu hv huv
  exact fun x hx e => (key hx).2 e

/-- A set on one side of a plane has its interior strictly on that side. -/
lemma interior_lt {S : Set (Fin 3 → ℝ)} {f : Fin 3 → ℝ} {c : ℝ} (hf : f ≠ 0) (h : ∀ x ∈ S, f ⬝ᵥ x ≤ c) :
    ∀ x ∈ interior S, f ⬝ᵥ x < c := by
  intro x hx
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hy : x + (ε / (2 * ‖f‖)) • f ∈ S := by
    apply hb
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have : ε / (2 * ‖f‖) * ‖f‖ = ε / 2 := by field_simp
    rw [this]; linarith
  have h1 := h _ hy
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
  have hff : 0 < f ⬝ᵥ f := by
    rcases lt_or_eq_of_le (dotProduct_self_star_nonneg f) with h2 | h2
    · simpa using h2
    · exact absurd (dotProduct_self_star_eq_zero.mp h2.symm) hf
  have : 0 < ε / (2 * ‖f‖) * (f ⬝ᵥ f) := by positivity
  linarith

/-- A set lies in a line. -/
def InLine (S : Set (Fin 3 → ℝ)) : Prop := ∃ a d : Fin 3 → ℝ, ∀ x ∈ S, ∃ t : ℝ, x = a + t • d

lemma InLine.mono {S T : Set (Fin 3 → ℝ)} (h : S ⊆ T) (hT : InLine T) : InLine S := by
  obtain ⟨a, d, hl⟩ := hT; exact ⟨a, d, fun x hx => hl x (h hx)⟩

/-- The hull of at most two corners lies in a line. -/
lemma inLine_hull {S : List ZV} (h : S.length ≤ 2) : InLine (hull S) := by
  refine ⟨evV (S.getD 0 default), evV (S.getD 1 default) - evV (S.getD 0 default), ?_⟩
  refine convexHull_min ?_ ?_
  · rintro x ⟨q, hq, rfl⟩
    match S, h, hq with
    | [a], _, hq => simp only [List.mem_singleton] at hq; subst hq; exact ⟨0, by simp⟩
    | [a, b], _, hq =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  · rintro x ⟨s, rfl⟩ y ⟨t, rfl⟩ u v hu hv huv
    refine ⟨u * s + v * t, ?_⟩
    have hv' : v = 1 - u := by linarith
    subst hv'
    module

/-- The edge form: `n · ((q − p) × (x − p))`. -/
def Er (n p q x : Fin 3 → ℝ) : ℝ := (n ⨯₃ (q - p)) ⬝ᵥ (x - p)

lemma Er_swap (n p q x : Fin 3 → ℝ) : Er n q p x = - Er n p q x := by
  simp only [Er, cross_apply, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma convex_Er (n p q : Fin 3 → ℝ) : Convex ℝ {x : Fin 3 → ℝ | 0 ≤ Er n p q x} := by
  have : {x : Fin 3 → ℝ | 0 ≤ Er n p q x} = {x | (n ⨯₃ (q - p)) ⬝ᵥ p ≤ (n ⨯₃ (q - p)) ⬝ᵥ x} := by
    ext x; simp only [Er, dotProduct_sub, Set.mem_ofPred_eq, sub_nonneg]
  rw [this]; exact convex_dot_ge _ _

/-- An edge form nonnegative at the corners is nonnegative on the hull. -/
lemma Er_hull {ps : List ZV} {n p q : Fin 3 → ℝ} (h : ∀ a ∈ ps, 0 ≤ Er n p q (evV a)) :
    ∀ x ∈ hull ps, 0 ≤ Er n p q x :=
  convexHull_min (by rintro x ⟨a, ha, rfl⟩; exact h a ha) (convex_Er n p q)

/-- Parallel vectors: `(n · n) m = (m · n) n` when `m × n = 0`. -/
lemma par_smul {m n : Fin 3 → ℝ} (h : m ⨯₃ n = 0) : (n ⬝ᵥ n) • m = (m ⬝ᵥ n) • n := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
  funext i
  fin_cases i <;> simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · linear_combination (n 1) * h2 - (n 2) * h1
  · linear_combination (n 2) * h0 - (n 0) * h2
  · linear_combination (n 0) * h1 - (n 1) * h0

/-- A point of the plane of a triangle on the inner side of its three edges lies in the triangle. -/
lemma tri_mem {n a b c x : Fin 3 → ℝ} (hpar : ((b - a) ⨯₃ (c - a)) ⨯₃ n = 0) (hpos : 0 < ((b - a) ⨯₃ (c - a)) ⬝ᵥ n)
    (hx : n ⬝ᵥ x = n ⬝ᵥ a) (h1 : 0 ≤ Er n a b x) (h2 : 0 ≤ Er n b c x) (h3 : 0 ≤ Er n c a x) :
    x ∈ hullR [a, b, c] := by
  set m := (b - a) ⨯₃ (c - a) with hm
  have hp := par_smul hpar
  have hnn : 0 < n ⬝ᵥ n := by
    rcases lt_or_eq_of_le (dotProduct_self_star_nonneg n) with h | h
    · simpa using h
    · have : n = 0 := dotProduct_self_star_eq_zero.mp h.symm
      rw [this, dotProduct_zero] at hpos; exact absurd hpos (lt_irrefl _)
  have conv : ∀ p q y : Fin 3 → ℝ, (n ⬝ᵥ n) * Er m p q y = (m ⬝ᵥ n) * Er n p q y := by
    intro p q y
    have e0 := congrFun hp 0
    have e1 := congrFun hp 1
    have e2 := congrFun hp 2
    simp only [Pi.smul_apply, smul_eq_mul] at e0 e1 e2
    simp only [Er, cross_apply, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 ⊢
    linear_combination ((q 1 - p 1) * (y 2 - p 2) - (q 2 - p 2) * (y 1 - p 1)) * e0 +
      ((q 2 - p 2) * (y 0 - p 0) - (q 0 - p 0) * (y 2 - p 2)) * e1 +
      ((q 0 - p 0) * (y 1 - p 1) - (q 1 - p 1) * (y 0 - p 0)) * e2
  have pos : ∀ p q : Fin 3 → ℝ, 0 ≤ Er n p q x → 0 ≤ Er m p q x := by
    intro p q h
    have := conv p q x
    have h' : 0 ≤ (m ⬝ᵥ n) * Er n p q x := mul_nonneg hpos.le h
    rw [← this] at h'
    exact nonneg_of_mul_nonneg_right h' hnn
  have hmx : m ⬝ᵥ (x - a) = 0 := by
    have e := congrArg (fun v => v ⬝ᵥ (x - a)) hp
    simp only [smul_dotProduct, smul_eq_mul] at e
    rw [dotProduct_sub n, hx, sub_self, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hnn.ne'
  have hmm : 0 < m ⬝ᵥ m := by
    rcases lt_or_eq_of_le (dotProduct_self_star_nonneg m) with h | h
    · simpa using h
    · have : m = 0 := dotProduct_self_star_eq_zero.mp h.symm
      rw [this, zero_dotProduct] at hpos; exact absurd hpos (lt_irrefl _)
  have w1 := pos b c h2
  have w2 := pos c a h3
  have w3 := pos a b h1
  have hsum : Er m b c x + Er m c a x + Er m a b x = m ⬝ᵥ m := by
    simp only [hm, Er, cross_apply, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hid : (m ⬝ᵥ m) • x = Er m b c x • a + Er m c a x • b + Er m a b x • c + (m ⬝ᵥ (x - a)) • m := by
    funext i
    fin_cases i <;>
      simp only [hm, Er, cross_apply, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  rw [hmx, zero_smul, add_zero] at hid
  have hx' : x = (Er m b c x / (m ⬝ᵥ m)) • a + (Er m c a x / (m ⬝ᵥ m)) • b + (Er m a b x / (m ⬝ᵥ m)) • c := by
    calc x = (m ⬝ᵥ m)⁻¹ • ((m ⬝ᵥ m) • x) := by rw [smul_smul, inv_mul_cancel₀ hmm.ne', one_smul]
      _ = _ := by rw [hid]; simp only [smul_add, smul_smul, div_eq_inv_mul]
  rw [hx']
  have hc : Convex ℝ (hullR [a, b, c]) := convex_convexHull ℝ _
  have ma : a ∈ hullR [a, b, c] := subset_convexHull ℝ _ (by simp)
  have mb : b ∈ hullR [a, b, c] := subset_convexHull ℝ _ (by simp)
  have mc : c ∈ hullR [a, b, c] := subset_convexHull ℝ _ (by simp)
  have s1 : Er m b c x / (m ⬝ᵥ m) + Er m c a x / (m ⬝ᵥ m) + Er m a b x / (m ⬝ᵥ m) = 1 := by
    rw [← add_div, ← add_div, hsum, div_self hmm.ne']
  have := hc.sum_mem (t := Finset.univ) (w := ![Er m b c x / (m ⬝ᵥ m), Er m c a x / (m ⬝ᵥ m), Er m a b x / (m ⬝ᵥ m)])
    (z := ![a, b, c]) (fun i _ => by fin_cases i <;> simp <;> positivity)
    (by simpa [Fin.sum_univ_three] using s1) (fun i _ => by fin_cases i <;> simp [ma, mb, mc])
  simpa [Fin.sum_univ_three] using this

/-- A convex set with four points of nonzero determinant has interior points. -/
lemma interior_of_det {S : Set (Fin 3 → ℝ)} (hS : Convex ℝ S) {a b c d : ZV} (ha : evV a ∈ S) (hb : evV b ∈ S)
    (hc : evV c ∈ S) (hd : evV d ∈ S) (hdet : ev (zvDet (zvSub b a) (zvSub c a) (zvSub d a)) ≠ 0) :
    (interior S).Nonempty := by
  have hT : convexHull ℝ ({evV a, evV b, evV c, evV d} : Set (Fin 3 → ℝ)) ⊆ S :=
    convexHull_min (by rintro x (rfl | rfl | rfl | rfl) <;> assumption) hS
  refine Set.Nonempty.mono (interior_mono hT) ?_
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨evV a, by simp⟩]
  have li : LinearIndependent ℝ ![evV b - evV a, evV c - evV a, evV d - evV a] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
    rw [← evV_sub, ← evV_sub, ← evV_sub] at hg
    obtain ⟨h0, h1, h2⟩ := indep_of_det hdet hg
    intro i; fin_cases i <;> assumption
  have top := li.span_eq_top_of_card_eq_finrank' (by simp)
  rw [eq_top_iff, ← top, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  fin_cases i <;> exact vsub_mem_vectorSpan ℝ (by simp) (by simp)

end Rec066
