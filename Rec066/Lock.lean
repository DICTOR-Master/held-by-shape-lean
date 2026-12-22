module

public import DictoHeptahedra.ZPhi

@[expose] public section

/-!
# First-order locking of one piece, with exact `ℤ[φ]` certificates (record 066, *Held by Shape Alone*)

A piece with reference point (centre) `c` touches its neighbours, which are held fixed. Each contact is given by the outward
normal `n` of the piece's face and one corner `q` of the contact polygon (the exact overlap of the two touching faces).
A first-order motion of the piece (velocity `v`, turning rate `ω`) is *admissible* when at every contact corner
`(v + ω × (q − c)) · n ≤ 0`. The piece is *locked* when only `v = ω = 0` is admissible, *slide-locked* when only `v = 0` is
admissible with `ω = 0`, *free* when a nonzero admissible motion exists.

`locked_of_chk`: twelve nonnegative exact combinations of the rows `(n, (q − c) × n)` equal to `D (±eᵢ)` prove locking
(Farkas). `slideFree_of_chk`: an exact translation `u ≠ 0` with `u · n ≤ 0` at every contact proves freedom.
All checks are decided by the kernel on `ℤ[φ]` pairs (`decide +kernel`).
-/

open DictoHeptahedraProof Matrix

namespace Rec066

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

lemma slideLocked_of_locked {c : ZV} {cs : List Contact} (h : Locked c cs) : SlideLocked c cs :=
  fun v hv => (h v 0 hv).1

lemma free_of_slideFree {c : ZV} {cs : List Contact} (h : SlideFree c cs) : Free c cs := by
  obtain ⟨v, hv, hA⟩ := h; exact ⟨v, 0, Or.inl hv, hA⟩

/-! ## Exact rows -/

/-- The row `(n, (q − c) × n)` of one contact corner. -/
def mkRow (c n q : ZV) : ZV × ZV := (n, zvCross (zvSub q c) n)

/-- The real value of a row at the motion `(v, ω)`. -/
noncomputable def val6 (r : ZV × ZV) (v ω : Fin 3 → ℝ) : ℝ := evV r.1 ⬝ᵥ v + evV r.2 ⬝ᵥ ω

lemma pen_eq (c n q : ZV) (v ω : Fin 3 → ℝ) :
    (v + ω ⨯₃ (evV q - evV c)) ⬝ᵥ evV n = val6 (mkRow c n q) v ω := by
  simp only [mkRow, val6, evV, zvCross, zvSub, dotProduct, Fin.sum_univ_three, cross_apply, ev_sub, ev_mul,
    Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

def zero6 : ZV × ZV := (((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)))
def add6 (a b : ZV × ZV) : ZV × ZV := (zvAdd a.1 b.1, zvAdd a.2 b.2)
def smul6 (k : ZP) (a : ZV × ZV) : ZV × ZV := (zvSmul k a.1, zvSmul k a.2)

lemma val6_zero (v ω : Fin 3 → ℝ) : val6 zero6 v ω = 0 := by
  simp [val6, zero6, evV, ev, dotProduct, Fin.sum_univ_three]

lemma val6_add (a b : ZV × ZV) (v ω : Fin 3 → ℝ) : val6 (add6 a b) v ω = val6 a v ω + val6 b v ω := by
  simp only [val6, add6, evV, zvAdd, ev_add, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma val6_smul (k : ZP) (a : ZV × ZV) (v ω : Fin 3 → ℝ) : val6 (smul6 k a) v ω = ev k * val6 a v ω := by
  simp only [val6, smul6, evV, zvSmul, ev_mul, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The exact combination `Σ λₖ (row of contact k)`. -/
def combo (c : ZV) : List (ZP × Contact) → ZV × ZV
  | [] => zero6
  | e :: t => add6 (smul6 e.1 (mkRow c e.2.1 e.2.2)) (combo c t)

lemma combo_nonpos (c : ZV) (cs : List Contact) (v ω : Fin 3 → ℝ) (hA : Admissible c cs v ω) :
    ∀ l : List (ZP × Contact), (∀ e ∈ l, zpNonneg e.1 = true ∧ e.2 ∈ cs) → val6 (combo c l) v ω ≤ 0
  | [], _ => by simp [combo, val6_zero]
  | e :: t, h => by
    simp only [combo, val6_add, val6_smul]
    have he := h e (by simp)
    have h1 : val6 (mkRow c e.2.1 e.2.2) v ω ≤ 0 := by rw [← pen_eq]; exact hA e.2 he.2
    have h2 := combo_nonpos c cs v ω hA t (fun x hx => h x (by simp [hx]))
    nlinarith [ev_nonneg he.1]

/-- One certificate: `D > 0`, every `λₖ ≥ 0`, every contact in the list, and `Σ λₖ rowₖ = D t` exactly. -/
def chk (c : ZV) (cs : List Contact) (D : ℕ) (t : ZV × ZV) (l : List (ZP × Contact)) : Bool :=
  decide (0 < D) && l.all (fun e => zpNonneg e.1 && cs.contains e.2) && decide (combo c l = smul6 ((D : ℤ), 0) t)

lemma chk_sound {c : ZV} {cs : List Contact} {D : ℕ} {t : ZV × ZV} {l : List (ZP × Contact)}
    (h : chk c cs D t l = true) {v ω : Fin 3 → ℝ} (hA : Admissible c cs v ω) : val6 t v ω ≤ 0 := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hD, hl⟩, hc⟩ := h
  have hn := combo_nonpos c cs v ω hA l (fun e he => ⟨(hl e he).1, (hl e he).2⟩)
  rw [hc, val6_smul] at hn
  have hDr : (0 : ℝ) < ev ((D : ℤ), 0) := by simp [ev]; exact_mod_cast hD
  by_contra hcon; push Not at hcon
  nlinarith

/-- The twelve targets `±eᵢ` in `ℝ⁶ = (v, ω)`. -/
def targets : List (ZV × ZV) :=
  [(((1, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0))), (((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (0, 0))),
   (((0, 0), (0, 0), (1, 0)), ((0, 0), (0, 0), (0, 0))), (((0, 0), (0, 0), (0, 0)), ((1, 0), (0, 0), (0, 0))),
   (((0, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0))), (((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (1, 0))),
   (((-1, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0))), (((0, 0), (-1, 0), (0, 0)), ((0, 0), (0, 0), (0, 0))),
   (((0, 0), (0, 0), (-1, 0)), ((0, 0), (0, 0), (0, 0))), (((0, 0), (0, 0), (0, 0)), ((-1, 0), (0, 0), (0, 0))),
   (((0, 0), (0, 0), (0, 0)), ((0, 0), (-1, 0), (0, 0))), (((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (-1, 0)))]

/-- The locking certificate of one piece: every target is reached by one of the combinations. -/
def chkLocked (c : ZV) (cs : List Contact) (cert : List (ℕ × List (ZP × Contact))) : Bool :=
  targets.all (fun t => cert.any (fun dl => chk c cs dl.1 t dl.2))

theorem locked_of_chk (c : ZV) (cs : List Contact) (cert : List (ℕ × List (ZP × Contact)))
    (h : chkLocked c cs cert = true) : Locked c cs := by
  intro v ω hA
  have key : ∀ t ∈ targets, val6 t v ω ≤ 0 := by
    intro t ht
    simp only [chkLocked, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨dl, -, hdl⟩ := h t ht
    exact chk_sound hdl hA
  simp only [targets, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at key
  simp only [val6, evV, ev, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at key
  push_cast at key
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := key
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp <;> linarith

/-! ## Free pieces: an exact admissible translation -/

/-- `u ≠ 0` (one coordinate exactly nonzero) and `u · n ≤ 0` at every contact. -/
def chkSlideFree (c : ZV) (cs : List Contact) (u : ZV) : Bool :=
  (zpPos u.1 || zpPos u.2.1 || zpPos u.2.2 || zpPos (zpNeg u.1) || zpPos (zpNeg u.2.1) || zpPos (zpNeg u.2.2)) &&
    cs.all (fun p => zpNonneg (zpNeg (zvDot u p.1)))

theorem slideFree_of_chk (c : ZV) (cs : List Contact) (u : ZV) (h : chkSlideFree c cs u = true) :
    SlideFree c cs := by
  simp only [chkSlideFree, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨hne, hall⟩ := h
  refine ⟨evV u, ?_, ?_⟩
  · intro h0
    have e0 := congrFun h0 0; have e1 := congrFun h0 1; have e2 := congrFun h0 2
    simp only [evV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply] at e0 e1 e2
    rcases hne with ((((hp | hp) | hp) | hp) | hp) | hp
    · have := ev_pos hp; linarith
    · have := ev_pos hp; linarith
    · have := ev_pos hp; linarith
    · have := ev_pos hp; rw [ev_neg] at this; linarith
    · have := ev_pos hp; rw [ev_neg] at this; linarith
    · have := ev_pos hp; rw [ev_neg] at this; linarith
  · intro p hp
    have := ev_nonneg (hall p hp)
    rw [ev_neg] at this
    have hd : ev (zvDot u p.1) = evV u ⬝ᵥ evV p.1 := by
      simp only [zvDot, ev_add, ev_mul, evV, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simp only [LinearMap.map_zero, LinearMap.zero_apply, add_zero]
    linarith

/-! ## Invariance under scaling and translation -/

/-- The data scaled: every contact corner by `k`, every normal by `m` (the centre is scaled by `k` too). -/
def scaleData (k m : ZP) (cs : List Contact) : List Contact := cs.map (fun p => (zvSmul m p.1, zvSmul k p.2))

lemma admissible_scale {k m : ZP} (hm : 0 < ev m) (c : ZV) (cs : List Contact) (v ω : Fin 3 → ℝ) :
    Admissible (zvSmul k c) (scaleData k m cs) v ω ↔ Admissible c cs v (ev k • ω) := by
  have hm' := hm
  unfold Admissible scaleData
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p _ => ?_
  have key : (v + ω ⨯₃ (evV (zvSmul k p.2) - evV (zvSmul k c))) ⬝ᵥ evV (zvSmul m p.1) =
      ev m * ((v + (ev k • ω) ⨯₃ (evV p.2 - evV c)) ⬝ᵥ evV p.1) := by
    simp only [evV_smul, dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- Locking is unchanged when the corners and the centre are scaled by `k > 0` and the normals by `m > 0` (`k`, `m`
in `ℤ[φ]`). -/
theorem locked_scale {k m : ZP} (hk : 0 < ev k) (hm : 0 < ev m) (c : ZV) (cs : List Contact) :
    Locked (zvSmul k c) (scaleData k m cs) ↔ Locked c cs := by
  have hk' := hk.ne'
  constructor
  · intro h v ω hA
    have hA' : Admissible (zvSmul k c) (scaleData k m cs) v ((ev k)⁻¹ • ω) := by
      rw [admissible_scale hm, smul_smul, mul_inv_cancel₀ hk', one_smul]; exact hA
    obtain ⟨h1, h2⟩ := h v _ hA'
    exact ⟨h1, (smul_eq_zero.mp h2).resolve_left (inv_ne_zero hk')⟩
  · intro h v ω hA
    obtain ⟨h1, h2⟩ := h v _ ((admissible_scale hm c cs v ω).mp hA)
    exact ⟨h1, (smul_eq_zero.mp h2).resolve_left hk'⟩

/-- Slide-locking is unchanged by the same scaling. -/
theorem slideLocked_scale {k m : ZP} (hm : 0 < ev m) (c : ZV) (cs : List Contact) :
    SlideLocked (zvSmul k c) (scaleData k m cs) ↔ SlideLocked c cs := by
  unfold SlideLocked
  refine forall_congr' fun v => ?_
  rw [admissible_scale hm, smul_zero]

/-- Freedom is unchanged by the same scaling. -/
theorem free_scale {k m : ZP} (hk : 0 < ev k) (hm : 0 < ev m) (c : ZV) (cs : List Contact) :
    Free (zvSmul k c) (scaleData k m cs) ↔ Free c cs := by
  have hk' := hk.ne'
  constructor
  · rintro ⟨v, ω, hne, hA⟩
    refine ⟨v, ev k • ω, ?_, (admissible_scale hm c cs v ω).mp hA⟩
    rcases hne with h | h
    · exact Or.inl h
    · exact Or.inr (smul_ne_zero hk' h)
  · rintro ⟨v, ω, hne, hA⟩
    refine ⟨v, (ev k)⁻¹ • ω, ?_, ?_⟩
    · rcases hne with h | h
      · exact Or.inl h
      · exact Or.inr (smul_ne_zero (inv_ne_zero hk') h)
    · rw [admissible_scale hm, smul_smul, mul_inv_cancel₀ hk', one_smul]; exact hA

/-- A nonzero admissible slide survives the same scaling. -/
theorem slideFree_scale {k m : ZP} (hm : 0 < ev m) (c : ZV) (cs : List Contact) :
    SlideFree (zvSmul k c) (scaleData k m cs) ↔ SlideFree c cs := by
  unfold SlideFree
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [admissible_scale hm, smul_zero]

/-- The data translated by `t`. -/
def shiftData (t : ZV) (cs : List Contact) : List Contact := cs.map (fun p => (p.1, zvAdd p.2 t))

lemma admissible_shift (t c : ZV) (cs : List Contact) (v ω : Fin 3 → ℝ) :
    Admissible (zvAdd c t) (shiftData t cs) v ω ↔ Admissible c cs v ω := by
  unfold Admissible shiftData
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, evV_add, add_sub_add_right_eq_sub]

lemma locked_shift (t c : ZV) (cs : List Contact) : Locked (zvAdd c t) (shiftData t cs) ↔ Locked c cs := by
  unfold Locked; simp only [admissible_shift]

/-! ## Faces, and lifting a piece straight out through one of them -/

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

lemma dot_ev (u v : ZV) : evV u ⬝ᵥ evV v = ev (zvDot u v) := by
  simp [evV, zvDot, dotProduct, Fin.sum_univ_three]

/-- The exact check of `IsFace`. -/
def chkFace (c : ZV) (ps : List ZV) (f : Face) : Bool :=
  decide (3 ≤ f.2.length) && f.2.all (fun a => ps.contains a && zpPos (zpSub (zvDot f.1 a) (zvDot f.1 c)) &&
    f.2.all (fun b => decide (zvDot f.1 b = zvDot f.1 a)) && ps.all (fun q => zpNonneg (zpSub (zvDot f.1 a) (zvDot f.1 q))))

theorem isFace_of_chk {c : ZV} {ps : List ZV} {f : Face} (h : chkFace c ps f = true) : IsFace c ps f := by
  simp only [chkFace, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨hl, h⟩ := h
  refine ⟨hl, fun a ha => ?_⟩
  obtain ⟨⟨⟨hm, hp⟩, he⟩, hq⟩ := h a ha
  refine ⟨hm, ?_, fun b hb => ?_, fun q hq' => ?_⟩
  · have := ev_pos hp; rw [ev_sub] at this; rw [dot_ev, dot_ev]; linarith
  · rw [dot_ev, dot_ev, he b hb]
  · have := ev_nonneg (hq q hq'); rw [ev_sub] at this; rw [dot_ev, dot_ev]; linarith

lemma admissible_slide_of_chk {c u : ZV} {fs : List Contact}
    (h : ∀ p ∈ fs, zpNonneg (zpNeg (zvDot u p.1)) = true) : Admissible c fs (evV u) 0 := by
  intro p hp
  have := ev_nonneg (h p hp); rw [ev_neg] at this
  simp only [LinearMap.map_zero, LinearMap.zero_apply, add_zero]
  rw [dot_ev]; linarith

lemma away_of_chk {u : ZV} {fs : List Contact} (h : ∀ p ∈ fs, zpPos (zpNeg (zvDot u p.1)) = true) :
    ∀ p ∈ fs, evV u ⬝ᵥ evV p.1 < 0 := by
  intro p hp
  have := ev_pos (h p hp); rw [ev_neg] at this
  rw [dot_ev]; linarith

/-- A piece that lifts out is slide-free. -/
theorem slideFree_of_liftsOut {c : ZV} {fs : List Contact} {b : Face} (h : LiftsOut c fs b) : SlideFree c fs := by
  refine ⟨evV b.1, ?_, h.2⟩
  intro h0
  obtain ⟨hl, hb⟩ := h.1
  obtain ⟨a, ha⟩ : ∃ a, a ∈ b.2 := List.exists_mem_of_length_pos (by omega)
  have := (hb a ha).2.1
  rw [h0, zero_dotProduct, zero_dotProduct] at this
  exact lt_irrefl _ this

/-- A face translated by `t`. -/
def shiftF (t : ZV) (f : Face) : Face := (f.1, f.2.map (fun q => zvAdd q t))

lemma contacts_shift (t : ZV) (fs : List Face) : contacts (fs.map (shiftF t)) = shiftData t (contacts fs) := by
  simp [contacts, shiftF, shiftData, List.map_flatMap, List.flatMap_map, Function.comp_def]

lemma dot_add (u a t : ZV) : evV u ⬝ᵥ evV (zvAdd a t) = evV u ⬝ᵥ evV a + evV u ⬝ᵥ evV t := by
  rw [evV_add, dotProduct_add]

lemma isFace_shift {t c : ZV} {ps : List ZV} {f : Face} (h : IsFace c ps f) :
    IsFace (zvAdd c t) (ps.map (fun q => zvAdd q t)) (shiftF t f) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simpa [shiftF] using hl, ?_⟩
  simp only [shiftF, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, dot_add]
  intro a ha
  obtain ⟨hm, hc, he, hq⟩ := h a ha
  exact ⟨⟨a, hm, rfl⟩, by linarith, fun b hb => by rw [he b hb], fun q hq' => by linarith [hq q hq']⟩

lemma liftsOut_shift {t c : ZV} {fs : List Face} {b : Face} (h : LiftsOut c (contacts fs) b) :
    LiftsOut (zvAdd c t) (contacts (fs.map (shiftF t))) (shiftF t b) := by
  rw [contacts_shift]
  refine ⟨?_, (admissible_shift t c _ _ _).mpr h.2⟩
  have e : (shiftF t b).2 ++ (shiftData t (contacts fs)).map Prod.snd =
      (b.2 ++ (contacts fs).map Prod.snd).map (fun q => zvAdd q t) := by
    simp [shiftF, shiftData, List.map_append, Function.comp_def]
  rw [e]; exact isFace_shift h.1

/-- The exact check of an exit through the face `b`, moving strictly away from every listed face corner. -/
def chkExit (c : ZV) (cs fs : List Contact) (b : Face) : Bool :=
  cs.all (fun q => fs.contains q) && chkFace c (b.2 ++ fs.map Prod.snd) b && fs.all (fun p => zpPos (zpNeg (zvDot b.1 p.1)))

theorem exit_of_chk {c : ZV} {cs fs : List Contact} {b : Face} (h : chkExit c cs fs b = true) :
    (∀ q ∈ cs, q ∈ fs) ∧ LiftsOut c fs b ∧ ∀ q ∈ fs, evV b.1 ⬝ᵥ evV q.1 < 0 := by
  simp only [chkExit, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, ⟨isFace_of_chk h2, admissible_slide_of_chk fun p hp => ?_⟩, away_of_chk h3⟩
  simp only [zpNonneg, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr (h3 p hp)

/-- The exact check of an exit through the face `b` (the slide admissible, not necessarily strictly away). -/
def chkExitW (c : ZV) (cs fs : List Contact) (b : Face) : Bool :=
  cs.all (fun q => fs.contains q) && chkFace c (b.2 ++ fs.map Prod.snd) b &&
    fs.all (fun p => zpNonneg (zpNeg (zvDot b.1 p.1)))

theorem exitW_of_chk {c : ZV} {cs fs : List Contact} {b : Face} (h : chkExitW c cs fs b = true) :
    (∀ q ∈ cs, q ∈ fs) ∧ LiftsOut c fs b := by
  simp only [chkExitW, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, isFace_of_chk h2, admissible_slide_of_chk h3⟩

end Rec066
