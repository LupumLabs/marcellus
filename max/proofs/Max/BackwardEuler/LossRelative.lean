import Max.Remeshing.RemeshingProjectionPowers

/-! # Loss-relative comparisons of contraction words

The error pairs the approximate forward path with the exact adjoint path.
The two losses telescope independently, even when the steps do not commute.
-/

namespace Max.LossRelative

open Max.RemeshingProjectionPowers (drop)
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bilinear error is controlled by the approximate and exact adjoint losses. -/
def Rel (ε : ℝ) (A B U : Module.End ℝ H) : Prop :=
  ∀ x y, 2 * ⟪A x - B x, y⟫_ℝ ≤ ε * (drop B x + drop U y)

/-- The error constant survives composition with the adjoints in reverse order. -/
theorem Rel.comp {ε : ℝ} {A₁ A₂ B₁ B₂ U₁ U₂ : Module.End ℝ H}
    (h₁ : Rel ε A₁ B₁ U₁) (h₂ : Rel ε A₂ B₂ U₂)
    (adj₂ : ∀ x y, ⟪A₂ x, y⟫_ℝ = ⟪x, U₂ y⟫_ℝ) :
    Rel ε (A₂.comp A₁) (B₂.comp B₁) (U₁.comp U₂) := by
  intro x y
  have left := h₁ x (U₂ y)
  have right := h₂ (B₁ x) y
  rw [← adj₂, map_sub, inner_sub_left] at left
  simp only [drop] at left
  simp only [inner_sub_left, drop] at right
  simp only [LinearMap.comp_apply, drop, inner_sub_left]
  linarith only [left, right]

private theorem adjoint_drop_le {A U : Module.End ℝ H}
    (adj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, U y⟫_ℝ) (x : H) :
    drop U (A x) ≤ drop A x := by
  have v : 0 ≤ ⟪x - U (A x), x - U (A x)⟫_ℝ := real_inner_self_nonneg
  have commute : ⟪U (A x), x⟫_ℝ = ⟪x, U (A x)⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_left, inner_sub_right, inner_sub_right, commute, ← adj x (A x)] at v
  simp only [real_inner_self_eq_norm_sq] at v
  dsimp [drop]
  linarith only [v]

private theorem drop_smul (U : Module.End ℝ H) (t : ℝ) (y : H) :
    drop U (t • y) = t ^ 2 * drop U y := by
  simp only [drop, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The bilinear comparison controls the product of the two losses, including zero. -/
theorem Rel.error_sq {ε : ℝ} {A B U : Module.End ℝ H} (h : Rel ε A B U) (x y : H) :
    ⟪A x - B x, y⟫_ℝ ^ 2 ≤ ε ^ 2 * drop B x * drop U y := by
  have disc := discrim_le_zero (a := ε * drop U y) (b := -(2 * ⟪A x - B x, y⟫_ℝ))
    (c := ε * drop B x) (by
      intro t
      have q := h x (t • y)
      rw [real_inner_smul_right, drop_smul] at q
      linarith only [q])
  dsimp [discrim] at disc
  linarith only [disc]

theorem Rel.eq_of_approx_drop_zero {ε : ℝ} {A B U : Module.End ℝ H}
    (h : Rel ε A B U) {x : H} (hzero : drop B x = 0) : A x = B x := by
  have err := h.error_sq x (A x - B x)
  rw [hzero, mul_zero, zero_mul, real_inner_self_eq_norm_sq] at err
  have hs : (‖A x - B x‖ ^ 2) ^ 2 = 0 := le_antisymm err (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (sq_eq_zero_iff.mp hs)))

theorem Rel.error_bound {ε : ℝ} {A B U : Module.End ℝ H} (h : Rel ε A B U) (he : 0 ≤ ε)
    (x y : H) (hB : 0 ≤ drop B x) (hU : 0 ≤ drop U y) :
    |⟪A x - B x, y⟫_ℝ| ≤ ε * Real.sqrt (drop B x) * Real.sqrt (drop U y) := by
  have hr := h.error_sq x y
  rw [← Real.sq_sqrt hB, ← Real.sq_sqrt hU] at hr
  have nn := mul_nonneg (mul_nonneg he (Real.sqrt_nonneg (drop B x))) (Real.sqrt_nonneg (drop U y))
  nlinarith only [hr, sq_abs ⟪A x - B x, y⟫_ℝ, abs_nonneg ⟪A x - B x, y⟫_ℝ, nn]

/-- The loss comparison stays finite at every error constant, including `ε = 1`. -/
theorem Rel.transfer_root {ε : ℝ} {A B U : Module.End ℝ H} (h : Rel ε A B U) (he : 0 ≤ ε)
    (adj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, U y⟫_ℝ) (x : H)
    (hB : 0 ≤ drop B x) (hA : 0 ≤ drop A x) (hU : 0 ≤ drop U (A x)) :
    Real.sqrt (drop B x) ≤ (Real.sqrt (1 + ε ^ 2) + ε) * Real.sqrt (drop A x) := by
  have q := (le_abs_self _).trans (h.error_bound he x (A x) hB hU)
  have smaller := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (adjoint_drop_le adj x))
    (mul_nonneg he (Real.sqrt_nonneg (drop B x)))
  have v : 0 ≤ ⟪A x - B x, A x - B x⟫_ℝ := real_inner_self_nonneg
  have commute : ⟪A x, B x⟫_ℝ = ⟪B x, A x⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_left, inner_sub_right, inner_sub_right, commute] at v
  simp only [real_inner_self_eq_norm_sq] at v
  simp only [inner_sub_left, real_inner_self_eq_norm_sq] at q
  have compare : drop B x - drop A x ≤ 2 * ε * Real.sqrt (drop B x) * Real.sqrt (drop A x) := by
    change (‖x‖ ^ 2 - ‖B x‖ ^ 2) - (‖x‖ ^ 2 - ‖A x‖ ^ 2) ≤ _
    linarith only [q, smaller, v]
  let s := Real.sqrt (drop B x)
  let r := Real.sqrt (drop A x)
  have sr : s ^ 2 - r ^ 2 ≤ 2 * ε * s * r := by
    simpa only [s, r, Real.sq_sqrt hA, Real.sq_sqrt hB] using compare
  have ksq := Real.sq_sqrt (show 0 ≤ (1 + ε ^ 2 : ℝ) by positivity)
  have sqb : (s - ε * r) ^ 2 ≤ (Real.sqrt (1 + ε ^ 2) * r) ^ 2 := by
    nlinarith only [sr, congrArg (fun v : ℝ => v * r ^ 2) ksq]
  have kpos := mul_nonneg (Real.sqrt_nonneg (1 + ε ^ 2)) (Real.sqrt_nonneg (drop A x))
  have step : s - ε * r ≤ Real.sqrt (1 + ε ^ 2) * r := by
    change 0 ≤ Real.sqrt (1 + ε ^ 2) * r at kpos
    nlinarith only [sqb, kpos]
  change s ≤ (Real.sqrt (1 + ε ^ 2) + ε) * r
  linarith only [step]

/-- Transfer a bound on the approximate read to the exact map in its own loss units. -/
theorem Rel.read_transfer {ε b : ℝ} {A B U : Module.End ℝ H}
    (h : Rel ε A B U) (he : 0 ≤ ε) (hb : 0 ≤ b)
    (adj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, U y⟫_ℝ) (x g : H)
    (hB : 0 ≤ drop B x) (hA : 0 ≤ drop A x) (hU : ∀ y, 0 ≤ drop U y)
    (original : |⟪B x - x, g⟫_ℝ| ≤ b * Real.sqrt (drop B x)) :
    |⟪A x - x, g⟫_ℝ| ≤ (b + ε * ‖g‖) * (Real.sqrt (1 + ε ^ 2) + ε) * Real.sqrt (drop A x) := by
  have hnorm : Real.sqrt (drop U g) ≤ ‖g‖ := by
    rw [← Real.sqrt_sq (norm_nonneg g)]
    apply Real.sqrt_le_sqrt
    exact sub_le_self _ (sq_nonneg _)
  have err := (h.error_bound he x g hB (hU g)).trans (mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg he (Real.sqrt_nonneg _)))
  have scaled := mul_le_mul_of_nonneg_left (h.transfer_root he adj x hB hA (hU _))
    (add_nonneg hb (mul_nonneg he (norm_nonneg g)))
  have split : ⟪A x - x, g⟫_ℝ = ⟪A x - B x, g⟫_ℝ + ⟪B x - x, g⟫_ℝ := by
    simp only [inner_sub_left]
    ring
  rw [split]
  calc
    _ ≤ |⟪A x - B x, g⟫_ℝ| + |⟪B x - x, g⟫_ℝ| := abs_add_le _ _
    _ ≤ (b + ε * ‖g‖) * Real.sqrt (drop B x) :=
      (add_le_add err original).trans_eq (by ring)
    _ ≤ _ := by simpa only [← mul_assoc] using scaled

variable {L : Type*}

/-- Apply a list of linear maps in chronological order. -/
def wordMap (S : L → Module.End ℝ H) : List L → Module.End ℝ H
  | [] => LinearMap.id
  | k :: w => (wordMap S w).comp (S k)

private theorem wordMap_append (S : L → Module.End ℝ H) (v w : List L) :
    wordMap S (v ++ w) = (wordMap S w).comp (wordMap S v) := by
  induction v with
  | nil => simp [wordMap]
  | cons k v ih => simp only [List.cons_append, wordMap, ih, LinearMap.comp_assoc]

theorem word_adjoint {A U : L → Module.End ℝ H}
    (adj : ∀ k x y, ⟪A k x, y⟫_ℝ = ⟪x, U k y⟫_ℝ) (w : List L) (x y : H) :
    ⟪wordMap A w x, y⟫_ℝ = ⟪x, wordMap U w.reverse y⟫_ℝ := by
  induction w generalizing x y with
  | nil => rfl
  | cons k w ih =>
    rw [List.reverse_cons, wordMap_append]
    simp only [wordMap, LinearMap.comp_apply, LinearMap.id_apply]
    exact (ih (A k x) y).trans (adj k x _)

theorem word_rel {A B U : L → Module.End ℝ H} {ε : ℝ}
    (adj : ∀ k x y, ⟪A k x, y⟫_ℝ = ⟪x, U k y⟫_ℝ) (w : List L)
    (localRel : ∀ k ∈ w, Rel ε (A k) (B k) (U k)) :
    Rel ε (wordMap A w) (wordMap B w) (wordMap U w.reverse) := by
  induction w with
  | nil =>
    intro x y
    simp [wordMap, drop]
  | cons k w ih =>
    have tail := ih (fun l hl => localRel l (List.mem_cons_of_mem _ hl))
    have head := localRel k List.mem_cons_self
    simpa only [wordMap, List.reverse_cons, wordMap_append, LinearMap.id_comp] using
      head.comp tail (word_adjoint adj w)

theorem word_drop_nonneg {S : L → Module.End ℝ H}
    (localDrop : ∀ k x, 0 ≤ drop (S k) x) (w : List L) (x : H) :
    0 ≤ drop (wordMap S w) x := by
  induction w generalizing x with
  | nil => simp [wordMap, drop]
  | cons k w ih =>
    have h₁ := localDrop k x
    have h₂ := ih (S k x)
    simp only [wordMap, LinearMap.comp_apply, drop] at h₁ h₂ ⊢
    linarith only [h₁, h₂]

/-- info: 'Max.LossRelative.word_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms word_rel

/-- info: 'Max.LossRelative.Rel.read_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rel.read_transfer

end Max.LossRelative
