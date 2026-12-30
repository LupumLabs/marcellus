import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspTensor

/-! # Universal derivative control on each comparison ball

The Coulomb field has scale-free bounds for its second and third
derivatives and for their variation. The same absolute constant works
at every location, exponent M and number of sources. Variation gains
a factor of 2^(-M) compared with the size bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspBounds

open Electrostatics Conditioned SplitScale BranchCuspKernel BranchCuspImplicit Metric
open scoped BranchCuspTensor

set_option autoImplicit false
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n k M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y : Space} {C D : ℝ} {K F : Space → E}

/-- One inverse gap per derivative after the first, normalized at the centre. -/
def Bound (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (M k : ℕ)
    (F : Space → E) (C : ℝ) : Prop :=
  ∀ y, dist x y ≤ reach p x M → gap p x ^ k * ‖F y‖ ≤ C * slope p q x

private theorem local_bound (rad : Radial K (k+3)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {F : Space → E} {x : Space}, Sources p q K F → (∃ i, q i ≠ 0) →
      (∀ i, x ≠ p i) → ∀ M, Bound p q x M k F C := by
  obtain ⟨C,hC,b⟩ := sum_bound rad
  have big := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)
  refine ⟨2^k * C * 3,by nlinarith,?_⟩
  intro n _ p q F x src live off M y hy
  have rp := reach_pos off M
  have close : dist x y ≤ 2 * reach p x M := by linarith
  have away := off_near off close
  have base := b src away
  have g := gap_ratio off (centre off M) close
  have s := slope_ratio (q := q) off close (centre off M)
  calc
    _ ≤ (2 * gap p y)^k * ‖F y‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gap_pos off).le g k) (norm_nonneg _)
    _ = 2^k * (gap p y ^ k * ‖F y‖) := by rw [mul_pow,mul_assoc]
    _ ≤ 2^k * (C * (3 * slope p q x)) := mul_le_mul_of_nonneg_left
      (base.trans (mul_le_mul_of_nonneg_left s (by linarith))) (by positivity)
    _ = _ := by ring

omit [NormedSpace ℝ E] in
private theorem mono (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (h : Bound p q x M k F C) (le : C ≤ D) : Bound p q x M k F D :=
  fun z hz => (h z hz).trans (mul_le_mul_of_nonneg_right le (slope_pos live off).le)

theorem delta (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (one : 1 ≤ C) (hy : dist x y ≤ reach p x M)
    (diff : ∀ z, (∀ i, z ≠ p i) → DifferentiableAt ℝ F z)
    (bound : Bound p q x M (k+1) (fderiv ℝ F) C) :
    (2:ℝ)^M * (gap p x ^ k * ‖F y - F x‖) ≤ C * slope p q x := by
  have rp := reach_pos off M
  have gp := gap_pos off
  have sp := slope_pos live off
  have cp : 0 < C := by linarith
  have close (z) (hz : z ∈ closedBall x (reach p x M)) : dist x z ≤ reach p x M := by
    rw [dist_comm]; exact hz
  have change := (convex_closedBall x (reach p x M)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => diff z (off_near off (show dist x z ≤ 2 * reach p x M by
      linarith [close z hz])))
    (C := C * slope p q x / gap p x ^ (k+1))
    (fun z hz => (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact bound z (close z hz)))
    (mem_closedBall_self rp.le) (show y ∈ closedBall x (reach p x M) by
      rwa [mem_closedBall,dist_comm])
  have len : ‖y-x‖ ≤ gap p x / (2:ℝ)^M := by
    rw [← dist_eq_norm,dist_comm]
    exact hy.trans (div_le_div_of_nonneg_left gp.le (by positivity)
      (by linarith only [show (0:ℝ) < 2^M by positivity]))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (change.trans
    (mul_le_mul_of_nonneg_left len (by positivity))) (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

/-- Quantitative input for the quartic comparison. -/
structure Control (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (M : ℕ) (C : ℝ) :
    Prop where
  one : 1 ≤ C
  second : Bound p q x M 1 (H p q) C
  third : Bound p q x M 2 (T p q) C
  changeH : ∀ y, dist x y ≤ reach p x M →
    2^M * (gap p x * ‖H p q y - H p q x‖) ≤ C * slope p q x
  changeT : ∀ y, dist x y ≤ reach p x M →
    2^M * (gap p x ^ 2 * ‖T p q y - T p q x‖) ≤ C * slope p q x

theorem uniform :
    ∃ C : ℝ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {x : Space}, (∃ i, q i ≠ 0) → (∀ i, x ≠ p i) → ∀ M, Control p q x M C := by
  have r1 := radial_deriv radial
  have r2 := radial_deriv r1
  have r3 := radial_deriv r2
  have r4 := radial_deriv r3
  obtain ⟨A,a,h2⟩ := local_bound (k := 1) r2
  obtain ⟨B,b,h3⟩ := local_bound (k := 2) r3
  obtain ⟨D,d,h4⟩ := local_bound (k := 3) r4
  let C := A+B+D
  have one : 1 ≤ C := by unfold C; linarith
  refine ⟨C,?_⟩
  intro n _ p q x live off M
  have s1 := sources_deriv radial (sources p q)
  have s2 := sources_deriv r1 s1
  have s3 := sources_deriv r2 s2
  have s4 := sources_deriv r3 s3
  have m2 : Bound p q x M 1 (H p q) C :=
    mono live off (h2 s2 live off M) (by unfold C; linarith)
  have m3 : Bound p q x M 2 (T p q) C :=
    mono live off (h3 s3 live off M) (by unfold C; linarith)
  have m4 : Bound p q x M 3 (fderiv ℝ (T p q)) C :=
    mono live off (h4 s4 live off M) (by unfold C; linarith)
  refine ⟨one,m2,m3,?_,?_⟩
  · intro y hy
    simpa only [pow_one] using delta (F := H p q) (k := 1) live off one hy
      (fun _ hz => (analyticAt_field hz q).fderiv.fderiv.differentiableAt) m3
  · intro y hy
    exact delta (F := T p q) (k := 2) live off one hy
      (fun _ hz => (analyticAt_field hz q).fderiv.fderiv.fderiv.differentiableAt) m4

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspBounds
