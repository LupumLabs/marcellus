import Max.Remeshing.RemeshingProjectionWindow
import Max.Remeshing.RemeshingSignedReturn

/-! A signed read can factor through selected charges pulled along the full word. -/

namespace Max.RemeshingPulledRead

open RemeshingProjectionCycle (Projection loss wordMap)
open RemeshingProjectionWindow (WindowStep ChargesBounded windowForm windowForm_le_loss)
open LinearMap (BilinForm)

set_option autoImplicit false

variable {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [AddCommGroup Z] [Module ℝ Z]

/-- The lower form on the declared starting coordinates. -/
def pulledCharge (w : List (WindowStep H)) (start : Z →ₗ[ℝ] H) : BilinForm ℝ Z :=
  (windowForm w).comp start start

/-- The defect is bound to the same ordered targets and the same starting coordinates. -/
noncomputable def signedDefect (w : List (WindowStep H)) (start : Z →ₗ[ℝ] H) (read : H →ₗ[ℝ] ℝ) :
    Z →ₗ[ℝ] ℝ :=
  RemeshingSignedReturn.defect start ((wordMap (w.map WindowStep.target)).comp start) read

private theorem window_symmetric (w : List (WindowStep H))
    (symm : ∀ e ∈ w, e.charge.IsSymm) : (windowForm w).IsSymm := by
  induction w with
  | nil => exact ⟨fun _ _ => rfl⟩
  | cons e tail ih =>
    have rest := ih (fun f member => symm f (List.mem_cons_of_mem e member))
    refine ⟨fun x y => ?_⟩
    change e.charge x y + windowForm tail (e.target x) (e.target y) =
      e.charge y x + windowForm tail (e.target y) (e.target x)
    rw [(symm e (List.mem_cons_self ..)).eq, rest.eq (e.target x) (e.target y)]

theorem pulledCharge_psd (w : List (WindowStep H)) (start : Z →ₗ[ℝ] H)
    (symm : ∀ e ∈ w, e.charge.IsSymm)
    (bounded : ∀ z, ChargesBounded w (start z)) : (pulledCharge w start).IsPosSemidef := by
  exact ⟨⟨fun x y => (window_symmetric w symm).eq (start x) (start y)⟩,
    ⟨fun z => (windowForm_le_loss w (start z) (bounded z)).1⟩⟩

/-- A dual solve against the pulled form certifies the signed tolerance on the
actual route. The form only needs to cover the requested row. -/
theorem witness_certifies (w : List (WindowStep H)) (start : Z →ₗ[ℝ] H)
    (read : H →ₗ[ℝ] ℝ) (b : Z) (cap : ℝ)
    (symm : ∀ e ∈ w, e.charge.IsSymm) (bounded : ∀ z, ChargesBounded w (start z))
    (solved : pulledCharge w start b = signedDefect w start read)
    (budget : signedDefect w start read b ≤ cap) :
    0 ≤ cap ∧
      ∀ z, (signedDefect w start read z)^2 ≤ cap * (2 * loss (w.map WindowStep.target) (start z)) := by
  have least := RemeshingSignedReturn.witness_isLeast (pulledCharge_psd w start symm bounded) solved
  have nonneg := least.1.1.trans budget
  refine ⟨nonneg, fun z => (least.1.2 z).trans ?_⟩
  calc
    _ ≤ cap * pulledCharge w start z z :=
      mul_le_mul_of_nonneg_right budget (windowForm_le_loss w (start z) (bounded z)).1
    _ ≤ _ := mul_le_mul_of_nonneg_left (windowForm_le_loss w (start z) (bounded z)).2 nonneg

/-- A read-visible null direction rules out this lower form as a certificate. -/
theorem no_witness_for_unseen_read (w : List (WindowStep H)) (start : Z →ₗ[ℝ] H)
    (read : H →ₗ[ℝ] ℝ) (z : Z)
    (psd : (pulledCharge w start).IsPosSemidef)
    (uncharged : pulledCharge w start z z = 0) (visible : signedDefect w start read z ≠ 0) :
    ¬ ∃ b, pulledCharge w start b = signedDefect w start read := by
  rintro ⟨b, solved⟩
  apply visible
  rw [← solved, psd.isSymm.eq, (RemeshingSignedReturn.zero_loss_iff_radical psd z).mp uncharged]
  rfl

section Control

private noncomputable def zeroTarget : Projection ℝ :=
  ⟨0, by intro x y; simp, by intro x; rfl⟩

private noncomputable def laterCharge : BilinForm ℝ ℝ := innerₗ ℝ

private noncomputable def controlWord : List (WindowStep ℝ) :=
  [⟨zeroTarget, 0⟩, ⟨zeroTarget, laterCharge⟩]

private theorem control_bounded (z : ℝ) : ChargesBounded controlWord z := by
  simp [controlWord, ChargesBounded, zeroTarget, laterCharge, sq_nonneg]

private theorem control_symmetric : ∀ e ∈ controlWord, e.charge.IsSymm := by
  intro e he
  simp only [controlWord, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨fun _ _ => rfl⟩
  · refine ⟨fun x y => ?_⟩
    change innerₗ ℝ x y = innerₗ ℝ y x
    simpa only [innerₗ_apply_apply] using real_inner_comm y x

/-- The unpulled final charge sees the unit input. Its actual incoming state
is zero. The omitted first projection accounts for the entire physical loss. -/
theorem uncharged_prefix_control :
    laterCharge 1 1 = 1 ∧ pulledCharge controlWord LinearMap.id 1 1 = 0 ∧
      signedDefect controlWord LinearMap.id LinearMap.id 1 = -1 ∧
      2 * loss (controlWord.map WindowStep.target) 1 = 1 ∧
      ¬ ∃ b, pulledCharge controlWord LinearMap.id b =
        signedDefect controlWord LinearMap.id LinearMap.id := by
  have lower : pulledCharge controlWord LinearMap.id 1 1 = 0 := by
    simp [pulledCharge, controlWord, windowForm, zeroTarget, laterCharge]
  have defect : signedDefect controlWord LinearMap.id LinearMap.id 1 = -1 := by
    simp [signedDefect, controlWord, RemeshingSignedReturn.defect_apply, zeroTarget]
  have refuse := no_witness_for_unseen_read controlWord LinearMap.id LinearMap.id 1
    (pulledCharge_psd controlWord LinearMap.id control_symmetric control_bounded) lower
    (defect.trans_ne (by norm_num))
  refine ⟨?_, lower, defect, ?_, refuse⟩
  · norm_num [laterCharge, innerₗ_apply_apply, real_inner_self_eq_norm_sq]
  · norm_num [controlWord, RemeshingProjectionCycle.word_loss, zeroTarget]

end Control

end Max.RemeshingPulledRead

/-- info: 'Max.RemeshingPulledRead.witness_certifies' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPulledRead.witness_certifies

/-- info: 'Max.RemeshingPulledRead.uncharged_prefix_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPulledRead.uncharged_prefix_control
