import Max.Arithmetic.ExclusionCompleteness
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.LinearAlgebra.Pi

/-! An exact information benchmark for a scalar target on a finite class of completions. -/

namespace Max.ExteriorTargetInformation

set_option autoImplicit false
noncomputable section

variable {Case : Type*} [Fintype Case] {State Residual : Case → Type*}
  [∀ i, AddCommGroup (State i)] [∀ i, Module ℝ (State i)]
  [∀ i, NormedAddCommGroup (Residual i)] [∀ i, NormedSpace ℝ (Residual i)]
  {Observed : Type*} [AddCommGroup Observed] [Module ℝ Observed]

private def sumMaps {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (maps : ∀ i, State i →ₗ[ℝ] Y) : ((i : Case) → State i) →ₗ[ℝ] Y :=
  ∑ i, (maps i).comp (LinearMap.proj i)

private theorem sumMaps_apply {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (maps : ∀ i, State i →ₗ[ℝ] Y) (x : ∀ i, State i) :
    sumMaps maps x = ∑ i, maps i (x i) := by
  simp [sumMaps]

omit [∀ i, Module ℝ (State i)] in
private theorem sum_at_single {Y : Type*} [AddCommMonoid Y] [DecidableEq Case]
    (f : ∀ j, State j → Y) (zero : ∀ j, f j 0 = 0) (i : Case) (x : State i) :
    (∑ j, f j (Pi.single i x j)) = f i x := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj x, zero]
  · simp

private def residualBudget (D : ∀ i, State i →ₗ[ℝ] Residual i) (ε : NNReal) :
    Seminorm ℝ ((i : Case) → State i) :=
  ε • ∑ i, (normSeminorm ℝ (Residual i)).comp ((D i).comp (LinearMap.proj i))

private theorem residualBudget_apply (D : ∀ i, State i →ₗ[ℝ] Residual i) (ε : NNReal)
    (x : ∀ i, State i) : residualBudget D ε x = (ε : ℝ) * ∑ i, ‖D i (x i)‖ := by
  have evaluate (s : Finset Case) :
      (∑ i ∈ s, (normSeminorm ℝ (Residual i)).comp ((D i).comp (LinearMap.proj i))) x =
        ∑ i ∈ s, ‖D i (x i)‖ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s fresh ih => simp [Finset.sum_insert fresh, ih, Seminorm.comp_apply]
  rw [residualBudget, Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul, evaluate]

/-- A single linear factor exists exactly when every balanced collection of compatible
residuals obeys the error budget. `observe` reads the common retained original IDs. -/
theorem exists_common_iff_balanced (D : ∀ i, State i →ₗ[ℝ] Residual i)
    (T : ∀ i, State i →ₗ[ℝ] ℝ) (observe : ∀ i, Residual i →ₗ[ℝ] Observed) (ε : NNReal) :
    (∃ W : Observed →ₗ[ℝ] ℝ, ∀ i x, |T i x - W (observe i (D i x))| ≤ (ε : ℝ) * ‖D i x‖) ↔
      ∀ x : ∀ i, State i, (∑ i, observe i (D i (x i))) = 0 →
        |∑ i, T i (x i)| ≤ (ε : ℝ) * ∑ i, ‖D i (x i)‖ := by
  constructor
  · rintro ⟨W, bound⟩ x balanced
    calc
      |∑ i, T i (x i)| = |∑ i, (T i (x i) - W (observe i (D i (x i))))| := by
        rw [Finset.sum_sub_distrib, ← map_sum, balanced, map_zero, sub_zero]
      _ ≤ ∑ i, |T i (x i) - W (observe i (D i (x i)))| :=
        by simpa only [Real.norm_eq_abs] using
          norm_sum_le (Finset.univ : Finset Case) (fun i => T i (x i) - W (observe i (D i (x i))))
      _ ≤ ∑ i, (ε : ℝ) * ‖D i (x i)‖ := Finset.sum_le_sum fun i _ => bound i (x i)
      _ = _ := (Finset.mul_sum _ _ _).symm
  · intro balanced
    let observed := sumMaps (fun i => (observe i).comp (D i))
    let target := sumMaps T
    have dominated (x : LinearMap.ker observed) :
        (target.comp (LinearMap.ker observed).subtype) x ≤ residualBudget D ε x := by
      have zero : ∑ i, observe i (D i ((x : ∀ i, State i) i)) = 0 := by
        simpa only [observed, sumMaps_apply, LinearMap.comp_apply] using LinearMap.mem_ker.mp x.2
      simpa only [target, LinearMap.comp_apply, Submodule.subtype_apply, sumMaps_apply,
        residualBudget_apply] using (le_abs_self _).trans (balanced x zero)
    obtain ⟨remainder, agrees, bound⟩ :=
      Module.Dual.exists_extension_of_le_seminorm_real (LinearMap.ker observed) _ dominated
    have vanishes : LinearMap.ker observed ≤ LinearMap.ker (target - remainder) := by
      intro x hx
      apply LinearMap.mem_ker.mpr
      exact sub_eq_zero.mpr (agrees ⟨x, hx⟩).symm
    obtain ⟨W, factor⟩ := ExclusionCompleteness.exists_factor_of_ker_le observed _ vanishes
    refine ⟨W, fun i x => ?_⟩
    classical
    let states : ∀ j, State j := Pi.single i x
    have h := bound states
    have atState : target states - W (observed states) = remainder states := by
      have eq : W (observed states) = target states - remainder states := LinearMap.congr_fun factor states
      rw [eq, sub_sub_cancel]
    have targetAt : target states = T i x := by
      rw [sumMaps_apply]
      exact sum_at_single (fun j y => T j y) (fun j => map_zero (T j)) i x
    have observeAt : observed states = observe i (D i x) := by
      rw [sumMaps_apply]
      exact sum_at_single (fun j y => observe j (D j y)) (fun j => by simp) i x
    have residualAt : (∑ j, ‖D j (states j)‖) = ‖D i x‖ :=
      sum_at_single (fun j y => ‖D j y‖) (fun j => by simp) i x
    rw [← atState, targetAt, observeAt, residualBudget_apply, residualAt] at h
    exact h

end
end Max.ExteriorTargetInformation

/-- info: 'Max.ExteriorTargetInformation.exists_common_iff_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetInformation.exists_common_iff_balanced
