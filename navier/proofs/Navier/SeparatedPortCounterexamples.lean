import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp and failed separated-port bounds at unit scale -/

namespace Navier.SeparatedPortCounterexamples

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def observe (i : Fin n) : Space n →L[ℝ] ℝ := EuclideanSpace.proj i

def inject (j : Fin n) : ℝ →L[ℝ] Space n := toSpanSingleton ℝ (EuclideanSpace.single j 1)

theorem observe_norm (i : Fin n) : ‖observe i‖ = 1 := by
  apply le_antisymm
  · apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact PiLp.norm_apply_le x i
  · simpa [observe] using (observe i).le_opNorm (EuclideanSpace.single i 1)

theorem inject_norm (j : Fin n) : ‖inject j‖ = 1 := by simp [inject]

theorem separated {i j : Fin n} (h : i ≠ j) : (observe i).comp (inject j) = 0 := by
  apply ext_ring
  simp [observe, inject, h]

def transfer (H : Space n ≃L[ℝ] Space n) (i j : Fin n) : ℝ →L[ℝ] ℝ :=
  (observe i).comp (H.symm.toContinuousLinearMap.comp (inject j))

private def unitFormEquiv (A : Space n →ₗ[ℝ] Space n)
    (h : ∀ x, ⟪A x, x⟫_ℝ = ‖x‖ ^ 2) : Space n ≃L[ℝ] Space n :=
  (LinearEquiv.ofInjectiveEndo A (by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    simpa [hx] using (h x).symm)).toContinuousLinearEquiv

/-- A skew coupling along the path 0, 1, 2. -/
def pathMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, -t, 0; t, 1, -t; 0, t, 1]

theorem path_form (t : ℝ) (x : Space 3) :
    ⟪(Matrix.toLpLin 2 2 (pathMatrix t)) x, x⟫_ℝ = ‖x‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
    Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, pathMatrix]
  ring

def path (t : ℝ) : Space 3 ≃L[ℝ] Space 3 :=
  unitFormEquiv (Matrix.toLpLin 2 2 (pathMatrix t)) (path_form t)

theorem path_apply (t : ℝ) (x : Space 3) :
    path t x = (Matrix.toLpLin 2 2 (pathMatrix t)) x := rfl

theorem path_inverse_source (t : ℝ) :
    (path t).symm (inject 2 1) =
      !₂[t ^ 2 / (1 + 2 * t ^ 2), t / (1 + 2 * t ^ 2), (1 + t ^ 2) / (1 + 2 * t ^ 2)] := by
  rw [ContinuousLinearEquiv.symm_apply_eq, path_apply]
  have hd : 0 < 1 + 2 * t ^ 2 := by positivity
  ext i
  fin_cases i <;>
    simp (config := { decide := true }) [Matrix.toLpLin_apply, pathMatrix, inject] <;>
    field_simp <;> ring

theorem path_transfer (t : ℝ) :
    ‖transfer (path t) 0 2‖ = t ^ 2 / (1 + 2 * t ^ 2) := by
  rw [← (toSpanSingletonLIE ℝ ℝ).symm.norm_map (transfer (path t) 0 2)]
  simp only [toSpanSingletonLIE_symm_apply, transfer, comp_apply, ContinuousLinearEquiv.coe_coe,
    path_inverse_source, observe, EuclideanSpace.coe_proj, Real.norm_eq_abs]
  change |t ^ 2 / (1 + 2 * t ^ 2)| = _
  exact abs_of_nonneg (by positivity)

/-- Even with both corner entries zero, no uniform improvement over one half follows. -/
theorem no_smaller_banded_bound {c : ℝ} (hc : c < 1 / 2) :
    ∃ t : ℝ, 0 < t ∧
      (∀ x, ⟪path t x, x⟫_ℝ = ‖x‖ ^ 2) ∧
      ‖observe (0 : Fin 3)‖ = 1 ∧ ‖inject (2 : Fin 3)‖ = 1 ∧
      (observe 0).comp (inject (2 : Fin 3)) = 0 ∧
      (observe 0).comp ((path t).toContinuousLinearMap.comp (inject 2)) = 0 ∧
      (observe 2).comp ((path t).toContinuousLinearMap.comp (inject 0)) = 0 ∧
      c < ‖transfer (path t) 0 2‖ := by
  have h : 0 < 1 - 2 * c := by linarith
  let t := Real.sqrt (1 / (1 - 2 * c))
  refine ⟨t, by unfold t; positivity, path_form t, observe_norm _, inject_norm _,
    separated (by decide), ?_, ?_, ?_⟩
  · apply ext_ring
    simp [inject, observe, path_apply, Matrix.toLpLin_apply, pathMatrix]
  · apply ext_ring
    simp [inject, observe, path_apply, Matrix.toLpLin_apply, pathMatrix]
  · rw [path_transfer, lt_div_iff₀ (by positivity)]
    have heq : t ^ 2 * (1 - 2 * c) = 1 := by
      rw [show t ^ 2 = _ from Real.sq_sqrt (by positivity : 0 ≤ 1 / (1 - 2 * c)),
        div_mul_cancel₀ _ h.ne']
    linarith

/-- Exact equality in the disk and the separated transfer bound. -/
theorem separated_saturation :
    ∃ H : Space 2 ≃L[ℝ] Space 2,
      (∀ x, ⟪H x, x⟫_ℝ = ‖x‖ ^ 2) ∧
      ‖observe (0 : Fin 2)‖ = 1 ∧ ‖inject (1 : Fin 2)‖ = 1 ∧
      (observe 0).comp (inject (1 : Fin 2)) = 0 ∧
      transfer H 0 1 = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧
      ∀ z, ‖H.symm z - (1 / 2 : ℝ) • z‖ = ‖z‖ / 2 := by
  let A : Space 2 →ₗ[ℝ] Space 2 := Matrix.toLpLin 2 2 !![1, -1; 1, 1]
  have hA (x : Space 2) : ⟪A x, x⟫_ℝ = ‖x‖ ^ 2 := by
    simp [A, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_two]
    ring
  let H := unitFormEquiv A hA
  refine ⟨H, hA, observe_norm _, inject_norm _, separated (by decide), ?_, ?_⟩
  · have hinv : H.symm (inject 1 1) = !₂[1 / 2, 1 / 2] := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      change inject 1 1 = A _
      ext i
      fin_cases i <;> norm_num [A, Matrix.toLpLin_apply, inject]
    apply ext_ring
    change H.symm (inject 1 1) 0 = (1 / 2 : ℝ) * 1
    rw [hinv, mul_one]
    rfl
  · intro z
    have heq : ⟪H (H.symm z), H.symm z⟫_ℝ = ‖H.symm z‖ ^ 2 := hA _
    rw [H.apply_symm_apply, real_inner_comm] at heq
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real,
      real_inner_smul_right, heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    ring

/-- Swapping the coordinates has inverse norm one and returns the entire source. -/
theorem inverse_norm_insufficient :
    ∃ H : Space 2 ≃L[ℝ] Space 2,
      ‖H.symm.toContinuousLinearMap‖ = 1 ∧
      ‖observe (0 : Fin 2)‖ = 1 ∧ ‖inject (1 : Fin 2)‖ = 1 ∧
      (observe 0).comp (inject (1 : Fin 2)) = 0 ∧
      ¬ (∀ x, ‖x‖ ^ 2 ≤ ⟪H x, x⟫_ℝ) ∧
      transfer H 0 1 = ContinuousLinearMap.id ℝ ℝ := by
  let S := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
  refine ⟨S.toContinuousLinearEquiv, S.symm.norm_toContinuousLinearMap,
    observe_norm _, inject_norm _, separated (by decide), ?_, ?_⟩
  · intro h
    have hx := h (EuclideanSpace.single 1 1)
    change _ ≤ ⟪S (EuclideanSpace.single 1 1), _⟫_ℝ at hx
    norm_num [S, EuclideanSpace.single, LinearIsometryEquiv.piLpCongrLeft_single,
      PiLp.inner_apply, Fin.sum_univ_two, PiLp.single_apply] at hx
  · apply ext_ring
    change S.symm (inject 1 1) 0 = 1
    simp [S, inject, EuclideanSpace.single, LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_single]

end

end Navier.SeparatedPortCounterexamples

/-- info: 'Navier.SeparatedPortCounterexamples.path_inverse_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SeparatedPortCounterexamples.path_inverse_source

/-- info: 'Navier.SeparatedPortCounterexamples.path_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SeparatedPortCounterexamples.path_transfer

/-- info: 'Navier.SeparatedPortCounterexamples.no_smaller_banded_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SeparatedPortCounterexamples.no_smaller_banded_bound

/-- info: 'Navier.SeparatedPortCounterexamples.separated_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SeparatedPortCounterexamples.separated_saturation

/-- info: 'Navier.SeparatedPortCounterexamples.inverse_norm_insufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SeparatedPortCounterexamples.inverse_norm_insufficient
