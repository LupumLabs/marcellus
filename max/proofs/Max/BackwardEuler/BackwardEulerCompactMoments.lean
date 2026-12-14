import Max.BackwardEuler.BackwardEulerMomentEnclosure
import Max.BackwardEuler.BackwardEulerGroupedMoments
import Max.BackwardEuler.BackwardEulerWindowMoments

/-! # From directed interval containment to an exact grouped Euler law -/

namespace Max.BackwardEulerMomentEnclosure

open Max.BackwardEulerGroupedMoments (GroupBox nominalVertex correctedWeight coalescedWeight)
open Max.LossRelative (implicitEuler exactFlow implicitEuler_mem_convexHull_exactFlow_of_power_moments)
open Set
open scoped BigOperators NNReal

set_option autoImplicit false
noncomputable section

variable {J : Type*} [Fintype J] {m : ℕ}

/-- Each expression denotes a true grouped moment, with the submitted degree
and exact local masses. -/
def trueGroupMoment (node : J → ℚ) (weight : Fin (m + 1) → J → ℚ) (degree : Fin m → ℕ)
    (k : Fin (m + 1)) (i : Fin m) : ℚ :=
  ∑ j, weight k j * node j ^ degree i

/-- The directed interval replay accepts a coordinate only when its whole
computed interval lies in the declared nominal box. -/
structure CheckedMomentIntervals (precision : ℕ) (node : J → ℚ) (weight : Fin (m + 1) → J → ℚ)
    (degree : Fin m → ℕ) (target : Fin m → ℚ) (radius tolerance : ℚ) : Prop where
  dim_pos : 0 < m
  radius_pos : 0 < radius
  tolerance_nonneg : 0 ≤ tolerance
  error_bound : tolerance ≤ radius / (32 * (m : ℚ) * ((m : ℚ) + 1))
  node_nonneg : ∀ j, 0 ≤ node j
  node_le_one : ∀ j, node j ≤ 1
  local_nonneg : ∀ k j, 0 ≤ weight k j
  local_sum : ∀ k, ∑ j, weight k j = 1
  node_used : ∀ j, ∃ k, 0 < weight k j
  contained : ∀ k i,
    let bounds := momentBounds precision node (weight k) node_nonneg node_le_one (degree i)
    nominalVertex target radius k i - tolerance ≤ bounds.1 ∧
      bounds.2 ≤ nominalVertex target radius k i + tolerance

variable {precision : ℕ} {node : J → ℚ} {weight : Fin (m + 1) → J → ℚ}
  {degree : Fin m → ℕ} {target : Fin m → ℚ} {radius tolerance : ℚ}

/-- The checked intervals enclose the true expressions used by the inverse. -/
theorem CheckedMomentIntervals.groupBox
    (checked : CheckedMomentIntervals precision node weight degree target radius tolerance) :
    GroupBox target (trueGroupMoment node weight degree) radius tolerance := by
  refine ⟨checked.dim_pos, checked.radius_pos, checked.tolerance_nonneg, checked.error_bound, ?_⟩
  intro k i
  obtain ⟨_, lower, upper, _⟩ := momentBounds_spec precision node (weight k) checked.node_nonneg
    checked.node_le_one (checked.local_nonneg k) (checked.local_sum k) (degree i)
  obtain ⟨left, right⟩ := checked.contained k i
  unfold trueGroupMoment
  rw [abs_le]
  exact ⟨by linarith only [left, lower], by linarith only [upper, right]⟩

/-- An exact weight expression on the submitted nodes. Its inverse consumes
the true moments from the original powers. -/
def compactMomentMass (node : J → ℚ) (weight : Fin (m + 1) → J → ℚ) (degree : Fin m → ℕ)
    (target : Fin m → ℚ) (radius : ℚ) (j : J) : ℚ :=
  coalescedWeight (correctedWeight (trueGroupMoment node weight degree) radius target) weight j

/-- Directed containment establishes exact, strictly positive masses and all
target moments through the fixed inverse expression. -/
theorem CheckedMomentIntervals.exact_law
    (checked : CheckedMomentIntervals precision node weight degree target radius tolerance) :
    (∀ j, 0 < compactMomentMass node weight degree target radius j) ∧
      (∑ j, compactMomentMass node weight degree target radius j = 1) ∧
      ∀ i, ∑ j, compactMomentMass node weight degree target radius j * node j ^ degree i = target i := by
  exact checked.groupBox.coalesced_exact target
    (fun i => by simpa only [sub_self, abs_zero] using checked.tolerance_nonneg)
    weight (fun j i => node j ^ degree i) checked.local_nonneg checked.local_sum checked.node_used
    (fun _ _ => rfl)

/-- The compact exact law is valid for the physical Euler window once the
target, support cutoff, and complete spectral cover have been bound. -/
theorem CheckedMomentIntervals.exactFlow_window {N : Type*} [Fintype N] [DecidableEq N]
    {L : Matrix N N ℝ} (checked : CheckedMomentIntervals precision node weight degree target radius tolerance)
    (psd : L.PosSemidef) (h H : ℝ≥0) {rate : ℝ} (hrate : 0 < rate)
    (cover : ∀ i, psd.isHermitian.eigenvalues i = 0 ∨
      ∃ v : Fin m, psd.isHermitian.eigenvalues i = (degree v : ℝ) * rate)
    (deadline : ∀ j, Real.exp (-((H : ℝ) * rate)) ≤ (node j : ℝ))
    (targetValue : ∀ i, (target i : ℝ) = (1 + (h : ℝ) * ((degree i : ℝ) * rate))⁻¹) :
    implicitEuler L h ∈ convexHull ℝ (exactFlow L '' Iic H) := by
  let degrees := Finset.univ.image degree
  have covers (i : N) : psd.isHermitian.eigenvalues i = 0 ∨
      ∃ d ∈ degrees, psd.isHermitian.eigenvalues i = (d : ℝ) * rate := by
    rcases cover i with zero | ⟨v, value⟩
    · exact Or.inl zero
    · exact Or.inr ⟨degree v, Finset.mem_image_of_mem degree (Finset.mem_univ v), value⟩
  let mass (j : J) : ℚ := compactMomentMass node weight degree target radius j
  obtain ⟨positive, normalized, moments⟩ := checked.exact_law
  refine implicitEuler_mem_convexHull_exactFlow_of_power_moments psd h H hrate covers
    (fun j => (node j : ℝ)) (fun j => (mass j : ℝ))
    (fun j => ⟨deadline j, by exact_mod_cast checked.node_le_one j⟩)
    (fun j => by exact_mod_cast (positive j).le) (by exact_mod_cast normalized) ?_
  intro d hd
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
  rw [← targetValue i]
  exact_mod_cast moments i

namespace MomentIntervalControl

private def pilotNode : Fin 2 → ℚ := ![3 / 8, 5 / 8]

private def localMass (group : Fin 2) (j : Fin 2) : ℚ :=
  if group = j then 1 else 0

/-- Kernel evaluation checks both pilot boxes at their allowed tolerance. -/
theorem checked :
    CheckedMomentIntervals 3 pilotNode localMass (fun _ : Fin 1 => 1)
      (fun _ => 1 / 2) (1 / 8) (1 / 512) := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> decide +kernel
  · intro j
    fin_cases j <;> decide +kernel
  · intro k j
    fin_cases k <;> fin_cases j <;> decide +kernel
  · intro k
    fin_cases k <;> decide +kernel
  · intro j
    exact ⟨j, by simp [localMass]⟩
  · intro k i
    fin_cases k <;> fin_cases i <;> decide +kernel

end MomentIntervalControl

/-- info: 'Max.BackwardEulerMomentEnclosure.CheckedMomentIntervals.exactFlow_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CheckedMomentIntervals.exactFlow_window

end

end Max.BackwardEulerMomentEnclosure
