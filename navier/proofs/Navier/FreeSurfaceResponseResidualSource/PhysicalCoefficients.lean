import Navier.FreeSurfaceResponseResidualSource.ReconstructionAssembly
import Navier.FreeSurfaceResponseResidualSource.ReconstructionSelectionsContact
import Navier.FreeSurfaceResponseResidualSource.PhysicalBasis

/-! Original BE/Radau coefficients and exact regrouping of the emitted flat
shape/stage traversal. The unused third BE weight vanishes by the actual table. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response ReconstructionAssembly
open Navier.FreeSurfaceResponse

def wordQ (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component : Fin 3) (index : Fin 8) (stage : Fin 3) : ℚ :=
  ResidualWords.rationalWord (originalWord receipt mode phase component index stage).val

def amplitude (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component : Fin 3) (index : Fin 8) (power : Fin 3) : ℚ :=
  ∑ stage : Fin 3, ReconstructionSelections.weight receipt.method power stage *
    wordQ receipt mode phase component index stage

def activeAmplitude (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component power : Fin 3) (index : Fin 8) : ℚ :=
  if index.val < (shapeCount receipt component).val then amplitude receipt mode phase component index power else 0

def w (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) : ClampedPolynomial :=
  PhysicalBasis.w (activeAmplitude receipt mode phase 0 power)

def zeta (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) : ClampedPolynomial :=
  PhysicalBasis.zeta (activeAmplitude receipt mode phase 1 power)

def eta (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) : ℚ :=
  amplitude receipt mode phase 2 0 power

theorem euler_amplitude (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component : Fin 3) (index : Fin 8) (power : Fin 3) (method : receipt.method = .BackwardEuler) :
    amplitude receipt mode phase component index power =
      ResidualMoments.eulerCoefficients (wordQ receipt mode phase component index 0)
        (wordQ receipt mode phase component index 1) power := by
  unfold amplitude
  rw [method]
  exact ReconstructionSelectionsContact.euler_action _ power

theorem radau_amplitude (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component : Fin 3) (index : Fin 8) (power : Fin 3) (method : receipt.method = .RadauIIA) :
    (amplitude receipt mode phase component index power : ℝ) =
      ResidualMoments.radauCoefficients (wordQ receipt mode phase component index 0 : ℝ)
        (wordQ receipt mode phase component index 1 : ℝ) (wordQ receipt mode phase component index 2 : ℝ) power := by
  have action := ReconstructionSelectionsContact.radau_action (wordQ receipt mode phase component index) power
  have cast := TemporalTable.radau_coefficients_cast (wordQ receipt mode phase component index 0)
    (wordQ receipt mode phase component index 1) (wordQ receipt mode phase component index 2) power
  unfold amplitude
  rw [method, action]
  exact cast

private theorem sum_blocks (count stages : Nat) (positive : 0 < stages) (term : Nat → Nat → ℚ) :
    (∑ cursor ∈ Finset.range (count*stages), term (cursor/stages) (cursor%stages)) =
      ∑ index ∈ Finset.range count, ∑ stage ∈ Finset.range stages, term index stage := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro stage inside
    have bound := Finset.mem_range.mp inside
    simp [Nat.add_comm (count*stages) stage, Nat.add_mul_div_right, positive,
      Nat.div_eq_of_lt bound, Nat.mod_eq_of_lt bound]

private theorem sum_first (count : Nat) (bound : count ≤ 8) (term : Fin 8 → ℚ) :
    (∑ index ∈ Finset.range count, if inside : index < 8 then term ⟨index, inside⟩ else 0) =
      ∑ index : Fin 8, if index.val < count then term index else 0 := by
  rw [Finset.sum_fin_eq_sum_range]
  let value := fun index : Nat => if inside : index < 8 then
    if index < count then term ⟨index, inside⟩ else 0 else 0
  have left : (∑ index ∈ Finset.range count, if inside : index < 8 then term ⟨index, inside⟩ else 0) =
      ∑ index ∈ Finset.range count, value index := by
    apply Finset.sum_congr rfl
    intro index inside
    have current := Finset.mem_range.mp inside
    simp only [value, if_pos current]
  rw [left]
  apply Finset.sum_subset (Finset.range_mono bound)
  intro index _ outside
  have not_current : ¬index < count := by simpa only [Finset.mem_range] using outside
  simp [value, not_current]

private theorem stage_sum (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component power : Fin 3) (depth : Nat) (index : Fin 8) :
    (∑ stage ∈ Finset.range (stageCount receipt.method),
      if inside : stage < 3 then contributionValue receipt mode phase component power depth index ⟨stage, inside⟩ else 0) =
      spatialWeight component index depth * amplitude receipt mode phase component index power := by
  cases method : receipt.method <;> fin_cases power
  all_goals norm_num [stageCount, method, contributionValue, amplitude, wordQ,
    ReconstructionSelections.weight, ReconstructionSelections.pair, Finset.sum_range_succ, Fin.sum_univ_succ]
  all_goals try rw [show (⟨2, by decide⟩ : Fin 3) = 2 from by decide]
  all_goals ring

theorem reconstruction_sum (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component power : Fin 3) (depth : Nat) (bound : (shapeCount receipt component).val ≤ 8) :
    reconstructionValue receipt mode phase component power depth =
      ∑ index : Fin 8, spatialWeight component index depth * activeAmplitude receipt mode phase component power index := by
  let term := fun index stage : Nat => if hi : index < 8 then
    if hs : stage < 3 then contributionValue receipt mode phase component power depth ⟨index, hi⟩ ⟨stage, hs⟩ else 0 else 0
  have positive : 0 < stageCount receipt.method := by cases receipt.method <;> decide
  change (∑ cursor ∈ Finset.range ((shapeCount receipt component).val * stageCount receipt.method),
    term (cursor / stageCount receipt.method) (cursor % stageCount receipt.method)) = _
  rw [sum_blocks _ _ positive]
  have regroup : (∑ index ∈ Finset.range (shapeCount receipt component).val,
      ∑ stage ∈ Finset.range (stageCount receipt.method), term index stage) =
      ∑ index ∈ Finset.range (shapeCount receipt component).val,
        if inside : index < 8 then spatialWeight component ⟨index, inside⟩ depth *
          amplitude receipt mode phase component ⟨index, inside⟩ power else 0 := by
    apply Finset.sum_congr rfl
    intro index current
    have inside : index < 8 := lt_of_lt_of_le (Finset.mem_range.mp current) bound
    simp only [term, dif_pos inside]
    exact stage_sum receipt mode phase component power depth ⟨index, inside⟩
  rw [regroup, sum_first _ bound (fun index => spatialWeight component index depth *
    amplitude receipt mode phase component index power)]
  apply Finset.sum_congr rfl
  intro index _
  simp only [activeAmplitude]
  split_ifs <;> simp

theorem reconstruction_w (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) (depth : Nat)
    (bound : receipt.operator.order.poloidal.val ≤ 8) :
    reconstructionValue receipt mode phase 0 power depth = (w receipt mode phase power).polynomial.coeff depth := by
  rw [reconstruction_sum receipt mode phase 0 power depth (by simpa [shapeCount] using bound),
    w, PhysicalBasis.w_coeff]
  apply Finset.sum_congr rfl
  intro index _
  simp only [spatialWeight, ↓reduceIte]
  ring

theorem reconstruction_chi (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) (depth : Nat)
    (bound : receipt.operator.order.transverse.val ≤ 8) :
    reconstructionValue receipt mode phase 1 power depth = (zeta receipt mode phase power).polynomial.derivative.coeff depth := by
  rw [reconstruction_sum receipt mode phase 1 power depth (by simpa [shapeCount] using bound),
    zeta, PhysicalBasis.chi_coeff]
  apply Finset.sum_congr rfl
  intro index _
  norm_num [spatialWeight]
  ring

theorem reconstruction_eta (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) :
    reconstructionValue receipt mode phase 2 power 0 = eta receipt mode phase power := by
  rw [reconstruction_sum receipt mode phase 2 power 0 (by simp [shapeCount])]
  simp [activeAmplitude, shapeCount, spatialWeight, eta]

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalCoefficients
