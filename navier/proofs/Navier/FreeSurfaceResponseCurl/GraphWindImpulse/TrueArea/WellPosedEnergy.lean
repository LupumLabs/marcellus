import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Mass
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.RealWakeCell

/-! Zero energy forces vanishing of the active real stage coordinates. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Continuation Projection
open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseDetail (Sector)
open Navier.FreeSurfaceResponseSource.Capture (stageCount)
open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

private theorem active_zero_of_energy_zero (p : RationalParameters) (order : Order)
    (inverse : CheckedInverse p order) (x : RealState)
    (zero : realEnergy (Wake.responseSlab p order) x = 0) (m : Fin 3) (r : Fin 17) (ph : Fin 2)
    (activeRow : active (order .poloidal) (order .transverse) r = 1) :
    x m r ph = 0 := by
  let u (s : Sector) (m : Fin 3) (ph : Fin 2) (i : ActiveShape order s) :=
    Wake.coefficientRate x s m ph i
  let kinetic (t : Fin 2) (m : Fin 3) (ph : Fin 2) :=
    let s := basisSector t
    u s m ph ⬝ᵥ (massBlockReal p order s m *ᵥ u s m ph)
  let height (m : Fin 3) (ph : Fin 2) := (x m heightRow ph)^2
  let restoring (m : Fin 3) := p.parameters.restoring (responseBand.frequency m)
  have energy := Wake.coefficient_energy_physical p order x
  change realEnergy (Wake.responseSlab p order) x = _ at energy
  rw [zero, slabKineticEnergy, massPair_as_blocks, Wake.coefficientSurfaceEnergy] at energy
  change 0 = (∑ t, ∑ n, ∑ a, kinetic t n a) / 2 + (∑ n, restoring n * ∑ a, height n a) / 2 at energy
  have kinetic_nonneg (t : Fin 2) (n : Fin 3) (a : Fin 2) : 0 ≤ kinetic t n a := by
    by_cases h : u (basisSector t) n a = 0
    · simp [kinetic, h]
    · exact le_of_lt (by simpa only [kinetic, star_trivial] using
        (massBlockReal_posDef inverse (basisSector t) n).dotProduct_mulVec_pos h)
  have restoring_pos (n : Fin 3) : 0 < restoring n :=
    p.parameters.restoring_pos (responseBand.frequency n)
  have height_nonneg (n : Fin 3) (a : Fin 2) : 0 ≤ height n a := sq_nonneg _
  have potential_nonneg (n : Fin 3) : 0 ≤ restoring n * ∑ a, height n a :=
    mul_nonneg (restoring_pos n).le (Finset.sum_nonneg fun a _ => height_nonneg n a)
  have kinetic_sum : 0 ≤ ∑ t, ∑ n, ∑ a, kinetic t n a :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun n _ =>
      Finset.sum_nonneg fun a _ => kinetic_nonneg t n a
  have potential_sum : 0 ≤ ∑ n, restoring n * ∑ a, height n a :=
    Finset.sum_nonneg fun n _ => potential_nonneg n
  have kinetic_zero : (∑ t, ∑ n, ∑ a, kinetic t n a) = 0 := by
    linarith only [energy, kinetic_sum, potential_sum]
  have potential_zero : (∑ n, restoring n * ∑ a, height n a) = 0 := by
    linarith only [energy, kinetic_sum, potential_sum]
  have velocity_zero (s : Sector) : u s m ph = 0 := by
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Finset.sum_nonneg fun n _ =>
      Finset.sum_nonneg fun a _ => kinetic_nonneg t n a)).1 kinetic_zero s.index (Finset.mem_univ _)
    have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ =>
      Finset.sum_nonneg fun a _ => kinetic_nonneg s.index n a)).1 hs m (Finset.mem_univ _)
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => kinetic_nonneg s.index m a)).1 hm ph
      (Finset.mem_univ _)
    change u (basisSector s.index) m ph ⬝ᵥ
      (massBlockReal p order (basisSector s.index) m *ᵥ u (basisSector s.index) m ph) = 0 at ha
    rw [basisSector_index] at ha
    by_contra h
    have positive := (massBlockReal_posDef inverse s m).dotProduct_mulVec_pos h
    rw [star_trivial, ha] at positive
    exact (lt_irrefl _ positive)
  rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · have hi : i.val < order .poloidal := by
      simpa [active, poloidalRow, i.isLt] using activeRow
    exact congrFun (velocity_zero .poloidal) ⟨i, hi⟩
  · have hi : i.val < order .transverse := by
      simpa [active, transverseRow, show ¬ 8 + i.val < 8 by omega,
        show 8 + i.val < 16 by omega] using activeRow
    exact congrFun (velocity_zero .transverse) ⟨i, hi⟩
  · have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ => potential_nonneg n)).1 potential_zero m
      (Finset.mem_univ _)
    have hp := (mul_eq_zero.mp hm).resolve_left (restoring_pos m).ne'
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => height_nonneg m a)).1 hp ph
      (Finset.mem_univ _)
    simpa [height] using ha

private theorem zero_realState (s : Wake.Slab) (m : Fin 3) :
    realState s m (0 : RealState) = 0 := by
  simp [realState, realForm, value]

private theorem realMode_active_zero (c : WindCell) (stages : RealStages)
    (fits : RealHomogeneous c 0 stages) (time : 0 < (c.duration : ℝ))
    (m : Fin 3) (j : Fin 2) (stage : j.val < stageCount c.method) :
    realState (Wake.slab c) m (stages j) = 0 := by
  let s := Wake.slab c
  have account := realMode_account c 0 stages fits time.ne' m
  change FreeSurfaceResponse.Temporal.energy (realState s m (realEndState c stages)) -
      FreeSurfaceResponse.Temporal.energy (realState s m (0 : RealState)) + _ + _ = 0 at account
  rw [zero_realState] at account
  simp only [FreeSurfaceResponse.Temporal.energy, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, sub_zero] at account
  have e_nonneg : 0 ≤ ‖realState s m (realEndState c stages)‖ ^ 2 / 2 := by positivity
  have loss_nonneg := realModeLoss_nonneg c 0 stages m
  have dissipation := mul_nonneg time.le (realModeDissipation_nonneg c stages m)
  have e_zero : ‖realState s m (realEndState c stages)‖ ^ 2 / 2 = 0 := by
    linarith only [account, e_nonneg, loss_nonneg, dissipation]
  have endpoint : realState s m (realEndState c stages) = 0 := by simpa using e_zero
  cases h : c.method with
  | BackwardEuler =>
    have jzero : j = 0 := by
      apply Fin.ext
      simp only [h, stageCount] at stage
      omega
    simpa only [jzero, realEndState, h, lastStage] using endpoint
  | RadauIIA =>
    have final : realState s m (stages 1) = 0 := by
      simpa only [realEndState, h, lastStage] using endpoint
    have loss_zero : realModeLoss c 0 stages m = 0 := by
      linarith only [account, e_nonneg, loss_nonneg, dissipation]
    rw [realModeLoss, h] at loss_zero
    change FreeSurfaceResponse.Temporal.radauLoss (realState s m 0)
      (fun i => realState s m (stages i)) = 0 at loss_zero
    have first : (3 : ℝ) • realState s m (stages 0) = 0 := by
      simpa [FreeSurfaceResponse.Temporal.radauLoss, FreeSurfaceResponse.Temporal.defect,
        zero_realState, final] using loss_zero
    fin_cases j
    · exact (smul_eq_zero.mp first).resolve_left (by norm_num)
    · exact final

/-- The zero initial state has no nonzero homogeneous stage on the active
rows. Radau's temporal defect fixes its first stage once its last stage is zero. -/
theorem homogeneous_active_zero (c : WindCell) (band : c.frequency = responseBand.frequency)
    (inverse : CheckedInverse c.parameters c.order) (stages : RealStages)
    (fits : RealHomogeneous c 0 stages) (time : 0 < (c.duration : ℝ))
    (j : Fin 2) (m : Fin 3) (r : Fin 17) (ph : Fin 2)
    (stage : j.val < stageCount c.method) (row : c.ActiveRow r) :
    stages j m r ph = 0 := by
  have slab : Wake.responseSlab c.parameters c.order = Wake.slab c := by
    change Wake.Slab.mk _ _ responseBand.frequency = Wake.Slab.mk _ _ c.frequency
    rw [band]
  have zero : realEnergy (Wake.responseSlab c.parameters c.order) (stages j) = 0 := by
    rw [slab]
    simp [realEnergy, FreeSurfaceResponse.Temporal.energy, realMode_active_zero c stages fits time _ j stage]
  exact active_zero_of_energy_zero c.parameters c.order inverse (stages j) zero m r ph row

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea
