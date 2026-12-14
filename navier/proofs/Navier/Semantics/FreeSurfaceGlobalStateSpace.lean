import Navier.Semantics.FreeSurfaceModeIndex
import Navier.Semantics.FreeSurfaceModeStateSpace
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The complete dependent horizontal Hilbert sum and its squared-energy tails. -/

namespace Navier.Semantics.FreeSurfaceGlobalStateSpace

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

section HilbertSum
variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

theorem lp2_summable (x : lp E 2) : Summable (fun i => ‖x i‖ ^ 2) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

theorem lp2_norm_sq (x : lp E 2) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

def ofFamily (x : ∀ i, E i) (hx : Summable (fun i => ‖x i‖ ^ 2)) : lp E 2 :=
  ⟨x, memℓp_gen (by simpa using hx)⟩

theorem ofFamily_apply (x : ∀ i, E i) (hx : Summable (fun i => ‖x i‖ ^ 2)) (i : ι) :
    ofFamily x hx i = x i := rfl

variable [DecidableEq ι]

def truncate (s : Finset ι) (x : lp E 2) : lp E 2 :=
  ∑ i ∈ s, lp.single 2 i (x i)

theorem truncate_apply (s : Finset ι) (x : lp E 2) (i : ι) :
    truncate s x i = if i ∈ s then x i else 0 := by
  classical
  simp only [truncate, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]

theorem norm_tail_sq (x : lp E 2) (s : Finset ι) :
    ‖x - truncate s x‖ ^ 2 = ∑' i : {i // i ∉ s}, ‖x i.1‖ ^ 2 := by
  have normTail : ‖x - ∑ i ∈ s, lp.single 2 i (x i)‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ i ∈ s, ‖x i‖ ^ 2 := by
    simpa using lp.norm_compl_sum_single (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x s
  have split := (lp2_summable x).sum_add_tsum_subtype_compl s
  have normTotal := lp2_norm_sq x
  unfold truncate
  linarith

theorem truncate_norm_sq (x : lp E 2) (s : Finset ι) :
    ‖truncate s x‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
  rw [lp2_norm_sq, tsum_eq_sum (s := s) (fun i hi => by rw [truncate_apply, if_neg hi]; simp)]
  exact Finset.sum_congr rfl (fun i hi => by rw [truncate_apply, if_pos hi])

theorem norm_tail_sq_le (x : lp E 2) (s : Finset ι) {B : ι → ℝ}
    (hB : Summable B) (bound : ∀ i, ‖x i‖ ^ 2 ≤ B i) :
    ‖x - truncate s x‖ ^ 2 ≤ (∑' i, B i) - ∑ i ∈ s, B i := by
  rw [norm_tail_sq]
  have tails := Summable.tsum_le_tsum (fun i : {i // i ∉ s} => bound i.1)
    ((lp2_summable x).subtype _) (hB.subtype _)
  have split := hB.sum_add_tsum_subtype_compl s
  linarith

/-- Summable squared energy, rather than summable coordinate norms, controls the tails uniformly. -/
theorem uniform_truncation {T : Type*} (S : Set T) (u : T → lp E 2) {B : ι → ℝ}
    (hB : Summable B) (bound : ∀ t ∈ S, ∀ i, ‖u t i‖ ^ 2 ≤ B i) :
    TendstoUniformlyOn (fun s t => truncate s (u t)) u atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε positive
  have close := (Metric.tendsto_nhds.mp hB.hasSum) (ε ^ 2) (sq_pos_of_pos positive)
  filter_upwards [close] with s hs
  intro t ht
  have tail := norm_tail_sq_le (u t) s hB (bound t ht)
  rw [Real.dist_eq, abs_sub_comm] at hs
  have small : (∑' i, B i) - ∑ i ∈ s, B i < ε ^ 2 := lt_of_le_of_lt (le_abs_self _) hs
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (u t - truncate s (u t))]

variable [∀ i, NormedSpace ℝ (E i)]

/-- Finite-coordinate continuity plus a summable squared-energy budget gives full lp2 continuity. -/
theorem continuousOn_of_squared_bound {T : Type*} [TopologicalSpace T] (S : Set T)
    (u : T → lp E 2) {B : ι → ℝ} (hB : Summable B)
    (bound : ∀ t ∈ S, ∀ i, ‖u t i‖ ^ 2 ≤ B i)
    (coordinates : ∀ i, ContinuousOn (fun t => u t i) S) : ContinuousOn u S := by
  apply (uniform_truncation S u hB bound).continuousOn
  apply Frequently.of_forall
  intro s
  exact continuousOn_finsetSum _ (fun i _ =>
    (lp.singleContinuousLinearMap ℝ E 2 i).continuous.comp_continuousOn (coordinates i))

end HilbertSum

abbrev State (p : Point) := lp (fun i : Index => X p (frequency i)) 2

instance (p : Point) : CompleteSpace (State p) := inferInstance
instance (p : Point) : InnerProductSpace ℝ (State p) := inferInstance

def coordinate (p : Point) (i : Index) : State p →L[ℝ] X p (frequency i) :=
  lp.evalCLM ℝ (fun j : Index => X p (frequency j)) 2 i

theorem state_norm_sq (p : Point) (x : State p) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := lp2_norm_sq x

theorem state_physical_energy (p : Point) (x : State p) :
    ‖x‖ ^ 2 = ∑' i, (‖velocity p (frequency i) (x i)‖ ^ 2 +
      restoringWeight p (frequency i) * ‖physicalHeight p (frequency i) (x i)‖ ^ 2) := by
  rw [state_norm_sq]
  apply tsum_congr
  intro i
  exact physical_state_norm_sq p (frequency i) (x i)

theorem finite_truncation_physical_energy (p : Point) (x : State p) (s : Finset Index) :
    ‖truncate s x‖ ^ 2 = (∑ i ∈ s, ‖velocity p (frequency i) (x i)‖ ^ 2) +
      FreeSurfaceHorizontalRealization.surfaceEnergy (finiteBand s) p
        (fun i => physicalHeight p (frequency i.1) (x i.1)) := by
  classical
  rw [truncate_norm_sq]
  let surface : Index → ℝ := fun i =>
    restoringWeight p (frequency i) * ‖physicalHeight p (frequency i) (x i)‖ ^ 2
  have surfaceSum : (∑ i : ↥s, surface i.1) = ∑ i ∈ s, surface i := Finset.sum_coe_sort s surface
  change (∑ i ∈ s, ‖x i‖ ^ 2) = (∑ i ∈ s, ‖velocity p (frequency i) (x i)‖ ^ 2) +
    ∑ i : ↥s, surface i.1
  rw [surfaceSum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i (_ : i ∈ s) => physical_state_norm_sq p (frequency i) (x i))

end
end Navier.Semantics.FreeSurfaceGlobalStateSpace
