import Navier.CyclicTail.FiveColumn
import Navier.CyclicTail.RelaxationSector

/-! Reconstruct a finite correction in the physical signed basis. -/

namespace Navier.CyclicTail.Lattice.Relaxation

open Five ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Bilinear entries on unnormalized columns. No positivity is assumed. -/
structure OrbitBlock where
  entry : Sector → Key → Key → ℝ
  symm : ∀ σ u v, entry σ u v = entry σ v u
  support : ∀ σ u v, outsideCube 4 u.1 → entry σ u v = 0
  parity : ∀ σ u v, color u.1 ≠ color v.1 → entry σ u v = 0
  cyclic : ∀ r σ u v, entry (turn r σ) (rotate r u) (rotate r v) = entry σ u v

namespace OrbitBlock

variable (B : OrbitBlock)

private def weight (σ : Sector) (u v : Key) : ℝ :=
  B.entry σ u v / ((mult u.1 : ℝ) * mult v.1)

/-- Each side of the rank-one operator contributes one orbit mass. -/
def correction : Lattice →L[ℝ] Lattice :=
  ∑ σ : Sector, ∑ u ∈ keys σ, ∑ v ∈ keys σ,
    B.weight σ u v • (innerSL ℝ (column σ v)).smulRight (column σ u)

def metric : Lattice →L[ℝ] Lattice := ContinuousLinearMap.id ℝ Lattice + B.correction

theorem metric_apply (x : Lattice) : B.metric x = x + B.correction x := rfl

private theorem expand (x : Lattice) :
    B.correction x = ∑ σ : Sector, ∑ u ∈ keys σ, ∑ v ∈ keys σ,
      (B.weight σ u v * ⟪column σ v, x⟫_ℝ) • column σ u := by
  simp only [correction, _root_.sum_apply, smul_apply, smulRight_apply,
    innerSL_apply_apply, smul_smul]

theorem selfAdjoint : IsSelfAdjoint B.metric := by
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff]
  intro x y
  rw [metric_apply, metric_apply, inner_add_left, inner_add_right, expand, expand]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [real_inner_comm x, weight, weight, B.symm σ v u]
  ring

/-- The correction has no output on shell five or farther. -/
theorem supported (x : Lattice) : exterior 4 (B.correction x) = 0 := by
  simp only [expand, map_sum, map_smul]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun u _ =>
    Finset.sum_eq_zero fun v _ => ?_
  rw [column_out]
  split
  · rename_i h
    simp [weight, B.support σ u v h]
  · exact smul_zero _

private theorem fixes {x : Lattice}
    (h : ∀ σ u, valid σ u → ⟪column σ u, x⟫_ℝ = 0) :
    B.metric x = x := by
  rw [metric_apply, expand, add_eq_left]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun u _ =>
    Finset.sum_eq_zero fun v hv => ?_
  rw [h σ v ((mem_keys σ v).mp hv), mul_zero, zero_smul]

theorem deleted (x : Lattice) (hx : exterior 2 x = 0) : B.metric x = x := by
  apply B.fixes
  intro σ u hu
  have eq := exterior_inner 2 (column σ u) x
  rwa [column_out, if_pos (show outsideCube 2 u.1 from hu.1.2.1), hx, inner_zero_right] at eq

/-- The support of the correction fixes the exterior one shell before the analysis cut. -/
theorem outside_four (x : Lattice) (hx : exterior 4 x = x) : B.metric x = x := by
  have h := B.selfAdjoint
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at h
  apply ext_inner_right ℝ
  intro y
  rw [h, metric_apply, inner_add_right, supported_inner hx (B.supported y), add_zero]

theorem outside (x : Lattice) (hx : exterior 5 x = x) : B.metric x = x := by
  have h := exterior_nested (by decide : 4 ≤ 5) x
  rw [hx] at h
  exact B.outside_four x h

theorem even (x : Lattice) : B.metric (checker x) = checker (B.metric x) := by
  simp only [metric_apply, expand, map_add, map_sum, map_smul, add_right_inj]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  have h : ⟪column σ v, checker x⟫_ℝ = color v.1 * ⟪column σ v, x⟫_ℝ := by
    rw [← checker.inner_map_map, checker_checker, checker_column, real_inner_smul_left]
  rw [h, checker_column, smul_smul]
  by_cases same : color u.1 = color v.1
  · rw [same, mul_comm (color v.1), mul_assoc]
  · simp [weight, B.parity σ u v same]

private theorem carried_sum {ι : Type} {S : Finset ι} {f g : ι → Lattice}
    {r : Fin 3} {e : Sector} (h : ∀ i ∈ S, carried r e (f i) (g i)) :
    carried r e (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  intro k
  simp only [lp.coeFn_sum, Finset.sum_apply, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi k

private theorem turn_keys (r : Fin 3) (σ : Sector) :
    keys (turn r σ) = (keys σ).image (rotate r) := by
  ext u
  rw [Finset.mem_image, mem_keys]
  constructor
  · intro h
    have h' := turn_valid (-r) h
    rw [turn_add, add_neg_cancel, turn_zero] at h'
    exact ⟨_, (mem_keys _ _).mpr h', by rw [rotate_add, neg_add_cancel, rotate_zero]⟩
  · rintro ⟨v, hv, rfl⟩
    exact turn_valid r ((mem_keys _ _).mp hv)

theorem transport (r : Fin 3) (e : Sector) {x y : Lattice} (h : carried r e x y) :
    carried r e (B.metric x) (B.metric y) := by
  rw [metric_apply, metric_apply]
  refine carried_add r e h ?_
  conv_rhs => rw [expand, ← Equiv.sum_comp (turnPerm r)]
  rw [expand]
  refine carried_sum fun σ _ => ?_
  simp only [turnPerm, Equiv.coe_fn_mk, turn_keys, Finset.sum_image (rotate_injective r).injOn]
  refine carried_sum fun u _ => carried_sum fun v _ => ?_
  have pair := carried_inner r e (carried_column r e σ v) h
  rw [real_inner_smul_left] at pair
  have eq := carried_smul r e (B.weight σ u v * ⟪column σ v, x⟫_ℝ) (carried_column r e σ u)
  rw [smul_smul, mul_assoc, ← pair, mul_right_comm (char σ e), char_sq, one_mul] at eq
  simp only [weight, B.cyclic, rotate_mult] at eq ⊢
  rwa [pair] at eq

theorem candidate : SectorCandidate B.metric where
  selfAdjoint := B.selfAdjoint
  outside := B.outside
  deleted := B.deleted
  even := B.even
  transport := fun r e _ _ => B.transport r e

/-- Both directed crossings see the identity on shell five. -/
theorem crossing (x : Lattice) :
    candidateCrossing B.metric x = exterior 5 (adjoint (atAmplitude 20) x + atAmplitude 20 x) := by
  simp only [candidateCrossing, comp_apply, add_apply, metric_apply, map_add,
    (amplitude_support 20 (B.supported x)).2, add_zero]

/-- Recover the sampled action by dividing each output row by its own mass. -/
theorem column_apply {σ : Sector} {v : Key} (hv : valid σ v) :
    B.metric (column σ v) = column σ v +
      ∑ u ∈ keys σ, (B.entry σ u v / mult u.1) • column σ u := by
  rw [metric_apply, expand, Finset.sum_eq_single σ]
  · congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_eq_single_of_mem v ((mem_keys _ _).mpr hv)]
    · rw [column_inner hv hv, if_pos ⟨rfl, rfl⟩, weight, div_mul_eq_div_div,
        div_mul_cancel₀ _ (by exact_mod_cast (mult_pos v.1).ne')]
    · intro w hw ne
      rw [column_inner ((mem_keys _ _).mp hw) hv, if_neg (fun h => ne h.2), mul_zero, zero_smul]
  · intro τ _ ne
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w hw => ?_
    rw [column_inner ((mem_keys _ _).mp hw) hv, if_neg (fun h => ne h.1), mul_zero, zero_smul]
  · simp

theorem column_pair {σ : Sector} {u v : Key} (hu : valid σ u) (hv : valid σ v) :
    ⟪B.metric (column σ v), column σ u⟫_ℝ =
      (if u = v then (mult u.1 : ℝ) else 0) + B.entry σ u v := by
  rw [column_apply B hv, inner_add_left, real_inner_comm (column σ u), column_inner hu hv,
    sum_inner, Finset.sum_eq_single_of_mem u ((mem_keys _ _).mpr hu)]
  · rw [real_inner_smul_left, column_inner hu hu, if_pos (show σ = σ ∧ u = u from ⟨rfl, rfl⟩),
      div_mul_cancel₀ _ (by exact_mod_cast (mult_pos u.1).ne')]
    simp
  · intro w hw ne
    rw [real_inner_smul_left, column_inner ((mem_keys _ _).mp hw) hu, if_neg (fun h => ne h.2),
      mul_zero]

end OrbitBlock
end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.candidate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.candidate

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.crossing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.crossing

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.column_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.column_apply

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.column_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.column_pair
