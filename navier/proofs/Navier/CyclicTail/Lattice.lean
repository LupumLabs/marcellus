import Mathlib.Analysis.InnerProductSpace.l2Space
import Navier.CyclicTail.Floor

/-! The bounded strong operator on the real Hilbert sum over the full lattice. -/

namespace Navier.CyclicTail

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

abbrev Lattice := lp (fun _ : Wave => Vec) 2

namespace Lattice

private theorem project_add (k : Wave) (v w : Vec) :
    project k (v + w) = project k v + project k w := by
  apply ext_inner_right ℝ
  intro u
  simp only [project_inner, inner_add_left]

private theorem project_smul (k : Wave) (c : ℝ) (v : Vec) :
    project k (c • v) = c • project k v := by
  apply ext_inner_right ℝ
  intro u
  simp only [project_inner, real_inner_smul_left]

private theorem block_add (k : Wave) (j : Fin 3) (s : Bool) (v w : Vec) :
    block k j s (v + w) = block k j s v + block k j s w := by
  apply ext_inner_right ℝ
  intro u
  simp only [inner_add_left, block_inner, project_add, edge]
  split
  · rw [inner_add_right, PiLp.add_apply]
    ring
  · rw [add_zero]

private theorem block_smul (k : Wave) (j : Fin 3) (s : Bool) (c : ℝ) (v : Vec) :
    block k j s (c • v) = c • block k j s v := by
  apply ext_inner_right ℝ
  intro u
  simp only [real_inner_smul_left, block_inner, project_smul, edge]
  split
  · rw [real_inner_smul_right, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [mul_zero]

private theorem block_sq (k : Wave) (j : Fin 3) (s : Bool) (v : Vec) :
    ‖block k j s v‖ ^ 2 ≤ 9 ^ 2 * ‖v‖ ^ 2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  by_cases hz : block k j s v = 0
  · rw [hz, norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  rw [← sq, ← real_inner_self_eq_norm_sq, block_inner]
  refine (le_abs_self _).trans ((directed k j s _ _ (project_transverse k _)
    (project_transverse _ v)).trans ?_)
  rw [mul_left_comm _ (9 : ℝ), ← mul_assoc]
  gcongr <;> exact norm_project_le _ _

private theorem mass (x : Lattice) : HasSum (fun k => ‖x k‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) x

private theorem shifted (j : Fin 3) (s : Bool) (x : Lattice) :
    HasSum (fun k => ‖x (neighbor k j s)‖ ^ 2) (‖x‖ ^ 2) := by
  let e : Wave ≃ Wave :=
    { toFun := fun k => neighbor k j s
      invFun := fun k => neighbor k j (!s)
      left_inv := fun k => neighbor_reverse k j s
      right_inv := fun k => by simpa using neighbor_reverse k j (!s) }
  exact e.hasSum_iff.mpr (mass x)

private def image (j : Fin 3) (s : Bool) (x : Lattice) : Lattice :=
  ⟨fun k => block k j s (x (neighbor k j s)), memℓp_gen (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact ((shifted j s x).summable.mul_left (9 ^ 2)).of_nonneg_of_le
      (fun _ => sq_nonneg _) fun k => block_sq k j s _)⟩

private def shift (j : Fin 3) (s : Bool) : Lattice →L[ℝ] Lattice :=
  ({ toFun := image j s
     map_add' := fun x y => lp.ext (funext fun k => block_add k j s _ _)
     map_smul' := fun c x => lp.ext (funext fun k => block_smul k j s c _)
     } : Lattice →ₗ[ℝ] Lattice).mkContinuous 9 fun x => by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact hasSum_le (fun k => block_sq k j s _) (mass (image j s x))
      ((shifted j s x).mul_left (9 ^ 2))

/-- The six projected shifts vanish across the core, leaving the identity there. -/
def operator : Lattice →L[ℝ] Lattice :=
  ContinuousLinearMap.id ℝ Lattice + ∑ j, ∑ s, shift j s

def realization : Realization operator where
  coord := lp.evalCLM ℝ (fun _ : Wave => Vec) 2
  parseval := mass
  action x k := by
    simp only [operator, add_apply, ContinuousLinearMap.id_apply, sum_apply, map_add, map_sum]
    rfl

theorem floor (x : Lattice) : (4902 / 10000 : ℝ) * ‖x‖ ^ 2 ≤ ⟪operator x, x⟫_ℝ :=
  realization.floor x

end Lattice

end

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.Lattice.floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.floor
