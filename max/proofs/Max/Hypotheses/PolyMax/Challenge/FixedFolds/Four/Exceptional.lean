import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Plane

/-! # The geometry of exceptional matches -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

namespace Exceptional

variable {e v w X Y P Q : Space} (s : Exceptional e v w X Y)
include s

theorem nonzero (out : w ∉ ℝ ∙ e) (nw : w ≠ 0) (other : Site e v w P Q)
    (diff : r P Q ≠ r X Y) : k e w X Y ≠ 0 := by
  intro van
  have eq : v = r X Y • w := by
    apply smul_right_injective Space (pow_ne_zero 2 (norm_ne_zero_iff.mpr s.ne))
    dsimp only
    rw [s.formula,van,zero_smul,add_zero,smul_smul]
  have hit := other.eq
  rw [eq,Five.scale] at hit
  have pm := s.inside out other diff
  have qm : Q ∈ plane e w := by
    rw [show Q = P-e by rw [← other.offset]; abel]
    exact Submodule.sub_mem _ pm (first_mem e w)
  have same : tidal w P = tidal w (ratio X Y • Q) := by
    rw [Planar.tidal_scale s.pos,← hit,← show r X Y = (ratio X Y)^3 from rfl,inv_smul_smul₀ s.rp.ne']
  have norm : ‖ratio X Y • Q‖ = ‖P‖ := by
    rcases Planar.parallel (dimension s.ne out).le pm (Submodule.smul_mem _ _ qm)
        (last_mem e w) other.nx (smul_ne_zero s.pos.ne' other.ny) nw same with h|h
    · rw [h]
    rw [h,norm_neg]
  rw [norm_smul,Real.norm_of_nonneg s.pos.le] at norm
  apply diff
  exact congrArg (· ^ 3) (show ratio P Q = ratio X Y from
    (div_eq_iff (norm_ne_zero_iff.mpr other.ny)).mpr norm.symm)

theorem left_dot : 3*‖e‖^2*⟪X,v⟫ = k e w X Y * ‖X‖^2 := by
  have eq : u e v X = k e w X Y := sub_eq_zero.mp s.zero
  exact (div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr s.nx))).mp eq

theorem right_dot : 3*‖e‖^2*r X Y*⟪Y,w⟫ = k e w X Y * ‖Y‖^2 := by
  have ny := norm_ne_zero_iff.mpr s.ny
  unfold k u
  field_simp

theorem distance : ‖X‖^2 - ‖Y‖^2 = 2*⟪X,e⟫ - ‖e‖^2 := by
  rw [← s.offset,inner_sub_right,norm_sub_sq_real,real_inner_self_eq_norm_sq]
  ring

theorem height :
    k e w X Y * (⟪X,e⟫ + ‖e‖^2) = -3*‖e‖^2*r X Y*⟪e,w⟫ := by
  have d := congrArg (fun z => ⟪X,z⟫) s.formula
  simp only [real_inner_smul_right,inner_add_right] at d
  have off : ⟪X,w⟫ - ⟪Y,w⟫ = ⟪e,w⟫ := by rw [← inner_sub_left,s.offset]
  linear_combination s.left_dot - s.right_dot - 3*d -
    3*‖e‖^2*r X Y*off + k e w X Y*s.distance

theorem ratio_sq : ‖X‖^2 = (ratio X Y)^2 * ‖Y‖^2 := by
  have ny := norm_ne_zero_iff.mpr s.ny
  unfold ratio
  field_simp

theorem symmetry (one : ratio X Y = 1) :
    w = v - (2*⟪e,v⟫/‖e‖^2) • e := by
  have t : r X Y = 1 := by rw [r,one,one_pow]
  have dist := s.ratio_sq
  rw [one,one_pow,one_mul] at dist
  have D := s.distance
  rw [dist,sub_self] at D
  have proj := s.height
  rw [t] at proj
  have eq := s.formula
  rw [t,mul_one] at eq
  have eq' := congrArg (fun z => ⟪e,z⟫) eq
  simp only [real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq] at eq'
  have ne := pow_ne_zero 2 (norm_ne_zero_iff.mpr s.ne)
  have co : 2*⟪e,v⟫ = k e w X Y := by
    apply mul_left_cancel₀ ne
    linear_combination 2*eq' + (2/3)*proj + (1/3)*k e w X Y*D
  apply smul_right_injective Space ne
  dsimp only
  rw [co,smul_sub,smul_smul,mul_div_cancel₀ _ ne,eq,add_sub_cancel_right]

end Exceptional

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
