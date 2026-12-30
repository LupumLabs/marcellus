import Max.Hypotheses.PolyMax.Challenge.Folds.Motion
import Max.Hypotheses.PolyMax.Challenge.Folds.Separation
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Independence of parameter responses at distinct singular roots -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path

variable {n : ℕ} {z : P n} {x y a b : Space}

theorem relative_slope (x p u : Space) :
    HasDerivAt (fun t : ℝ => x - (p - t • u)) u 0 := by
  have hu : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa only [one_smul] using! (hasDerivAt_id' (0 : ℝ)).smul_const u
  simp_rw [sub_sub_eq_add_sub, add_sub_right_comm]
  exact hu.const_add _

theorem dipole_slope {p : Space} (hx : x ≠ p) (u a : Space) :
    HasDerivAt (fun t : ℝ => dipole (x - (p - t • u)) a) ⟪action (x-p) a,u⟫ 0 := by
  have ne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hd := relative_slope x p u
  have hnorm := hd.norm_sq.sqrt (by simpa using pow_ne_zero 2 ne)
  simp only [Real.sqrt_sq (norm_nonneg _),zero_smul,sub_zero] at hnorm
  have hi := hd.inner ℝ (hasDerivAt_const 0 a)
  have h := hi.div (hnorm.pow 3) (by simpa using pow_ne_zero 3 ne)
  simp only [zero_smul,sub_zero,inner_zero_right,zero_add] at h
  convert! h using 1
  simp only [action,dipole,inner_sub_left,real_inner_smul_left,real_inner_comm u a]
  norm_num
  field_simp

theorem independent (good : Good z) (root : Equilibrium z.1 z.2 x)
    (away : ∀ i, y ≠ z.1 i) (ne : x ≠ y)
    (ker : jacobian z.1 z.2 x a = 0)
    (flat : Flat (fun p : P n => ⟪field p.1 p.2 x,a⟫ - ⟪field p.1 p.2 y,b⟫) z) :
    a = 0 ∧ b = 0 := by
  let f (p : Space) := dipole (x-p) a - dipole (y-p) b
  have van : Flat (fun p : P n => ∑ i, p.2 i * f (p.1 i)) z := by
    simpa only [field_scalar,f,mul_sub,Finset.sum_sub_distrib] using flat
  have matched (i) : Match (x-z.1 i) (y-z.1 i) a b := by
    obtain ⟨h0,hd⟩ := split_sources good f van i
    refine ⟨sub_ne_zero.mpr (root.1 i),sub_ne_zero.mpr (away i),sub_eq_zero.mp h0,?_⟩
    have kills (u : Space) : ⟪action (x-z.1 i) a,u⟫ = ⟪action (y-z.1 i) b,u⟫ := by
      have dg := hd (fun t => z.1 i - t • u) (by simp) (by fun_prop)
      exact sub_eq_zero.mp ((HasDerivAt.sub (dipole_slope (root.1 i) u a)
        (dipole_slope (away i) u b)).unique dg)
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,kills,sub_self]
  have ha : a = 0 := by_contra fun h => no_match good root ne ker h matched
  refine ⟨ha,?_⟩
  obtain ⟨i⟩ := some_site good
  exact by_contra fun hb => action_ne (matched i).right hb
    ((matched i).vector.symm.trans (by simp [ha,action,dipole]))

end
end Max.Hypotheses.PolyMax.Challenge.Folds
