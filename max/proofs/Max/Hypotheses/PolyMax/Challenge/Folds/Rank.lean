import Max.Hypotheses.PolyMax.Challenge.Folds.Single
import Max.Hypotheses.PolyMax.Challenge.Folds.Dual

/-! # The augmented system is submersive at every critical point -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path

variable {n : ℕ} {z a : P n} {x v b : Space} {c : ℝ} {path : ℝ → P n} {t : ℝ}

/-- Vary the normalized kernel vector. First the radial test removes the
normalization multiplier, then the other tests give a second kernel vector. -/
private theorem multiplier (crit : Critical z x v)
    (flat : Flat (fun u => c*(‖u‖^2-1) + ⟪jacobian z.1 z.2 x u,b⟫) v) :
    c = 0 ∧ jacobian z.1 z.2 x b = 0 := by
  let J := jacobian z.1 z.2 x
  have eq (w : Space) : c*(2*⟪v,w⟫) + ⟪J w,b⟫ = 0 := by
    let f (s : ℝ) := v + s • w
    have df : HasDerivAt f w 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v
    have hz := flat f (by simp [f]) df.differentiableAt
    have left : HasDerivAt (fun s => ‖f s‖^2-1) (2*⟪f 0,w⟫) 0 :=
      df.norm_sq.sub_const _
    have right := (J.hasFDerivAt.comp_hasDerivAt 0 df).inner ℝ (hasDerivAt_const 0 b)
    have both := HasDerivAt.add (left.const_mul c) right
    simpa only [f,zero_smul,add_zero,inner_zero_right,zero_add] using both.unique hz
  have hc : c = 0 := by
    have h := eq v
    rw [show J v = 0 from crit.ker,real_inner_self_eq_norm_sq,crit.unit,inner_zero_left] at h
    linarith
  refine ⟨hc,?_⟩
  have h := eq (J b)
  rw [hc,zero_mul,zero_add] at h
  change ⟪jacobian z.1 z.2 x (J b),b⟫ = 0 at h
  rw [jacobian_symm z x crit.root.1] at h
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp h

def family (path : ℝ → P n) (u : P n × State) := system (shift path u.1) u.2

theorem family_smooth (sm : ContDiff ℝ 1 path) (u : P n × State)
    (away : ∀ i, u.2.2.1 ≠ (u.1 + path u.2.1).1 i) :
    ContDiffAt ℝ 1 (family path) u :=
  smooth_test (f := fun w : P n × State => w.1 + path w.2.1)
    (contDiffAt_fst.add (sm.contDiffAt.comp u contDiffAt_snd.fst))
    contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd away

theorem family_rank (sm : ContDiff ℝ 1 path)
    (good : Good (a + path t)) (crit : Critical (a + path t) x v) :
    Function.Surjective (fderiv ℝ (family path) (a,t,x,v)) := by
  apply onto
  intro φ kill
  obtain ⟨c,A,B,form⟩ := coordinates φ
  have d := (family_smooth sm (a,t,x,v) crit.root.1).differentiableAt one_ne_zero
  have flat := pullback d kill (g := fun u : Space => (a,t,x,u)) (by fun_prop) (a := v) rfl
  have mv : Flat (fun u => c*(‖u‖^2-1) +
      ⟪jacobian (a + path t).1 (a + path t).2 x u,B⟫) v := by
    simpa only [family,system,shift,test,form,crit.root.2,inner_zero_left,add_zero] using flat
  obtain ⟨hc,kb⟩ := multiplier crit mv
  have vary := pullback d kill (g := fun u : P n => (u-path t,t,x,v))
    (by fun_prop) (a := a + path t) (by simp)
  have van : Flat (fun p : P n =>
      ⟪field p.1 p.2 x,A⟫ + ⟪jacobian p.1 p.2 x v,B⟫) (a + path t) := by
    simpa only [family,system,shift,test,form,hc,zero_mul,zero_add,sub_add_cancel] using vary
  obtain ⟨ha,hb⟩ := single good crit.root crit.ne crit.ker kb van
  rintro ⟨s,y,w⟩
  simp [form,hc,ha,hb]

end
end Max.Hypotheses.PolyMax.Challenge.Folds
