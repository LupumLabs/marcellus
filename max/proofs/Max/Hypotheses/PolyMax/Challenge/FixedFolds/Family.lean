import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Clean
import Max.Hypotheses.PolyMax.Challenge.Folds.SpaceTime

/-! # Transversality of the normalized kernel equations -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {path : ℝ → Sites n} {a : Sites n} {q : Fin n → ℝ}
  {t : ℝ} {x v : Space}

def travel (path : ℝ → Sites n) (q : Fin n → ℝ) (a : Sites n) (t : ℝ) : Path.P n :=
  (a+path t,q)

theorem smooth_travel (sm : ContDiff ℝ 1 path) (q : Fin n → ℝ) (a : Sites n) :
    ContDiff ℝ 1 (travel path q a) := (contDiff_const.add sm).prodMk contDiff_const

def family (path : ℝ → Sites n) (q : Fin n → ℝ) (u : Sites n × State) :=
  system (travel path q u.1) u.2

theorem family_smooth (sm : ContDiff ℝ 1 path) (u : Sites n × State)
    (away : ∀ i, u.2.2.1 ≠ (u.1 + path u.2.1) i) :
    ContDiffAt ℝ 1 (family path q) u :=
  smooth_test (f := fun w : Sites n × State => travel path q w.1 w.2.1)
    ((contDiffAt_fst.add (sm.contDiffAt.comp u contDiffAt_snd.fst)).prodMk contDiffAt_const)
    contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd away

theorem family_rank (sm : ContDiff ℝ 1 path) (clean : Clean (a+path t) q)
    (crit : Critical (a+path t,q) x v) :
    Function.Surjective (fderiv ℝ (family path q) (a,t,x,v)) := by
  apply onto
  intro φ kill
  obtain ⟨c,A,B,form⟩ := coordinates φ
  have d := (family_smooth (q := q) sm (a,t,x,v) crit.root.1).differentiableAt one_ne_zero
  have vary := pullback d kill (g := fun u : Sites n => (u-path t,t,x,v))
    (by fun_prop) (a := a + path t) (by simp)
  have van : Flat (fun p : Sites n =>
      ⟪field p q x,A⟫ + ⟪jacobian p q x v,B⟫) (a + path t) := by
    simpa only [family,system,travel,test,form,crit.unit,sub_self,mul_zero,zero_add,
      sub_add_cancel] using vary
  obtain ⟨ha,hb⟩ := clean.single crit van
  have flat := pullback d kill (g := fun u : Space => (a,t,x,u)) (by fun_prop) (a := v) rfl
  have mv : Flat (fun u : Space => c*(‖u‖^2-1)) v := by
    simpa only [family,system,travel,test,form,ha,hb,inner_zero_right,add_zero] using flat
  have dz := mv (fun r => v+r • v) (by simp) (fixed_line v v).differentiableAt
  have eq := (((fixed_line v v).norm_sq.sub_const 1).const_mul c).unique dz
  have hc : c = 0 := by
    rw [zero_smul,add_zero,real_inner_self_eq_norm_sq,crit.unit] at eq
    linarith
  rintro ⟨s,y,w⟩
  simp [form,hc,ha,hb]

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
