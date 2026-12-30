import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Generic

/-! # Genericity using only conormals at actual kernel vectors -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open ContinuousLinearMap MeasureTheory

variable {n : ℕ} {path : ℝ → Sites n} {a : Sites n} {q : Fin n → ℝ}
  {t : ℝ} {x v y w : Space}

def First (p : Sites n) (q : Fin n → ℝ) : Prop :=
  ∀ x v, Critical (p,q) x v → ∀ A B : Space,
    Flat (fun u : Sites n => ⟪field u q x,A⟫ + ⟪jacobian u q x v,B⟫) p →
      A = 0 ∧ B = 0

def Second (p : Sites n) (q : Fin n → ℝ) : Prop :=
  ∀ x v y w, Critical (p,q) x v → Critical (p,q) y w → x ≠ y → ∀ c d : ℝ,
    Flat (fun u : Sites n => ⟪field u q x,c • v⟫ - ⟪field u q y,d • w⟫) p →
      c = 0 ∧ d = 0

theorem First.onto (sm : ContDiff ℝ 1 path) (h : First (a+path t) q)
    (crit : Critical (a+path t,q) x v) :
    Function.Surjective (fderiv ℝ (FixedFolds.family path q) (a,t,x,v)) := by
  apply Folds.onto
  intro φ kill
  obtain ⟨c,A,B,form⟩ := coordinates φ
  have d := (FixedFolds.family_smooth (q := q) sm (a,t,x,v) crit.root.1).differentiableAt one_ne_zero
  have vary := pullback d kill (g := fun u : Sites n => (u-path t,t,x,v))
    (by fun_prop) (a := a + path t) (by simp)
  obtain ⟨ha,hb⟩ := h x v crit A B (by
    simpa only [FixedFolds.family,system,travel,test,form,crit.unit,sub_self,mul_zero,zero_add,
      sub_add_cancel] using vary)
  have flat := pullback d kill (g := fun u : Space => (a,t,x,u)) (by fun_prop) (a := v) rfl
  have mv : Flat (fun u : Space => c*(‖u‖^2-1)) v := by
    simpa only [FixedFolds.family,system,travel,test,form,ha,hb,inner_zero_right,add_zero] using flat
  have dz := mv (fun r => v+r • v) (by simp) (fixed_line v v).differentiableAt
  have eq := (((fixed_line v v).norm_sq.sub_const 1).const_mul c).unique dz
  rw [zero_smul,add_zero,real_inner_self_eq_norm_sq,crit.unit] at eq
  have hc : c = 0 := by linarith
  rintro ⟨s,y,w⟩
  simp [form,hc,ha,hb]

private theorem spatial (sm : ContDiff ℝ 1 path)
    (crit : Critical (a+path t,q) x v) (u : Space × Space) :
    HasDerivAt (fun r : ℝ => system (travel path q a) (t,(x,v)+r • u))
      (fderiv ℝ (system (travel path q a)) (t,x,v) (0,u)) 0 := by
  let F := system (travel path q a)
  have d : HasFDerivAt F (fderiv ℝ F (t,x,v)) (t,(x,v)+(0:ℝ) • u) := by
    simpa using ((smooth_system (smooth_travel sm q a) (s := (t,x,v))
      crit.root.1).differentiableAt one_ne_zero).hasFDerivAt
  exact d.comp_hasDerivAt (0:ℝ) (HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) t) (fixed_line _ u))

theorem Second.onto (sm : ContDiff ℝ 1 path) (h : Second (a+path t) q) (ne : x ≠ y)
    (left : Critical (a+path t,q) x v) (right : Critical (a+path t,q) y w)
    (hl : Fold (travel path q a) t x v) (hr : Fold (travel path q a) t y w) :
    Function.Surjective (fderiv ℝ (FixedFolds.pair path q) (a,t,(x,v),y,w)) := by
  apply Folds.onto
  intro φ kill
  let L := φ.comp (inl ℝ State State)
  let R := φ.comp (inr ℝ State State)
  have eq (r s : State) : φ (r,s) = L r + R s := by
    rw [show (r,s) = (r,0) + (0,s) by simp [Prod.mk_add_mk],map_add]
    rfl
  have diff := (FixedFolds.pair_smooth (q := q) sm (a,t,(x,v),y,w)
    left.root.1 right.root.1).differentiableAt one_ne_zero
  have k (u m : Space × Space) :
      L (fderiv ℝ (system (travel path q a)) (t,x,v) (0,u)) +
      R (fderiv ℝ (system (travel path q a)) (t,y,w) (0,m)) = 0 := by
    have flat := pullback diff kill (g := fun p : (Space × Space) × Space × Space =>
      (a,t,p)) (by fun_prop) (a := ((x,v),y,w)) rfl
    have van := flat (fun r => ((x,v)+r • u,(y,w)+r • m)) (by simp) (by fun_prop)
    rw [← eq]
    exact (φ.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      (HasDerivAt.prodMk (spatial sm left u) (spatial sm right m))).unique van
  have zero : ((0,0) : State) = 0 := rfl
  obtain ⟨c,hc⟩ := hl.normal (smooth_travel sm q a) left L (fun u => by simpa [zero] using k u 0)
  obtain ⟨d,hd⟩ := hr.normal (smooth_travel sm q a) right R (fun u => by simpa [zero] using k 0 u)
  have form (r s) : φ (r,s) = c * ⟪r.2.1,v⟫ + d * ⟪s.2.1,w⟫ :=
    (eq r s).trans (congrArg₂ (· + ·) (hc r) (hd s))
  have vary := pullback diff kill (g := fun u : Sites n => (u-path t,t,(x,v),y,w))
    (by fun_prop) (a := a+path t) (by simp)
  obtain ⟨cl,cr⟩ := h x v y w left right ne c (-d) (by
    simpa only [FixedFolds.pair,form,system,test,travel,sub_add_cancel,real_inner_smul_right,
      neg_mul,sub_neg_eq_add] using vary)
  rintro ⟨r,s⟩
  rw [form,cl,neg_eq_zero.mp cr,zero_mul,zero_mul,zero_add]

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five
