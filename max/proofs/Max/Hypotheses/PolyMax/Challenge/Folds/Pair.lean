import Max.Hypotheses.PolyMax.Challenge.Folds.SpaceTime

/-! # Full rank for two folds at the same parameter -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path ContinuousLinearMap

abbrev Twin := ℝ × (Space × Space) × (Space × Space)

variable {n : ℕ} {a : P n} {path : ℝ → P n} {t : ℝ} {x v y w : Space}

def pair (path : ℝ → P n) (u : P n × Twin) : State × State :=
  (system (shift path u.1) (u.2.1,u.2.2.1),system (shift path u.1) (u.2.1,u.2.2.2))

theorem pair_smooth (sm : ContDiff ℝ 1 path) (u : P n × Twin)
    (left : ∀ i, u.2.2.1.1 ≠ (u.1 + path u.2.1).1 i)
    (right : ∀ i, u.2.2.2.1 ≠ (u.1 + path u.2.1).1 i) :
    ContDiffAt ℝ 1 (pair path) u := by
  have hs : ContDiffAt ℝ 1 (fun d : P n × Twin => d.1 + path d.2.1) u :=
    contDiffAt_fst.add (sm.contDiffAt.comp u contDiffAt_snd.fst)
  exact (smooth_test hs contDiffAt_snd.snd.fst.fst contDiffAt_snd.snd.fst.snd left).prodMk
    (smooth_test hs contDiffAt_snd.snd.snd.fst contDiffAt_snd.snd.snd.snd right)

private theorem pair_fixed (sm : ContDiff ℝ 1 path)
    (left : Critical (a+path t) x v) (right : Critical (a+path t) y w) (k l : Space × Space) :
    fderiv ℝ (pair path) (a,t,(x,v),y,w) (0,0,k,l) =
      (fderiv ℝ (system (shift path a)) (t,x,v) (0,k),
        fderiv ℝ (system (shift path a)) (t,y,w) (0,l)) := by
  let p := ((x,v),y,w)
  let i := (hasFDerivAt_const (𝕜 := ℝ) a p).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) t p).prodMk (hasFDerivAt_id p))
  have d := (pair_smooth sm (a,t,p) left.root.1 right.root.1).differentiableAt one_ne_zero
  have dl := (smooth_system (smooth_shift a sm) (s := (t,x,v)) left.root.1).differentiableAt
    one_ne_zero
  have dr := (smooth_system (smooth_shift a sm) (s := (t,y,w)) right.root.1).differentiableAt
    one_ne_zero
  have h := d.hasFDerivAt.comp p i
  have j := (hasFDerivAt_const (𝕜 := ℝ) t p).prodMk
    (fst ℝ (Space × Space) (Space × Space)).hasFDerivAt
  have m := (hasFDerivAt_const (𝕜 := ℝ) t p).prodMk
    (snd ℝ (Space × Space) (Space × Space)).hasFDerivAt
  have hj := HasFDerivAt.comp p (f := fun r : (Space × Space) × Space × Space => (t,r.1))
    dl.hasFDerivAt j
  have hm := HasFDerivAt.comp p (f := fun r : (Space × Space) × Space × Space => (t,r.2))
    dr.hasFDerivAt m
  exact DFunLike.congr_fun (h.unique (hj.prodMk hm)) (k,l)

theorem pair_rank (sm : ContDiff ℝ 1 path) (good : Good (a + path t)) (ne : x ≠ y)
    (left : Critical (a + path t) x v) (right : Critical (a + path t) y w)
    (hl : Fold (shift path a) t x v) (hr : Fold (shift path a) t y w) :
    Function.Surjective (fderiv ℝ (pair path) (a,t,(x,v),y,w)) := by
  apply onto
  intro φ kill
  let L := φ.comp (inl ℝ State State)
  let R := φ.comp (inr ℝ State State)
  have eq (r s : State) : φ (r,s) = L r + R s := by
    rw [show (r,s) = (r,0) + (0,s) by simp [Prod.mk_add_mk],map_add]
    rfl
  have k (u m : Space × Space) := kill (0,0,u,m)
  simp only [pair_fixed sm left right,eq] at k
  have zero : ((0,0) : State) = 0 := rfl
  obtain ⟨c,hc⟩ := hl.normal (smooth_shift a sm) left L (fun u => by simpa [zero] using k u 0)
  obtain ⟨d,hd⟩ := hr.normal (smooth_shift a sm) right R (fun u => by simpa [zero] using k 0 u)
  have form (r s) : φ (r,s) = c * ⟪r.2.1,v⟫ + d * ⟪s.2.1,w⟫ :=
    (eq r s).trans (congrArg₂ (· + ·) (hc r) (hd s))
  have diff := (pair_smooth sm (a,t,(x,v),y,w) left.root.1 right.root.1).differentiableAt
    one_ne_zero
  have h := pullback diff kill (g := fun z : P n => (z-path t,t,(x,v),y,w))
    (by fun_prop) (a := a + path t) (by simp)
  have van : Flat (fun p : P n =>
      ⟪field p.1 p.2 x,c • v⟫ - ⟪field p.1 p.2 y,(-d) • w⟫) (a + path t) := by
    simpa only [pair,form,system,test,shift,sub_add_cancel,real_inner_smul_right,
      neg_mul,sub_neg_eq_add] using h
  have ker : jacobian (a+path t).1 (a+path t).2 x (c • v) = 0 := by
    rw [map_smul,left.ker,smul_zero]
  obtain ⟨cl,cr⟩ := independent good left.root right.root.1 ne ker van
  have cz := (smul_eq_zero.mp cl).resolve_right left.ne
  have dz := neg_eq_zero.mp ((smul_eq_zero.mp cr).resolve_right right.ne)
  rintro ⟨r,s⟩
  rw [form,cz,dz,zero_mul,zero_mul,zero_add]

end
end Max.Hypotheses.PolyMax.Challenge.Folds
