import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Family
import Max.Hypotheses.PolyMax.Challenge.Folds.Pair

/-! # Two spatially distinct events cannot share a parameter -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open ContinuousLinearMap

variable {n : ℕ} {path : ℝ → Sites n} {a : Sites n} {q : Fin n → ℝ}
  {t : ℝ} {x v y w : Space}

def pair (path : ℝ → Sites n) (q : Fin n → ℝ) (u : Sites n × Twin) : State × State :=
  (system (travel path q u.1) (u.2.1,u.2.2.1),system (travel path q u.1) (u.2.1,u.2.2.2))

theorem pair_smooth (sm : ContDiff ℝ 1 path) (u : Sites n × Twin)
    (left : ∀ i, u.2.2.1.1 ≠ (u.1 + path u.2.1) i)
    (right : ∀ i, u.2.2.2.1 ≠ (u.1 + path u.2.1) i) :
    ContDiffAt ℝ 1 (pair path q) u := by
  have hs : ContDiffAt ℝ 1 (fun d : Sites n × Twin => travel path q d.1 d.2.1) u :=
    (contDiffAt_fst.add (sm.contDiffAt.comp u contDiffAt_snd.fst)).prodMk contDiffAt_const
  exact (smooth_test hs contDiffAt_snd.snd.fst.fst contDiffAt_snd.snd.fst.snd left).prodMk
    (smooth_test hs contDiffAt_snd.snd.snd.fst contDiffAt_snd.snd.snd.snd right)

/-- At fixed sites and time, the two spatial derivatives act independently. -/
private theorem split (sm : ContDiff ℝ 1 path)
    (left : Critical (a+path t,q) x v) (right : Critical (a+path t,q) y w) (k l : Space × Space) :
    fderiv ℝ (pair path q) (a,t,(x,v),y,w) (0,0,k,l) =
      (fderiv ℝ (system (travel path q a)) (t,x,v) (0,k),
        fderiv ℝ (system (travel path q a)) (t,y,w) (0,l)) := by
  let p := ((x,v),y,w)
  let i := (hasFDerivAt_const (𝕜 := ℝ) a p).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) t p).prodMk (hasFDerivAt_id p))
  have d := (pair_smooth (q := q) sm (a,t,p) left.root.1 right.root.1).differentiableAt one_ne_zero
  have joint := smooth_travel sm q a
  have dl := (smooth_system joint (s := (t,x,v)) left.root.1).differentiableAt one_ne_zero
  have dr := (smooth_system joint (s := (t,y,w)) right.root.1).differentiableAt one_ne_zero
  have j := (hasFDerivAt_const (𝕜 := ℝ) t p).prodMk
    (fst ℝ (Space × Space) (Space × Space)).hasFDerivAt
  have m := (hasFDerivAt_const (𝕜 := ℝ) t p).prodMk
    (snd ℝ (Space × Space) (Space × Space)).hasFDerivAt
  have hj := HasFDerivAt.comp p (f := fun r : (Space × Space) × Space × Space => (t,r.1))
    dl.hasFDerivAt j
  have hm := HasFDerivAt.comp p (f := fun r : (Space × Space) × Space × Space => (t,r.2))
    dr.hasFDerivAt m
  exact DFunLike.congr_fun ((d.hasFDerivAt.comp p i).unique (hj.prodMk hm)) (k,l)

theorem pair_rank (sm : ContDiff ℝ 1 path) (clean : Clean (a+path t) q) (ne : x ≠ y)
    (left : Critical (a+path t,q) x v) (right : Critical (a+path t,q) y w)
    (hl : Fold (travel path q a) t x v) (hr : Fold (travel path q a) t y w) :
    Function.Surjective (fderiv ℝ (pair path q) (a,t,(x,v),y,w)) := by
  apply onto
  intro φ kill
  let L := φ.comp (inl ℝ State State)
  let R := φ.comp (inr ℝ State State)
  have eq (r s : State) : φ (r,s) = L r + R s := by
    rw [show (r,s) = (r,0) + (0,s) by simp [Prod.mk_add_mk],map_add]
    rfl
  have k (u m : Space × Space) := kill (0,0,u,m)
  simp only [split sm left right,eq] at k
  have zero : ((0,0) : State) = 0 := rfl
  obtain ⟨c,hc⟩ := hl.normal (smooth_travel sm q a) left L (fun u => by simpa [zero] using k u 0)
  obtain ⟨d,hd⟩ := hr.normal (smooth_travel sm q a) right R (fun u => by simpa [zero] using k 0 u)
  have form (r s) : φ (r,s) = c * ⟪r.2.1,v⟫ + d * ⟪s.2.1,w⟫ :=
    (eq r s).trans (congrArg₂ (· + ·) (hc r) (hd s))
  have diff := (pair_smooth (q := q) sm (a,t,(x,v),y,w)
    left.root.1 right.root.1).differentiableAt one_ne_zero
  have h := pullback diff kill (g := fun u : Sites n => (u-path t,t,(x,v),y,w))
    (by fun_prop) (a := a+path t) (by simp)
  have van : Flat (fun p : Sites n =>
      ⟪field p q x,c • v⟫ - ⟪field p q y,(-d) • w⟫) (a + path t) := by
    simpa only [pair,form,system,test,travel,sub_add_cancel,real_inner_smul_right,
      neg_mul,sub_neg_eq_add] using h
  obtain ⟨cl,cr⟩ := clean.pair left right ne van
  rintro ⟨r,s⟩
  rw [form,cl,neg_eq_zero.mp cr,zero_mul,zero_mul,zero_add]

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
