import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldCriterion
import Max.Hypotheses.PolyMax.Scratch.SignSpread.LocalCapacity

/-! # The sign forced by an incoming regular lift

Earlier points in the same connected branch have strictly larger
charge-weighted increment than at the reached endpoint. On any chart
of the zero locus the weighted increment therefore cannot have a
local maximum. A simple fold makes the second derivative strictly
positive, fixing the sign of the product of two odd quantities.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldArrival

open Electrostatics Challenge Folds Filter Topology Graph Component EndMap

set_option autoImplicit false
noncomputable section

open LocalCapacity FoldParameter FoldAcceleration FoldHeight

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x z v : Space} {t : unitInterval} {A : X →L[ℝ] ℝ} {γ : ℝ → X}

def weight (q : Fin n → ℝ) (i : Fin n) : X →L[ℝ] ℝ :=
  q i • ContinuousLinearMap.fst ℝ ℝ Space

theorem order (live : q i ≠ 0) {s : unitInterval} (lt : s < t) :
    q i * Prepared.time q i t < q i * Prepared.time q i s := by
  have h := mul_pos (sub_pos.mpr (show (s : ℝ) < (t : ℝ) from lt))
    (sq_pos_of_ne_zero live)
  unfold Prepared.time
  linarith

theorem no_peak (live : q i ≠ 0) (a : Ends p q i x t z)
    (c : Chart (force (Prepared.line p q i)) (Prepared.time q i t,z) v A γ) :
    ¬IsLocalMax (weight q i ∘ γ) (A (Prepared.time q i t,z)) := by
  intro peak
  obtain ⟨event,h,lim⟩ := a
  have earlier := Terminal.times h event lim
  have back : ∀ᶠ y in 𝓝 (Prepared.time q i t,z),
      force (Prepared.line p q i) y = 0 → weight q i y ≤ weight q i (Prepared.time q i t,z) := by
    filter_upwards [c.back,A.continuous.continuousAt.eventually peak] with y inv bound
    intro root
    simpa only [Function.comp_apply,inv root,c.center] using bound
  have near := (continuous_map q i).continuousAt (x := (t,z))
  obtain ⟨_,⟨w,hw,rfl⟩,test⟩ :=
    ((mem_closure_iff_frequently.mp lim).and_eventually (near.eventually back)).exists
  have lt : time w < t := by
    change time w ∈ Set.Iio t
    rw [← earlier]
    exact ⟨w,hw,rfl⟩
  apply (order live lt).not_ge
  apply test
  simp only [force,liftTime,Prepared.path]
  exact w.property.1.2

theorem convex (live : q i ≠ 0) (a : Ends p q i x t z)
    (crit : Critical (Prepared.line p q i (Prepared.time q i t)) z v)
    (fold : Fold (Prepared.line p q i) (Prepared.time q i t) z v)
    (c : Chart (force (Prepared.line p q i)) (Prepared.time q i t,z) v A γ) :
    0 < q i * (acc γ (A (Prepared.time q i t,z))).1 := by
  have d := (weight q i).hasFDerivAt.comp_hasDerivAt _ c.speed
  have stat : deriv (weight q i ∘ γ) (A (Prepared.time q i t,z)) = 0 := by
    rw [d.deriv]
    exact mul_zero (q i)
  have low : 0 ≤ q i * (acc γ (A (Prepared.time q i t,z))).1 := by
    by_contra! bad
    have k := coordinate c.smooth (weight q i)
    exact no_peak live a c
      (isLocalMax_of_deriv_deriv_neg (k.trans_lt bad) stat d.continuousAt)
  apply lt_of_le_of_ne low
  intro zero
  have flat := (mul_eq_zero.mp zero.symm).resolve_left live
  have h := acceleration crit c
  rw [flat,zero_mul,zero_add] at h
  exact FoldOrdinary.nonzero crit fold h

theorem sign (live : q i ≠ 0) (a : Ends p q i x t z)
    (crit : Critical (Prepared.line p q i (Prepared.time q i t)) z v)
    (fold : Fold (Prepared.line p q i) (Prepared.time q i t) z v) :
    q i * radial p i z v * FoldDetRate.cubic p (Transport.move q i t) z v < 0 := by
  obtain ⟨A,γ,c⟩ := FoldHeight.chart crit fold
  have h := acceleration crit c
  rw [Prepared.path] at h
  have rate := eq_neg_of_add_eq_zero_right h
  change FoldDetRate.cubic p (Transport.move q i t) z v = _ at rate
  rw [rate]
  have neg := neg_neg_of_pos (mul_pos (convex live a crit fold c)
    (sq_pos_of_ne_zero (transverse crit fold)))
  exact lt_of_eq_of_lt (by ring) neg

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldArrival
