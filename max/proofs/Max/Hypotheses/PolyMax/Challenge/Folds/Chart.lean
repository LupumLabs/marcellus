import Max.Hypotheses.PolyMax.Challenge.Folds.Isolated

/-! # A scalar parameter on the space-time curve of zeros -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path

/-- Complete a submersion to coordinates and restrict the inverse to the zero slice. -/
theorem zero_chart {F : ℝ × Space → Space} {z : ℝ × Space}
    (smooth : ContDiffAt ℝ 1 F z) (zero : F z = 0)
    (onto : Function.Surjective (fderiv ℝ F z)) :
    ∃ (A : ℝ × Space →L[ℝ] ℝ) (γ : ℝ → ℝ × Space),
      (∀ᶠ y in 𝓝 z, F y = 0 → γ (A y) = y) ∧
      ∀ᶠ r in 𝓝 (A z), DifferentiableAt ℝ γ r ∧ A (γ r) = r ∧ F (γ r) = 0 := by
  obtain ⟨A,H,near⟩ := Parametric.joint_coordinates smooth onto
  let G (y : ℝ × Space) := (A y,F y)
  let T := A.prod (fderiv ℝ F z)
  have cd : ContDiffAt ℝ 1 G z := A.contDiff.contDiffAt.prodMk smooth
  have hd : HasFDerivAt G T z :=
    A.hasFDerivAt.prodMk (smooth.differentiableAt one_ne_zero).hasFDerivAt
  have inv := (near.self_of_nhds.2.hasFDerivAt.comp z hd).unique
    ((hasFDerivAt_id z).congr_of_eventuallyEq (near.mono fun _ hy => hy.1))
  have left : Function.LeftInverse (fderiv ℝ H (G z)) T :=
    fun u => DFunLike.congr_fun inv u
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr left.injective)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp left.injective))
  have he : HasFDerivAt G (e : _ →L[ℝ] _) z := hd
  have strict := cd.hasStrictFDerivAt' he one_ne_zero
  let J := cd.localInverse he one_ne_zero
  have ch : ContDiffAt ℝ 1 J (G z) := cd.to_localInverse he one_ne_zero
  refine ⟨A,fun r => J (r,0),?_,?_⟩
  · filter_upwards [strict.eventually_left_inverse] with y hy eq
    change J (A y,0) = y
    rw [← eq]
    exact hy
  have slice : Tendsto (fun r : ℝ => (r,(0 : Space))) (𝓝 (A z)) (𝓝 (G z)) := by
    rw [show G z = (A z,0) by simp [G,zero]]
    exact (continuous_id.prodMk continuous_const).tendsto _
  filter_upwards [slice.eventually (ch.eventually (by simp)),
    slice.eventually strict.eventually_right_inverse] with r hr h
  exact ⟨(hr.differentiableAt one_ne_zero).comp r
    (differentiableAt_id.prodMk (differentiableAt_const _)),congrArg Prod.fst h,congrArg Prod.snd h⟩

variable {n : ℕ} {path : ℝ → P n} {t : ℝ} {x v : Space}

private theorem critical_of_stationary (sm : ContDiff ℝ 1 path)
    {A : ℝ × Space →L[ℝ] ℝ} {γ : ℝ → ℝ × Space} {r : ℝ}
    (away : ∀ i, (γ r).2 ≠ (path (γ r).1).1 i) (diff : DifferentiableAt ℝ γ r)
    (inv : ∀ᶠ u in 𝓝 r, A (γ u) = u ∧ force path (γ u) = 0)
    (stationary : deriv (fun u => (γ u).1) r = 0) :
    ¬ Nondegenerate (path (γ r).1).1 (path (γ r).1).2 (γ r).2 := by
  intro reg
  let w := deriv γ r
  have hγ : HasDerivAt γ w r := diff.hasDerivAt
  have dA : A w = 1 := (A.hasFDerivAt.comp_hasDerivAt r hγ).unique
    ((hasDerivAt_id' r).congr_of_eventuallyEq (inv.mono fun _ h => h.1))
  have hf : HasFDerivAt (force path) (fderiv ℝ (force path) (γ r)) (γ r) :=
    ((smooth_force sm away).differentiableAt one_ne_zero).hasFDerivAt
  have dF : fderiv ℝ (force path) (γ r) w = 0 :=
    (hf.comp_hasDerivAt r hγ).unique
      ((hasDerivAt_const r (0 : Space)).congr_of_eventuallyEq (inv.mono fun _ h => h.2))
  have proj : HasDerivAt (fun u => (γ u).1) w.1 r :=
    (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt r hγ
  have fst : w.1 = 0 := proj.deriv.symm.trans stationary
  have snd : w.2 = 0 := by
    apply reg.2.1
    rw [map_zero,fderiv_field away,← force_fixed sm away,← fst]
    exact dF
  rw [show w = 0 from Prod.ext fst snd,map_zero] at dA
  exact zero_ne_one dA

/-- A regular space-time chart has just one possible stationary time
in its parameter interval, since a stationary time forces a spatial kernel. -/
theorem Simple.chart (simple : Simple path t) (sm : ContDiff ℝ 1 path)
    (crit : Critical (path t) x v) :
    ∃ (A : ℝ × Space →L[ℝ] ℝ) (γ : ℝ → ℝ × Space),
      (∀ᶠ y in 𝓝 (t,x), force path y = 0 → γ (A y) = y) ∧
      ∀ᶠ r in 𝓝 (A (t,x)), ContinuousAt (fun u => (γ u).1) r ∧
        (deriv (fun u => (γ u).1) r = 0 → r = A (t,x)) := by
  obtain ⟨A,γ,left,right⟩ := zero_chart (smooth_force sm crit.root.1) crit.root.2
    ((simple.fold _ _ crit).onto_force sm crit.root.1)
  refine ⟨A,γ,left,?_⟩
  have cont : Tendsto γ (𝓝 (A (t,x))) (𝓝 (t,x)) := by
    simpa only [left.self_of_nhds crit.root.2] using
      right.self_of_nhds.1.continuousAt.tendsto
  filter_upwards [right.eventually_nhds,cont.eventually (away_near sm crit.root.1),
    cont.eventually (simple.isolated sm crit.root)] with r hr away isolated
  obtain ⟨diff,inv,zero⟩ := hr.self_of_nhds
  refine ⟨diff.continuousAt.fst,fun h => ?_⟩
  have bad := critical_of_stationary (A := A) (γ := γ) sm away diff
    (hr.mono fun _ hu => hu.2) h
  exact inv.symm.trans (congrArg A (isolated ⟨away,zero⟩ bad))

end
end Max.Hypotheses.PolyMax.Challenge.Folds
