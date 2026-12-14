import Navier.Semantics.DriftNearUniformCoordinateMixed

/-! The exact reflected equation and its zero data are invariant under depth reversal. -/

namespace Navier.Semantics.DriftNearUniformCoordinate

open Set ContinuousLinearMap
open scoped ContDiff

set_option autoImplicit false

private theorem neg_closed {x : ℝ} (hx : x ∈ Icc (-1) 1) : -x ∈ Icc (-1) 1 :=
  ⟨neg_le_neg hx.2, by simpa only [neg_neg] using neg_le_neg hx.1⟩

private theorem neg_open {x : ℝ} (hx : x ∈ Ioo (-1) 1) : -x ∈ Ioo (-1) 1 :=
  ⟨neg_lt_neg hx.2, by simpa only [neg_neg] using neg_lt_neg hx.1⟩

/-- Reflection preserves the closed-cylinder witness. The first depth
derivative changes sign and the second derivative keeps its sign. -/
theorem ReflectedDirichlet.reflect {h T : ℝ} {Z Zt Zx Zxx K F : ℝ → ℝ → ℝ}
    (solution : ReflectedDirichlet h T Z Zt Zx Zxx K F) :
    ReflectedDirichlet h T (fun t x => Z t (-x)) (fun t x => Zt t (-x))
      (fun t x => -Zx t (-x)) (fun t x => Zxx t (-x)) K F := by
  let slab := Icc (0 : ℝ) T ×ˢ Icc (-1 : ℝ) 1
  let reverse : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (fst ℝ ℝ ℝ).prod (-snd ℝ ℝ ℝ)
  have reverseFits : MapsTo reverse slab slab := fun p hp => ⟨hp.1, neg_closed hp.2⟩
  have reverseContinuous {G : ℝ → ℝ → ℝ} (continuous : ContinuousOn (Function.uncurry G) slab) :
      ContinuousOn (fun p : ℝ × ℝ => G p.1 (-p.2)) slab :=
    continuous.comp reverse.continuous.continuousOn reverseFits
  refine {
    velocity := reverseContinuous solution.velocity
    rate := reverseContinuous solution.rate
    slope := (reverseContinuous solution.slope).neg
    initial := fun x hx => solution.initial (-x) (neg_closed hx)
    beds := ?_
    jet := ?_
    second := ?_
    equation := ?_
  }
  · intro t ht
    obtain ⟨left, right⟩ := solution.beds t ht
    exact ⟨by simpa only [neg_neg] using right, left⟩
  · intro t ht x hx
    have chained := (solution.jet t ht (-x) (neg_closed hx)).comp (t, x)
      reverse.hasFDerivAt.hasFDerivWithinAt reverseFits
    apply chained.congr_fderiv
    apply ContinuousLinearMap.ext
    intro p
    simp [reverse, smul_eq_mul]
  · intro t ht x hx
    have sign : HasDerivAt (fun z : ℝ => -z) (-1) x := (hasDerivAt_id x).neg
    have second := (solution.second t ht (-x) (neg_open hx)).comp x sign
    have reversed : HasDerivAt (-(fun z : ℝ => Zx t (-z))) (Zxx t (-x)) x := by
      simpa only [Function.comp_def, mul_neg_one, neg_neg] using second.neg
    exact reversed
  · intro t ht x hx
    simpa only [reflectedDiffusivity_even, reflectedForcing_even, reflectedDrift_odd, neg_mul, mul_neg]
      using solution.equation t ht (-x) (neg_open hx)

/-- Uniqueness of the velocity on the closed cylinder for the same coefficients and forcing. -/
def ReflectedDirichletUnique (h T : ℝ) (K F : ℝ → ℝ → ℝ) : Prop :=
  ∀ {Z Zt Zx Zxx V Vt Vx Vxx : ℝ → ℝ → ℝ},
    ReflectedDirichlet h T Z Zt Zx Zxx K F → ReflectedDirichlet h T V Vt Vx Vxx K F →
    EqOn (Function.uncurry Z) (Function.uncurry V) (Icc 0 T ×ˢ Icc (-1) 1)

/-- Exact uniqueness identifies the reverse witness with the original velocity. -/
theorem ReflectedDirichlet.even_of_unique {h T : ℝ} {Z Zt Zx Zxx K F : ℝ → ℝ → ℝ}
    (solution : ReflectedDirichlet h T Z Zt Zx Zxx K F)
    (unique : ReflectedDirichletUnique h T K F) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-1) 1, Z t (-x) = Z t x := by
  intro t ht x hx
  exact unique solution.reflect solution (show (t, x) ∈ Icc 0 T ×ˢ Icc (-1) 1 from ⟨ht, hx⟩)

/-- The doubled solver can supply uniqueness in place of a separate symmetry premise. -/
theorem smoothRampSolvable_of_reflected_unique {h T κ B qEnd α : ℝ}
    (depth : 0 < h) (positive : 0 < κ) (αpos : 0 < α) (αlt : α < 1)
    (solve : ∀ K : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry K) →
      (∀ t y, K t y ∈ Icc κ B) →
      (∀ t : ℝ, ∀ x ∈ Icc (-1) 1, κ ^ 2 / (B * h ^ 2) ≤ reflectedDiffusivity h K t x) →
      ParabolicHolder T α (reflectedDiffusivity h K) →
      ParabolicHolder T α (reflectedDrift h K) →
      ParabolicHolder T α (reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K)) →
      reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K) 0 (-1) = 0 →
      reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K) 0 1 = 0 →
      ReflectedDirichletUnique h T K (DriftNearUniformRampLift.liftForcing h T qEnd K) ∧
        ∃ Z Zt Zx Zxx Ztx : ℝ → ℝ → ℝ,
          ReflectedDirichlet h T Z Zt Zx Zxx K (DriftNearUniformRampLift.liftForcing h T qEnd K) ∧
          ReflectedInteriorMixed T Zt Zx Zxx Ztx) :
    DriftNearUniformRamp.SmoothRampSolvable h T κ B qEnd := by
  apply smoothRampSolvable_of_reflected depth positive αpos αlt
  intro K smooth band elliptic principal first forcing left right
  obtain ⟨unique, Z, Zt, Zx, Zxx, Ztx, solution, mixed⟩ :=
    solve K smooth band elliptic principal first forcing left right
  exact ⟨Z, Zt, Zx, Zxx, Ztx, solution,
    fun t ht => solution.even_of_unique unique t (Ioc_subset_Icc_self ht), mixed⟩

end Navier.Semantics.DriftNearUniformCoordinate

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.ReflectedDirichlet.reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.ReflectedDirichlet.reflect

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.ReflectedDirichlet.even_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.ReflectedDirichlet.even_of_unique

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.smoothRampSolvable_of_reflected_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.smoothRampSolvable_of_reflected_unique
