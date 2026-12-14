import Navier.Semantics.DriftDepthMonotoneMaximum
import Navier.Semantics.DriftNearUniformCoordinateSymmetry

/-! A closed-slab comparison of two witnesses of the same reflected equation. -/

namespace Navier.Semantics.DriftNearUniformCoordinate

open Set
open scoped ContDiff Topology

set_option autoImplicit false

private theorem reflected_solution_le {h T : ℝ} {K F Z Zt Zx Zxx V Vt Vx Vxx : ℝ → ℝ → ℝ}
    (principal : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (-1) 1, 0 ≤ reflectedDiffusivity h K t x)
    (solution : ReflectedDirichlet h T Z Zt Zx Zxx K F)
    (other : ReflectedDirichlet h T V Vt Vx Vxx K F) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-1) 1, Z t x ≤ V t x := by
  let D (t y : ℝ) := Z t (y - 1) - V t (y - 1)
  let Dt (t y : ℝ) := Zt t (y - 1) - Vt t (y - 1)
  let Dy (t y : ℝ) := Zx t (y - 1) - Vx t (y - 1)
  let Dyy (t y : ℝ) := Zxx t (y - 1) - Vxx t (y - 1)
  have closed {y : ℝ} (hy : y ∈ Icc 0 2) : y - 1 ∈ Icc (-1) 1 :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have interior {y : ℝ} (hy : y ∈ Ioo 0 2) : y - 1 ∈ Ioo (-1) 1 :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  let shift (p : ℝ × ℝ) := (p.1, p.2 - 1)
  have shiftContinuous : Continuous shift := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have shiftFits : MapsTo shift (Icc 0 T ×ˢ Icc 0 2) (Icc 0 T ×ˢ Icc (-1) 1) :=
    fun _ hp => ⟨hp.1, closed hp.2⟩
  have joint (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc (-1) 1) :=
    (solution.jet t ht x hx).sub (other.jet t ht x hx)
  have comparison : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 2, D t y ≤ 0 := by
    apply DriftDepthMonotone.slab_nonpos (Dt := Dt) (Dy := Dy) (Dyy := Dyy)
    · exact (solution.velocity.sub other.velocity).comp shiftContinuous.continuousOn shiftFits
    · intro y hy
      simp [D, solution.initial _ (closed hy), other.initial _ (closed hy)]
    · intro t ht
      simp [D, (solution.beds t ht).1, (other.beds t ht).1]
    · intro t ht
      have endpoint : (2 : ℝ) - 1 = 1 := by norm_num
      simp [D, endpoint, (solution.beds t ht).2, (other.beds t ht).2]
    · intro t ht y hy
      have ht' := Ioc_subset_Icc_self ht
      have xy := closed (Ioo_subset_Icc_self hy)
      have line : HasDerivAt (fun s : ℝ => (s, y - 1)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (y - 1))
      have fits : MapsTo (fun s : ℝ => (s, y - 1)) (Icc 0 t) (Icc 0 T ×ˢ Icc (-1) 1) :=
        fun _ hs => ⟨⟨hs.1, hs.2.trans ht.2⟩, xy⟩
      simpa [D, Dt, Function.comp_def] using
        (joint t ht' (y - 1) xy).comp_hasDerivWithinAt t line.hasDerivWithinAt fits
    · intro t ht y hy
      have ht' := Ioc_subset_Icc_self ht
      have line : HasDerivAt (fun z : ℝ => (t, z - 1)) (0, 1) y :=
        (hasDerivAt_const y t).prodMk ((hasDerivAt_id y).sub_const 1)
      have fits : MapsTo (fun z : ℝ => (t, z - 1)) (Icc 0 2) (Icc 0 T ×ˢ Icc (-1) 1) :=
        fun _ hz => ⟨ht', closed hz⟩
      have derivative := (joint t ht' (y - 1) (closed (Ioo_subset_Icc_self hy))).comp_hasDerivWithinAt
        y line.hasDerivWithinAt fits
      simpa [D, Dy, Function.comp_def] using derivative.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
    · intro t ht y hy
      have second := (solution.second t ht (y - 1) (interior hy)).sub (other.second t ht (y - 1) (interior hy))
      have line : HasDerivAt (fun z : ℝ => z - 1) 1 y := (hasDerivAt_id y).sub_const 1
      simpa [Dy, Dyy, Function.comp_def] using second.comp y line
    · intro t ht y hy _ stationary curvature
      have balance : Dt t y = reflectedDiffusivity h K t (y - 1) * Dyy t y +
          reflectedDrift h K t (y - 1) * Dy t y := by
        dsimp only [Dt, Dyy, Dy]
        rw [solution.equation t ht (y - 1) (interior hy), other.equation t ht (y - 1) (interior hy)]
        ring
      rw [balance, stationary, mul_zero, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (principal t ht (y - 1) (interior hy)) curvature
  intro t ht x hx
  have shifted : x + 1 ∈ Icc (0 : ℝ) 2 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have nonpos := comparison t ht (x + 1) shifted
  simpa only [D, add_sub_cancel_right, sub_nonpos] using nonpos

/-- Nonnegative principal coefficient gives exact uniqueness despite the drift. -/
theorem reflectedDirichlet_unique_of_nonnegative {h T : ℝ} {K F : ℝ → ℝ → ℝ}
    (principal : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (-1) 1, 0 ≤ reflectedDiffusivity h K t x) :
    ReflectedDirichletUnique h T K F := by
  intro Z Zt Zx Zxx V Vt Vx Vxx solution other p hp
  exact le_antisymm (reflected_solution_le principal solution other p.1 hp.1 p.2 hp.2)
    (reflected_solution_le principal other solution p.1 hp.1 p.2 hp.2)

/-- The original positive band supplies uniqueness throughout the closed doubled cylinder. -/
theorem reflectedDirichlet_unique {h T κ B : ℝ} {K F : ℝ → ℝ → ℝ}
    (depth : 0 < h) (positive : 0 < κ)
    (continuous : Continuous (Function.uncurry K)) (band : ∀ t y, K t y ∈ Icc κ B) :
    ReflectedDirichletUnique h T K F := by
  apply reflectedDirichlet_unique_of_nonnegative
  intro t _ x _
  have high : 0 < B := positive.trans_le ((band t 0).1.trans (band t 0).2)
  exact (div_nonneg (sq_nonneg κ) (mul_nonneg high.le (sq_nonneg h))).trans
    (reflectedDiffusivity_lower depth positive continuous band t x)

/-- Only existence and the interior mixed contacts are supplied by the doubled solver. -/
theorem smoothRampSolvable_of_dirichlet {h T κ B qEnd α : ℝ}
    (depth : 0 < h) (positive : 0 < κ) (αpos : 0 < α) (αlt : α < 1)
    (solve : ∀ K : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry K) →
      (∀ t y, K t y ∈ Icc κ B) →
      (∀ t : ℝ, ∀ x ∈ Icc (-1) 1, κ ^ 2 / (B * h ^ 2) ≤ reflectedDiffusivity h K t x) →
      ParabolicHolder T α (reflectedDiffusivity h K) →
      ParabolicHolder T α (reflectedDrift h K) →
      ParabolicHolder T α (reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K)) →
      reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K) 0 (-1) = 0 →
      reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K) 0 1 = 0 →
      ∃ Z Zt Zx Zxx Ztx : ℝ → ℝ → ℝ,
        ReflectedDirichlet h T Z Zt Zx Zxx K (DriftNearUniformRampLift.liftForcing h T qEnd K) ∧
          ReflectedInteriorMixed T Zt Zx Zxx Ztx) :
    DriftNearUniformRamp.SmoothRampSolvable h T κ B qEnd := by
  apply smoothRampSolvable_of_reflected_unique depth positive αpos αlt
  intro K smooth band elliptic principal first forcing left right
  exact ⟨reflectedDirichlet_unique depth positive smooth.continuous band,
    solve K smooth band elliptic principal first forcing left right⟩

end Navier.Semantics.DriftNearUniformCoordinate

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.reflectedDirichlet_unique_of_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.reflectedDirichlet_unique_of_nonnegative

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.reflectedDirichlet_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.reflectedDirichlet_unique

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.smoothRampSolvable_of_dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.smoothRampSolvable_of_dirichlet
