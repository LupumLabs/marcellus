import Navier.Semantics.DriftNearUniformEnergy
import Navier.Semantics.FreeSurfaceWeakCompactness

/-! Bounded coefficient convergence identifies the weak diffusion flux of
a bounded sequence of square-integrable physical slopes. -/

namespace Navier.Semantics.DriftNearUniformWeakFlux

open Filter MeasureTheory
open DriftNearUniformEnergy (mismatch mismatch_sq_tendsto)
open scoped Topology ENNReal

set_option autoImplicit false

noncomputable section

private theorem inner_toLp_real {μ : Measure (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ p, f p * g p ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p a b
  simp only [RCLike.inner_apply, conj_trivial, a, b, mul_comm]

private theorem inner_toLp_right {μ : Measure (ℝ × ℝ)} (u : Lp ℝ 2 μ)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 μ) :
    inner ℝ (hf.toLp f) u = ∫ p, f p * u p ∂μ := by
  simpa only [Lp.toLp_coeFn] using inner_toLp_real hf (Lp.memLp u)

/-- A fixed L² test times the varying coefficient converges strongly.
The slope enters only through its bounded L² norm and a weak limit. -/
theorem flux_tendsto_of_weak_slopes {μ : Measure (ℝ × ℝ)} {B C : ℝ}
    {Kₙ Vy : ℕ → ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (approxMeasurable : ∀ n, AEStronglyMeasurable (Function.uncurry (Kₙ n)) μ)
    (targetBound : MemLp (Function.uncurry K) ∞ μ)
    (bounds : ∀ n, ∀ᵐ p ∂μ, ‖Kₙ n p.1 p.2‖ ≤ B)
    (coefficients : ∀ᵐ p ∂μ, Tendsto (fun n => Kₙ n p.1 p.2) atTop (𝓝 (K p.1 p.2)))
    (slope : ∀ n, MemLp (Function.uncurry (Vy n)) 2 μ)
    (slopeBound : ∀ n, ‖(slope n).toLp (Function.uncurry (Vy n))‖ ≤ C)
    {u : Lp ℝ 2 μ} {indices : ℕ → ℕ} (increasing : StrictMono indices)
    (weak : ∀ ℓ : StrongDual ℝ (Lp ℝ 2 μ),
      Tendsto (fun n => ℓ ((slope (indices n)).toLp (Function.uncurry (Vy (indices n)))))
        atTop (𝓝 (ℓ u))) (ψ : Lp ℝ 2 μ) :
    Tendsto (fun n => ∫ p, (Kₙ (indices n) p.1 p.2 * Vy (indices n) p.1 p.2) * ψ p ∂μ)
      atTop (𝓝 (∫ p, (K p.1 p.2 * u p) * ψ p ∂μ)) := by
  let δ (n : ℕ) := mismatch (Kₙ n) K (fun t y => ψ (t, y))
  have test : MemLp (Function.uncurry (fun t y : ℝ => ψ (t, y))) 2 μ := Lp.memLp ψ
  obtain ⟨δLp, δEnergy⟩ := mismatch_sq_tendsto approxMeasurable targetBound.1 bounds coefficients test
  have exactEnergy (n : ℕ) : ‖(δLp n).toLp (δ n)‖ ^ 2 = ∫ p, δ n p ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_real]
    simp only [pow_two]
  have δSq : Tendsto (fun n => ‖(δLp n).toLp (δ n)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [exactEnergy] using δEnergy
  have δSmall : Tendsto (fun n => ‖(δLp n).toLp (δ n)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp δSq
  have error : Tendsto
      (fun n => ∫ p, δ (indices n) p * Vy (indices n) p.1 p.2 ∂μ) atTop (𝓝 0) := by
    have bound (n : ℕ) : ‖∫ p, δ (indices n) p * Vy (indices n) p.1 p.2 ∂μ‖ ≤
        ‖(δLp (indices n)).toLp (δ (indices n))‖ * C := by
      have pairing : inner ℝ ((δLp (indices n)).toLp (δ (indices n)))
          ((slope (indices n)).toLp (Function.uncurry (Vy (indices n)))) =
          ∫ p, δ (indices n) p * Vy (indices n) p.1 p.2 ∂μ :=
        inner_toLp_real (δLp (indices n)) (slope (indices n))
      rw [← pairing]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (slopeBound _) (norm_nonneg _))
    apply squeeze_zero_norm bound
    simpa only [Function.comp_def, zero_mul] using (δSmall.comp increasing.tendsto_atTop).mul_const C
  let fixed (p : ℝ × ℝ) := K p.1 p.2 * ψ p
  have fixedLp : MemLp fixed 2 μ := (Lp.memLp ψ).mul targetBound
  have stable : Tendsto (fun n => ∫ p, fixed p * Vy (indices n) p.1 p.2 ∂μ)
      atTop (𝓝 (∫ p, fixed p * u p ∂μ)) := by
    have limit := weak (innerSL ℝ (fixedLp.toLp fixed))
    have exactPair (n : ℕ) : inner ℝ (fixedLp.toLp fixed)
        ((slope (indices n)).toLp (Function.uncurry (Vy (indices n)))) =
        ∫ p, fixed p * Vy (indices n) p.1 p.2 ∂μ := inner_toLp_real fixedLp (slope (indices n))
    simpa only [innerSL_apply_apply, exactPair, inner_toLp_right] using limit
  have split (n : ℕ) :
      (∫ p, (Kₙ (indices n) p.1 p.2 * Vy (indices n) p.1 p.2) * ψ p ∂μ) =
      (∫ p, fixed p * Vy (indices n) p.1 p.2 ∂μ) +
      ∫ p, δ (indices n) p * Vy (indices n) p.1 p.2 ∂μ := by
    have mainInt : Integrable (fun p => fixed p * Vy (indices n) p.1 p.2) μ :=
      fixedLp.integrable_mul (slope (indices n))
    have errorInt : Integrable (fun p => δ (indices n) p * Vy (indices n) p.1 p.2) μ :=
      (δLp (indices n)).integrable_mul (slope (indices n))
    calc
      _ = ∫ p, fixed p * Vy (indices n) p.1 p.2 + δ (indices n) p * Vy (indices n) p.1 p.2 ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun p => by unfold fixed δ mismatch; ring
      _ = _ := integral_add mainInt errorInt
  have target : (∫ p, fixed p * u p ∂μ) = ∫ p, (K p.1 p.2 * u p) * ψ p ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by unfold fixed; ring
  simpa only [← split, add_zero, target] using stable.add error

/-- A single weak subsequence of the actual slopes also identifies the
diffusive flux against every fixed L² test. -/
theorem exists_weak_slope_and_flux {μ : Measure (ℝ × ℝ)} {B C : ℝ}
    {Kₙ Vy : ℕ → ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (approxMeasurable : ∀ n, AEStronglyMeasurable (Function.uncurry (Kₙ n)) μ)
    (targetBound : MemLp (Function.uncurry K) ∞ μ)
    (bounds : ∀ n, ∀ᵐ p ∂μ, ‖Kₙ n p.1 p.2‖ ≤ B)
    (coefficients : ∀ᵐ p ∂μ, Tendsto (fun n => Kₙ n p.1 p.2) atTop (𝓝 (K p.1 p.2)))
    (slope : ∀ n, MemLp (Function.uncurry (Vy n)) 2 μ)
    (slopeBound : ∀ n, ‖(slope n).toLp (Function.uncurry (Vy n))‖ ≤ C) :
    ∃ (u : Lp ℝ 2 μ) (indices : ℕ → ℕ), StrictMono indices ∧ ‖u‖ ≤ C ∧
      ∀ ψ : Lp ℝ 2 μ,
        Tendsto (fun n => ∫ p, ψ p * Vy (indices n) p.1 p.2 ∂μ)
          atTop (𝓝 (∫ p, ψ p * u p ∂μ)) ∧
        Tendsto (fun n => ∫ p, (Kₙ (indices n) p.1 p.2 * Vy (indices n) p.1 p.2) * ψ p ∂μ)
          atTop (𝓝 (∫ p, (K p.1 p.2 * u p) * ψ p ∂μ)) := by
  obtain ⟨u, indices, _, bounded, increasing, weak⟩ := FreeSurfaceWeakCompactness.exists_weak_subsequence
    (fun n => (slope n).toLp (Function.uncurry (Vy n))) C slopeBound
  refine ⟨u, indices, increasing, bounded, fun ψ => ⟨?_, ?_⟩⟩
  · have limit := weak (innerSL ℝ ψ)
    have exactInner (n : ℕ) : inner ℝ ψ ((slope n).toLp (Function.uncurry (Vy n))) =
        ∫ p, ψ p * Vy n p.1 p.2 ∂μ := by
      simpa only [Lp.toLp_coeFn, Function.uncurry] using inner_toLp_real (Lp.memLp ψ) (slope n)
    have atLimit : inner ℝ ψ u = ∫ p, ψ p * u p ∂μ := by
      simpa only [Lp.toLp_coeFn] using inner_toLp_real (Lp.memLp ψ) (Lp.memLp u)
    simpa only [innerSL_apply_apply, exactInner, atLimit] using limit
  · exact flux_tendsto_of_weak_slopes approxMeasurable targetBound bounds coefficients slope slopeBound
      increasing weak ψ

end
end Navier.Semantics.DriftNearUniformWeakFlux

/-- info: 'Navier.Semantics.DriftNearUniformWeakFlux.flux_tendsto_of_weak_slopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakFlux.flux_tendsto_of_weak_slopes

/-- info: 'Navier.Semantics.DriftNearUniformWeakFlux.exists_weak_slope_and_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakFlux.exists_weak_slope_and_flux
