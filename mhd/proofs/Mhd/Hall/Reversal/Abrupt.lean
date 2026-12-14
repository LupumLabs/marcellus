import Mhd.Hall.Reversal.Blind
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Abrupt control at a fixed positive delay

Every fixed input asymptotically retains its mass. On a fixed finite-dimensional
unit sphere this is uniform, so the sphere can be chosen before the readings.
Compactness at each resolution then gives an indistinguishable, almost completely
absorbed input. The resolution threshold is independent of the readings.
-/

namespace Mhd.HallReversal

open Set Filter Module
open scoped Topology InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- A finite net upgrades preservation of each fixed norm to a uniform
lower bound over any compact input class. -/
theorem eventually_abrupt_on_compact (A : ℕ → X →L[ℂ] X)
    (hA : ∀ m x, ‖A m x‖ ≤ ‖x‖) (hlim : ∀ x, Tendsto (fun m => ‖A m x‖) atTop (𝓝 ‖x‖))
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x ∈ K, ‖x‖ - ε < ‖A m x‖ := by
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨s, _, hs, hcover⟩ := hK.finite_cover_balls hthird
  have hnet : ∀ᶠ m in atTop, ∀ z ∈ s, ‖z‖ - ε / 3 < ‖A m z‖ :=
    (eventually_all_finite hs).mpr fun z _ =>
      (hlim z).eventually_const_lt (sub_lt_self _ hthird)
  filter_upwards [hnet] with m hm x hx
  obtain ⟨z, hz, hdist⟩ := mem_iUnion₂.mp (hcover hx)
  rw [Metric.mem_ball, dist_eq_norm] at hdist
  have hclose := norm_sub_norm_le (A m z) (A m x)
  rw [norm_sub_rev (A m z) (A m x), ← map_sub] at hclose
  linarith [hm z hz, norm_sub_norm_le x z, hA m (x - z)]

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- At a fixed delay, even linear observations chosen afresh at every
resolution admit orthogonal unit inputs in their common kernel with surviving
masses arbitrarily close to one and zero. Only the dimension budget is fixed. -/
theorem eventually_abrupt_pair (A : ℕ → X →L[ℂ] X) (hX : ¬ FiniteDimensional ℂ X)
    (hc : ∀ m, IsCompactOperator (A m)) (hA : ∀ m x, ‖A m x‖ ≤ ‖x‖)
    (hlim : ∀ x, Tendsto (fun m => ‖A m x‖) atTop (𝓝 ‖x‖)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ L : X →ₗ[ℂ] V, ∃ x y : X,
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ L x = 0 ∧ L y = 0 ∧ ⟪x, y⟫_ℂ = 0 ∧
      1 - δ < ‖A m x‖ ^ 2 ∧ ‖A m y‖ ^ 2 < δ := by
  have hrank : Cardinal.aleph0 ≤ Module.rank ℂ X :=
    not_lt.mp (fun h => hX (Module.rank_lt_aleph0_iff.mp h))
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_rank
    ((Cardinal.natCast_lt_aleph0 (n := finrank ℂ V + 1)).le.trans hrank)
  let W := Submodule.span ℂ (range b)
  have hdim : finrank ℂ V < finrank ℂ W := by
    simp [W, finrank_span_eq_card hb]
  haveI : FiniteDimensional ℂ W := Module.Finite.span_of_finite ℂ (finite_range b)
  haveI := FiniteDimensional.proper ℂ W
  have hK := (isCompact_sphere (0 : W) 1).image W.subtypeL.continuous
  filter_upwards [eventually_abrupt_on_compact A hA hlim hK (half_pos hδ)] with m hm L
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L.domRestrict W) hdim
  obtain ⟨u, hu, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let x : W := (‖u‖ : ℂ)⁻¹ • u
  have hx : ‖x‖ = 1 := norm_smul_inv_norm hu₀
  have hLx : L x = 0 := by
    change (L.domRestrict W) ((‖u‖ : ℂ)⁻¹ • u) = 0
    rw [map_smul, LinearMap.mem_ker.mp hu, smul_zero]
  have hmx := hm x ⟨x, by simp [hx], rfl⟩
  rw [show ‖(x : X)‖ = 1 from hx] at hmx
  obtain ⟨y, hy, hLy, hmy⟩ := exists_blind_small (L.prod (innerₛₗ ℂ (x : X))) hX
    (A m) (hc m) hδ
  exact ⟨x, y, hx, hy, hLx, congrArg Prod.fst hLy, congrArg Prod.snd hLy,
    by linarith [sq_nonneg (‖A m x‖ - 1)], hmy⟩

/-- Every scalar predictor from the joint linear readings and initial mass
makes error strictly exceeding one half minus the tolerance on some unit input.
The same witness defeats a history predictor evaluated at the chosen delay. -/
theorem eventually_abrupt_loss_error (A : ℕ → X →L[ℂ] X) (hX : ¬ FiniteDimensional ℂ X)
    (hc : ∀ m, IsCompactOperator (A m)) (hA : ∀ m x, ‖A m x‖ ≤ ‖x‖)
    (hlim : ∀ x, Tendsto (fun m => ‖A m x‖) atTop (𝓝 ‖x‖)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ (L : X →ₗ[ℂ] V) (p : V → ℝ → ℝ), ∃ x : X, ‖x‖ = 1 ∧ L x = 0 ∧
      1 / 2 - δ < |(‖x‖ ^ 2 - ‖A m x‖ ^ 2) - p (L x) (‖x‖ ^ 2)| := by
  filter_upwards [eventually_abrupt_pair V A hX hc hA hlim hδ] with m hm L p
  obtain ⟨x, y, hx, hy, hLx, hLy, _, hmx, hmy⟩ := hm L
  rcases le_total (1 / 2) (p 0 1) with hp | hp
  · refine ⟨x, hx, hLx, ?_⟩
    rw [hx, hLx, one_pow]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · refine ⟨y, hy, hLy, ?_⟩
    rw [hy, hLy, one_pow]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end Mhd.HallReversal
