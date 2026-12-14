import Max.Hypotheses.Electrostatics.KernelMomentRule
import Max.Hypotheses.Electrostatics.KernelOuterRank
import Max.Hypotheses.Electrostatics.KernelRadialMaximum
import Max.Hypotheses.Electrostatics.KernelSphereCount

/-! # Uniform counts directly from finite two-radius moments

No extension operator, growth estimate or rank hypothesis is an input.
All support counts ignore repetitions and weights of zero.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Module Finset

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r : ℝ} {m j b : ℕ}

theorem exists_radial (dim : finrank ℝ V = 3) (hr : 0 < r ∧ r ≤ 1) (m : ℕ) :
    ∃ T : (V → ℝ) →ₗ[ℝ] (V → ℝ), Radial T r m ∧ Multipliers T r (2*m) := by
  obtain ⟨T, one, layers⟩ := exists_multiplier dim r (2*m)
  refine ⟨T, ⟨hr, one, ?_, fun i hi => layers i (by omega)⟩, layers⟩
  intro f hf pos z
  obtain ⟨g, hg, eq⟩ := decompose dim hf
  have boundary (a : UnitNode V) : 0 ≤ ∑ i, g i a.val := by
    rw [← Finset.sum_apply, eq]
    exact pos _ a.property
  have h := extension_nonneg dim g hg boundary hr z
  rw [← eq, map_sum, Finset.sum_apply]
  exact h.trans_eq (sum_congr rfl fun i _ =>
    (layers.apply one (Nat.le_of_lt_succ i.isLt) (hg i) z).symm)

namespace TwoRadius

variable (mom : TwoRadius x y w v r (2*m)) (dim : finrank ℝ V = 3)
include mom dim

/-- Retain the rounded cutoff and count only the outer rank at that degree. -/
theorem rank_bound_at_cutoff (mass : 0 < ∑ i, v i) :
    (m/2^17+1)^2 < 2 * (finrank ℝ (outerGram x w (m/2^17)).range +
      (Band.support y v).card) := by
  obtain ⟨T, rad, layers⟩ := exists_radial dim mom.radius m
  rw [outerGram_rank dim x mom.outer]
  exact sphere_rank_bound_at_cutoff dim rad layers (mom.rule dim rad.one layers)
    mom.outer mom.inner mass

/-- The rank is that of the outer Gram form on the full degree-m space. -/
theorem rank_bound (mass : 0 < ∑ i, v i) :
    (m+1)^2 < 2^35 * (finrank ℝ (outerGram x w m).range + (Band.support y v).card) := by
  have h := scale_rank_bound (mom.rank_bound_at_cutoff dim mass)
  rw [outerGram_rank dim x mom.outer] at h ⊢
  exact h.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (sampleRank_mono _ (Nat.div_le_self _ _)) _))

/-- Strict support bound for a low-degree annihilator, uniform in the radius. -/
theorem kernel_bound (mass : 0 < ∑ i, v i) {p : V → ℝ} (hp : p ∈ space V j)
    (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0) (zero : ∀ z ∈ Band.support x w, p z.val = 0)
    (low : 8*j ≤ m/2^17) : (m/2^17+1)^2 < 4*(Band.support y v).card := by
  obtain ⟨T, rad, layers⟩ := exists_radial dim mom.radius m
  exact sphere_kernel_bound dim rad layers (mom.rule dim rad.one layers) mom.outer mom.inner
    mass hp active zero low

theorem small_mass (hb : b ≤ m) (small : (∑ i, w i) * inverseDimension r b < 1) :
    (b+1)^2 ≤ (Band.support y v).card := by
  obtain ⟨T, rad, layers⟩ := exists_radial dim mom.radius m
  exact small_mass_support dim rad layers (mom.rule dim rad.one layers) mom.outer mom.inner hb small

/-- The full Gram deficit determines the radius-dependent lower bound. -/
theorem radial_rank_bound :
    (1 - (finrank ℝ (outerGram x w m).range : ℝ) / ((m:ℝ)+1)^2) * radialDimension r m ≤
      (Band.support y v).card := by
  obtain ⟨T, rad, layers⟩ := exists_radial dim mom.radius m
  obtain ⟨a, ha, merged⟩ := (mom.rule dim rad.one layers).merge_outer mom.outer
  rw [outerGram_rank dim x mom.outer]
  exact rank_radial dim rad merged (fun i => (ha i).le) mom.inner

/-- At arbitrary annihilator degree retain the exact radial dimension. -/
theorem radial_bound {p : V → ℝ} (hp : p ∈ space V j)
    (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0) (zero : ∀ z ∈ Band.support x w, p z.val = 0)
    (hj : j ≤ m) :
    (((m-j:ℕ):ℝ)+1)^2 * radialDimension r m ≤
      (Band.support y v).card * ((m:ℝ)+1)^2 := by
  obtain ⟨T, rad, layers⟩ := exists_radial dim mom.radius m
  obtain ⟨a, ha, merged⟩ := (mom.rule dim rad.one layers).merge_outer mom.outer
  have cap := radial_support dim rad merged (fun i => (ha i).le) mom.inner
  have nonneg : 0 ≤ radialDimension r m := by
    have := mom.radius.1
    unfold radialDimension
    exact sum_nonneg fun i _ => by positivity
  have lower := kernel_mass dim rad merged mom.inner hp active
    (fun i => zero _ i.property) hj
  have h := (mul_le_mul_of_nonneg_right lower nonneg).trans cap
  rw [div_mul_eq_mul_div] at h
  exact (div_le_iff₀ (by positivity)).mp h

end TwoRadius
end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
