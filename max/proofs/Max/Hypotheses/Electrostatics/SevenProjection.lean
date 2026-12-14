import Max.Hypotheses.Electrostatics.ComplexProjection
import Max.Hypotheses.Electrostatics.SevenSystem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp

/-! # Reaching the boundary of the complex weight equations

The cubic membership and gradient equations are polynomial once all
coordinates are required to be nonzero and denominators are cleared.
If one weight ratio varies infinitely, every prescribed numerator admits
a denominator for which the ratio takes cofinitely many complex values.
Normalize the roots and use compactness to approach a coordinate zero.
The extra linear restriction `cube t ∈ L` is preserved throughout.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open MvPolynomial Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

section Equations

variable [DecidableEq ι]

private def linearTest (f : Module.Dual ℂ (ι → ℂ)) : MvPolynomial ι ℂ :=
  ∑ i, X i ^ 3 * C (f (Pi.single i 1))

private theorem eval_linearTest (f : Module.Dual ℂ (ι → ℂ)) (t : ι → ℂ) :
    eval t (linearTest f) = f (cube t) := by
  simp only [linearTest, map_sum, map_mul, map_pow, eval_X, eval_C]
  conv_rhs => rw [← Finset.univ_sum_single (cube t), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : Pi.single i (cube t i) = t i ^ 3 • (Pi.single i 1 : ι → ℂ) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rfl
  rw [he, map_smul, smul_eq_mul]

private def gradientTest (a w : ι → ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (a i * w i) * ∏ j ∈ Finset.univ.erase i, X j ^ 2

private theorem eval_gradientTest (a w t : ι → ℂ) (ht : ∀ i, t i ≠ 0) :
    eval t (gradientTest a w) = 0 ↔ ∑ i, a i * w i / t i ^ 2 = 0 := by
  have ne : ∏ i, t i ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ht i)
  have eq : eval t (gradientTest a w) = (∑ i, a i * w i / t i ^ 2) * ∏ i, t i ^ 2 := by
    simp only [gradientTest, map_sum, map_mul, eval_C, map_prod, map_pow, eval_X, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.mul_prod_erase Finset.univ (fun j => t j ^ 2) hi,
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (ht i))]
  rw [eq, mul_eq_zero, or_iff_left ne]

def equations (W L : Submodule ℂ (ι → ℂ)) (a : ι → ℂ) : Set (MvPolynomial ι ℂ) :=
  linearTest '' (W ⊓ L).dualAnnihilator ∪ gradientTest a '' W

theorem equations_iff (W L : Submodule ℂ (ι → ℂ)) (a t : ι → ℂ)
    (ht : ∀ i, t i ≠ 0) :
    (∀ f ∈ equations W L a, eval t f = 0) ↔ cube t ∈ W ⊓ L ∧
      ∀ w ∈ W, ∑ i, a i * w i / t i ^ 2 = 0 := by
  simp only [equations, Set.mem_union, or_imp, forall_and, Set.forall_mem_image,
    SetLike.mem_coe,
    eval_linearTest, eval_gradientTest a _ t ht,
    Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]

end Equations

variable {W L : Submodule ℂ (ι → ℂ)} {a : ι → ℂ}

theorem ratios_cofinite {i j : ι} (inf : (ratios W L a i j).Infinite) :
    (ratios W L a i j)ᶜ.Finite := by
  classical
  have eq : ratios W L a i j =
      ComplexProjection.ratioValues (equations W L a) X (X i ^ 3) (X j ^ 3) := by
    ext z
    simp only [ratios, ComplexProjection.ratioValues, Set.mem_setOf_eq,
      eval_X, map_pow]
    constructor
    · rintro ⟨t, ht, hl, hz⟩
      exact ⟨t, (equations_iff W L a t ht.ne).mpr ⟨⟨ht.mem, hl⟩, ht.grad⟩,
        ht.ne, pow_ne_zero _ (ht.ne j), hz⟩
    · rintro ⟨t, he, ht, _, hz⟩
      obtain ⟨⟨hw, hl⟩, hg⟩ := (equations_iff W L a t ht).mp he
      exact ⟨t, ⟨ht, hw, hg⟩, hl, hz⟩
  rw [eq] at inf ⊢
  exact ComplexProjection.ratio_cofinite inf

/-- For a prescribed numerator `i`, if both `i/j` and `i/k` take only
finitely many values, their quotient cannot give infinitely many `j/k`. -/
theorem Many.varying (hm : Many W L a) (i : ι) :
    ∃ j, (ratios W L a i j).Infinite := by
  obtain ⟨j, k, inf⟩ := hm
  by_contra! small
  apply inf
  have fin := ((small k).prod (small j)).image (fun p => p.1 / p.2)
  apply fin.subset
  rintro _ ⟨t, ht, hl, rfl⟩
  have hi : cube t i ≠ 0 := pow_ne_zero _ (ht.ne i)
  refine ⟨(_, _), ⟨⟨t, ht, hl, rfl⟩, ⟨t, ht, hl, rfl⟩⟩, ?_⟩
  dsimp
  have hj : cube t j ≠ 0 := pow_ne_zero _ (ht.ne j)
  have hk : cube t k ≠ 0 := pow_ne_zero _ (ht.ne k)
  field_simp

private theorem sequence_zero {S : Set ℂ} (h : Sᶜ.Finite) :
    ∃ r : ℕ → ℂ, (∀ n, r n ∈ S) ∧ Function.Injective r ∧ Tendsto r atTop (𝓝 0) := by
  let r (n : ℕ) := (n : ℂ)⁻¹
  have inj : Function.Injective r := inv_injective.comp Nat.cast_injective
  have ev : ∀ᶠ n in atTop, r n ∈ S :=
    (inj.tendsto_cofinite.mono_left atTop_le_cofinite) (mem_cofinite.mpr h)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  exact ⟨fun n => r (n + N), fun n => hN _ (Nat.le_add_left _ _),
    fun _ _ he => Nat.add_right_cancel (inj he),
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N)⟩

/-- Normalize a solution while preserving every ratio of cubes. -/
theorem Solution.normalize {t : ι → ℂ} (ht : Solution W a t) (i : ι) :
    ∃ u, Solution W a u ∧ ‖u‖ = 1 ∧ (∀ L : Submodule ℂ (ι → ℂ), cube t ∈ L → cube u ∈ L) ∧
      ∀ j, cube u i / cube u j = cube t i / cube t j := by
  have ne : t ≠ 0 := fun h => ht.ne i (by rw [h]; rfl)
  let c : ℂ := (‖t‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ne))
  have scale : cube (c • t) = c ^ 3 • cube t := by
    funext k
    simp [cube, mul_pow]
  refine ⟨c • t, ⟨fun k => mul_ne_zero hc (ht.ne k), ?_, ?_⟩, norm_smul_inv_norm (𝕜 := ℂ) ne, ?_, ?_⟩
  · rw [scale]
    exact W.smul_mem _ ht.mem
  · intro w hw
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_comm (c ^ 2),
      div_mul_eq_div_div, ← Finset.sum_div, ht.grad w hw, zero_div]
  · intro L hl
    rw [scale]
    exact L.smul_mem _ hl
  · intro j
    rw [scale, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (pow_ne_zero _ hc)]

private theorem normalized {i j : ι} {z : ℂ} (hz : z ∈ ratios W L a i j) :
    ∃ t : ι → ℂ, Solution W a t ∧ cube t ∈ L ∧
      cube t i / cube t j = z ∧ ‖t‖ = 1 := by
  obtain ⟨t, ht, hl, rfl⟩ := hz
  obtain ⟨u, hu, hn, sub, eq⟩ := ht.normalize i
  exact ⟨u, hu, sub L hl, eq j, hn⟩

/-- An infinitely varying weight ratio approaches zero injectively along
normalized solutions. The corresponding ratio of roots tends to zero
as well, even if the limiting denominator vanishes. -/
theorem ratio_boundary {i j : ι} (inf : (ratios W L a i j).Infinite) :
    ∃ (t : ℕ → ι → ℂ) (s : ι → ℂ), (∀ n, Solution W a (t n)) ∧
      (∀ n, cube (t n) ∈ L) ∧ Tendsto t atTop (𝓝 s) ∧ s ≠ 0 ∧ s i = 0 ∧
      Function.Injective (fun n => cube (t n) i / cube (t n) j) ∧
      Tendsto (fun n => t n i / t n j) atTop (𝓝 0) := by
  obtain ⟨r, hr, inj, lim⟩ := sequence_zero (ratios_cofinite inf)
  choose t ht hL he hn using fun n => normalized (hr n)
  have sphere (n : ℕ) : t n ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, hn]
  obtain ⟨s, hs, φ, inc, conv⟩ := (isCompact_sphere _ _).tendsto_subseq sphere
  rw [Metric.mem_sphere, dist_zero_right] at hs
  have root : Tendsto (fun n => t n i / t n j) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp lim (ε ^ 3) (pow_pos hε _)] with n hn
    apply lt_of_pow_lt_pow_left₀ 3 hε.le
    rw [dist_zero_right, ← norm_pow, div_pow]
    change ‖cube (t n) i / cube (t n) j‖ < _
    rwa [he, ← dist_zero_right]
  have sub := root.comp inc.tendsto_atTop
  refine ⟨t ∘ φ, s, fun n => ht _, fun n => hL _, conv,
    norm_ne_zero_iff.mp (hs ▸ one_ne_zero), ?_, ?_, sub⟩
  · have zero := sub.mul (conv.apply_nhds j)
    rw [zero_mul] at zero
    apply tendsto_nhds_unique_of_eventuallyEq (conv.apply_nhds i) zero
    exact Eventually.of_forall fun n => (div_mul_cancel₀ _ ((ht (φ n)).ne j)).symm
  · intro m n h
    apply inc.injective
    apply inj
    rw [← he, ← he]
    exact h

/-- Any prescribed coordinate can approach zero along projectively distinct
solutions, while the limiting root vector stays nonzero. This applies both
to the entire projective system and with a further linear restriction. -/
theorem boundary (hm : Many W L a) (i : ι) :
    ∃ (t : ℕ → ι → ℂ) (s : ι → ℂ), (∀ n, Solution W a (t n)) ∧
      (∀ n, cube (t n) ∈ L) ∧ Tendsto t atTop (𝓝 s) ∧ s ≠ 0 ∧ s i = 0 ∧
      ∃ j k, Function.Injective (fun n => cube (t n) j / cube (t n) k) := by
  obtain ⟨j, inf⟩ := hm.varying i
  obtain ⟨t, s, ht, hl, conv, nz, hi, inj, _⟩ := ratio_boundary inf
  exact ⟨t, s, ht, hl, conv, nz, hi, i, j, inj⟩

end
end Max.Hypotheses.Electrostatics.SevenSystem
