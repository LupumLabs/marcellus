import Max.BackwardEuler.AttenuatedRotationReset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation

/-! # Uniform inradius from the registered reset anchor -/

namespace Max.AttenuatedAnchorInradius

noncomputable section
set_option autoImplicit false

open AttenuatedRotationReset (rowAdvance)
open NeutralQuadraticEnvelope (generator_coordinates)
open scoped BigOperators ComplexConjugate

private def direction2 : ℂ := ⟨-7 / 25, -24 / 25⟩
private def direction4 : ℂ := ⟨-527 / 625, 336 / 625⟩

private theorem transpose_coordinates :
    star (NeutralQuadraticEnvelope.generator : ℂ) = ⟨3 / 5, -4 / 5⟩ := by
  rw [generator_coordinates]
  change conj (⟨3 / 5, 4 / 5⟩ : ℂ) = (⟨3 / 5, -4 / 5⟩ : ℂ)
  apply Complex.ext <;> norm_num [Complex.conj_re, Complex.conj_im]

private theorem advance_twice_anchor (r : ℝ) :
    rowAdvance r (rowAdvance r (1 / 4)) = (r ^ 2 / 4) • direction2 := by
  apply Complex.ext <;>
    simp only [rowAdvance, transpose_coordinates, direction2, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im] <;> ring

private theorem advance_twice_direction2 (r : ℝ) :
    rowAdvance r (rowAdvance r ((r ^ 2 / 4) • direction2)) = (r ^ 4 / 4) • direction4 := by
  apply Complex.ext <;>
    simp only [rowAdvance, transpose_coordinates, direction2, direction4, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

private theorem combination_mem {K : Set ℂ} (hK : Convex ℝ K)
    {x y z : ℂ} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) :
    a • x + b • y + c • z ∈ K := by
  let weights : Fin 3 → ℝ := ![a, b, c]
  let points : Fin 3 → ℂ := ![x, y, z]
  have sum := hK.sum_mem (t := (Finset.univ : Finset (Fin 3))) (w := weights) (z := points)
    (fun i _ => by fin_cases i <;> simpa [weights] using ‹_›)
    (by simpa [Fin.sum_univ_three, weights] using hs)
    (fun i _ => by fin_cases i <;> simpa [points] using ‹_›)
  simpa [Fin.sum_univ_three, weights, points] using sum

private theorem origin_mem {K : Set ℂ} (hK : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (h0 : (1 / 4 : ℂ) ∈ K) (h2 : (r ^ 2 / 4) • direction2 ∈ K)
    (h4 : (r ^ 4 / 4) • direction4 ∈ K) : (0 : ℂ) ∈ K := by
  let total : ℝ := 25 + 14 / r ^ 2 + 25 / r ^ 4
  have ht : 0 < total := by dsimp [total]; positivity
  have sumWeights : 25 / total + (14 / r ^ 2) / total + (25 / r ^ 4) / total = 1 := by
    rw [← add_div, ← add_div, div_self ht.ne']
  have inside := combination_mem hK h0 h2 h4
    (a := 25 / total) (b := (14 / r ^ 2) / total) (c := (25 / r ^ 4) / total)
    (by positivity) (by positivity) (by positivity) sumWeights
  have zero :
      (25 / total) • (1 / 4 : ℂ) + ((14 / r ^ 2) / total) • ((r ^ 2 / 4) • direction2) +
        ((25 / r ^ 4) / total) • ((r ^ 4 / 4) • direction4) = 0 := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, Complex.zero_re, Complex.zero_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, direction2, direction4] <;>
      field_simp [hr.ne', ht.ne'] <;> ring
  exact zero ▸ inside

private theorem scaledTriangle_mem {K : Set ℂ} (hK : Convex ℝ K) {r : ℝ}
    (hr : 1 / 2 ≤ r) (origin : (0 : ℂ) ∈ K) (anchor : (1 / 4 : ℂ) ∈ K)
    (h2 : (r ^ 2 / 4) • direction2 ∈ K) (h4 : (r ^ 4 / 4) • direction4 ∈ K) :
    (1 / 64 : ℂ) ∈ K ∧ (1 / 64 : ℝ) • direction2 ∈ K ∧ (1 / 64 : ℝ) • direction4 ∈ K := by
  have hrPos : 0 < r := by linarith
  have small {k : ℕ} (bound : (1 / 64 : ℝ) ≤ r ^ k / 4) {u : ℂ}
      (mem : (r ^ k / 4) • u ∈ K) : (1 / 64 : ℝ) • u ∈ K := by
    have positive : 0 < r ^ k / 4 := by positivity
    have ratio : ((1 / 64 : ℝ) / (r ^ k / 4)) ∈ Set.Icc 0 1 :=
      ⟨by positivity, (div_le_one₀ positive).mpr bound⟩
    simpa only [smul_smul, div_mul_cancel₀ _ positive.ne'] using hK.smul_mem_of_zero_mem origin mem ratio
  have hr2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) hr 2
  have hr4 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) hr 4
  have near := hK.smul_mem_of_zero_mem origin anchor (show (1 / 16 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  have scale : (1 / 16 : ℝ) • (1 / 4 : ℂ) = (1 / 64 : ℂ) := by
    apply Complex.ext <;> norm_num [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  exact ⟨scale ▸ near,
    small (k := 2) (by linarith) h2, small (k := 4) (by linarith) h4⟩

/-- The anchor and its second and fourth iterates give a centered disk uniformly
for every invariant convex set at radii at least one half. -/
theorem closedBall_subset_of_anchor_orbit {K : Set ℂ} (hK : Convex ℝ K) {r : ℝ}
    (hr : 1 / 2 ≤ r) (anchor : (1 / 4 : ℂ) ∈ K) (closed : Set.MapsTo (rowAdvance r) K K) :
    Metric.closedBall (0 : ℂ) (1 / 320) ⊆ K := by
  have after2 : (r ^ 2 / 4) • direction2 ∈ K :=
    advance_twice_anchor r ▸ closed (closed anchor)
  have after4 : (r ^ 4 / 4) • direction4 ∈ K :=
    advance_twice_direction2 r ▸ closed (closed after2)
  have origin := origin_mem hK (by linarith) anchor after2 after4
  obtain ⟨p0, p2, p4⟩ := scaledTriangle_mem hK hr origin anchor after2 after4
  intro z hz
  have normBound : ‖z‖ ≤ 1 / 320 := by simpa [Metric.mem_closedBall] using hz
  have xr := abs_le.mp ((Complex.abs_re_le_norm z).trans normBound)
  have yi := abs_le.mp ((Complex.abs_im_le_norm z).trans normBound)
  let a : ℝ := 25 / 64 + 39 * z.re + (44 / 3) * z.im
  let b : ℝ := 7 / 32 - 14 * z.re - 48 * z.im
  let c : ℝ := 25 / 64 - 25 * z.re + (100 / 3) * z.im
  have inside := combination_mem hK p0 p2 p4
    (a := a) (b := b) (c := c)
    (by dsimp [a]; linarith [xr.1, yi.1])
    (by dsimp [b]; linarith [xr.2, yi.2])
    (by dsimp [c]; linarith [xr.2, yi.1])
    (by dsimp [a, b, c]; ring)
  have combination : a • (1 / 64 : ℂ) + b • ((1 / 64 : ℝ) • direction2) +
      c • ((1 / 64 : ℝ) • direction4) = z := by
    apply Complex.ext <;>
      norm_num [a, b, c, direction2, direction4, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
      ring
  exact combination ▸ inside

end
end Max.AttenuatedAnchorInradius

/-- info: 'Max.AttenuatedAnchorInradius.closedBall_subset_of_anchor_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedAnchorInradius.closedBall_subset_of_anchor_orbit
