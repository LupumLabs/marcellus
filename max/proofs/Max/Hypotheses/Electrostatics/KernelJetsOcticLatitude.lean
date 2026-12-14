import Max.Hypotheses.Electrostatics.KernelJetsMeridian
import Max.Hypotheses.Electrostatics.KernelJetsOrbit
import Max.Hypotheses.Electrostatics.KernelJetsOctic

/-! # Two meridians and the band 1/10 ≤ z² ≤ 1/9

The quartic obstruction to layers four and six admits a separator in
layers six and eight. Its leading layer is positive at both poles and
throughout the band, so repeated factors there are allowed.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic

def latitudeLeading (u : Ambient) : ℝ := 10 * P₆ (u 2)

def latitudeTrailing (u : Ambient) : ℝ :=
  -5 * octicZonal u + 4 * octicFour u + 2 * octicEight u

theorem latitudeLeading_layer : Band.Layer 5 latitudeLeading := by
  let north : UnitNode Ambient := ⟨EuclideanSpace.single 2 1, by simp⟩
  unfold latitudeLeading
  simpa [north, EuclideanSpace.inner_single_left, Pi.smul_def] using
    (P₆_layer north).smul 10

theorem latitudeTrailing_layer : Band.Layer 7 latitudeTrailing :=
  ((octicZonal_layer.smul (-5)).add (octicFour_layer.smul 4)).add (octicEight_layer.smul 2)

private theorem leading_eq (u : Ambient) :
    latitudeLeading u =
      10 * (231 * (u 2 ^ 2) ^ 3 - 315 * (u 2 ^ 2) ^ 2 + 105 * u 2 ^ 2 - 5) / 16 := by
  unfold latitudeLeading P₆
  ring

theorem latitude_leading (u : Ambient)
    (site : u 2 ^ 2 = 1 ∨ u 2 ^ 2 ∈ Set.Icc (1/10:ℝ) (1/9)) :
    1 ≤ latitudeLeading u := by
  rw [leading_eq]
  rcases site with h | ⟨lo,hi⟩
  · norm_num [h]
  · have cap := pow_le_pow_left₀ (sq_nonneg _) hi 2
    linarith [pow_le_pow_left₀ (by norm_num) lo 3]

/-- Subtract the margin in the degree-four Bernstein basis in squared height.
The remaining coefficients are nonnegative, with one zero. -/
private theorem meridian_margin (u : Ambient) (h : R u = (1 - u 2 ^ 2) ^ 2)
    (cap : 0 ≤ 1 - u 2 ^ 2) : 7/32 ≤ latitudeLeading u + latitudeTrailing u := by
  have eq : latitudeLeading u + latitudeTrailing u = 7/32 +
      (153/32 * (u 2 ^ 2) ^ 4 + 33/8 * (u 2 ^ 2) ^ 3 * (1 - u 2 ^ 2) +
       139/16 * (u 2 ^ 2) ^ 2 * (1 - u 2 ^ 2) ^ 2 + 165/128 * (1 - u 2 ^ 2) ^ 4) := by
    rw [leading_eq]
    unfold latitudeTrailing octicZonal octicFour octicEight P₈
    rw [h]
    ring
  rw [eq]
  exact le_add_of_nonneg_right (by positivity)

/-- On a meridian use the height polynomial. In the band, complete
the square in R and bound the remainder at the lower endpoint. -/
theorem latitude_bound (u : UnitNode Ambient)
    (site : xy u.val = 0 ∨ u.val 2 ^ 2 ∈ Set.Icc (1/10:ℝ) (1/9)) :
    7/32 ≤ latitudeLeading u.val + latitudeTrailing u.val := by
  rcases site with h | h
  · apply meridian_margin
    · change u.val 0 * u.val 1 = 0 at h
      rcases mul_eq_zero.mp h with h₀ | h₁ <;> simp [R, *]
    · linarith [sphere_eq u, sq_nonneg (u.val 0), sq_nonneg (u.val 1)]
  · let t := u.val 2 ^ 2
    let d := 1/9 - t
    have lo : 0 ≤ d := sub_nonneg.mpr h.2
    have hi : d ≤ 1/90 := by unfold d t; linarith [h.1]
    have eq : latitudeLeading u.val + latitudeTrailing u.val =
        (2*R u.val + 65*t^2-26*t+1)^2 + 1903/2187 - 3109/243*d -
          2551/9*d^2 - 48269/24*d^3 - 573231/128*d^4 := by
      rw [leading_eq]
      unfold latitudeTrailing octicZonal octicFour octicEight P₈ d t
      ring
    rw [eq]
    linarith only [sq_nonneg (2*R u.val + 65*t^2-26*t+1), hi,
      pow_le_pow_left₀ lo hi 2, pow_le_pow_left₀ lo hi 3, pow_le_pow_left₀ lo hi 4]

/-- The original quartic and sextic obstruction does not annihilate degree eight. -/
theorem orbit_octic : Orbit.heightAverage P₈ = 13/210 := by
  rw [Orbit.heightAverage_eq]
  norm_num [P₈]

/-- Any nonnegative weights on this zero set with zero sixth zonal
moment must retain a positive octic moment if they have positive mass. -/
theorem octic_residual {ι : Type*} [Fintype ι] (x : ι → UnitNode Ambient) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (site : ∀ i, 0 < w i → xy (x i).val = 0 ∨ (x i).val 2 ^ 2 ∈ Set.Icc (1/10:ℝ) (1/9))
    (six : ∑ i, w i * P₆ ((x i).val 2) = 0) :
    (∑ i, w i) * (7/32) ≤ evaluate x w latitudeTrailing := by
  have h : (∑ i, w i) * (7/32) ≤
      ∑ i, w i * (latitudeLeading (x i).val + latitudeTrailing (x i).val) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rcases (hw i).eq_or_lt with hz | pos
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (latitude_bound _ (site i pos)) pos.le
  simp only [mul_add, Finset.sum_add_distrib, latitudeLeading, mul_left_comm (w _) 10,
    ← Finset.mul_sum, six, mul_zero, zero_add] at h
  exact h

variable {ι κ : Type*} {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient}
  {w : κ → ℝ} {v : ι → ℝ} {r : ℝ} {D n : ℕ} {F : Ambient → ℝ}

/-- Includes the quartic with extra factor z² − 1/9 and every positive
power of that extra factor. The cutoff depends only on the two tests. -/
theorem latitude_detection [Fintype ι] [Fintype κ] (mom : TwoRadius x y w v r D)
    (budget : 8 ≤ D) (hF : F ∈ space Ambient n)
    (site : ∀ u : UnitNode Ambient, F u.val = 0 → u.val 2 ^ 2 ∈ Set.Icc (1/10:ℝ) (1/9))
    (outer : ∀ i, 0 < w i → (xy * F) (x i).val = 0) :
    ∃ i, 0 < v i ∧ firstJet y (2+n) (restrict (mul_mem xy_mem hF)) i ≠ 0 := by
  refine detect_pair mom latitudeLeading_layer latitudeTrailing_layer (by decide) (by omega)
    (show (0:ℝ) < 7/32 by norm_num) hF ?_ ?_ outer
  · exact fun u hu => latitude_bound u (hu.imp_right (site u))
  · exact fun u hu => (by norm_num : (0:ℝ) ≤ 1).trans
      (latitude_leading u.val (hu.imp_right (site u)))

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
