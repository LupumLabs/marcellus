import Max.Arithmetic.DyadicJetSlowShift

/-! §4. Restoring a common slow binomial preserves the valuation
of every full determinant. This includes the fixed-subset minimum.
The assertion concerns all coefficient degrees 0 through m+r-1 together.
It does not extend to minors using only some of these degrees. -/

namespace Max.Arithmetic.DyadicJetSlow

open Matrix DyadicJetIntegral DyadicJetBinomial PowerSeries

set_option autoImplicit false

noncomputable section

variable {m r : ℕ}

/-- The slow factor in w = z / (64/9). -/
def slow (e : ℚ) := rescale (64/9 : ℚ) (perturb e)

theorem slow_eq (e : ℚ) : slow e = rescale (16/25 : ℚ) (binomialSeries ℚ e) := by
  ext i
  change coeff i (rescale (64/9 : ℚ)
    (rescale (64/9+4 : ℚ)⁻¹ (binomialSeries ℚ e))) = _
  rw [coeff_rescale, coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow]
  norm_num

theorem slow_depth {e : ℚ} (he : e = 1/2 ∨ e = -(1/2)) (i : ℕ) :
    coeff i (slow e) ≠ 0 ∧
    padicValRat 2 (coeff i (slow e)) = 2 * (i : ℤ) + DyadicJetSpectrum.bits i := by
  have hc : padicValRat 2 (64/9) = 6 := by
    have h : padicValNat 2 64 = 6 := DyadicJetEndpoint.valuation_eq (by decide) (by decide)
    have g : padicValNat 2 9 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    rw [show (64/9 : ℚ) = (↑(64 : ℕ) : ℚ) / ↑(9 : ℕ) by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat, h, g]
    norm_num
  obtain ⟨hz, hd⟩ := perturb_depth he i
  have hn : (64/9 : ℚ)^i ≠ 0 := by positivity
  rw [slow, coeff_rescale]
  refine ⟨mul_ne_zero hn hz, ?_⟩
  rw [padicValRat.mul hn hz, padicValRat.pow, hc, hd, DyadicJetSpectrum.bits]
  have := DyadicJetEndpoint.factorial_bits i
  omega

open Polynomial in
private lemma reduced (y : Fin r → R) (p : Fin r → R[X])
    (hp : ∀ j, 2 ∣ p j - Polynomial.X ^ j.val) :
    ∃ u : R, IsUnit u ∧ (Matrix.of fun i => ev p (y i)).det =
      localRing.subtype (vandermonde y).det * (u : ℚ) := by
  obtain ⟨u, hu, eq⟩ := eval_unit y p hp
  refine ⟨u, hu, ?_⟩
  have e := congrArg localRing.subtype eq
  rw [RingHom.map_det, map_mul] at e
  exact e

/-- The multiplier can be any common series congruent to 1 modulo 2. -/
theorem common_transfer (x : Fin m → R) (y : Fin r → R) (s : PowerSeries ℚ)
    (hs : coeff 0 s = 1) (a : ℕ → R) (ha : ∀ i, coeff (i+1) s = ↑(2*a i)) :
    ∃ u : R, IsUnit u ∧ (matrix x y s).det = (u : ℚ) * (matrix x y 1).det := by
  obtain ⟨u, hu, h⟩ := reduced y (deform (m+r) a (family x))
    (deform_congr a _ (family_congr x))
  obtain ⟨v, hv, g⟩ := reduced y (family x) (family_congr x)
  obtain ⟨w, hw⟩ := hv.exists_right_inv
  have hc : (v : ℚ) * (w : ℚ) = 1 := congrArg Subtype.val hw
  have b : (matrix x y 1).det = factor x r * (localRing.subtype (vandermonde y).det * (v : ℚ)) := by
    simpa only [matrix, one_mul, g] using (base x y).trans (congrArg (factor x r * ·) g)
  refine ⟨u*w, hu.mul (IsUnit.of_mul_eq_one _ ((mul_comm w v).trans hw)), ?_⟩
  rw [shifted x y s hs a ha, h, b, Subring.coe_mul]
  calc
    _ = factor x r * (localRing.subtype (vandermonde y).det * (u : ℚ)) *
        ((v : ℚ) * (w : ℚ)) := by rw [hc, mul_one]
    _ = _ := by ring

/-- No separation or optimality assumptions on the chosen arguments. -/
theorem full_transfer (x : Fin m → R) (y : Fin r → R) {e : ℚ}
    (he : e = 1/2 ∨ e = -(1/2)) :
    ∃ u : R, IsUnit u ∧ (matrix x y (slow e)).det = (u : ℚ) * (matrix x y 1).det := by
  have h (i : ℕ) : ∃ a : R, coeff (i+1) (slow e) = ↑(2*a) := by
    have hb : (↑(1 : ℕ) : ℤ) ≤ padicValRat 2 (coeff (i+1) (slow e)) := by
      rw [(slow_depth he _).2]
      omega
    obtain ⟨b, hb, a, ha⟩ := lift_dvd hb
    exact ⟨a, by rw [← hb, ha, pow_one]⟩
  choose a ha using h
  exact common_transfer x y _ (by simp [slow, coeff_rescale, perturb_zero]) a ha

/-- Extracted column constants and the change from w to z may be restored
with arbitrary rational weights. -/
def weighted (x : Fin m → R) (y : Fin r → R) (s : PowerSeries ℚ)
    (c d : Fin (m+r) → ℚ) : ℚ :=
  (diagonal c * matrix x y s * diagonal d).det

theorem weighted_transfer (x : Fin m → R) (y : Fin r → R) {e : ℚ}
    (he : e = 1/2 ∨ e = -(1/2)) (c d : Fin (m+r) → ℚ) :
    (weighted x y (slow e) c d = 0 ↔ weighted x y 1 c d = 0) ∧
    padicValRat 2 (weighted x y (slow e) c d) = padicValRat 2 (weighted x y 1 c d) := by
  obtain ⟨u, hu, h⟩ := full_transfer x y he
  obtain ⟨hn, hv⟩ := (unit_iff u).mp hu
  have eq : weighted x y (slow e) c d = (u : ℚ) * weighted x y 1 c d := by
    simp only [weighted, det_mul, h]
    ring
  rw [eq]
  refine ⟨by simp [hn], ?_⟩
  by_cases z : weighted x y 1 c d = 0
  · simp [z]
  rw [padicValRat.mul hn z, hv, zero_add]

/-- The full set of finite costs for a fixed integer subset and half rank.
The allowed half arguments and both scales may depend on the application. -/
def costs (x : Fin m → R) (Y : Set (Fin r → R))
    (c d : (Fin r → R) → Fin (m+r) → ℚ) (s : PowerSeries ℚ) : Set ℤ :=
  {v | ∃ y ∈ Y, weighted x y s (c y) (d y) ≠ 0 ∧
    padicValRat 2 (weighted x y s (c y) (d y)) = v}

theorem fixed_subset (x : Fin m → R) (Y : Set (Fin r → R))
    (c d : (Fin r → R) → Fin (m+r) → ℚ) {e : ℚ} (he : e = 1/2 ∨ e = -(1/2)) :
    costs x Y c d (slow e) = costs x Y c d 1 := by
  ext v
  apply exists_congr
  intro y
  obtain ⟨hz, hv⟩ := weighted_transfer x y he (c y) (d y)
  simp only [ne_eq, hz, hv]

end
end Max.Arithmetic.DyadicJetSlow
