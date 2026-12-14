import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Sqrt

/-! # Convexity in the height alone

`y ↦ √(∑ᵢ cᵢ / mᵢ(y))` is convex wherever every `mᵢ(y) = αᵢ y + βᵢ` is positive, for weights
`cᵢ ≥ 0` (`sqrt_sum_div_convexOn`). No joint convexity in height and slope is involved.

This is the progress density of a perspective metric at a fixed slope: with
`G = ∑ᵢ Sᵢ / mᵢ`, `Sᵢ` positive semidefinite and `mᵢ` positive affine, and `p` the unit rate at
that slope, `F² = pᵀ G p = ∑ᵢ (pᵀ Sᵢ p) / mᵢ`. The identification of `F` with this expression
is not made here.

Proof: `m ↦ 1 / √m` is convex on positive reals (`inv_sqrt_combo`), each
`√cᵢ / √(mᵢ(y))` is therefore convex and nonnegative, and the Euclidean norm of a vector of
nonnegative convex functions is convex (monotone on the orthant, then Cauchy-Schwarz).
-/

open Finset

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

/-- `m ↦ 1 / √m` is convex on the positive reals, in the two-point form. -/
theorem inv_sqrt_combo {x z a b : ℝ} (hx : 0 < x) (hz : 0 < z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : (√(a * x + b * z))⁻¹ ≤ a * (√x)⁻¹ + b * (√z)⁻¹ := by
  set p := √x with hp
  set q := √z with hq
  have hp0 : 0 < p := Real.sqrt_pos.2 hx
  have hq0 : 0 < q := Real.sqrt_pos.2 hz
  have hxp : x = p ^ 2 := (Real.sq_sqrt hx.le).symm
  have hzq : z = q ^ 2 := (Real.sq_sqrt hz.le).symm
  have hlin : 0 < a * p + b * q := by
    rcases ha.eq_or_lt with h | h
    · have hb1 : b = 1 := by linarith
      rw [← h, hb1]
      linarith
    · have := mul_pos h hp0
      have := mul_nonneg hb hq0.le
      linarith
  have hb' : b = 1 - a := by linarith
  have h1 : a * p + b * q ≤ √(a * x + b * z) := by
    rw [Real.le_sqrt' hlin, hxp, hzq, hb']
    nlinarith [mul_nonneg (mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - a)) (sq_nonneg (p - q))]
  refine (inv_anti₀ hlin h1).trans ?_
  set u := p⁻¹ with hu
  set v := q⁻¹ with hv
  have hu0 : 0 < u := inv_pos.2 hp0
  have hv0 : 0 < v := inv_pos.2 hq0
  have hup : u * p = 1 := inv_mul_cancel₀ hp0.ne'
  have hvq : v * q = 1 := inv_mul_cancel₀ hq0.ne'
  have hcross : 2 ≤ u * q + v * p := by
    have hprod : u * q * (v * p) = 1 := by
      calc u * q * (v * p) = (u * p) * (v * q) := by ring
        _ = 1 := by rw [hup, hvq, mul_one]
    have hpos : 0 < u * q + v * p := by positivity
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [sq_nonneg (u * q - v * p), mul_pos (sub_pos.2 hlt) hpos]
  rw [inv_eq_one_div, div_le_iff₀ hlin]
  have hexp : (a * u + b * v) * (a * p + b * q) =
      a ^ 2 * (u * p) + b ^ 2 * (v * q) + a * b * (u * q + v * p) := by ring
  rw [hexp, hup, hvq]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hcross)]

/-- The Euclidean norm of a nonnegative combination is at most the combination of the norms. -/
theorem sqrt_sum_sq_combo {ι : Type*} (s : Finset ι) (U V : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    √(∑ i ∈ s, (a * U i + b * V i) ^ 2) ≤ a * √(∑ i ∈ s, U i ^ 2) + b * √(∑ i ∈ s, V i ^ 2) := by
  set P := ∑ i ∈ s, U i ^ 2 with hP
  set Q := ∑ i ∈ s, V i ^ 2 with hQ
  have hP0 : 0 ≤ P := sum_nonneg fun i _ => sq_nonneg _
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => sq_nonneg _
  have hR : ∑ i ∈ s, U i * V i ≤ √P * √Q := Real.sum_mul_le_sqrt_mul_sqrt s U V
  have hexp : ∑ i ∈ s, (a * U i + b * V i) ^ 2 =
      a ^ 2 * P + 2 * (a * b) * ∑ i ∈ s, U i * V i + b ^ 2 * Q := by
    rw [hP, hQ, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [Real.sqrt_le_left (by positivity), hexp]
  have h1 : √P ^ 2 = P := Real.sq_sqrt hP0
  have h2 : √Q ^ 2 = Q := Real.sq_sqrt hQ0
  nlinarith [mul_le_mul_of_nonneg_left hR (mul_nonneg ha hb)]

/-- **Convexity in the height.** For weights `c i ≥ 0` and affine `m i y = α i * y + β i`
positive on a convex set `D`, the function `y ↦ √(∑ i, c i / m i y)` is convex on `D`. -/
theorem sqrt_sum_div_convexOn {ι : Type*} (s : Finset ι) {c α β : ι → ℝ} {D : Set ℝ}
    (hD : Convex ℝ D) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hpos : ∀ i ∈ s, ∀ y ∈ D, 0 < α i * y + β i) :
    ConvexOn ℝ D fun y => √(∑ i ∈ s, c i / (α i * y + β i)) := by
  refine ⟨hD, fun x hx z hz a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set u : ι → ℝ → ℝ := fun i y => √(c i) * (√(α i * y + β i))⁻¹ with hu
  have hsq : ∀ i ∈ s, ∀ y ∈ D, c i / (α i * y + β i) = u i y ^ 2 := by
    intro i hi y hy
    simp only [hu]
    rw [mul_pow, Real.sq_sqrt (hc i hi), inv_pow, Real.sq_sqrt (hpos i hi y hy).le,
      div_eq_mul_inv]
  have hu0 : ∀ i ∈ s, ∀ y ∈ D, 0 ≤ u i y := fun i hi y hy =>
    mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hmem : a * x + b * z ∈ D := hD hx hz ha hb hab
  have hconv : ∀ i ∈ s, u i (a * x + b * z) ≤ a * u i x + b * u i z := by
    intro i hi
    have haff : α i * (a * x + b * z) + β i = a * (α i * x + β i) + b * (α i * z + β i) := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    have := inv_sqrt_combo (hpos i hi x hx) (hpos i hi z hz) ha hb hab
    simp only [hu]
    rw [haff]
    calc √(c i) * (√(a * (α i * x + β i) + b * (α i * z + β i)))⁻¹
        ≤ √(c i) * (a * (√(α i * x + β i))⁻¹ + b * (√(α i * z + β i))⁻¹) :=
          mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = a * (√(c i) * (√(α i * x + β i))⁻¹) + b * (√(c i) * (√(α i * z + β i))⁻¹) := by ring
  have e0 : ∑ i ∈ s, c i / (α i * (a * x + b * z) + β i) = ∑ i ∈ s, u i (a * x + b * z) ^ 2 :=
    sum_congr rfl fun i hi => hsq i hi _ hmem
  have ex : ∑ i ∈ s, c i / (α i * x + β i) = ∑ i ∈ s, u i x ^ 2 :=
    sum_congr rfl fun i hi => hsq i hi x hx
  have ez : ∑ i ∈ s, c i / (α i * z + β i) = ∑ i ∈ s, u i z ^ 2 :=
    sum_congr rfl fun i hi => hsq i hi z hz
  rw [e0, ex, ez]
  refine (Real.sqrt_le_sqrt (sum_le_sum fun i hi => ?_)).trans
    (sqrt_sum_sq_combo s (fun i => u i x) (fun i => u i z) ha hb)
  exact pow_le_pow_left₀ (hu0 i hi _ hmem) (hconv i hi) 2

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
