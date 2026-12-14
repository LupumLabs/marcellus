import Mhd.Kyp.Hall.Locality.SampledMultiplierBernstein
import Mathlib.Topology.Algebra.Polynomial

/-!
# An explicit bound on the gain of a separate multiplier

The closest sample to a maximum is within π/m for either parity.
The curvature estimate first bounds the circle norm, then bounds
the drop from the missing site to its nearest live neighbor.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Set
open Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments

variable {m d : ℕ} {f : ℝ → ℝ}

private theorem nearest (hm : 0 < m) {x : ℝ} (hx : x ∈ Icc 0 π) :
    ∃ j ≤ m/2, |point m j-x| ≤ π/m := by
  let z := x*m/(2*π)
  have hz : 0 ≤ z := by have := hx.1; unfold z; positivity
  have hu : z ≤ (m:ℝ)/2 := by
    unfold z
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg m)]
  let j := min ⌊z+1/2⌋₊ (m/2)
  have hj : |(j:ℝ)-z| ≤ 1/2 := by
    rw [abs_le]
    have hfloor : (⌊z+1/2⌋₊:ℝ) ≤ z+1/2 := Nat.floor_le (by positivity)
    have hround : (m:ℝ) ≤ 2*↑(m/2:ℕ)+1 := by exact_mod_cast (show m ≤ 2*(m/2)+1 by omega)
    unfold j
    rw [Nat.cast_min]
    refine ⟨?_,by linarith only [hfloor,min_le_left (⌊z+1/2⌋₊:ℝ) (↑(m/2:ℕ))]⟩
    rw [le_sub_iff_add_le,le_min_iff]
    constructor
    · linarith only [Nat.lt_floor_add_one (z+1/2)]
    linarith only [hu,hround]
  refine ⟨j,min_le_right _ _,?_⟩
  rw [show point m j-x = (j-z)*(2*π/m) by unfold point z; field_simp,abs_mul,
    abs_of_pos (by positivity : 0 < 2*π/m)]
  exact (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 2*π/m)).trans_eq (by ring)

private theorem circle_bound (hm : 0 < m) (hf : Harmonics d f)
    (hg : ∀ j ≤ m/2, |f (point m j)| ≤ 1) {x : ℝ} (hx : x ∈ Icc 0 π)
    (hp : 0 < f x) (hb : ∀ t, |f t| ≤ f x) :
    f x * (1-π^2*(2*(d:ℝ)/m)^2/8) ≤ 1 := by
  have hk : IsLocalMax f x := Filter.Eventually.of_forall fun t => (le_abs_self _).trans (hb t)
  obtain ⟨j,hj,he⟩ := nearest hm hx
  have hu := hf.stationary_bound hp hb hk.deriv_eq_zero (point m j)
  have hs := (le_abs_self _).trans (hg j hj)
  have hv := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hv
  have ht := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (d:ℝ)^2*f x/2)
  rw [show f x * (1-π^2*(2*(d:ℝ)/m)^2/8) = f x - (d:ℝ)^2*f x/2*(π/m)^2 by ring]
  linarith only [hu,hs,ht]

/-- Grid norm one controls the full circle norm as long as the denominator is positive. -/
theorem Harmonics.grid_bound (hm : 0 < m) (hf : Harmonics d f)
    (hg : ∀ j ≤ m/2, |f (point m j)| ≤ 1)
    (hr : 0 < 1-π^2*(2*(d:ℝ)/m)^2/8) (y : ℝ) :
    |f y| ≤ (1-π^2*(2*(d:ℝ)/m)^2/8)⁻¹ := by
  obtain ⟨p,_,he⟩ := hf.as_polynomial
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) p.continuous.abs.continuousOn
  let x := arccos u
  have hx : x ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have hb (t : ℝ) : |f t| ≤ |f x| := by
    rw [← he,← he,show cos x = u from cos_arccos hu.1 hu.2]
    exact hmax ⟨neg_one_le_cos t,cos_le_one t⟩
  refine (hb y).trans ?_
  rw [← one_div,le_div_iff₀ hr]
  rcases lt_trichotomy (f x) 0 with h|h|h
  · have hn : Harmonics d (fun t => -f t) := by simpa using hf.scale (-1)
    rw [abs_of_neg h]
    refine circle_bound hm hn (by simpa using hg) hx (neg_pos.mpr h) ?_
    simpa [abs_of_neg h] using hb
  · simp [h]
  rw [abs_of_pos h]
  exact circle_bound hm hf hg hx h (by simpa [abs_of_pos h] using hb)

/-- Explicit finite deficit bound, valid for every degree in the indicated range. -/
theorem bestError_multiplier_deficit (hm : 2 ≤ m) (hr : 0 < 1-π^2*(2*(d:ℝ)/m)^2/8) :
    1-bestError m d ≤ π^2*(2*(d:ℝ)/m)^2/(2*(1-π^2*(2*(d:ℝ)/m)^2/8)) := by
  obtain ⟨a,ha,hb⟩ := bestError_attained m d
  let f (t : ℝ) := value a (cos t)
  have hf : Harmonics d f := Harmonics.of_coeff a
  have hz : f 0 = 1 := by simpa [f] using ha
  have he (i : Fin (m/2)) : |f (point m (i.val+1))| ≤ bestError m d := by
    have h : point m (i.val+1) = angle m i := by unfold point angle; push_cast; ring
    rw [h]
    exact hb i
  have hg : ∀ j ≤ m/2, |f (point m j)| ≤ 1 := by
    rintro (_|j) hj
    · simp [point,hz]
    exact (he ⟨j,by omega⟩).trans (bestError_mem _ _).2
  have hu := hf.stationary_bound (inv_pos.mpr hr) (hf.grid_bound (by omega) hg hr)
    hf.deriv_zero (point m 1)
  have hs : f (point m 1) ≤ bestError m d := (le_abs_self _).trans (he ⟨0,by omega⟩)
  rw [hz,sub_zero] at hu
  refine (show 1-bestError m d ≤ (d:ℝ)^2*(1-π^2*(2*(d:ℝ)/m)^2/8)⁻¹/2*
    (point m 1)^2 by linarith only [hu,hs]).trans_eq ?_
  rw [point,Nat.cast_one,div_mul_eq_div_div]
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
