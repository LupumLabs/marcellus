import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.Packing.Entropy.Sum
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Counting sites retained in occupied regions

For finitely many marked net points, remove a largest cluster inside
each region of radius H times the scale. The sum of the remaining
counts is bounded using only separation, the logarithm of the ratio
of radii and the logarithm of the site count.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Finset MeasureTheory Metric Entropy
open scoped Real

set_option autoImplicit false
noncomputable section

variable {P : Finset Space} {S : ℤ → Finset Space} {H h : ℝ} {J : ℕ}

private theorem volume_real (x : Space) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ 3 * (π * 4 / 3) := by
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal
      (by positivity : 0 ≤ π * 4 / 3)]

/-- At a given scale only boundedly many buffered regions meet a site. -/
theorem Net.overlap (net : Net P S) (A : Finset (ℤ × Space))
    (center : ∀ a ∈ A, a.2 ∈ S a.1) (hH : 0 < H) (u : Space) (k : ℤ) :
    ((marks A H u k).card : ℝ) ≤ (4 * H + 1) ^ 3 := by
  let W := marks A H u k
  let f (a : ℤ × Space) := ball a.2 (scale k / 2)
  have info (a) (ha : a ∈ W) : a.1 = k ∧ a.2 ∈ S k ∧ dist a.2 u < 2 * (H * scale k) := by
    obtain ⟨h, eq⟩ := mem_filter.mp ha
    obtain ⟨mem, d⟩ := mem_filter.mp h
    exact ⟨eq, eq ▸ center a mem, eq ▸ d⟩
  have dis : (W : Set (ℤ × Space)).PairwiseDisjoint f := by
    intro a ha b hb ne
    obtain ⟨ea, ca, _⟩ := info a ha
    obtain ⟨eb, cb, _⟩ := info b hb
    have far := net.separated k _ ca _ cb
      (fun eq => ne (Prod.ext (ea.trans eb.symm) eq))
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    linarith only [far, mem_ball.mp hx, mem_ball.mp hy, dist_triangle_left a.2 b.2 x]
  have sub : (⋃ a ∈ W, f a) ⊆ ball u ((4 * H + 1) * (scale k / 2)) := by
    intro x hx
    obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp hx
    apply mem_ball.mpr
    linarith only [mem_ball.mp hx, (info a ha).2.2, dist_triangle x a.2 u]
  have b := measureReal_mono (μ := volume) sub
  have hs := scale_pos k
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball),
    volume_real u (by positivity)] at b
  simp only [f, volume_real _ (by positivity : 0 < scale k / 2), sum_const, nsmul_eq_mul] at b
  apply le_of_mul_le_mul_right _ (show 0 < (scale k / 2)^3 * (π * 4 / 3) by positivity)
  exact b.trans_eq (by ring)

/-- Spatial entropy bound with a prescribed separation of scales. -/
theorem Net.entropy (net : Net P S) (A : Finset (ℤ × Space))
    (center : ∀ a ∈ A, a.2 ∈ S a.1)
    (hh : 0 < h) (le : h ≤ H) (gap : 8*H ≤ h * 2^J) :
    ∑ a ∈ A, (retained (region P a.2 (H * scale a.1)) (h * scale a.1) : ℝ) ≤
      3 * (4 * H + 1) ^ 3 * J * P.card * Real.log P.card := by
  have pos := hh.trans_le le
  exact Entropy.total P A hh le gap (by positivity) (fun u _ => net.overlap A center pos u)

/-- With H = 2¹⁵ and h = 2⁻⁶⁰ N⁻⁵, the sum of retained site counts is
O(N log²(2N)), including all boundary contributions. -/
theorem Net.entropy_residue (net : Net P S) (ne : P.Nonempty) (A : Finset (ℤ × Space))
    (center : ∀ a ∈ A, a.2 ∈ S a.1) :
    ∑ a ∈ A, (retained (region P a.2 (2^15 * scale a.1))
      ((2^60 * (P.card : ℝ)^5)⁻¹ * scale a.1) : ℝ) ≤
      3 * (4 * (2:ℝ)^15 + 1) ^ 3 * (79 + 5 * Real.log P.card / Real.log 2) *
        P.card * Real.log P.card := by
  let N : ℝ := P.card
  have one : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ P.card from card_pos.mpr ne)
  have pos : 0 < N := lt_of_lt_of_le one_pos one
  have two := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let t := 78 + 5 * Real.log N / Real.log 2
  have ht : 0 ≤ t := by have := Real.log_nonneg one; unfold t; positivity
  have gap : 8 * (2:ℝ)^15 ≤ (2^60 * N^5)⁻¹ * 2^⌈t⌉₊ := by
    have high : 2^78 * N^5 ≤ (2:ℝ)^⌈t⌉₊ := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      have bound := Nat.le_ceil t
      unfold t at bound
      rw [← le_sub_iff_add_le', div_le_iff₀ two] at bound
      norm_num
      linarith only [bound]
    rw [le_inv_mul_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) high
  have le : (2^60 * N^5)⁻¹ ≤ (2:ℝ)^15 := by
    have low := one_le_pow₀ (n := 5) one
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  refine (net.entropy A center (by positivity) le gap).trans ?_
  have nonneg := Real.log_natCast_nonneg P.card
  have shift : (⌈t⌉₊:ℝ) ≤ 79 + 5 * Real.log P.card / Real.log 2 := by
    have bound := Nat.ceil_lt_add_one ht
    change (⌈t⌉₊:ℝ) ≤ 79 + 5 * Real.log N / Real.log 2
    unfold t at *
    linarith only [bound]
  gcongr

end
end Max.Hypotheses.PolyMax.Packing
