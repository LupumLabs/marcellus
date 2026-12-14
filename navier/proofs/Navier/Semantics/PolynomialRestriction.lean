import Navier.Semantics.BernsteinEnclosure

/-! Affine restriction and full-box Bernstein enclosures, including point axes. -/

namespace Navier.Semantics.BernsteinEnclosure

open Finset

noncomputable section

def restrictAxis {n : ℕ} (a : Fin (n + 1) → ℝ) (low width : ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ i, a i * i.val.choose k.val * low ^ (i.val - k.val) * width ^ k.val

theorem affine_monomial (n i : ℕ) (hi : i ≤ n) (low width x : ℝ) :
    (∑ k ∈ range (n + 1), (i.choose k : ℝ) * low ^ (i - k) * width ^ k * x ^ k) =
      (low + width * x) ^ i := by
  calc
    _ = ∑ k ∈ range (i + 1), (i.choose k : ℝ) * low ^ (i - k) * width ^ k * x ^ k := by
      symm
      apply sum_subset (range_mono (Nat.succ_le_succ hi))
      intro k _ hk
      have hki : i < k := by simp only [mem_range] at hk; omega
      simp [Nat.choose_eq_zero_of_lt hki]
    _ = _ := by
      rw [add_comm low (width * x), add_pow]
      apply sum_congr rfl
      intro k _
      simp only [mul_pow]
      ring

theorem restrictAxis_value {n : ℕ} (a : Fin (n + 1) → ℝ) (low width x : ℝ) :
    (∑ k, restrictAxis a low width k * x ^ k.val) = ∑ i, a i * (low + width * x) ^ i.val := by
  simp only [restrictAxis, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = a i * ∑ k : Fin (n + 1), (i.val.choose k.val : ℝ) * low ^ (i.val - k.val) *
        width ^ k.val * x ^ k.val := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      congr 1
      simpa [sum_range] using affine_monomial n i.val (Nat.le_of_lt_succ i.isLt) low width x

def restrictTensor {n m : ℕ} (a : Grid n m) (t0 dt y0 dy : ℝ)
    (k : Fin (n + 1)) (l : Fin (m + 1)) : ℝ :=
  restrictAxis (fun j => restrictAxis (fun i => a i j) t0 dt k) y0 dy l

theorem restriction_value {n m : ℕ} (a : Grid n m) (t0 dt y0 dy z eta : ℝ) :
    powerValue (restrictTensor a t0 dt y0 dy) z eta =
      powerValue a (t0 + dt * z) (y0 + dy * eta) := by
  unfold powerValue restrictTensor
  calc
    _ = ∑ k, (∑ l, restrictAxis (fun j => restrictAxis (fun i => a i j) t0 dt k)
        y0 dy l * eta ^ l.val) * z ^ k.val := by
      apply sum_congr rfl
      intro k _
      rw [sum_mul]
      apply sum_congr rfl
      intro l _
      ring
    _ = ∑ k, (∑ j, restrictAxis (fun i => a i j) t0 dt k *
        (y0 + dy * eta) ^ j.val) * z ^ k.val := by simp_rw [restrictAxis_value]
    _ = ∑ j, (∑ k, restrictAxis (fun i => a i j) t0 dt k * z ^ k.val) *
        (y0 + dy * eta) ^ j.val := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp_rw [restrictAxis_value]
      simp only [sum_mul]
      rw [sum_comm]

theorem affine_coordinate (low high x : ℝ) (hx : x ∈ Set.Icc low high) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, x = low + (high - low) * u := by
  by_cases h : high = low
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [mul_zero, add_zero]
    exact le_antisymm (hx.2.trans_eq h) hx.1
  · have hw : 0 < high - low := sub_pos.mpr (lt_of_le_of_ne (hx.1.trans hx.2) (Ne.symm h))
    refine ⟨(x - low) / (high - low), ⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le, ?_⟩, ?_⟩
    · apply (div_le_one hw).2
      linarith [hx.2]
    · field_simp
      ring

theorem box_hull {n m : ℕ} (a : Grid n m) (t0 t1 y0 y1 low high t y : ℝ)
    (ht : t ∈ Set.Icc t0 t1) (hy : y ∈ Set.Icc y0 y1)
    (hb : ∀ i j, tensorControls (restrictTensor a t0 (t1 - t0) y0 (y1 - y0)) i j ∈
      Set.Icc low high) : powerValue a t y ∈ Set.Icc low high := by
  obtain ⟨z, hz, rfl⟩ := affine_coordinate t0 t1 t ht
  obtain ⟨eta, he, rfl⟩ := affine_coordinate y0 y1 y hy
  rw [← restriction_value]
  exact power_hull _ low high z eta hz he hb

end
end Navier.Semantics.BernsteinEnclosure

/-- info: 'Navier.Semantics.BernsteinEnclosure.restriction_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BernsteinEnclosure.restriction_value

/-- info: 'Navier.Semantics.BernsteinEnclosure.box_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BernsteinEnclosure.box_hull
