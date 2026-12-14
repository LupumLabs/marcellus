import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fin.Basic

/-! W1 and W2, arithmetic only: nothing here reads a kernel. `share a n i` is
the Euclidean floor share `a / n` plus one unit on the first `a % n` children.

Proved: `sum_share`, `share_between`, `sum_sq_share_le`, `defect`, `share_distance`,
`distance_floor`, `share_distance_eq_zero_iff`, `weighted_share_le`, `density_share_le`,
`nested_share`, `nested_share_multiset`, `share_of_dvd`, `share_four_zero`, `share_four_three`,
`share_four_le_zero`. Shortcuts refuted with witness: `patch_weights_index_order_loses`,
`heavy_weights_balanced_values_lose`, `nested_share_row_major_control`. -/

namespace Navier.HangingFaceFlux.WordLattice

open Finset

variable {n m : ℕ}

/-- The share of child `i`. Division and remainder are Euclidean. -/
def share (a : ℤ) (n : ℕ) (i : Fin n) : ℤ := a / n + if (i : ℤ) < a % n then 1 else 0

theorem share_eq (a : ℤ) (n : ℕ) (i : Fin n) :
    share a n i = a / n ∨ share a n i = a / n + 1 := by
  unfold share
  split_ifs <;> simp

theorem count_lt (hn : 0 < n) (a : ℤ) :
    ∑ i : Fin n, (if (i : ℤ) < a % n then (1 : ℤ) else 0) = a % n := by
  have h0 : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (by exact_mod_cast hn.ne')
  have h1 : a % (n : ℤ) < n := Int.emod_lt_of_pos a (by exact_mod_cast hn)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hr] at h1 ⊢
  have hrn : r ≤ n := by exact_mod_cast h1.le
  have hcast : ∀ i : Fin n, ((i : ℕ) : ℤ) < (r : ℤ) ↔ (i : ℕ) < r := fun i => Nat.cast_lt
  simp only [hcast]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then (1 : ℤ) else 0) n, Finset.sum_boole]
  have hf : (range n).filter (fun i => i < r) = range r := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [hf, card_range]

/-- For `0 < n` the shares sum to `a`. -/
theorem sum_share (hn : 0 < n) (a : ℤ) : ∑ i, share a n i = a := by
  simp only [share, Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, count_lt hn]
  have := Int.emod_def a n
  linarith

/-- For `0 < n` every share lies between `a` and zero. -/
theorem share_between (hn : 0 < n) (a : ℤ) (i : Fin n) :
    min a 0 ≤ share a n i ∧ share a n i ≤ max a 0 := by
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (by positivity)
  have h1 : a % (n : ℤ) < n := Int.emod_lt_of_pos a (by positivity)
  have hdef := Int.emod_def a n
  set q := a / (n : ℤ) with hq
  set r := a % (n : ℤ) with hr
  unfold share
  rw [← hq, ← hr]
  rcases le_or_gt 0 q with hq0 | hq0
  · have hmul := mul_nonneg (sub_nonneg.2 hn') hq0
    split_ifs with hi
    · have hr1 : 1 ≤ r := by
        have : (0 : ℤ) ≤ (i : ℕ) := Int.natCast_nonneg _
        omega
      exact ⟨(min_le_right _ _).trans (by linarith), le_max_of_le_left (by nlinarith)⟩
    · exact ⟨(min_le_right _ _).trans (by linarith), le_max_of_le_left (by nlinarith)⟩
  · have hmul := mul_nonneg (sub_nonneg.2 hn') (by linarith : (0 : ℤ) ≤ -q - 1)
    split_ifs with hi
    · exact ⟨(min_le_left _ _).trans (by nlinarith), le_max_of_le_right (by linarith)⟩
    · exact ⟨(min_le_left _ _).trans (by nlinarith), le_max_of_le_right (by linarith)⟩

/-- If `n ∣ a`, every share is `a / n`. -/
theorem share_of_dvd {a : ℤ} (h : (n : ℤ) ∣ a) (i : Fin n) : share a n i = a / n := by
  have hr : a % (n : ℤ) = 0 := Int.emod_eq_zero_of_dvd h
  have : ¬ ((i : ℕ) : ℤ) < 0 := by omega
  simp [share, hr, this]

/-- The secant of the square through `q` and `q + 1` lies below it at every integer. -/
theorem secant_le_sq (q x : ℤ) : (2 * q + 1) * x - q * (q + 1) ≤ x ^ 2 := by
  rcases le_or_gt x q with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℤ) ≤ q + 1 - x)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ x - q - 1) (by linarith : (0 : ℤ) ≤ x - q)]

theorem share_sq (a : ℤ) (n : ℕ) (i : Fin n) :
    share a n i ^ 2 = (2 * (a / n) + 1) * share a n i - a / n * (a / n + 1) := by
  rcases share_eq a n i with h | h <;> rw [h] <;> ring

theorem sum_sq_share (hn : 0 < n) (a : ℤ) :
    ∑ i, share a n i ^ 2 = (2 * (a / n) + 1) * a - n * (a / n * (a / n + 1)) := by
  simp only [share_sq, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_share hn, Finset.sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For `0 < n` and `∑ i, p i = a`, the shares have a sum of squares at most that of `p`. -/
theorem sum_sq_share_le (hn : 0 < n) {a : ℤ} (p : Fin n → ℤ) (hp : ∑ i, p i = a) :
    ∑ i, share a n i ^ 2 ≤ ∑ i, p i ^ 2 := by
  rw [sum_sq_share hn]
  calc (2 * (a / n) + 1) * a - n * (a / n * (a / n + 1))
      = ∑ i, ((2 * (a / n) + 1) * p i - a / n * (a / n + 1)) := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hp, Finset.sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ i, p i ^ 2 := Finset.sum_le_sum fun i _ => secant_le_sq _ _

/-- For `0 < n`, `n ∑ i, share a n i ^ 2 = a ^ 2 + (a % n) (n - a % n)`. -/
theorem defect (hn : 0 < n) (a : ℤ) :
    n * ∑ i, share a n i ^ 2 = a ^ 2 + a % n * (n - a % n) := by
  rw [sum_sq_share hn, Int.emod_def]
  ring

/-- For `0 < n` and `∑ i, p i = a`, the squared distance of `p` from the rational split is
`∑ i, p i ^ 2 - a ^ 2 / n`. -/
theorem sum_sq_sub_mean (hn : 0 < n) {a : ℤ} (p : Fin n → ℤ) (hp : ∑ i, p i = a) :
    ∑ i, ((p i : ℚ) - (a : ℚ) / n) ^ 2 = (∑ i, (p i : ℚ) ^ 2) - (a : ℚ) ^ 2 / n := by
  have hp' : ∑ i, (p i : ℚ) = a := by exact_mod_cast hp
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hexp : ∀ i, ((p i : ℚ) - (a : ℚ) / n) ^ 2 =
      (p i : ℚ) ^ 2 - 2 * ((a : ℚ) / n) * p i + ((a : ℚ) / n) ^ 2 := fun i => by ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp',
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- For `0 < n` the shares sit at squared distance `r (n - r) / n` from the rational split,
with `r = a % n`. -/
theorem share_distance (hn : 0 < n) (a : ℤ) :
    ∑ i, ((share a n i : ℚ) - (a : ℚ) / n) ^ 2 =
      ((a % n : ℤ) : ℚ) * (n - ((a % n : ℤ) : ℚ)) / n := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (n : ℚ) * ∑ i, (share a n i : ℚ) ^ 2 =
      (a : ℚ) ^ 2 + ((a % n : ℤ) : ℚ) * (n - ((a % n : ℤ) : ℚ)) := by
    exact_mod_cast defect hn a
  rw [sum_sq_sub_mean hn _ (sum_share hn a)]
  field_simp
  linarith

/-- For `0 < n` and `∑ i, p i = a`, the squared distance of `p` from the rational split is at
least `r (n - r) / n`, with `r = a % n`. -/
theorem distance_floor (hn : 0 < n) {a : ℤ} (p : Fin n → ℤ) (hp : ∑ i, p i = a) :
    ((a % n : ℤ) : ℚ) * (n - ((a % n : ℤ) : ℚ)) / n ≤ ∑ i, ((p i : ℚ) - (a : ℚ) / n) ^ 2 := by
  rw [← share_distance hn a, sum_sq_sub_mean hn _ (sum_share hn a), sum_sq_sub_mean hn p hp]
  have h : (∑ i, (share a n i : ℚ) ^ 2) ≤ ∑ i, (p i : ℚ) ^ 2 := by
    exact_mod_cast sum_sq_share_le hn p hp
  linarith

/-- For `0 < n` the squared distance of the shares from the rational split is zero iff
`n ∣ a`. -/
theorem share_distance_eq_zero_iff (hn : 0 < n) (a : ℤ) :
    ∑ i, ((share a n i : ℚ) - (a : ℚ) / n) ^ 2 = 0 ↔ (n : ℤ) ∣ a := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have h1 : a % (n : ℤ) < n := Int.emod_lt_of_pos a (by positivity)
  rw [share_distance hn, div_eq_zero_iff, Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.1 h with h | h
      · exact_mod_cast h
      · have : ((a % n : ℤ) : ℚ) < n := by exact_mod_cast h1
        linarith
    · exact absurd h hn'.ne'
  · intro h
    left
    rw [h]
    simp

/-! ## W1: weighted norms -/

private theorem weighted_expand (w c : ℚ) (x : Fin n → ℚ) :
    ∑ i, w * (x i - c) ^ 2 = w * ∑ i, x i ^ 2 - 2 * w * c * ∑ i, x i + n * (w * c ^ 2) := by
  have h : ∀ i, w * (x i - c) ^ 2 = w * x i ^ 2 - 2 * w * c * x i + w * c ^ 2 :=
    fun i => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Arithmetic only. For `0 < n`, `∑ i, p i = a`, one weight `0 ≤ w` and any
centre `c`, `∑ i, w (share a n i - c)² ≤ ∑ i, w (p i - c)²`. -/
theorem weighted_share_le (hn : 0 < n) {a : ℤ} (p : Fin n → ℤ) (hp : ∑ i, p i = a) {w : ℚ}
    (hw : 0 ≤ w) (c : ℚ) :
    ∑ i, w * ((share a n i : ℚ) - c) ^ 2 ≤ ∑ i, w * ((p i : ℚ) - c) ^ 2 := by
  have h : (∑ i, (share a n i : ℚ) ^ 2) ≤ ∑ i, (p i : ℚ) ^ 2 := by
    exact_mod_cast sum_sq_share_le hn p hp
  have hs : ∑ i, (share a n i : ℚ) = a := by exact_mod_cast sum_share hn a
  have hp' : ∑ i, (p i : ℚ) = a := by exact_mod_cast hp
  rw [weighted_expand, weighted_expand, hs, hp']
  nlinarith [mul_le_mul_of_nonneg_left h hw]

/-- Arithmetic only. For `0 < n`, `∑ i, p i = a` and one area `0 < μ`, the
shares have a density error `∑ i, μ (x i / μ - a / (n μ))²` at most that of `p`. -/
theorem density_share_le (hn : 0 < n) {a : ℤ} (p : Fin n → ℤ) (hp : ∑ i, p i = a) {μ : ℚ}
    (hμ : 0 < μ) :
    ∑ i, μ * ((share a n i : ℚ) / μ - (a : ℚ) / (n * μ)) ^ 2 ≤
      ∑ i, μ * ((p i : ℚ) / μ - (a : ℚ) / (n * μ)) ^ 2 := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have scale : ∀ x : ℚ, μ * (x / μ - (a : ℚ) / (n * μ)) ^ 2 = μ⁻¹ * (x - (a : ℚ) / n) ^ 2 := by
    intro x
    field_simp
  simp only [scale]
  exact weighted_share_le hn p hp (inv_nonneg.2 hμ.le) _

/-- Five-cell weights of `mismatch_numerator`: the coarse cell counts four times. -/
def patchWeight : Fin 5 → ℤ := ![4, 1, 1, 1, 1]

/-- Weights of a density norm with one light cell and four cells sixteen times heavier. -/
def heavyWeight : Fin 5 → ℤ := ![1, 16, 16, 16, 16]

/-- Twenty-five times the weighted squared distance of a five-cell split from the common
centre `a / 5`. -/
def fiveCost (w : Fin 5 → ℤ) (a : ℤ) (p : Fin 5 → ℤ) : ℤ := ∑ i, w i * (5 * p i - a) ^ 2

/-- Control for W1 with the patch weights: in index order the balanced split of `1` puts its
unit on the heavy coarse cell, at cost `68`; the same value on the first fine cell costs `23`. -/
theorem patch_weights_index_order_loses :
    (List.finRange 5).map (share 1 5) = [1, 0, 0, 0, 0] ∧
      fiveCost patchWeight 1 (share 1 5) = 68 ∧ fiveCost patchWeight 1 ![0, 1, 0, 0, 0] = 23 := by
  decide +kernel

/-- Control for W1 with heavy weights: splitting `2` as `(2, 0, 0, 0, 0)` beats every
placement of the balanced values `{1, 1, 0, 0, 0}`. -/
theorem heavy_weights_balanced_values_lose :
    fiveCost heavyWeight 2 ![2, 0, 0, 0, 0] = 320 ∧
      ∀ b : Fin 5 → Bool, (∑ i, (if b i then (1 : ℤ) else 0)) = 2 →
        320 < fiveCost heavyWeight 2 (fun i => if b i then 1 else 0) := by
  decide +kernel

/-! ## W2: nesting -/

private theorem nested_core {a : ℤ} (hn : 0 < n) (hm : 0 < m) (l : Fin m) (i : Fin n) :
    share (share a n i) m l = a / (m * n : ℕ) +
      if ((i : ℕ) + n * (l : ℕ) : ℤ) < a % (m * n : ℕ) then 1 else 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hmn : (0 : ℤ) < (m * n : ℕ) := by push_cast; positivity
  have hi : ((i : ℕ) : ℤ) < n := by exact_mod_cast i.isLt
  have hl : ((l : ℕ) : ℤ) < m := by exact_mod_cast l.isLt
  have hi0 : (0 : ℤ) ≤ (i : ℕ) := Int.natCast_nonneg _
  have hl0 : (0 : ℤ) ≤ (l : ℕ) := Int.natCast_nonneg _
  set N : ℤ := ((m * n : ℕ) : ℤ) with hN
  have hNmn : N = (m : ℤ) * n := by rw [hN]; push_cast; ring
  set Q := a / N
  set R := a % N
  have hR0 : 0 ≤ R := Int.emod_nonneg a hmn.ne'
  have hR1 : R < N := Int.emod_lt_of_pos a hmn
  have ha : a = N * Q + R := (Int.mul_ediv_add_emod a N).symm
  set u := R / n
  set v := R % n
  have hv0 : 0 ≤ v := Int.emod_nonneg R hn'.ne'
  have hv1 : v < n := Int.emod_lt_of_pos R hn'
  have hR : R = n * u + v := (Int.mul_ediv_add_emod R n).symm
  have hu0 : 0 ≤ u := Int.ediv_nonneg hR0 hn'.le
  have hu1 : u < m := by
    by_contra h
    have : (n : ℤ) * m ≤ n * u := mul_le_mul_of_nonneg_left (not_lt.mp h) hn'.le
    nlinarith
  have hdiv : a / n = m * Q + u ∧ a % n = v := by
    rw [Int.ediv_emod_unique hn']
    refine ⟨?_, hv0, hv1⟩
    rw [ha, hNmn, hR]
    ring
  set c : ℤ := u + if ((i : ℕ) : ℤ) < v then 1 else 0 with hc
  have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> omega
  have hc1 : c ≤ m := by rw [hc]; split_ifs <;> omega
  have hshare : share a n i = m * Q + c := by
    simp only [share, hdiv.1, hdiv.2, hc]
    ring
  have hinner : share (m * Q + c) m l = Q + if ((l : ℕ) : ℤ) < c then 1 else 0 := by
    rcases lt_or_eq_of_le hc1 with hlt | heq
    · have hd : (m * Q + c) / m = Q ∧ (m * Q + c) % m = c := by
        rw [Int.ediv_emod_unique hm']
        exact ⟨by ring, hc0, hlt⟩
      simp only [share, hd.1, hd.2]
    · have hd : (m * Q + c) / m = Q + 1 ∧ (m * Q + c) % m = 0 := by
        rw [Int.ediv_emod_unique hm']
        exact ⟨by rw [heq]; ring, le_rfl, hm'⟩
      have hl' : ((l : ℕ) : ℤ) < c := by rw [heq]; exact hl
      have hl'' : ¬ ((l : ℕ) : ℤ) < 0 := by omega
      simp only [share, hd.1, hd.2, if_pos hl', if_neg hl'']
      ring
  rw [hshare, hinner]
  congr 1
  have key : ((l : ℕ) : ℤ) < c ↔ ((i : ℕ) + n * (l : ℕ) : ℤ) < R := by
    rw [hR, hc]
    rcases lt_trichotomy ((l : ℕ) : ℤ) u with h | h | h
    · have : (n : ℤ) * ((l : ℕ) + 1) ≤ n * u := mul_le_mul_of_nonneg_left (by omega) hn'.le
      constructor
      · intro _; nlinarith
      · intro _; split_ifs <;> omega
    · rw [h]
      constructor
      · intro hlt; split_ifs at hlt with hiv <;> omega
      · intro hlt
        have : ((i : ℕ) : ℤ) < v := by linarith
        rw [if_pos this]; omega
    · have : (n : ℤ) * (u + 1) ≤ n * (l : ℕ) := mul_le_mul_of_nonneg_left (by omega) hn'.le
      constructor
      · intro hlt; split_ifs at hlt <;> omega
      · intro hlt; nlinarith
  simp only [key]

/-- For `0 < n` and `0 < m`,
`share (share a n i) m l = share a (m * n) (finProdFinEquiv (l, i))`, at index `i + n * l`. -/
theorem nested_share (a : ℤ) (hn : 0 < n) (hm : 0 < m) (l : Fin m) (i : Fin n) :
    share (share a n i) m l = share a (m * n) (finProdFinEquiv (l, i)) := by
  rw [nested_core hn hm l i]
  simp [share]

/-- For `0 < n` and `0 < m`, the nested and direct splits are equal
as multisets. -/
theorem nested_share_multiset (a : ℤ) (hn : 0 < n) (hm : 0 < m) :
    (univ : Finset (Fin m × Fin n)).val.map (fun x => share (share a n x.2) m x.1) =
      (univ : Finset (Fin (m * n))).val.map (share a (m * n)) := by
  rw [← Multiset.map_univ_val_equiv finProdFinEquiv, Multiset.map_map]
  congr 1
  funext x
  exact nested_share a hn hm x.1 x.2

/-- Control for W2: the row-major index `i * m + l` is not the nested position. For `a = 6`
over two parents of two children, nested child `(i, l) = (0, 1)` holds `1` while the direct
split holds `2` at row-major index `1`. -/
theorem nested_share_row_major_control :
    share (share 6 2 0) 2 1 = 1 ∧ share 6 (2 * 2) ⟨0 * 2 + 1, by decide⟩ = 2 := by
  decide +kernel

/-! ## Four children -/

/-- The first child holds the ceiling share. -/
theorem share_four_zero (a : ℤ) : share a 4 0 = (a + 3) / 4 := by
  simp only [share, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]
  split_ifs <;> omega

/-- The last child holds the floor share. -/
theorem share_four_three (a : ℤ) : share a 4 3 = a / 4 := by
  unfold share
  rw [if_neg (by change ¬ ((3 : ℤ) < a % 4); omega), add_zero]
  rfl

/-- Each of four shares lies between the last share and the first. -/
theorem share_four_le_zero (a : ℤ) (i : Fin 4) :
    share a 4 3 ≤ share a 4 i ∧ share a 4 i ≤ share a 4 0 := by
  rw [share_four_zero, share_four_three]
  fin_cases i <;> simp only [share] <;> norm_num <;> split_ifs <;> omega

end Navier.HangingFaceFlux.WordLattice
