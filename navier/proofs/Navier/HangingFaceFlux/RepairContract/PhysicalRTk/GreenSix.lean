import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Green

/-! The patch Green identity against continuous tests on the six rectangles, for every field
order `k` and test degree `t`. The field `ξ` lives on the five cells; the test `v` lies in
`T_t = ker continuityMatrix t` on `R00, R01, K00, K01, K10, K11`. The `pairMatrix` work equals the
native row sum with the row tests `rowTest6 t v`: on `C0` the moments of the two halves `R00, R01`
pulled back through `y = (j+s)/2`, on the fine cells the moments of their rectangle.

The proof applies `cell_green` on each rectangle to the restricted field `pieceField`, merges
`R00, R01` into `C0` (their seam cancels by continuity), and reuses `assembly`. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Finset Matrix

/-- The restriction of rectangle `ρ` in its field cell: half `ρ` of `C0` for `ρ ≤ 1`, else none. -/
def pieceHalf (ρ : ℕ) : Option ℕ := if ρ ≤ 1 then some ρ else none

/-- Coefficients of component `c` of the field on rectangle `ρ`, in the coordinates of `ρ`. -/
def pieceField (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (c ρ a m : ℕ) : ℚ :=
  if ρ ≤ 1 then ∑ b ∈ range (k + 2), fc ξ 0 c a b * tieCoeff (some ρ) b m else fc ξ (ρ - 1) c a m

/-- Moments on the five field cells of a test on the six rectangles. On `C0`: the cell and the
west and east moments of `R00, R01` pulled back through `y = (j+s)/2` with weight `1/2`, the south
moment of `R00` and the north moment of `R01`. On the fine cell `r ≥ 1`: the moments of
rectangle `r + 1`. -/
def sixMoments (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) : Moments where
  cell r a b := if r = 0 then
      (∑ m ∈ range (b + 1), tieCoeff (some 0) b m * cellMoment t v 0 a m +
        ∑ m ∈ range (b + 1), tieCoeff (some 1) b m * cellMoment t v 1 a m) / 2
    else cellMoment t v (r + 1) a b
  west r b := if r = 0 then
      (∑ m ∈ range (b + 1), tieCoeff (some 0) b m * westMoment t v 0 m +
        ∑ m ∈ range (b + 1), tieCoeff (some 1) b m * westMoment t v 1 m) / 2
    else westMoment t v (r + 1) b
  east r b := if r = 0 then
      (∑ m ∈ range (b + 1), tieCoeff (some 0) b m * eastMoment t v 0 m +
        ∑ m ∈ range (b + 1), tieCoeff (some 1) b m * eastMoment t v 1 m) / 2
    else eastMoment t v (r + 1) b
  south r a := if r = 0 then southMoment t v 0 a else southMoment t v (r + 1) a
  north r a := if r = 0 then northMoment t v 1 a else northMoment t v (r + 1) a

/-- The row test of a six-rectangle test `v`, from `v` alone. -/
def rowTest6 (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (row : Row) : ℚ := (sixMoments t v).rowTest row

/-! ### Restriction coefficients -/

theorem tieCoeff_gt (h : Option ℕ) (b m : ℕ) (hbm : b < m) : tieCoeff h b m = 0 := by
  cases h with
  | none => simp [tieCoeff, show b ≠ m by omega]
  | some j => simp [tieCoeff, show ¬ m ≤ b by omega]

/-- The binomial factor of `pairEntry` is the restriction coefficient of rectangle `ρ`. -/
theorem binom_tie (ρ b m : ℕ) (hmb : m ≤ b) :
    (b.choose m : ℚ) * yLow ρ ^ (b - m) * yScale ρ ^ m = tieCoeff (pieceHalf ρ) b m := by
  rcases Nat.lt_or_ge ρ 2 with hρ | hρ
  · interval_cases ρ
    · simp only [yLow, yScale, pieceHalf, tieCoeff, if_pos hmb, show (0 : ℕ) ≤ 1 by norm_num,
        if_true, show (0 : ℕ) ≠ 1 by norm_num, if_false, Nat.cast_zero]
      rcases Nat.eq_or_lt_of_le hmb with rfl | hlt
      · simp
      · simp [zero_pow (show b - m ≠ 0 by omega)]
    · simp only [yLow, yScale, pieceHalf, tieCoeff, if_pos hmb, le_refl, if_true, Nat.cast_one,
        one_pow, mul_one]
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hmb, _root_.one_div_pow, mul_one_div]
  · simp only [yLow, yScale, pieceHalf, tieCoeff, if_neg (show ρ ≠ 1 by omega),
      if_neg (show ¬ ρ ≤ 1 by omega), one_pow, mul_one]
    rcases Nat.eq_or_lt_of_le hmb with rfl | hlt
    · simp
    · simp [zero_pow (show b - m ≠ 0 by omega), show b ≠ m by omega]

theorem sum_tie_extend (h : Option ℕ) (n b : ℕ) (hb : b < n) (Y : ℕ → ℚ) :
    ∑ m ∈ range (b + 1), tieCoeff h b m * Y m = ∑ m ∈ range n, tieCoeff h b m * Y m :=
  sum_subset (range_subset_range.mpr (by omega)) fun m _ hm' => by
    rw [tieCoeff_gt h b m (by simp at hm'; omega), zero_mul]

/-- Exchange of a coefficient sum and a triangular restriction sum. -/
theorem restrict_pair (h : Option ℕ) (n : ℕ) (X Y : ℕ → ℚ) :
    ∑ b ∈ range n, X b * ∑ m ∈ range (b + 1), tieCoeff h b m * Y m =
      ∑ m ∈ range n, (∑ b ∈ range n, X b * tieCoeff h b m) * Y m := by
  rw [← sum_mul_sum_swap]
  exact sum_congr rfl fun b hb => by rw [sum_tie_extend h n b (mem_range.mp hb)]

/-- The derivative of a restriction: `2 (m+1) T(b+1, m+1) = (b+1) T(b, m)`. -/
theorem tie_deriv (j b m : ℕ) :
    2 * ((m : ℚ) + 1) * tieCoeff (some j) (b + 1) (m + 1) = ((b : ℚ) + 1) * tieCoeff (some j) b m := by
  simp only [tieCoeff]
  by_cases hmb : m ≤ b
  · rw [if_pos (by omega), if_pos hmb, show b + 1 - (m + 1) = b - m by omega]
    have hc : ((b + 1).choose (m + 1) : ℚ) * ((m : ℚ) + 1) = ((b : ℚ) + 1) * b.choose m := by
      exact_mod_cast (Nat.add_one_mul_choose_eq b m).symm
    calc 2 * ((m : ℚ) + 1) * (((b + 1).choose (m + 1) : ℚ) * (j : ℚ) ^ (b - m) / 2 ^ (b + 1)) =
        (((b + 1).choose (m + 1) : ℚ) * ((m : ℚ) + 1)) * (j : ℚ) ^ (b - m) / 2 ^ b := by
          rw [pow_succ]; field_simp
      _ = ((b : ℚ) + 1) * ((b.choose m : ℚ) * (j : ℚ) ^ (b - m) / 2 ^ b) := by rw [hc]; ring
  · rw [if_neg (by omega), if_neg hmb]
    ring

theorem tie0_colsum (n b : ℕ) (hb : b < n) : ∑ m ∈ range n, tieCoeff (some 0) b m = 1 / 2 ^ b := by
  rw [sum_eq_single b]
  · simp [tieCoeff]
  · intro m _ hmb
    simp only [tieCoeff]
    split_ifs with h
    · simp [zero_pow (show b - m ≠ 0 by omega)]
    · rfl
  · intro h; exact absurd (mem_range.mpr hb) h

theorem tie1_colsum (n b : ℕ) (hb : b < n) : ∑ m ∈ range n, tieCoeff (some 1) b m = 1 := by
  have h := sum_tie_extend (some 1) n b hb (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  have hs : ∑ m ∈ range (b + 1), tieCoeff (some 1) b m = (∑ m ∈ range (b + 1), (b.choose m : ℚ)) / 2 ^ b := by
    rw [sum_div]
    refine sum_congr rfl fun m hm => ?_
    simp [tieCoeff, show m ≤ b by rw [mem_range] at hm; omega]
  rw [hs, ← Nat.cast_sum, Nat.sum_range_choose]
  simp

theorem tie0_col0 (b : ℕ) : tieCoeff (some 0) b 0 = if b = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [tieCoeff]
  · simp [tieCoeff, zero_pow (show b ≠ 0 by omega), show b ≠ 0 by omega]

theorem tie1_col0 (b : ℕ) : tieCoeff (some 1) b 0 = 1 / 2 ^ b := by
  simp [tieCoeff]

/-! ### Work on the six rectangles -/

theorem owner_lt (ρ : ℕ) (hρ : ρ < 6) : owner ρ < 5 := by
  interval_cases ρ <;> decide

theorem pairEntry_zero (ρ a b e d : ℕ) :
    pairEntry (owner ρ) 0 a b ρ e d = ∑ m ∈ range (b + 1),
      tieCoeff (pieceHalf ρ) b m * (six.hy ρ * e / ((a + e) * (m + d + 1))) := by
  unfold pairEntry
  rw [if_pos rfl]
  refine sum_congr rfl fun m hm => ?_
  rw [binom_tie ρ b m (by rw [mem_range] at hm; omega), if_pos rfl, ite_one_le]

theorem pairEntry_one (ρ a b e d : ℕ) :
    pairEntry (owner ρ) 1 a b ρ e d = ∑ m ∈ range (b + 1),
      tieCoeff (pieceHalf ρ) b m * (six.hx ρ * d / ((a + e + 1) * (m + d))) := by
  unfold pairEntry
  rw [if_pos rfl]
  refine sum_congr rfl fun m hm => ?_
  rw [binom_tie ρ b m (by rw [mem_range] at hm; omega), if_neg one_ne_zero, ite_one_le]

/-- The restricted field collects the triangular restriction sums. -/
theorem piece_collect (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (ρ : ℕ) (hρ : ρ < 6)
    (c a : ℕ) (K : ℕ → ℚ) :
    ∑ b ∈ range (k + 2), (∑ m ∈ range (b + 1), tieCoeff (pieceHalf ρ) b m * K m) *
        fc ξ (owner ρ) c a b =
      ∑ m ∈ range (k + 2), pieceField k ξ c ρ a m * K m := by
  have hswap : ∑ b ∈ range (k + 2), (∑ m ∈ range (b + 1), tieCoeff (pieceHalf ρ) b m * K m) *
      fc ξ (owner ρ) c a b = ∑ m ∈ range (k + 2),
        (∑ b ∈ range (k + 2), fc ξ (owner ρ) c a b * tieCoeff (pieceHalf ρ) b m) * K m := by
    rw [← restrict_pair]
    exact sum_congr rfl fun b _ => mul_comm _ _
  rw [hswap]
  refine sum_congr rfl fun m hm => ?_
  congr 1
  by_cases h1 : ρ ≤ 1
  · have ho : owner ρ = 0 := by interval_cases ρ <;> rfl
    simp only [pieceField, pieceHalf, if_pos h1, ho]
  · have ho : owner ρ = ρ - 1 := by interval_cases ρ <;> rfl
    simp only [pieceField, pieceHalf, if_neg h1, ho, tieCoeff, mul_ite, mul_one, mul_zero,
      sum_ite_eq', if_pos hm]

theorem pairEntry_sum (k ρ : ℕ) (hρ : ρ < 6) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (e d : ℕ) :
    ∑ r ∈ range 5, ∑ c ∈ range 2, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
        pairEntry r c a b ρ e d * fc ξ r c a b =
      ∑ a ∈ range (k + 2), ∑ m ∈ range (k + 2),
        (pieceField k ξ 0 ρ a m * (six.hy ρ * e / ((a + e) * (m + d + 1))) +
          pieceField k ξ 1 ρ a m * (six.hx ρ * d / ((a + e + 1) * (m + d)))) := by
  rw [sum_eq_single (owner ρ) (fun r _ hr => by simp [pairEntry, Ne.symm hr])
    (fun h => absurd (mem_range.mpr (owner_lt ρ hρ)) h), sum_range_two, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [pairEntry_zero, pairEntry_one, sum_add_distrib]
  rw [piece_collect k ξ ρ hρ 0 a, piece_collect k ξ ρ hρ 1 a]

theorem six_hx_ne (ρ : ℕ) (hρ : ρ < 6) : six.hx ρ ≠ 0 := by
  interval_cases ρ <;> norm_num [Mesh.hx, six]

theorem six_hy_ne (ρ : ℕ) (hρ : ρ < 6) : six.hy ρ ≠ 0 := by
  interval_cases ρ <;> norm_num [Mesh.hy, six]

theorem pieceField_padA (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k) (ρ : ℕ) (hρ : ρ < 6) (a : ℕ) (ha : a < k + 2) :
    pieceField k ξ 0 ρ a (k + 1) = 0 := by
  unfold pieceField
  split_ifs with h1
  · rw [sum_range_succ, sum_eq_zero fun b hb => by
      rw [tieCoeff_gt _ b (k + 1) (by rw [mem_range] at hb; omega), mul_zero],
      fc_padA k ξ hξ 0 a (by norm_num) ha, zero_mul, add_zero]
  · exact fc_padA k ξ hξ (ρ - 1) a (by omega) ha

theorem pieceField_padB (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k) (ρ : ℕ) (hρ : ρ < 6) (m : ℕ) (hm : m < k + 2) :
    pieceField k ξ 1 ρ (k + 1) m = 0 := by
  unfold pieceField
  split_ifs with h1
  · exact sum_eq_zero fun b hb => by
      rw [fc_padB k ξ hξ 0 b (by norm_num) (mem_range.mp hb), zero_mul]
  · exact fc_padB k ξ hξ (ρ - 1) m (by omega) hm

/-- The right side of `cell_green` on rectangle `ρ` for the restricted field. -/
def pieceRHS (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (v : Fin (scalarSize 6 t) → ℚ)
    (ρ : ℕ) : ℚ :=
  -(six.hx ρ * six.hy ρ) * ∑ a ∈ range (k + 1), ∑ m ∈ range (k + 1),
      divC (six.hx ρ) (six.hy ρ) (pieceField k ξ 0 ρ) (pieceField k ξ 1 ρ) a m * cellMoment t v ρ a m
    + six.hy ρ * ∑ m ∈ range (k + 1), (∑ a ∈ range (k + 2), pieceField k ξ 0 ρ a m) * eastMoment t v ρ m
    - six.hy ρ * ∑ m ∈ range (k + 1), pieceField k ξ 0 ρ 0 m * westMoment t v ρ m
    + six.hx ρ * ∑ a ∈ range (k + 1), (∑ m ∈ range (k + 2), pieceField k ξ 1 ρ a m) * northMoment t v ρ a
    - six.hx ρ * ∑ a ∈ range (k + 1), pieceField k ξ 1 ρ a 0 * southMoment t v ρ a

/-- The work on the six rectangles is the sum of the rectangle right sides. -/
theorem work6_eq (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (hξ : ξ ∈ rtSpace five k)
    (v : Fin (scalarSize 6 t) → ℚ) :
    v ⬝ᵥ (pairMatrix k t *ᵥ ξ) = ∑ ρ ∈ range 6, pieceRHS k t ξ v ρ := by
  rw [work_eq_sum pairEntry (pairMatrix k t) (fun _ _ => rfl) ξ v]
  refine sum_congr rfl fun ρ hρ => ?_
  rw [mem_range] at hρ
  simp only [pairEntry_sum k ρ hρ ξ]
  rw [sum_reorder]
  refine Eq.trans ?_ (cell_green (k + 1) (t + 1) (six.hx ρ) (six.hy ρ) (six_hx_ne ρ hρ)
    (six_hy_ne ρ hρ) (pieceField k ξ 0 ρ) (pieceField k ξ 1 ρ) (fun e d => sc v ρ e d)
    (fun a ha => pieceField_padA k ξ hξ ρ hρ a ha) (fun m hm => pieceField_padB k ξ hξ ρ hρ m hm))
  refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun d _ => ?_
  ring

/-! ### Merging the rectangles into the five cells -/

theorem piece_two (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (v : Fin (scalarSize 6 t) → ℚ) : pieceRHS k t ξ v 2 = cellRHS k ξ (sixMoments t v) 1 := rfl

theorem piece_three (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (v : Fin (scalarSize 6 t) → ℚ) : pieceRHS k t ξ v 3 = cellRHS k ξ (sixMoments t v) 2 := rfl

theorem piece_four (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (v : Fin (scalarSize 6 t) → ℚ) : pieceRHS k t ξ v 4 = cellRHS k ξ (sixMoments t v) 3 := rfl

theorem piece_five (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (v : Fin (scalarSize 6 t) → ℚ) : pieceRHS k t ξ v 5 = cellRHS k ξ (sixMoments t v) 4 := rfl

theorem half_split2 (n n' : ℕ) (F G H : ℕ → ℕ → ℚ) :
    ∑ a ∈ range n, ∑ b ∈ range n', F a b * ((G a b + H a b) / 2) =
      (∑ a ∈ range n, ∑ b ∈ range n', F a b * G a b + ∑ a ∈ range n, ∑ b ∈ range n', F a b * H a b) / 2 := by
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib, sum_div]
  exact sum_congr rfl fun b _ => by ring

theorem half_split1 (n : ℕ) (F G H : ℕ → ℚ) :
    ∑ b ∈ range n, F b * ((G b + H b) / 2) =
      (∑ b ∈ range n, F b * G b + ∑ b ∈ range n, F b * H b) / 2 := by
  rw [← sum_add_distrib, sum_div]
  exact sum_congr rfl fun b _ => by ring

/-- The restriction of the coarse divergence to a half is the divergence of the restriction. -/
theorem div_restrict (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k) (j : ℕ) (hj : j ≤ 1) (a m : ℕ) (ha : a < k + 1) :
    ∑ b ∈ range (k + 1), divC 1 1 (fun a b => fc ξ 0 0 a b) (fun a b => fc ξ 0 1 a b) a b *
        tieCoeff (some j) b m =
      divC 1 (1 / 2) (pieceField k ξ 0 j) (pieceField k ξ 1 j) a m := by
  have hA : pieceField k ξ 0 j (a + 1) m =
      ∑ b ∈ range (k + 1), fc ξ 0 0 (a + 1) b * tieCoeff (some j) b m := by
    rw [pieceField, if_pos hj, sum_range_succ, fc_padA k ξ hξ 0 (a + 1) (by norm_num) (by omega),
      zero_mul, add_zero]
  have hB : pieceField k ξ 1 j a (m + 1) =
      ∑ b ∈ range (k + 1), fc ξ 0 1 a (b + 1) * tieCoeff (some j) (b + 1) (m + 1) := by
    rw [pieceField, if_pos hj, sum_range_succ', tieCoeff_gt _ 0 (m + 1) (by omega), mul_zero,
      add_zero]
  rw [divC, hA, hB, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [divC]
  linear_combination (-(fc ξ 0 1 a (b + 1))) * tie_deriv j b m

theorem six_cell_zero (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k) (v : Fin (scalarSize 6 t) → ℚ)
    (hseam : ∀ a, northMoment t v 0 a = southMoment t v 1 a) :
    pieceRHS k t ξ v 0 + pieceRHS k t ξ v 1 = cellRHS k ξ (sixMoments t v) 0 := by
  have hD : ∀ j ≤ 1, ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
      divC 1 1 (fun a b => fc ξ 0 0 a b) (fun a b => fc ξ 0 1 a b) a b *
        ∑ m ∈ range (b + 1), tieCoeff (some j) b m * cellMoment t v j a m =
      ∑ a ∈ range (k + 1), ∑ m ∈ range (k + 1),
        divC 1 (1 / 2) (pieceField k ξ 0 j) (pieceField k ξ 1 j) a m * cellMoment t v j a m := by
    intro j hj
    refine sum_congr rfl fun a ha => ?_
    rw [restrict_pair]
    exact sum_congr rfl fun m _ => by rw [div_restrict k ξ hξ j hj a m (mem_range.mp ha)]
  have hE : ∀ j ≤ 1, ∑ b ∈ range (k + 1), (∑ a ∈ range (k + 2), fc ξ 0 0 a b) *
      ∑ m ∈ range (b + 1), tieCoeff (some j) b m * eastMoment t v j m =
      ∑ m ∈ range (k + 1), (∑ a ∈ range (k + 2), pieceField k ξ 0 j a m) * eastMoment t v j m := by
    intro j hj
    have hcol : ∀ m, ∑ a ∈ range (k + 2), pieceField k ξ 0 j a m =
        ∑ b ∈ range (k + 1), (∑ a ∈ range (k + 2), fc ξ 0 0 a b) * tieCoeff (some j) b m := by
      intro m
      simp only [pieceField, if_pos hj]
      rw [sum_comm, sum_range_succ (fun b => ∑ a ∈ range (k + 2), fc ξ 0 0 a b * tieCoeff (some j) b m)
        (k + 1), sum_eq_zero (s := range (k + 2)) (fun a ha => by
          rw [fc_padA k ξ hξ 0 a (by norm_num) (mem_range.mp ha), zero_mul]), add_zero]
      exact sum_congr rfl fun b _ => (sum_mul _ _ _).symm
    rw [restrict_pair]
    exact sum_congr rfl fun m _ => by rw [hcol m]
  have hW : ∀ j ≤ 1, ∑ b ∈ range (k + 1), fc ξ 0 0 0 b *
      ∑ m ∈ range (b + 1), tieCoeff (some j) b m * westMoment t v j m =
      ∑ m ∈ range (k + 1), pieceField k ξ 0 j 0 m * westMoment t v j m := by
    intro j hj
    rw [restrict_pair]
    refine sum_congr rfl fun m _ => ?_
    simp only [pieceField, if_pos hj]
    rw [sum_range_succ (fun b => fc ξ 0 0 0 b * tieCoeff (some j) b m) (k + 1),
      fc_padA k ξ hξ 0 0 (by norm_num) (by omega), zero_mul, add_zero]
  have hN1 : ∀ a, ∑ m ∈ range (k + 2), pieceField k ξ 1 1 a m = ∑ b ∈ range (k + 2), fc ξ 0 1 a b := by
    intro a
    simp only [pieceField, if_pos le_rfl]
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [← mul_sum, tie1_colsum (k + 2) b (mem_range.mp hb), mul_one]
  have hN0 : ∀ a, ∑ m ∈ range (k + 2), pieceField k ξ 1 0 a m =
      ∑ b ∈ range (k + 2), fc ξ 0 1 a b * (1 / 2 ^ b) := by
    intro a
    simp only [pieceField, if_pos (zero_le_one' ℕ)]
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [← mul_sum, tie0_colsum (k + 2) b (mem_range.mp hb)]
  have hS0 : ∀ a, pieceField k ξ 1 0 a 0 = fc ξ 0 1 a 0 := by
    intro a
    simp [pieceField, tie0_col0]
  have hS1 : ∀ a, pieceField k ξ 1 1 a 0 = ∑ b ∈ range (k + 2), fc ξ 0 1 a b * (1 / 2 ^ b) := by
    intro a
    simp only [pieceField, if_pos le_rfl, tie1_col0]
  have hseamT : ∑ a ∈ range (k + 1), (∑ m ∈ range (k + 2), pieceField k ξ 1 0 a m) * northMoment t v 0 a =
      ∑ a ∈ range (k + 1), pieceField k ξ 1 1 a 0 * southMoment t v 1 a :=
    sum_congr rfl fun a _ => by rw [hN0, hS1, hseam]
  have d0 := hD 0 (by norm_num)
  have d1 := hD 1 le_rfl
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 le_rfl
  have w0 := hW 0 (by norm_num)
  have w1 := hW 1 le_rfl
  have hcell : divTerm k ξ (sixMoments t v) 0 = -(∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
      divC 1 1 (fun a b => fc ξ 0 0 a b) (fun a b => fc ξ 0 1 a b) a b *
        ∑ m ∈ range (b + 1), tieCoeff (some 0) b m * cellMoment t v 0 a m +
      ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
      divC 1 1 (fun a b => fc ξ 0 0 a b) (fun a b => fc ξ 0 1 a b) a b *
        ∑ m ∈ range (b + 1), tieCoeff (some 1) b m * cellMoment t v 1 a m) / 2 := by
    have h : divTerm k ξ (sixMoments t v) 0 = -(1 * 1) * ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
        divC 1 1 (fun a b => fc ξ 0 0 a b) (fun a b => fc ξ 0 1 a b) a b *
          ((∑ m ∈ range (b + 1), tieCoeff (some 0) b m * cellMoment t v 0 a m +
            ∑ m ∈ range (b + 1), tieCoeff (some 1) b m * cellMoment t v 1 a m) / 2) := rfl
    rw [h, half_split2]
    ring
  have heast : eastTerm k ξ (sixMoments t v) 0 = (∑ b ∈ range (k + 1), (∑ a ∈ range (k + 2), fc ξ 0 0 a b) *
      ∑ m ∈ range (b + 1), tieCoeff (some 0) b m * eastMoment t v 0 m +
      ∑ b ∈ range (k + 1), (∑ a ∈ range (k + 2), fc ξ 0 0 a b) *
      ∑ m ∈ range (b + 1), tieCoeff (some 1) b m * eastMoment t v 1 m) / 2 := by
    have h : eastTerm k ξ (sixMoments t v) 0 = ∑ b ∈ range (k + 1), (∑ a ∈ range (k + 2), fc ξ 0 0 a b) *
        ((∑ m ∈ range (b + 1), tieCoeff (some 0) b m * eastMoment t v 0 m +
          ∑ m ∈ range (b + 1), tieCoeff (some 1) b m * eastMoment t v 1 m) / 2) := rfl
    rw [h, half_split1]
  have hwest : westTerm k ξ (sixMoments t v) 0 = (∑ b ∈ range (k + 1), fc ξ 0 0 0 b *
      ∑ m ∈ range (b + 1), tieCoeff (some 0) b m * westMoment t v 0 m +
      ∑ b ∈ range (k + 1), fc ξ 0 0 0 b *
      ∑ m ∈ range (b + 1), tieCoeff (some 1) b m * westMoment t v 1 m) / 2 := by
    have h : westTerm k ξ (sixMoments t v) 0 = ∑ b ∈ range (k + 1), fc ξ 0 0 0 b *
        ((∑ m ∈ range (b + 1), tieCoeff (some 0) b m * westMoment t v 0 m +
          ∑ m ∈ range (b + 1), tieCoeff (some 1) b m * westMoment t v 1 m) / 2) := rfl
    rw [h, half_split1]
  have hnorth : northTerm k ξ (sixMoments t v) 0 =
      ∑ a ∈ range (k + 1), (∑ m ∈ range (k + 2), pieceField k ξ 1 1 a m) * northMoment t v 1 a :=
    sum_congr rfl fun a _ => by rw [hN1]; rfl
  have hsouth : southTerm k ξ (sixMoments t v) 0 =
      ∑ a ∈ range (k + 1), pieceField k ξ 1 0 a 0 * southMoment t v 0 a :=
    sum_congr rfl fun a _ => by rw [hS0]; rfl
  rw [cellRHS, hcell, heast, hwest, hnorth, hsouth, d0, d1, e0, e1, w0, w1, pieceRHS, pieceRHS]
  simp only [show six.hx 0 = 1 from rfl, show six.hy 0 = 1 / 2 from rfl, show six.hx 1 = 1 from rfl,
    show six.hy 1 = 1 / 2 from rfl, show five.hx 0 = 1 from rfl, show five.hy 0 = 1 from rfl]
  linear_combination hseamT

/-- The work on the six rectangles is the sum of the five cell right sides with `sixMoments`. -/
theorem six_decomp (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k) (v : Fin (scalarSize 6 t) → ℚ)
    (hseam : ∀ a, northMoment t v 0 a = southMoment t v 1 a) :
    v ⬝ᵥ (pairMatrix k t *ᵥ ξ) = ∑ r ∈ range 5, cellRHS k ξ (sixMoments t v) r := by
  rw [work6_eq k t ξ hξ v, sum_range_five, sum_range_succ, sum_range_five, ← six_cell_zero k t ξ hξ v hseam,
    piece_two, piece_three, piece_four, piece_five]

/-! ### Continuity on the six rectangles -/

theorem cont_zero (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ)
    (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) (row : ScalarRow)
    (hrow : row ∈ continuityRows t) :
    ∑ ρ ∈ range 6, ∑ e ∈ range (t + 1), ∑ d ∈ range (t + 1), row.entry ρ e d * sc v ρ e d = 0 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hrow
  have h := congrFun (LinearMap.mem_ker.mp hv) i
  rw [Matrix.mulVecLin_apply] at h
  rw [← sum_scalar 6 t ((continuityRows t).get i).entry v]
  exact h

/-- Value of a vertical continuity row on a broken scalar. -/
theorem scalar_cslice {n p : ℕ} (v : Fin (scalarSize n p) → ℚ) (L R m : ℕ)
    (hL : L < n) (hR : R < n) (hLR : L ≠ R) (hm : m < p + 1) :
    ∑ ρ ∈ range n, ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1),
      ((if ρ = L ∧ d = m then 1 else 0) - (if ρ = R ∧ e = 0 ∧ d = m then 1 else 0)) * sc v ρ e d =
      ∑ e ∈ range (p + 1), sc v L e m - sc v R 0 m := by
  calc _ = ∑ ρ ∈ range n, ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1),
        ((if ρ = L then (if d = m then 1 else 0) else 0) -
          (if ρ = R ∧ e = 0 ∧ d = m then 1 else 0)) * sc v ρ e d :=
        sum_congr rfl fun ρ _ => sum_congr rfl fun e _ => sum_congr rfl fun d _ => by rw [ite_and]
    _ = ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1), sc v L e d * (if d = m then 1 else 0) -
        sc v R 0 m := scalar_vslice v L R m (fun d => if d = m then 1 else 0) hL hR hLR hm
    _ = _ := by simp [hm]

theorem cont_vcont (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ)
    (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) (L R : ℕ) (hL : L < 6) (hR : R < 6)
    (hLR : L ≠ R) (hf : (L, R, (none : Option ℕ)) ∈ six.vfaces) (m : ℕ) (hm : m < t + 1) :
    ∑ e ∈ range (t + 1), sc v L e m = sc v R 0 m := by
  have h := cont_zero t v hv (.vcont L R m) (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨(L, R, none), hf, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩⟩))
  simp only [ScalarRow.entry] at h
  rw [scalar_cslice v L R m hL hR hLR hm] at h
  linarith

theorem cont_hcont (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ)
    (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) (B A : ℕ) (hB : B < 6) (hA : A < 6)
    (hBA : B ≠ A) (hf : (B, A) ∈ six.hfaces) (m : ℕ) (hm : m < t + 1) :
    ∑ d ∈ range (t + 1), sc v B m d = sc v A m 0 := by
  have h := cont_zero t v hv (.hcont B A m) (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(B, A), hf, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩⟩))
  simp only [ScalarRow.entry] at h
  rw [scalar_hslice v B A m hB hA hBA hm] at h
  linarith

/-- The patch Green identity against `T_t`, for every `k` and `t`. -/
theorem six_green_identity (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k) (v : Fin (scalarSize 6 t) → ℚ)
    (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) :
    v ⬝ᵥ (pairMatrix k t *ᵥ ξ) =
      ((nativeRows five k).map fun row => rowValue five k row ξ * rowTest6 t v row).sum := by
  have cv := cont_vcont t v hv
  have ch := cont_hcont t v hv
  have ew : ∀ L R, L < 6 → R < 6 → L ≠ R → (L, R, (none : Option ℕ)) ∈ six.vfaces →
      ∀ b, eastMoment t v L b = westMoment t v R b :=
    fun L R hL hR hLR hf => east_eq_west v L R (cv L R hL hR hLR hf)
  have ns : ∀ B A, B < 6 → A < 6 → B ≠ A → (B, A) ∈ six.hfaces →
      ∀ a, northMoment t v B a = southMoment t v A a :=
    fun B A hB hA hBA hf => north_eq_south v B A (ch B A hB hA hBA hf)
  have e02 := ew 0 2 (by norm_num) (by norm_num) (by norm_num) (by simp [six])
  have e13 := ew 1 3 (by norm_num) (by norm_num) (by norm_num) (by simp [six])
  rw [six_decomp k t ξ hξ v (ns 0 1 (by norm_num) (by norm_num) (by norm_num) (by simp [six]))]
  refine assembly k ξ hξ (sixMoments t v)
    (fun m _ => ew 2 4 (by norm_num) (by norm_num) (by norm_num) (by simp [six]) m)
    (fun m _ => ew 3 5 (by norm_num) (by norm_num) (by norm_num) (by simp [six]) m)
    (fun m _ => ns 2 3 (by norm_num) (by norm_num) (by norm_num) (by simp [six]) m)
    (fun m _ => ns 4 5 (by norm_num) (by norm_num) (by norm_num) (by simp [six]) m)
    (fun b hb => ?_)
  show (∑ m ∈ range (b + 1), tieCoeff (some 0) b m * eastMoment t v 0 m +
      ∑ m ∈ range (b + 1), tieCoeff (some 1) b m * eastMoment t v 1 m) / 2 =
    (∑ m ∈ range (k + 1), tieCoeff (some 0) b m * westMoment t v 2 m +
      ∑ m ∈ range (k + 1), tieCoeff (some 1) b m * westMoment t v 3 m) / 2
  simp only [e02, e13, sum_tie_extend _ (k + 1) b hb]

/-- Corollary: a field of `nativeKernel five k` does zero `pairMatrix` work against every element
of `ker continuityMatrix t`, for every `k` and `t`. -/
theorem six_native_work_zero (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ nativeKernel five k) (v : Fin (scalarSize 6 t) → ℚ)
    (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) :
    v ⬝ᵥ (pairMatrix k t *ᵥ ξ) = 0 := by
  rw [six_green_identity k t ξ (padded_le_rtSpace five k _ hξ) v hv]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
  rw [rowValue_native_zero k ξ hξ row hrow, zero_mul]

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
