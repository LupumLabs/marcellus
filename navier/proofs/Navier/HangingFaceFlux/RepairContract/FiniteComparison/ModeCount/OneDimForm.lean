import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceRows

/-! A one-dimensional hat and bubble matrix on the partition `0, 1, 3/2, 2`.

Coordinates, for polynomial degree `p ≥ 1` (the argument `hp : 0 < p` of `xForm`, `scaledEntry` and
`xScaled`): the four endpoint hats `0, 1, 2, 3`, then for each cell `c = 0, 1, 2` (lengths `1`,
`1/2`, `1/2`) the bubbles of degree `j = 2, ..., p` at index `4 + c (p - 1) + (j - 2)`; at `p = 1`
there are only the hats. The matrix `xForm p Q hp` is defined by closed-form rational entries, with
`h` the cell length: hat blocks `h/3 - 1/(Q h)` on the diagonal and `h/6 + 1/(Q h)` between the two
hats of a cell, summed over cells; hat to bubble `-h/2` at `j = 2` and `h/6` (left hat) or `-h/6`
(right hat) at `j = 3`; bubble diagonal `h (1/(2j+1) + 1/(2j-3)) - 4 (2j-1)/(Q h)`; bubble `j` to `j
+ 2` in one cell `-h/(2j+1)`; zero otherwise. Read as Galerkin entries these are the mass matrix
minus `Q⁻¹` times the stiffness matrix for the hats and the bubbles `P_j - P_(j-2)`; no integral is
formalized here, and the theorems concern the matrix as defined.

`xScaled p Q hp` is `12 Q d_i d_k` times the entry, with `d = 1` on hats and `(2j-3)(2j+1)` on
bubbles, read as an integer through its numerator. When `0 < Q` and every scaled entry has
denominator one, the form of `xForm p Q hp` cast to `ℝ` is equivalent to the form of
`xScaled p Q hp` cast to `ℝ` (`xForm_equivalent`). -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

open Finset Matrix

namespace OneDim

private def lengthAt (c : ℕ) : ℚ :=
  if c = 0 then 1 else 1 / 2

private def hatEntry (Q a b : ℕ) : ℚ :=
  if a = b then
    (if 1 ≤ a then lengthAt (a - 1) / 3 - 1 / (Q * lengthAt (a - 1)) else 0) +
      (if a ≤ 2 then lengthAt a / 3 - 1 / (Q * lengthAt a) else 0)
  else if b = a + 1 then lengthAt a / 6 + 1 / (Q * lengthAt a)
  else 0

private def hatBubble (a c j : ℕ) : ℚ :=
  if a = c then (if j = 2 then -lengthAt c / 2 else if j = 3 then lengthAt c / 6 else 0)
  else if a = c + 1 then
    (if j = 2 then -lengthAt c / 2 else if j = 3 then -lengthAt c / 6 else 0)
  else 0

private def bubbleEntry (Q c j j' : ℕ) : ℚ :=
  if j = j' then
    lengthAt c * (1 / (2 * j + 1) + 1 / (2 * j - 3)) - 4 * (2 * j - 1) / (Q * lengthAt c)
  else if j' = j + 2 then -lengthAt c / (2 * j + 1)
  else 0

private def entry (p Q i k : ℕ) : ℚ :=
  if k < 4 then hatEntry Q i k
  else if i < 4 then hatBubble i ((k - 4) / (p - 1)) ((k - 4) % (p - 1) + 2)
  else if (i - 4) / (p - 1) = (k - 4) / (p - 1) then
    bubbleEntry Q ((i - 4) / (p - 1)) ((i - 4) % (p - 1) + 2) ((k - 4) % (p - 1) + 2)
  else 0

/-- The hat and bubble matrix of degree `p ≥ 1`, dimension `3 p + 1`. -/
def xForm (p Q : ℕ) (_ : 0 < p) : Matrix (Fin (3 * p + 1)) (Fin (3 * p + 1)) ℚ :=
  fun i k => entry p Q (min i k) (max i k)

theorem xForm_symm (p Q : ℕ) (hp : 0 < p) (i k : Fin (3 * p + 1)) :
    xForm p Q hp i k = xForm p Q hp k i := by
  simp only [xForm, min_comm (i : ℕ), max_comm (i : ℕ)]

/-- Decoding a bubble coordinate `4 + c (p - 1) + o` with `o < p - 1`: cell `c`, offset `o`. -/
theorem bubble_decode {p c o : ℕ} (ho : o < p - 1) :
    (4 + c * (p - 1) + o - 4) / (p - 1) = c ∧ (4 + c * (p - 1) + o - 4) % (p - 1) = o := by
  have hp1 : 0 < p - 1 := by omega
  have h : 4 + c * (p - 1) + o - 4 = (p - 1) * c + o := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm]
  rw [h, Nat.mul_add_div hp1, Nat.div_eq_of_lt ho, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt ho]
  exact ⟨rfl, rfl⟩

private theorem entry_bubbles {p Q i k c c' o o' : ℕ} (hi : i = 4 + c * (p - 1) + o)
    (hk : k = 4 + c' * (p - 1) + o') (ho : o < p - 1) (ho' : o' < p - 1)
    (h : c ≠ c' ∨ (o ≠ o' ∧ o' ≠ o + 2 ∧ o ≠ o' + 2)) : entry p Q i k = 0 := by
  obtain ⟨d1, m1⟩ := bubble_decode (c := c) ho
  obtain ⟨d2, m2⟩ := bubble_decode (c := c') ho'
  unfold entry
  rw [if_neg (by omega), if_neg (by omega), hi, hk, d1, d2, m1, m2]
  split_ifs with hc
  · unfold bubbleEntry
    rw [if_neg (by omega), if_neg (by omega)]
  · rfl

/-- Bubbles in different cells, or in one cell with offsets differing by neither `0` nor `2`, have
a zero entry of `xForm`. -/
theorem xForm_bubbles_zero {p Q : ℕ} {hp : 0 < p} (i k : Fin (3 * p + 1)) {c c' o o' : ℕ}
    (hi : (i : ℕ) = 4 + c * (p - 1) + o) (hk : (k : ℕ) = 4 + c' * (p - 1) + o') (ho : o < p - 1)
    (ho' : o' < p - 1) (h : c ≠ c' ∨ (o ≠ o' ∧ o' ≠ o + 2 ∧ o ≠ o' + 2)) :
    xForm p Q hp i k = 0 := by
  rcases le_total (i : ℕ) k with hle | hle
  · simp only [xForm]
    rw [min_eq_left hle, max_eq_right hle]
    exact entry_bubbles hi hk ho ho' h
  · simp only [xForm]
    rw [min_eq_right hle, max_eq_left hle]
    refine entry_bubbles hk hi ho' ho ?_
    rcases h with h | ⟨h1, h2, h3⟩
    · exact Or.inl (Ne.symm h)
    · exact Or.inr ⟨Ne.symm h1, h3, h2⟩

/-- A hat and a bubble have a zero entry of `xForm` when the bubble offset is at least `2` or the
hat is not an endpoint of the bubble's cell. -/
theorem xForm_hat_bubble_zero {p Q : ℕ} {hp : 0 < p} (h k : Fin (3 * p + 1)) {c o : ℕ}
    (hh : (h : ℕ) < 4) (hk : (k : ℕ) = 4 + c * (p - 1) + o) (ho : o < p - 1)
    (hz : 2 ≤ o ∨ ((h : ℕ) ≠ c ∧ (h : ℕ) ≠ c + 1)) : xForm p Q hp h k = 0 := by
  have hle : (h : ℕ) ≤ k := by omega
  simp only [xForm]
  rw [min_eq_left hle, max_eq_right hle]
  obtain ⟨d, m⟩ := bubble_decode (c := c) ho
  unfold entry
  rw [if_neg (by omega), if_pos hh, hk, d, m]
  unfold hatBubble
  rcases hz with hz | ⟨h1, h2⟩
  · split_ifs <;> first | rfl | (exfalso; omega)
  · rw [if_neg h1, if_neg h2]

/-- Hats two or more apart have a zero entry of `xForm`. -/
theorem xForm_hats_zero {p Q : ℕ} {hp : 0 < p} (h h' : Fin (3 * p + 1)) (hh : (h : ℕ) < 4)
    (hh' : (h' : ℕ) < 4) (hd : (h : ℕ) + 2 ≤ h' ∨ (h' : ℕ) + 2 ≤ h) : xForm p Q hp h h' = 0 := by
  rcases le_total (h : ℕ) h' with hle | hle
  · simp only [xForm]
    rw [min_eq_left hle, max_eq_right hle]
    unfold entry hatEntry
    rw [if_pos hh', if_neg (by omega), if_neg (by omega)]
  · simp only [xForm]
    rw [min_eq_right hle, max_eq_left hle]
    unfold entry hatEntry
    rw [if_pos hh, if_neg (by omega), if_neg (by omega)]

/-- For `2 ≤ p`, the hats `0`, `1` and the degree-two bubble `4` of cell `0` are pairwise coupled
in `xForm` (entries `1/6 + 1/Q`, `-1/2`, `-1/2`): a triangle in its sparsity graph. -/
theorem xForm_triangle {p Q : ℕ} (hp : 2 ≤ p) :
    xForm p Q (by omega) ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 ∧
      xForm p Q (by omega) ⟨0, by omega⟩ ⟨4, by omega⟩ ≠ 0 ∧
      xForm p Q (by omega) ⟨1, by omega⟩ ⟨4, by omega⟩ ≠ 0 := by
  simp only [xForm, entry, hatEntry, hatBubble, lengthAt]
  norm_num
  positivity

/-- Bubbles of offsets `o` and `o + 2 < p - 1` in one cell have a nonzero entry of `xForm`
(`-h/(2 o + 5)`, `h` the cell length). -/
theorem xForm_bubble_step_ne_zero {p Q : ℕ} {hp : 0 < p} (i k : Fin (3 * p + 1)) {c o : ℕ}
    (hi : (i : ℕ) = 4 + c * (p - 1) + o) (hk : (k : ℕ) = 4 + c * (p - 1) + (o + 2))
    (ho : o + 2 < p - 1) : xForm p Q hp i k ≠ 0 := by
  have hle : (i : ℕ) ≤ k := by omega
  simp only [xForm]
  rw [min_eq_left hle, max_eq_right hle]
  obtain ⟨d1, m1⟩ := bubble_decode (c := c) (show o < p - 1 by omega)
  obtain ⟨d2, m2⟩ := bubble_decode (c := c) ho
  unfold entry
  rw [if_neg (by omega), if_neg (by omega), hi, hk, d1, d2, m1, m2, if_pos rfl]
  unfold bubbleEntry
  rw [if_neg (by omega), if_pos (by omega)]
  have hl : lengthAt c ≠ 0 := by
    unfold lengthAt
    split_ifs <;> norm_num
  exact div_ne_zero (neg_ne_zero.mpr hl) (by positivity)

/-- Coordinate scale: `1` on the hats, `(2j-3)(2j+1)` on the bubble of degree `j`. -/
def scale (p : ℕ) (i : Fin (3 * p + 1)) : ℤ :=
  if (i : ℕ) < 4 then 1
  else (2 * (((i - 4) % (p - 1) + 2 : ℕ) : ℤ) - 3) * (2 * (((i - 4) % (p - 1) + 2 : ℕ) : ℤ) + 1)

theorem scale_ne_zero (p : ℕ) (i : Fin (3 * p + 1)) : scale p i ≠ 0 := by
  unfold scale
  split_ifs
  · exact one_ne_zero
  · apply mul_ne_zero <;> omega

/-- The scaled entry `12 Q d_i d_k (xForm p Q hp) i k`. -/
def scaledEntry (p Q : ℕ) (hp : 0 < p) (i k : Fin (3 * p + 1)) : ℚ :=
  12 * Q * scale p i * scale p k * xForm p Q hp i k

/-- The integer matrix read from the numerators of the scaled entries. -/
def xScaled (p Q : ℕ) (hp : 0 < p) : Matrix (Fin (3 * p + 1)) (Fin (3 * p + 1)) ℤ :=
  fun i k => (scaledEntry p Q hp i k).num

theorem xScaled_symm (p Q : ℕ) (hp : 0 < p) (i k : Fin (3 * p + 1)) :
    xScaled p Q hp i k = xScaled p Q hp k i := by
  simp only [xScaled, scaledEntry, xForm_symm p Q hp i k]
  ring_nf

/-- If every scaled entry has denominator one and `0 < Q`, the form of `xForm p Q hp` cast to
`ℝ` is equivalent to the form of `xScaled p Q hp` cast to `ℝ`. -/
theorem xForm_equivalent {p Q : ℕ} {hp : 0 < p} (hQ : 0 < Q)
    (hden : ∀ i k, (scaledEntry p Q hp i k).den = 1) :
    QuadraticMap.Equivalent ((xForm p Q hp).map ((↑) : ℚ → ℝ)).toQuadraticForm'
      ((xScaled p Q hp).map ((↑) : ℤ → ℝ)).toQuadraticForm' := by
  have hentry : ∀ i k, ((xScaled p Q hp i k : ℤ) : ℝ) =
      12 * Q * scale p i * scale p k * (xForm p Q hp i k : ℝ) := fun i k => by
    have h := Rat.coe_int_num_of_den_eq_one (hden i k)
    have h' : ((xScaled p Q hp i k : ℚ) : ℝ) = ((scaledEntry p Q hp i k : ℚ) : ℝ) := by
      rw [xScaled, h]
    rw [Rat.cast_intCast] at h'
    rw [h', scaledEntry]
    push_cast
    ring
  have hd : ∀ i, (scale p i : ℝ) ≠ 0 := fun i => by exact_mod_cast scale_ne_zero p i
  let e : (Fin (3 * p + 1) → ℝ) ≃ₗ[ℝ] (Fin (3 * p + 1) → ℝ) :=
    LinearEquiv.piCongrRight fun i =>
      LinearEquiv.smulOfNeZero ℝ ℝ (scale p i : ℝ)⁻¹ (inv_ne_zero (hd i))
  have hq : (0 : ℝ) < 12 * Q := by positivity
  refine equivalent_of_scaled hq e fun x => ?_
  rw [matrixForm_apply]
  simp only [dotProduct, mulVec, map_apply, hentry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [e, LinearEquiv.piCongrRight_apply, LinearEquiv.smulOfNeZero_apply, smul_eq_mul]
  field_simp
  rw [mul_assoc _ (scale p i : ℝ), mul_div_cancel_right₀ _ (mul_ne_zero (hd i) (hd k))]

end OneDim

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
