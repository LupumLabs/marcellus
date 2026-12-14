import Max.Arithmetic.DyadicEvaluation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation

/-!. Integer row certificates for the normalized slopes at the target depths. -/

namespace Max.Arithmetic.DyadicThresholdCertificates

open DyadicEvaluation InterpolationJetRank

set_option autoImplicit false

/-- Parameter `D` is the perturbation depth minus three. Index `D` denotes zero slope. -/
def slope (D : ℕ) (d : Fin (D + 1)) : ℤ := if d.val = D then 1 else 9 ^ (2 ^ d.val)

/-- The shared perturbation has depth `D + 3`. -/
def perturbation (D : ℕ) : ℤ := 9 ^ (2 ^ D : ℕ)

-- Each certificate uses a convenient row order. Transfer the conclusion to any complete order.
private theorem of_certificate {n K L N : ℕ} (g U : ℤ) (order : Fin n → Row K L)
    (ho : Function.Bijective order) (H : Matrix (Fin n) (Fin n) ℤ) (e : Fin n → ℕ)
    (hl : ∀ i j, i < j → H i j = 0) (hd : ∀ i, H i i = 1) (he : N ≤ ∑ i, e i)
    (hbox : ∀ (i : Fin n) (x : Fin (K * L)) (y : Fin K) (z : Fin L),
      (2 : ℤ) ^ e i ∣ ∑ r, H i r * entry g U x y z (order r))
    (rows : Fin n → Row K L) (hr : Function.Bijective rows) (x y z : Fin n → ℕ) :
    (2 : ℤ) ^ N ∣ (Matrix.of fun i j => entry g U (x j) (y j) (z j) (rows i)).det := by
  have hdet : H.det = 1 := by
    rw [Matrix.det_of_lowerTriangular _ (fun i j h => hl i j h)]
    simp [hd]
  have h := pow_dvd_det_of_box g U order H e (by rw [hdet]; exact odd_one) hbox x y z
  let σ := (Equiv.ofBijective rows hr).trans (Equiv.ofBijective order ho).symm
  let A := Matrix.of fun i j => entry g U (x j) (y j) (z j) (order i)
  have ha : (Matrix.of fun i j => entry g U (x j) (y j) (z j) (rows i)) = A.submatrix σ id := by
    ext i j
    have hi : order (σ i) = rows i := (Equiv.ofBijective order ho).apply_symm_apply (rows i)
    simp only [A, Matrix.submatrix_apply, Matrix.of_apply, id_eq, hi]
  rw [ha, Matrix.det_permute]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow (2 : ℤ) he).trans h) _

-- Checking the sparse dot product avoids expanding every zero entry of the row transform.
private def weights {n : ℕ} : List (Fin n × ℤ) → Fin n → ℤ
  | [], _ => 0
  | (i, c) :: rest, j => (if i = j then c else 0) + weights rest j

private theorem weights_apply {n : ℕ} (l : List (Fin n × ℤ)) (v : Fin n → ℤ) :
    ∑ j, weights l j * v j = (l.map fun p => p.2 * v p.1).sum := by
  induction l with
  | nil => simp [weights]
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    simp only [weights, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    simp [ite_mul]

private def order9 : Fin 9 → Row 2 3 :=
  ![row 0 0 0, row 1 0 0, row 1 0 1, row 1 0 2, row 0 0 1, row 0 0 2,
    row 0 1 0, row 0 1 1, row 0 1 2]

private def exponents9 (d : Fin 9) : Fin 9 → ℕ :=
  if d.val < 2 then ![0, 0, 4, 7, 11, 13, 0, 3, 7]
  else ![0, 0, 5, 10, 5, 10, 0, 5, 10]

-- The first two slopes use the block certificates, with rows reordered for unit diagonal.
-- At base depth at least five it suffices to replace Y and Y² by Y - 1 and (Y - 1)².
private def combinations9 (d : Fin 9) : Fin 9 → List (Fin 9 × ℤ) :=
  let c (a b t : ℤ) := if d.val = 0 then a else if d.val = 1 then b else t
  ![[(0, 1)],
    [(1, 1)],
    [(1, c 7 15 (-1)), (2, 1)],
    [(1, c 89 497 1), (2, c 38 14 (-2)), (3, 1)],
    [(0, -1), (1, c 1498 1492 0), (2, c 1584 1184 0), (3, c 1550 444 0), (4, 1)],
    [(0, c 2049 26625 1), (1, c 8020 4200 0), (2, c 6592 14080 0), (3, c 3820 14488 0),
      (4, c 6142 6142 (-2)), (5, 1)],
    [(6, 1)],
    [(6, c 7 15 (-1)), (7, 1)],
    [(6, c 9 81 1), (7, c 118 430 (-2)), (8, 1)]]

private def transform9 (d : Fin 9) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i => weights (combinations9 d i)

private theorem box9 : ∀ (d : Fin 9) (i : Fin 9) (x : Fin 6) (y : Fin 2) (z : Fin 3),
    (2 : ℤ) ^ exponents9 d i ∣ ∑ r,
      transform9 d i r * entry (slope 8 d) (perturbation 8) x y z (order9 r) := by
  simp only [transform9, Matrix.of_apply, weights_apply]
  decide +kernel

/-- The inherited nine-row target at depth eleven, including the zero slope. -/
theorem nine (d : Fin 9) (rows : Fin 9 → Row 2 3) (hr : Function.Bijective rows)
    (x y z : Fin 9 → ℕ) :
    (2 : ℤ) ^ 45 ∣ (Matrix.of fun i j =>
      entry (slope 8 d) (perturbation 8) (x j) (y j) (z j) (rows i)).det := by
  have ho : Function.Bijective order9 := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor <;> decide +kernel
  have hl : ∀ d i j, i < j → transform9 d i j = 0 := by decide +kernel
  have hd : ∀ d i, transform9 d i i = 1 := by decide +kernel
  have hs : ∀ d, 45 ≤ ∑ i, exponents9 d i := by decide +kernel
  exact of_certificate _ _ order9 ho (transform9 d) (exponents9 d) (hl d) (hd d)
    (hs d) (box9 d) rows hr x y z

private def order18 : Fin 18 → Row 3 3 :=
  ![row 0 0 0, row 1 0 0, row 2 0 0, row 2 0 1, row 2 0 2, row 1 0 1,
    row 0 0 1, row 1 0 2, row 0 0 2, row 0 1 0, row 1 1 0, row 1 1 1,
    row 1 1 2, row 0 1 1, row 0 1 2, row 0 2 0, row 0 2 1, row 0 2 2]

private def exponents18 (d : Fin 13) : Fin 18 → ℕ :=
  if d.val = 0 then ![0, 0, 1, 4, 9, 12, 15, 16, 18, 0, 0, 4, 7, 12, 16, 1, 4, 8]
  else if d.val < 4 then ![0, 0, 1, 1, 7, 13, 15, 15, 18, 0, 0, 3, 7, 15, 16, 1, 5, 10]
  else ![0, 0, 1, 7, 14, 7, 7, 14, 14, 0, 0, 7, 14, 7, 14, 0, 7, 14]

-- For d = 1, 2, 3, scale the d = 1 coefficients by the change x ↦ q x.
-- The last three shallow rows include the factor y² - y. For d ≥ 4 use powers of Y - 1
-- and the even row x² + x to obtain the extra bit.
private def combinations18 (d : Fin 13) : Fin 18 → List (Fin 18 × ℤ) :=
  let q : ℤ := 2 ^ (d.val - 1)
  let c (a b t : ℤ) := if d.val = 0 then a else if d.val < 4 then b else t
  ![[(0, 1)],
    [(1, 1)],
    [(1, 1), (2, 1)],
    [(2, c 7 15 (-1)), (3, 1)],
    [(1, c 128 (512 / q) 0), (2, c 241 225 1), (3, c 462 542 (-2)), (4, 1)],
    [(1, c 4095 32767 (-1)), (2, c 634 (31828 * q) 0), (3, c 2800 (18336 * q) 0),
      (4, c 1198 (22588 * q) 0), (5, 1)],
    [(0, c 32767 32767 (-1)), (1, c 7176 (23600 * q) 0), (2, c 6008 (5472 * q ^ 2) 0),
      (3, c 9584 (3520 * q ^ 2) 0), (4, c 17272 (6240 * q ^ 2) 0), (5, c 4624 0 0), (6, 1)],
    [(1, c 13407 100433 1), (2, c 40264 (51496 * q) 0), (3, c 48160 (85760 * q) 0),
      (4, c 22984 (71896 * q) 0), (5, c 52128 30638 (-2)), (7, 1)],
    [(0, c 163841 1998849 1), (1, c 25208 (13997328 * q) 0), (2, c 159184 (4686912 * q ^ 2) 0),
      (3, c 81696 (8660096 * q ^ 2) 0), (4, c 61776 (14590016 * q ^ 2) 0),
      (5, c 197728 (12536192 * q) 0), (6, c 98302 14778366 (-2)),
      (7, c 170280 (3350896 * q) 0), (8, 1)],
    [(9, 1)],
    [(10, 1)],
    [(10, c 7 15 (-1)), (11, 1)],
    [(10, c 89 497 1), (11, c 38 14 (-2)), (12, 1)],
    [(9, c 4095 32767 (-1)), (10, c 3546 (26068 * q) 0), (11, c 1584 (17568 * q) 0),
      (12, c 1550 (29116 * q) 0), (13, 1)],
    [(9, c 13375 32769 1), (10, c 60552 (77928 * q) 0), (11, c 6688 (79616 * q) 0),
      (12, c 61320 (6296 * q) 0), (13, c 52160 98302 (-2)), (14, 1)],
    [(9, c (-1) (-1) 0), (15, 1)],
    [(9, c (-7) (-15) 0), (13, c (-1) (-1) 0), (15, c 7 15 (-1)), (16, 1)],
    [(9, c (-9) (-81) 0), (13, c (-118) (-430) 0), (14, c (-1) (-1) 0), (15, c 9 81 1),
      (16, c 118 430 (-2)), (17, 1)]]

private def transform18 (d : Fin 13) : Matrix (Fin 18) (Fin 18) ℤ :=
  Matrix.of fun i => weights (combinations18 d i)

private theorem box18 : ∀ (d : Fin 13) (i : Fin 18) (x : Fin 9) (y : Fin 3) (z : Fin 3),
    (2 : ℤ) ^ exponents18 d i ∣ ∑ r,
      transform18 d i r * entry (slope 12 d) (perturbation 12) x y z (order18 r) := by
  simp only [transform18, Matrix.of_apply, weights_apply]
  decide +kernel

/-- One bit above the inherited eighteen-row target at depth fifteen, including the zero slope. -/
theorem eighteen (d : Fin 13) (rows : Fin 18 → Row 3 3) (hr : Function.Bijective rows)
    (x y z : Fin 18 → ℕ) :
    (2 : ℤ) ^ 127 ∣ (Matrix.of fun i j =>
      entry (slope 12 d) (perturbation 12) (x j) (y j) (z j) (rows i)).det := by
  have ho : Function.Bijective order18 := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor <;> decide +kernel
  have hl : ∀ d i j, i < j → transform18 d i j = 0 := by decide +kernel
  have hd : ∀ d i, transform18 d i i = 1 := by decide +kernel
  have hs : ∀ d, 127 ≤ ∑ i, exponents18 d i := by decide +kernel
  exact of_certificate _ _ order18 ho (transform18 d) (exponents18 d) (hl d) (hd d)
    (hs d) (box18 d) rows hr x y z

end Max.Arithmetic.DyadicThresholdCertificates
