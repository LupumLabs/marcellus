import Max.Arithmetic.DyadicJetSlowPolynomial

/-! §4. Factor the full binomial determinant through evaluation
of a smaller integral polynomial family at the moving half arguments. -/

namespace Max.Arithmetic.DyadicJetSlow

open Matrix Finset DyadicJetIntegral

set_option autoImplicit false

noncomputable section

variable {m r n : ℕ}

theorem choose_det (v : Fin n → ℚ) :
    (Matrix.of fun i j : Fin n => Ring.choose (v i) j.val).det =
      (vandermonde v).det / ∏ j : Fin n, (j.val.factorial : ℚ) := by
  rw [eq_div_iff (prod_ne_zero_iff.mpr fun j _ =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm, ← det_mul_row,
    det_eval_matrixOfPolynomials_eq_det_vandermonde v (fun j => descPochhammer ℚ j.val)
      (fun _ => descPochhammer_natDegree _ _) (fun _ => monic_descPochhammer _ _)]
  congr 1
  ext i j
  simp only [of_apply, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval,
    descPochhammer_eval_eq_ascPochhammer]

private lemma pairs (v : Fin n → ℚ) :
    (vandermonde v).det = ∏ i, ∏ j, if i < j then v j - v i else 1 := by
  rw [det_vandermonde]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter]
  congr 1
  ext
  simp

private lemma split (v : Fin m → ℚ) (w : Fin r → ℚ) :
    (vandermonde (Fin.append v w)).det =
      (vandermonde v).det * (∏ j, ∏ i, (w j - v i)) * (vandermonde w).det := by
  have lt (i : Fin m) (j : Fin r) : i.castAdd r < j.natAdd m := by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have ll (i j : Fin m) : i.castAdd r < j.castAdd r ↔ i < j := Iff.rfl
  have gt (i : Fin m) (j : Fin r) := not_lt.mpr (lt i j).le
  simp only [pairs, Fin.prod_univ_add, Fin.append_left, Fin.append_right, lt, gt,
    if_true, if_false, Fin.natAdd_lt_natAdd_iff, ll, prod_const_one,
    mul_one, prod_mul_distrib]
  rw [prod_comm (f := fun i j => w j - v i), mul_assoc]

/-- Coefficient vector in ascending degree, truncated before degree n. -/
def jet (n : ℕ) (f : PowerSeries ℚ) : Fin n → ℚ := fun j => PowerSeries.coeff j.val f

open PowerSeries in
def half (y : R) : PowerSeries ℚ := binomialSeries ℚ ((y : ℚ) + 1/2)

/-- Store the selected columns as rows. Only the moving rows carry the multiplier. -/
def grid (x : Fin m → R) (a : Fin r → Fin (m+r) → ℚ) : Matrix (Fin (m+r)) (Fin (m+r)) ℚ :=
  Matrix.of (Fin.append (fun i => jet (m+r) (PowerSeries.binomialSeries ℚ (x i : ℚ))) a)

def matrix (x : Fin m → R) (y : Fin r → R) (s : PowerSeries ℚ) :=
  grid x (fun i => jet (m+r) (s * half (y i)))

open Polynomial

/-- Clearing one factor of two per mixed pair makes this polynomial
congruent to 1 modulo 2. -/
def mixed (x : Fin m → R) : R[X] := ∏ i, (1 + 2 * (X - C (x i)))

def family (x : Fin m → R) (j : Fin r) : R[X] := mixed x * X ^ j.val

theorem family_congr (x : Fin m → R) (j : Fin r) : 2 ∣ family x j - X ^ j.val := by
  suffices ∀ s : Finset (Fin m), (2 : R[X]) ∣ (∏ i ∈ s, (1 + 2 * (X - C (x i)))) - 1 by
    rw [family, ← sub_one_mul]
    exact dvd_mul_of_dvd_left (this _) _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, add_mul, one_mul, add_sub_right_comm]
    exact dvd_add ih (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

def ev (p : Fin r → R[X]) (y : R) : Fin r → ℚ := fun j => ((p j).eval y : R)

private lemma ev_det (x : Fin m → R) (y : Fin r → R) :
    (Matrix.of fun i => ev (family x) (y i)).det =
      ((2 : ℚ)^m)^r * (∏ j, ∏ i, ((y j : ℚ) + 1/2 - (x i : ℚ))) *
        (vandermonde fun j => (y j : ℚ) + 1/2).det := by
  let v (j : Fin r) := (2 : ℚ)^m * ∏ i, ((y j : ℚ) + 1/2 - (x i : ℚ))
  have h (j : Fin r) : ↑((mixed x).eval (y j) : R) = v j := by
    simp [mixed, eval_prod, show ((2 : R) : ℚ) = 2 by rfl]
    rw [show v j = ∏ i, (2 * ((y j : ℚ) + 1/2 - (x i : ℚ))) by
      simp [v, prod_mul_distrib]]
    exact prod_congr rfl fun i _ => by ring
  have e : (Matrix.of fun i => ev (family x) (y i)) =
      Matrix.of fun i j => v i * vandermonde (fun j => (y j : ℚ)) i j := by
    ext i j
    simp only [ev, family, of_apply, eval_mul, eval_pow, eval_X, Subring.coe_mul,
      Subring.coe_pow, h, vandermonde_apply]
  rw [e, det_mul_column, det_vandermonde_add]
  simp [v, prod_mul_distrib]

def factor (x : Fin m → R) (r : ℕ) : ℚ :=
  (vandermonde fun i => (x i : ℚ)).det /
    ((∏ j : Fin (m+r), (j.val.factorial : ℚ)) * ((2 : ℚ)^m)^r)

theorem base (x : Fin m → R) (y : Fin r → R) :
    (grid x (fun i => jet (m+r) (half (y i)))).det =
      factor x r * (Matrix.of fun i => ev (family x) (y i)).det := by
  let v := Fin.append (fun i => (x i : ℚ)) (fun j => (y j : ℚ) + 1/2)
  have e : grid x (fun i => jet (m+r) (half (y i))) =
      Matrix.of fun i j : Fin (m+r) => Ring.choose (v i) j.val := by
    ext i j
    cases i using Fin.addCases <;> simp [grid, v, jet, half, -PowerSeries.binomialSeries_add]
  rw [e, choose_det, ev_det, factor]
  unfold v
  rw [split]
  have hp : (∏ j : Fin (m+r), (j.val.factorial : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  simp only [mul_comm, mul_left_comm, mul_assoc]

end
end Max.Arithmetic.DyadicJetSlow
