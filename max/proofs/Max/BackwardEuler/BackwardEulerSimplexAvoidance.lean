import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite endpoint-grid avoidance for sparse monomial curves -/

namespace Max.LossRelative

open scoped BigOperators InnerProductSpace Matrix

set_option autoImplicit false
noncomputable section

/-- The lower endpoint of the window for degrees bounded by `D`. -/
def endpointWindowStart (D : ℕ) : ℝ := 1 - 1 / (2 * (D : ℝ))

private def powerEvalMatrix {n : ℕ} (d : Fin n → ℕ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => x i ^ d j

/-- One row per sample, with the constant monomial in the first column. -/
def endpointEvalMatrix {m : ℕ} (degree : Fin m → ℕ) (x : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  powerEvalMatrix (Fin.cons 0 degree) x

/-- The required determinant lower bound for samples at spacing at least `h`. -/
def endpointGridDetLowerBound (m : ℕ) (h : ℝ) : ℝ := h ^ (m * (m + 1) / 2) / 2 ^ m

/-- The clearance threshold for the endpoint-grid counting argument. -/
def endpointGridClearance (m : ℕ) (h : ℝ) : ℝ :=
  h ^ (m * (m + 1) / 2) / (2 ^ (m + 1) * ((m : ℝ) + 1) ^ 2 * m.factorial)

theorem endpointGridClearance_pos {m : ℕ} {h : ℝ} (hh : 0 < h) :
    0 < endpointGridClearance m h := by
  unfold endpointGridClearance
  positivity

/-- A spacing at most one gives a clearance at most one. -/
theorem endpointGridClearance_le_one {m : ℕ} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    endpointGridClearance m h ≤ 1 := by
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hf : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hden : (1 : ℝ) ≤ 2 ^ (m + 1) * ((m : ℝ) + 1) ^ 2 * m.factorial :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm)) hf
  unfold endpointGridClearance
  exact (div_le_iff₀ (zero_lt_one.trans_le hden)).2
    (by simpa only [one_mul] using (pow_le_one₀ hh0 hh1).trans hden)

/-- The sparse alternant estimate needed by finite avoidance. The degree order and bound
enter the algebraic proof of this property. Samples are presented in increasing order. -/
def EndpointAlternantBound {m : ℕ} (degree : Fin m → ℕ) (D : ℕ) : Prop :=
  ∀ (h : ℝ) (x : Fin (m + 1) → ℝ), 0 < h →
    (∀ i, x i ∈ Set.Icc (endpointWindowStart D) 1) →
    (∀ i j, i < j → h ≤ x j - x i) →
    endpointGridDetLowerBound m h ≤ |(endpointEvalMatrix degree x).det|

theorem half_le_endpointWindowStart {D : ℕ} (hD : 0 < D) :
    (1 / 2 : ℝ) ≤ endpointWindowStart D := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdiv : 1 / (2 * (D : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold endpointWindowStart
  linarith

/-- Bernoulli's inequality on the endpoint window. -/
theorem half_le_endpointWindowStart_pow {D : ℕ} (hD : 0 < D) :
    (1 / 2 : ℝ) ≤ endpointWindowStart D ^ D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h := one_add_mul_sub_le_pow
    (show (-1 : ℝ) ≤ endpointWindowStart D from by linarith [half_le_endpointWindowStart hD]) D
  calc
    (1 / 2 : ℝ) = 1 + (D : ℝ) * (endpointWindowStart D - 1) := by
      unfold endpointWindowStart
      field_simp [ne_of_gt hD']
      ring
    _ ≤ _ := h

/-- A common lower bound on a power whose degree is at most `m * D`. -/
theorem endpointWindowStart_pow_lower {m D k : ℕ} (hD : 0 < D) (hk : k ≤ m * D) :
    (1 / 2 : ℝ) ^ m ≤ endpointWindowStart D ^ k := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hnonneg : 0 ≤ endpointWindowStart D := by linarith [half_le_endpointWindowStart hD]
  have hle : endpointWindowStart D ≤ 1 := sub_le_self _ (by positivity)
  calc
    (1 / 2 : ℝ) ^ m ≤ (endpointWindowStart D ^ D) ^ m :=
      pow_le_pow_left₀ (by norm_num) (half_le_endpointWindowStart_pow hD) _
    _ = endpointWindowStart D ^ (m * D) := by rw [← pow_mul, Nat.mul_comm D m]
    _ ≤ _ := pow_le_pow_of_le_one hnonneg hle hk

private theorem det_vandermonde_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    0 ≤ (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
    sub_nonneg.mpr (hx (Finset.mem_Ioi.mp hj)).le

private theorem det_vandermonde_succ {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (Matrix.vandermonde x).det =
      (∏ i : Fin n, (x i.succ - x 0)) * (Matrix.vandermonde fun i : Fin n => x i.succ).det := by
  simp only [Matrix.det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]

/-- Interlacing exponents arise by subtracting multiples of the preceding columns and
expanding the resulting geometric sums in the determinant. Keeping one summand gives
a lower bound by the ordinary Vandermonde determinant times a power of the window start. -/
private theorem det_powerEvalMatrix_ge {n : ℕ} (d : Fin n → ℕ) (x : Fin n → ℝ)
    (hd : StrictMono d) (hx : StrictMono x) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsx : ∀ i, s ≤ x i) :
    s ^ (∑ i, d i) * (Matrix.vandermonde x).det ≤ (powerEvalMatrix d x).det := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let t := x 0
    let xs (i : Fin n) := x i.succ
    have ht : 0 ≤ t := hs0.trans (hsx 0)
    have hxs : StrictMono xs := fun _ _ hij => hx (Fin.succ_lt_succ_iff.mpr hij)
    have hadj (j : Fin n) : d j.castSucc < d j.succ := hd (Fin.castSucc_lt_succ_iff.mpr le_rfl)
    let choices (j : Fin n) := Finset.Ico (d j.castSucc) (d j.succ)
    let term (j : Fin n) (k : ℕ) (i : Fin n) := t ^ (d j.succ - 1 - k) * xs i ^ k
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i =>
      Fin.cons (x i ^ d 0) (fun j => x i ^ d j.succ - t ^ (d j.succ - d j.castSucc) * x i ^ d j.castSucc)
    let C : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑ k ∈ choices j, term j k i
    have hAB : (powerEvalMatrix d x).det = B.det := by
      apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun j => t ^ (d j.succ - d j.castSucc))
      · intro i
        rfl
      · intro i j
        simp only [powerEvalMatrix, B, Fin.cons_succ, sub_add_cancel]
    have hBzero (j : Fin n) : B 0 j.succ = 0 := by
      change t ^ d j.succ - t ^ (d j.succ - d j.castSucc) * t ^ d j.castSucc = 0
      rw [← pow_add, Nat.sub_add_cancel (hadj j).le, sub_self]
    have hminor : B.submatrix Fin.succ Fin.succ = Matrix.of fun i j => (xs i - t) * C i j := by
      ext i j
      change xs i ^ d j.succ - t ^ (d j.succ - d j.castSucc) * xs i ^ d j.castSucc =
        (xs i - t) * ∑ k ∈ Finset.Ico (d j.castSucc) (d j.succ), t ^ (d j.succ - 1 - k) * xs i ^ k
      rw [← (Commute.all (xs i) t).geom_sum₂_Ico_mul (hadj j).le, mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hdet : (powerEvalMatrix d x).det = t ^ d 0 * ((∏ i, (xs i - t)) * C.det) := by
      rw [hAB, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hBzero, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, hminor, Matrix.det_mul_column]
      rfl
    have hCexpand : C.det = ∑ k ∈ Fintype.piFinset choices,
        (∏ j, t ^ (d j.succ - 1 - k j)) * (powerEvalMatrix k xs).det := by
      rw [← Matrix.det_transpose C]
      have hrows : Cᵀ = fun j => ∑ k ∈ choices j, term j k := by
        ext j i
        simp only [Matrix.transpose_apply, C, Finset.sum_apply]
      rw [hrows]
      change Matrix.detRowAlternating.toMultilinearMap (fun j => ∑ k ∈ choices j, term j k) = _
      rw [MultilinearMap.map_sum_finset]
      apply Finset.sum_congr rfl
      intro k _
      change (Matrix.of fun j i => t ^ (d j.succ - 1 - k j) * (powerEvalMatrix k xs)ᵀ j i).det = _
      rw [Matrix.det_mul_column, Matrix.det_transpose]
    have hchosen_mono (k : Fin n → ℕ) (hk : k ∈ Fintype.piFinset choices) : StrictMono k := by
      intro i j hij
      have hi := (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk i)).2
      have hj := (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk j)).1
      exact hi.trans_le ((hd.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans hj)
    have hnonneg (k : Fin n → ℕ) (hk : k ∈ Fintype.piFinset choices) :
        0 ≤ (∏ j, t ^ (d j.succ - 1 - k j)) * (powerEvalMatrix k xs).det := by
      have hbound := ih k xs (hchosen_mono k hk) hxs (fun i => hsx i.succ)
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg ht _)
        ((mul_nonneg (pow_nonneg hs0 _) (det_vandermonde_nonneg hxs)).trans hbound)
    let high (j : Fin n) := d j.succ - 1
    have hhigh : high ∈ Fintype.piFinset choices := by
      apply Fintype.mem_piFinset.mpr
      intro j
      apply Finset.mem_Ico.mpr
      have hj := hadj j
      dsimp only [high]
      omega
    have hC : s ^ (∑ j, high j) * (Matrix.vandermonde xs).det ≤ C.det := by
      apply (ih high xs (hchosen_mono high hhigh) hxs (fun i => hsx i.succ)).trans
      rw [hCexpand]
      simpa only [high, Nat.sub_self, pow_zero, Finset.prod_const_one, one_mul] using
        Finset.single_le_sum hnonneg hhigh
    have hgap : 0 ≤ ∏ i, (xs i - t) :=
      Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hx (Fin.succ_pos i)).le
    have hdegree : d 0 + ∑ j, high j ≤ ∑ j, d j := by
      rw [Fin.sum_univ_succ]
      exact Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _) _
    rw [hdet, det_vandermonde_succ]
    calc
      _ ≤ s ^ (d 0 + ∑ j, high j) * ((∏ i, (xs i - t)) * (Matrix.vandermonde xs).det) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs0 hs1 hdegree)
          (mul_nonneg hgap (det_vandermonde_nonneg hxs))
      _ = s ^ d 0 * ((∏ i, (xs i - t)) * (s ^ (∑ j, high j) * (Matrix.vandermonde xs).det)) := by
        rw [pow_add]
        ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hs0 (hsx 0) _)
        (mul_le_mul_of_nonneg_left hC hgap)
        (mul_nonneg hgap (mul_nonneg (pow_nonneg hs0 _) (det_vandermonde_nonneg hxs)))
        (pow_nonneg ht _)

private theorem spacing_pow_le_det_vandermonde {n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (x : Fin n → ℝ) (hgap : ∀ i j, i < j → h ≤ x j - x i) :
    h ^ (∑ i : Fin n, (i : ℕ)) ≤ (Matrix.vandermonde x).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [det_vandermonde_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_add]
    have hfirst : h ^ n ≤ ∏ i : Fin n, (x i.succ - x 0) := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod (s := Finset.univ) (fun (_ : Fin n) _ => hh)
          (fun i _ => hgap 0 i.succ (Fin.succ_pos i))
    rw [mul_comm (h ^ ∑ i : Fin n, (i : ℕ))]
    exact mul_le_mul hfirst (ih _ (fun i j hij => hgap i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)))
      (pow_nonneg hh _) ((pow_nonneg hh _).trans hfirst)

/-- The endpoint determinant is at least `2⁻ᵐ` times the ordinary Vandermonde determinant. -/
theorem endpointEvalMatrix_det_ge_vandermonde {m D : ℕ} {degree : Fin m → ℕ} (hD : 0 < D)
    (positive : ∀ i, 0 < degree i) (ascending : StrictMono degree) (bounded : ∀ i, degree i ≤ D)
    (x : Fin (m + 1) → ℝ) (hmono : StrictMono x)
    (hx : ∀ i, x i ∈ Set.Icc (endpointWindowStart D) 1) :
    (1 / 2 : ℝ) ^ m * (Matrix.vandermonde x).det ≤ (endpointEvalMatrix degree x).det := by
  let d : Fin (m + 1) → ℕ := Fin.cons 0 degree
  have hd : StrictMono d := by
    intro i j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact fun hij => (not_lt_of_ge (Fin.zero_le i) hij).elim
    · refine Fin.cases ?_ (fun i => ?_) i
      · intro _
        exact positive j
      · intro hij
        exact ascending (Fin.succ_lt_succ_iff.mp hij)
  have hsum : (∑ i, d i) ≤ m * D := by
    simp only [d, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add]
    exact (Finset.sum_le_sum fun i _ => bounded i).trans_eq (by simp)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hs0 : 0 ≤ endpointWindowStart D := by linarith [half_le_endpointWindowStart hD]
  have hs1 : endpointWindowStart D ≤ 1 := sub_le_self _ (by positivity)
  calc
    _ ≤ endpointWindowStart D ^ (∑ i, d i) * (Matrix.vandermonde x).det :=
      mul_le_mul_of_nonneg_right (endpointWindowStart_pow_lower hD hsum) (det_vandermonde_nonneg hmono)
    _ ≤ _ := det_powerEvalMatrix_ge d x hd hmono hs0 hs1 (fun i => (hx i).1)

/-- Increasing positive degrees bounded by `D` satisfy the sparse alternant bound. -/
theorem endpointAlternantBound_of_degrees {m D : ℕ} {degree : Fin m → ℕ} (hD : 0 < D)
    (positive : ∀ i, 0 < degree i) (ascending : StrictMono degree) (bounded : ∀ i, degree i ≤ D) :
    EndpointAlternantBound degree D := by
  intro h x hh hx hgap
  have hmono : StrictMono x := fun i j hij => sub_pos.mp (hh.trans_le (hgap i j hij))
  have hvan := spacing_pow_le_det_vandermonde hh.le x hgap
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id, Nat.add_sub_cancel,
    Nat.mul_comm (m + 1) m] at hvan
  calc
    endpointGridDetLowerBound m h = (1 / 2 : ℝ) ^ m * h ^ (m * (m + 1) / 2) := by
      rw [endpointGridDetLowerBound, one_div_pow, div_eq_mul_inv, one_div, mul_comm]
    _ ≤ (1 / 2 : ℝ) ^ m * (Matrix.vandermonde x).det :=
      mul_le_mul_of_nonneg_left hvan (by positivity)
    _ ≤ (endpointEvalMatrix degree x).det :=
      endpointEvalMatrix_det_ge_vandermonde hD positive ascending bounded x hmono hx
    _ ≤ _ := le_abs_self _

/-- If only one column has a smaller entry bound, each Leibniz term contains
exactly one entry from that column. -/
private theorem abs_det_le_factorial_mul_of_column {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) (r : ℝ) (hcol : ∀ i, |A i j| ≤ r)
    (hother : ∀ i k, k ≠ j → |A i k| ≤ 1) :
    |A.det| ≤ (n.factorial : ℝ) * r := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k, A (σ k) k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin n), r := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod,
        ← Finset.mul_prod_erase Finset.univ (fun k => |A (σ k) k|) (Finset.mem_univ j)]
      calc
        _ ≤ |A (σ j) j| * 1 := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
            (fun k hk => hother (σ k) k (Finset.ne_of_mem_erase hk))
        _ ≤ r := by simpa only [mul_one] using hcol (σ j)
    _ = _ := by simp [Fintype.card_perm]

private theorem factorial_mul_endpointGridClearance (m : ℕ) (h : ℝ) :
    ((m + 1).factorial : ℝ) * endpointGridClearance m h =
      endpointGridDetLowerBound m h * (1 / (2 * ((m : ℝ) + 1))) := by
  rw [endpointGridClearance, endpointGridDetLowerBound, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, pow_succ (2 : ℝ) m]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hm, hf]

/-- With the endpoint determinant bound, a unit spatial coefficient vector cannot have
small evaluations at `m + 1` separated samples. The constant coefficient is arbitrary. -/
private theorem not_all_endpointSamples_small {m : ℕ} (degree : Fin m → ℕ)
    (h : ℝ) (hh : 0 < h) (x : Fin (m + 1) → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 1)
    (hdet : endpointGridDetLowerBound m h ≤ |(endpointEvalMatrix degree x).det|)
    (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) (hu : ‖u‖ = 1)
    (hsmall : ∀ j, |c + ∑ i, u i * x j ^ degree i| ≤ endpointGridClearance m h) : False := by
  let A := endpointEvalMatrix degree x
  let coeff : Fin (m + 1) → ℝ := Fin.cons c (fun i => u i)
  let v : Fin (m + 1) → ℝ := fun j => c + ∑ i, u i * x j ^ degree i
  have hentry (i j : Fin (m + 1)) : |A i j| ≤ 1 := by
    change |x i ^ ((Fin.cons 0 degree : Fin (m + 1) → ℕ) j)| ≤ 1
    rw [abs_of_nonneg (pow_nonneg (hx i).1 _)]
    exact pow_le_one₀ (hx i).1 (hx i).2
  have heval : A *ᵥ coeff = v := by
    funext j
    simp only [A, endpointEvalMatrix, powerEvalMatrix, v, coeff, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, pow_zero, one_mul]
    simp only [mul_comm]
  have hcramer (j : Fin (m + 1)) : (A.updateCol j v).det = A.det * coeff j := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, ← heval,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  let bound : ℝ := 1 / (2 * ((m : ℝ) + 1))
  have hL : 0 < endpointGridDetLowerBound m h := by unfold endpointGridDetLowerBound; positivity
  have hcoeff (j : Fin (m + 1)) : |coeff j| ≤ bound := by
    apply (mul_le_mul_iff_right₀ hL).mp
    calc
      _ ≤ |A.det| * |coeff j| := mul_le_mul_of_nonneg_right hdet (abs_nonneg _)
      _ = |(A.updateCol j v).det| := by rw [hcramer, abs_mul]
      _ ≤ ((m + 1).factorial : ℝ) * endpointGridClearance m h :=
        abs_det_le_factorial_mul_of_column _ j _ (fun i => by simpa using hsmall i)
          (fun i k hk => by simpa only [Matrix.updateCol_ne hk] using hentry i k)
      _ = endpointGridDetLowerBound m h * bound := factorial_mul_endpointGridClearance m h
  have hbound : bound ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcoord (i : Fin m) : |u i| ≤ bound := by
    simpa only [coeff, Fin.cons_succ] using hcoeff i.succ
  have hsquares (i : Fin m) : (u i) ^ 2 ≤ bound := by
    rw [← sq_abs, pow_two]
    calc
      |u i| * |u i| ≤ |u i| * 1 :=
        mul_le_mul_of_nonneg_left ((hcoord i).trans hbound) (abs_nonneg _)
      _ ≤ bound := by simpa only [mul_one] using hcoord i
  have hnorm : 1 ≤ (m : ℝ) * bound := by
    calc
      1 = ‖u‖ ^ 2 := by rw [hu, one_pow]
      _ = ∑ i, (u i) ^ 2 := EuclideanSpace.real_norm_sq_eq u
      _ ≤ ∑ _ : Fin m, bound := Finset.sum_le_sum fun i _ => hsquares i
      _ = _ := by simp
  have hnorm' : (m : ℝ) * bound < 1 := by
    dsimp only [bound]
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (not_lt_of_ge hnorm) hnorm'

/-- A spatial unit normal and any constant term have at most `m` small values
on a finite separated grid in the endpoint window. -/
theorem card_small_affineMomentValues_le {m D : ℕ} {degree : Fin m → ℕ}
    (hD : 0 < D) (hAlt : EndpointAlternantBound degree D) {h : ℝ} (hh : 0 < h)
    (grid : Finset ℝ) (hwindow : ∀ x ∈ grid, x ∈ Set.Icc (endpointWindowStart D) 1)
    (hsep : ∀ x ∈ grid, ∀ y ∈ grid, x < y → h ≤ y - x)
    (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) (hu : ‖u‖ = 1) :
    (grid.filter fun x => |c + ∑ i, u i * x ^ degree i| ≤ endpointGridClearance m h).card ≤ m := by
  classical
  by_contra! hcard
  obtain ⟨samples, hsamples, hsize⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)
  let x : Fin (m + 1) → ℝ := samples.orderEmbOfFin hsize
  have hmem (i : Fin (m + 1)) := Finset.mem_filter.mp (hsamples (samples.orderEmbOfFin_mem hsize i))
  have hx (i : Fin (m + 1)) := hwindow (x i) (hmem i).1
  have hspacing (i j : Fin (m + 1)) (hij : i < j) : h ≤ x j - x i :=
    hsep _ (hmem i).1 _ (hmem j).1 ((samples.orderEmbOfFin hsize).strictMono hij)
  have hx01 (i : Fin (m + 1)) : x i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(show (0 : ℝ) ≤ endpointWindowStart D from by linarith [half_le_endpointWindowStart hD]).trans
      (hx i).1, (hx i).2⟩
  exact not_all_endpointSamples_small degree h hh x hx01 (hAlt h x hh hx hspacing) c u hu
    (fun i => (hmem i).2)

/-- More than `m` times as many grid points as unit normals gives one point with
strict clearance from every affine hyperplane through `center` in the family. -/
theorem exists_endpointGrid_point_of_unit_normals {m D : ℕ} {degree : Fin m → ℕ}
    (hD : 0 < D) (hAlt : EndpointAlternantBound degree D) {h : ℝ} (hh : 0 < h)
    (grid : Finset ℝ) (hwindow : ∀ x ∈ grid, x ∈ Set.Icc (endpointWindowStart D) 1)
    (hsep : ∀ x ∈ grid, ∀ y ∈ grid, x < y → h ≤ y - x)
    {J : Type*} (forbidden : Finset J) (hcard : m * forbidden.card < grid.card)
    (center : EuclideanSpace ℝ (Fin m)) (normal : J → EuclideanSpace ℝ (Fin m))
    (hnormal : ∀ j ∈ forbidden, ‖normal j‖ = 1) :
    ∃ x ∈ grid, ∀ j ∈ forbidden, endpointGridClearance m h <
      |inner ℝ (normal j) (WithLp.toLp 2 (fun i => x ^ degree i) - center)| := by
  classical
  let bad (j : J) := grid.filter fun x =>
    |-inner ℝ (normal j) center + ∑ i, normal j i * x ^ degree i| ≤ endpointGridClearance m h
  have hbad (j : J) (hj : j ∈ forbidden) : (bad j).card ≤ m :=
    card_small_affineMomentValues_le hD hAlt hh grid hwindow hsep _ _ (hnormal j hj)
  have hunion := Finset.card_biUnion_le_card_mul forbidden bad m hbad
  have hsmall : (forbidden.biUnion bad).card < grid.card := by
    exact hunion.trans_lt (by simpa only [Nat.mul_comm] using hcard)
  obtain ⟨x, hx, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨x, hx, fun j hj => lt_of_not_ge ?_⟩
  intro hclose
  apply hnot
  apply Finset.mem_biUnion.mpr
  refine ⟨j, hj, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
  rw [inner_sub_right, PiLp.inner_apply (normal j) (WithLp.toLp 2 (fun i => x ^ degree i))] at hclose
  simpa only [Real.inner_apply, PiLp.toLp_apply, sub_eq_neg_add] using hclose

/-- Using `m * H + 1` equally spaced samples in the endpoint window gives one grid
point with strict clearance against every supplied unit normal. -/
theorem exists_endpointGrid_point_of_unit_normals_in_window {m D H : ℕ} {degree : Fin m → ℕ}
    (hm : 0 < m) (hD : 0 < D) (hH : 0 < H)
    (positive : ∀ i, 0 < degree i) (ascending : StrictMono degree) (bounded : ∀ i, degree i ≤ D)
    {τ : ℝ} (hτ : 0 < τ) (hwidth : τ ≤ 1 / (2 * (D : ℝ)))
    {J : Type*} (forbidden : Finset J) (hcard : forbidden.card ≤ H)
    (center : EuclideanSpace ℝ (Fin m)) (normal : J → EuclideanSpace ℝ (Fin m))
    (hnormal : ∀ j ∈ forbidden, ‖normal j‖ = 1) :
    ∃ x ∈ Set.Icc (1 - τ) 1,
      (∃ i : Fin (m * H + 1), x = 1 - τ + (i : ℕ) * (τ / ((m * H : ℕ) : ℝ))) ∧
      ∀ j ∈ forbidden, endpointGridClearance m (τ / ((m * H : ℕ) : ℝ)) <
        |inner ℝ (normal j) (WithLp.toLp 2 (fun i => x ^ degree i) - center)| := by
  classical
  let Q := m * H
  let h := τ / (Q : ℝ)
  let samples (i : Fin (Q + 1)) := 1 - τ + (i : ℕ) * h
  have hQ : 0 < Q := Nat.mul_pos hm hH
  have hQreal : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hh : 0 < h := div_pos hτ hQreal
  have hend : (Q : ℝ) * h = τ := by
    dsimp only [h]
    field_simp [hQreal.ne']
  have hsep (i j : Fin (Q + 1)) (hij : i < j) : h ≤ samples j - samples i := by
    have hij' : (i : ℕ) + 1 ≤ (j : ℕ) := Nat.succ_le_of_lt hij
    have hijreal : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij'
    have hdiff := mul_le_mul_of_nonneg_right hijreal hh.le
    dsimp only [samples]
    linarith
  have hmono : StrictMono samples := fun i j hij => sub_pos.mp (hh.trans_le (hsep i j hij))
  let samplesEmb : Fin (Q + 1) ↪ ℝ := ⟨samples, hmono.injective⟩
  let grid := Finset.univ.map samplesEmb
  have hmem {x : ℝ} : x ∈ grid ↔ ∃ i : Fin (Q + 1), samples i = x := by
    simp [grid, samplesEmb]
  have hsamples (i : Fin (Q + 1)) : samples i ∈ Set.Icc (1 - τ) 1 := by
    have hi : ((i : ℕ) : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact ⟨le_add_of_nonneg_right (by positivity), by
      dsimp only [samples]
      linarith [mul_le_mul_of_nonneg_right hi hh.le]⟩
  have hgridWindow (x : ℝ) (hx : x ∈ grid) : x ∈ Set.Icc (endpointWindowStart D) 1 := by
    obtain ⟨i, rfl⟩ := hmem.mp hx
    have hleft : endpointWindowStart D ≤ 1 - τ := sub_le_sub_left hwidth 1
    exact ⟨hleft.trans (hsamples i).1, (hsamples i).2⟩
  have hgridSep (x : ℝ) (hx : x ∈ grid) (y : ℝ) (hy : y ∈ grid) (hxy : x < y) : h ≤ y - x := by
    obtain ⟨i, rfl⟩ := hmem.mp hx
    obtain ⟨j, rfl⟩ := hmem.mp hy
    exact hsep i j (hmono.lt_iff_lt.mp hxy)
  have hgridCard : m * forbidden.card < grid.card := by
    simpa only [grid, Finset.card_map, Finset.card_univ, Fintype.card_fin] using
      (Nat.lt_succ_of_le (Nat.mul_le_mul_left m hcard))
  obtain ⟨x, hx, havoid⟩ := exists_endpointGrid_point_of_unit_normals hD
    (endpointAlternantBound_of_degrees hD positive ascending bounded) hh grid hgridWindow hgridSep
    forbidden hgridCard center normal hnormal
  obtain ⟨i, rfl⟩ := hmem.mp hx
  exact ⟨samples i, hsamples i, ⟨i, rfl⟩, havoid⟩

end

end Max.LossRelative
