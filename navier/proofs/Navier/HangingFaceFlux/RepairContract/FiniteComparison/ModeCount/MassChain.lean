import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! One parity chain of the physical primitive mass in derivative-orthonormal coordinates.
In the scaled coordinates `z = c / √(2j - 1)` its form is a weighted Dirichlet difference sum,
and min-max over the discrete sine modes bounds its `j`-th eigenvalue from below. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Finset Module

/-- Polynomial degree `j₀ + 2p` at chain position `p`. -/
def chainDegree (j₀ p : ℕ) : ℝ :=
  j₀ + 2 * p

/-- Diagonal mass entry `h² / (2 (2j+1)(2j-3))` of the primitive of degree `j`. -/
def massDiag (h j : ℝ) : ℝ :=
  h ^ 2 / (2 * (2 * j + 1) * (2 * j - 3))

/-- Mass entry `-h² / (4 (2j+1) √((2j-1)(2j+3)))` between degrees `j` and `j + 2`. -/
def massOff (h j : ℝ) : ℝ :=
  -h ^ 2 / (4 * (2 * j + 1) * Real.sqrt ((2 * j - 1) * (2 * j + 3)))

/-- The form `cᵀ A c` of the tridiagonal chain block on positions `p < N`, for coefficients
that vanish at position `N`. -/
def chainMass (h : ℝ) (j₀ N : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ p ∈ range N, (massDiag h (chainDegree j₀ p) * c p ^ 2 +
    2 * massOff h (chainDegree j₀ p) * c p * c (p + 1))

/-- The Legendre scale `√(2j - 1)` with `c = √(2j - 1) z`. -/
def chainScale (j₀ p : ℕ) : ℝ :=
  Real.sqrt (2 * chainDegree j₀ p - 1)

private theorem chainDegree_ge {j₀ : ℕ} (hj : 2 ≤ j₀) (p : ℕ) : 2 ≤ chainDegree j₀ p := by
  have : (2 : ℝ) ≤ j₀ := by exact_mod_cast hj
  have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  unfold chainDegree
  linarith

theorem chainScale_pos {j₀ : ℕ} (hj : 2 ≤ j₀) (p : ℕ) : 0 < chainScale j₀ p :=
  Real.sqrt_pos.mpr (by linarith [chainDegree_ge hj p])

theorem chainScale_sq {j₀ : ℕ} (hj : 2 ≤ j₀) (p : ℕ) :
    chainScale j₀ p ^ 2 = 2 * chainDegree j₀ p - 1 :=
  Real.sq_sqrt (by linarith [chainDegree_ge hj p])

private theorem chainMass_telescope (h : ℝ) {j₀ : ℕ} (hj : 2 ≤ j₀) (z : ℕ → ℝ) (M : ℕ) :
    chainMass h j₀ M (fun p => chainScale j₀ p * z p) =
      h ^ 2 / 4 * (z 0 ^ 2 / (2 * chainDegree j₀ 0 - 3) +
        ∑ p ∈ range M, (z p - z (p + 1)) ^ 2 / (2 * chainDegree j₀ p + 1) -
          z M ^ 2 / (2 * chainDegree j₀ M - 3)) := by
  induction M with
  | zero => simp [chainMass]
  | succ M ih =>
    rw [chainMass, sum_range_succ, ← chainMass, ih, sum_range_succ]
    set J := chainDegree j₀ M with hJdef
    have hJ2 : 2 ≤ J := chainDegree_ge hj M
    have hnext : chainDegree j₀ (M + 1) = J + 2 := by
      simp only [hJdef, chainDegree, Nat.cast_add, Nat.cast_one]
      ring
    have hs : chainScale j₀ M ^ 2 = 2 * J - 1 := chainScale_sq hj M
    have hroot : Real.sqrt ((2 * J - 1) * (2 * J + 3)) =
        chainScale j₀ M * chainScale j₀ (M + 1) := by
      rw [Real.sqrt_mul (by linarith), chainScale, chainScale, hnext, ← hJdef]
      congr 2
      ring
    have hs0 : chainScale j₀ M ≠ 0 := (chainScale_pos hj M).ne'
    have hs1 : chainScale j₀ (M + 1) ≠ 0 := (chainScale_pos hj (M + 1)).ne'
    have hdiag : massDiag h J * (chainScale j₀ M * z M) ^ 2 =
        h ^ 2 / 4 * (1 / (2 * J + 1) + 1 / (2 * J - 3)) * z M ^ 2 := by
      rw [massDiag, mul_pow, hs]
      have h1 : (2 * J + 1) ≠ 0 := by linarith
      have h3 : (2 * J - 3) ≠ 0 := by linarith
      field_simp
      ring
    have hoff : 2 * massOff h J * (chainScale j₀ M * z M) *
        (chainScale j₀ (M + 1) * z (M + 1)) = -(h ^ 2 / (2 * (2 * J + 1))) * z M * z (M + 1) := by
      rw [massOff, hroot]
      have h1 : (2 * J + 1) ≠ 0 := by linarith
      field_simp
      ring
    rw [hdiag, hoff, hnext]
    have h1 : (2 * J + 1) ≠ 0 := by linarith
    have h3 : (2 * J - 3) ≠ 0 := by linarith
    have h5 : (2 * (J + 2) - 3) = 2 * J + 1 := by ring
    rw [h5]
    field_simp
    ring

/-- The chain form is the weighted Dirichlet difference sum in `z = c / √(2j - 1)`, endpoint
differences included: `cᵀ A c = h²/4 Σ_r (z_r - z_(r+2))² / (2r+1)` over chain edges. -/
theorem chainMass_eq_differenceSum (h : ℝ) {j₀ : ℕ} (hj : 2 ≤ j₀) (N : ℕ) (c : ℕ → ℝ)
    (hc : c N = 0) :
    chainMass h j₀ N c =
      h ^ 2 / 4 * ((c 0 / chainScale j₀ 0) ^ 2 / (2 * chainDegree j₀ 0 - 3) +
        ∑ p ∈ range N, (c p / chainScale j₀ p - c (p + 1) / chainScale j₀ (p + 1)) ^ 2 /
          (2 * chainDegree j₀ p + 1)) := by
  have hc' : c = fun p => chainScale j₀ p * (c p / chainScale j₀ p) := by
    funext p
    rw [mul_div_cancel₀ _ (chainScale_pos hj p).ne']
  conv_lhs => rw [hc']
  rw [chainMass_telescope h hj, hc, zero_div, zero_pow two_ne_zero, zero_div, sub_zero]

/-- Dirichlet difference form on chain positions `p < N`, zero below position `0`. -/
def dirichletForm (N : ℕ) (y z : ℕ → ℝ) : ℝ :=
  y 0 * z 0 + ∑ p ∈ range N, (y p - y (p + 1)) * (z p - z (p + 1))

/-- Euclidean pairing on chain positions `p < N`. -/
def chainInner (N : ℕ) (y z : ℕ → ℝ) : ℝ :=
  ∑ p ∈ range N, y p * z p

/-- Coefficient vectors supported on chain positions `p < N`. -/
def chainSpace (N : ℕ) : Submodule ℝ (ℕ → ℝ) where
  carrier := {c | ∀ p, N ≤ p → c p = 0}
  add_mem' := fun ha hb p hp => by simp [ha p hp, hb p hp]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun t c hc p hp => by simp [hc p hp]

/-- Discrete sine mode `k` on the `n - 1` chain positions. -/
def sineMode (n k p : ℕ) : ℝ :=
  if p < n - 1 then Real.sin (((p + 1 : ℕ) : ℝ) * (k * Real.pi / n)) else 0

/-- Eigenvalue `2 (1 - cos (kπ / n))` of the sine mode `k`. -/
def sineValue (n k : ℕ) : ℝ :=
  2 * (1 - Real.cos (k * Real.pi / n))

theorem dirichletForm_comm (N : ℕ) (y z : ℕ → ℝ) : dirichletForm N y z = dirichletForm N z y := by
  rw [dirichletForm, dirichletForm, mul_comm (y 0)]
  congr 1
  exact sum_congr rfl fun p _ => mul_comm _ _

theorem chainInner_comm (N : ℕ) (y z : ℕ → ℝ) : chainInner N y z = chainInner N z y :=
  sum_congr rfl fun _ _ => mul_comm _ _

private theorem dirichletForm_add_left (N : ℕ) (u v z : ℕ → ℝ) :
    dirichletForm N (u + v) z = dirichletForm N u z + dirichletForm N v z := by
  simp only [dirichletForm, Pi.add_apply]
  rw [add_add_add_comm, ← sum_add_distrib]
  congr 1
  · ring
  · exact sum_congr rfl fun p _ => by ring

private theorem dirichletForm_smul_left (N : ℕ) (t : ℝ) (u z : ℕ → ℝ) :
    dirichletForm N (t • u) z = t * dirichletForm N u z := by
  simp only [dirichletForm, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun p _ => by ring

theorem dirichletForm_sum_left {ι : Type*} (N : ℕ) (s : Finset ι) (a : ι → ℝ)
    (r : ι → ℕ → ℝ) (z : ℕ → ℝ) :
    dirichletForm N (∑ i ∈ s, a i • r i) z = ∑ i ∈ s, a i * dirichletForm N (r i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dirichletForm]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, dirichletForm_add_left, dirichletForm_smul_left, ih]

theorem chainInner_sum_left {ι : Type*} (N : ℕ) (s : Finset ι) (a : ι → ℝ)
    (r : ι → ℕ → ℝ) (z : ℕ → ℝ) :
    chainInner N (∑ i ∈ s, a i • r i) z = ∑ i ∈ s, a i * chainInner N (r i) z := by
  simp only [chainInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring

private theorem sin_recurrence (x : ℝ) (M : ℕ) :
    Real.sin (((M + 1 + 1 : ℕ) : ℝ) * x) + Real.sin ((M : ℝ) * x) =
      2 * Real.sin (((M + 1 : ℕ) : ℝ) * x) * Real.cos x := by
  have h1 : ((M + 1 + 1 : ℕ) : ℝ) * x = ((M + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
  have h2 : (M : ℝ) * x = ((M + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

private theorem sine_telescope (x : ℝ) (z : ℕ → ℝ) (M : ℕ) :
    Real.sin (((0 + 1 : ℕ) : ℝ) * x) * z 0 + ∑ p ∈ range M,
        (Real.sin (((p + 1 : ℕ) : ℝ) * x) - Real.sin (((p + 1 + 1 : ℕ) : ℝ) * x)) *
          (z p - z (p + 1)) =
      2 * (1 - Real.cos x) * ∑ p ∈ range M, Real.sin (((p + 1 : ℕ) : ℝ) * x) * z p +
        z M * (Real.sin (((M + 1 : ℕ) : ℝ) * x) - Real.sin ((M : ℝ) * x)) := by
  induction M with
  | zero => simp [mul_comm]
  | succ M ih =>
    rw [sum_range_succ, ← add_assoc, ih, sum_range_succ]
    have hrec := sin_recurrence x M
    push_cast at hrec ⊢
    linear_combination (-z M) * hrec

/-- The sine mode `k` solves the Dirichlet difference equation with eigenvalue `sineValue n k`
against every vector vanishing at position `n - 1`. -/
theorem dirichletForm_sineMode {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {z : ℕ → ℝ} (hz : z (n - 1) = 0) :
    dirichletForm (n - 1) (sineMode n k) z =
      sineValue n k * chainInner (n - 1) (sineMode n k) z := by
  set x := (k : ℝ) * Real.pi / n
  have hend : Real.sin (((n - 1 + 1 : ℕ) : ℝ) * x) = 0 := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [show n - 1 + 1 = n by omega, show (n : ℝ) * x = k * Real.pi by
      simp only [x]; field_simp]
    exact Real.sin_nat_mul_pi k
  have hmode (p : ℕ) (hp : p ≤ n - 1) :
      sineMode n k p = Real.sin (((p + 1 : ℕ) : ℝ) * x) := by
    unfold sineMode
    split_ifs with h
    · rfl
    · rw [show p = n - 1 by omega, hend]
  have hD : dirichletForm (n - 1) (sineMode n k) z =
      Real.sin (((0 + 1 : ℕ) : ℝ) * x) * z 0 + ∑ p ∈ range (n - 1),
        (Real.sin (((p + 1 : ℕ) : ℝ) * x) - Real.sin (((p + 1 + 1 : ℕ) : ℝ) * x)) *
          (z p - z (p + 1)) := by
    rw [dirichletForm, hmode 0 (by omega)]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_range.mp hp
    rw [hmode p (by omega), hmode (p + 1) (by omega)]
  have hI : chainInner (n - 1) (sineMode n k) z =
      ∑ p ∈ range (n - 1), Real.sin (((p + 1 : ℕ) : ℝ) * x) * z p := by
    refine sum_congr rfl fun p hp => ?_
    rw [hmode p (by have := mem_range.mp hp; omega)]
  rw [hD, sine_telescope, hz, zero_mul, add_zero, hI, sineValue]

private theorem sineMode_zero {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    sineMode n k 0 = Real.sin (k * Real.pi / n) := by
  rw [sineMode, if_pos (by omega)]
  simp

private theorem sineMode_mem (n k : ℕ) : sineMode n k ∈ chainSpace (n - 1) := by
  intro p hp
  rw [sineMode, if_neg (by omega)]

private theorem sineValue_lt {n k l : ℕ} (hkl : k < l) (hl : l ≤ n) :
    sineValue n k < sineValue n l := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkl' : (k : ℝ) < l := by exact_mod_cast hkl
  have hl' : (l : ℝ) ≤ n := by exact_mod_cast hl
  have h1 : (k : ℝ) * Real.pi / n < l * Real.pi / n := by
    apply div_lt_div_of_pos_right _ hn
    exact mul_lt_mul_of_pos_right hkl' Real.pi_pos
  have h2 : (l : ℝ) * Real.pi / n ≤ Real.pi := by
    rw [div_le_iff₀ hn]
    nlinarith [Real.pi_pos]
  have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1
  unfold sineValue
  linarith

private theorem sineMode_orthogonal {n k l : ℕ} (hn : 2 ≤ n) (hkl : k ≠ l) (hk : k ≤ n)
    (hl : l ≤ n) : chainInner (n - 1) (sineMode n k) (sineMode n l) = 0 := by
  have hk0 : sineMode n l (n - 1) = 0 := sineMode_mem n l (n - 1) le_rfl
  have hl0 : sineMode n k (n - 1) = 0 := sineMode_mem n k (n - 1) le_rfl
  have h1 := dirichletForm_sineMode hn k hk0
  have h2 := dirichletForm_sineMode hn l hl0
  rw [dirichletForm_comm, h2, chainInner_comm] at h1
  have hne : sineValue n l ≠ sineValue n k := by
    rcases lt_or_gt_of_ne hkl with h | h
    · exact (sineValue_lt h hl).ne'
    · exact (sineValue_lt h hk).ne
  have h3 : (sineValue n l - sineValue n k) *
      chainInner (n - 1) (sineMode n k) (sineMode n l) = 0 := by
    linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h

private theorem sineMode_norm_pos {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    0 < chainInner (n - 1) (sineMode n k) (sineMode n k) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hpos : 0 < Real.sin (k * Real.pi / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      positivity
    · rw [div_lt_iff₀ hn']
      have : (k : ℝ) < n := by exact_mod_cast hkn
      nlinarith [Real.pi_pos]
  have hsingle :
      sineMode n k 0 * sineMode n k 0 ≤ chainInner (n - 1) (sineMode n k) (sineMode n k) :=
    single_le_sum (f := fun p => sineMode n k p * sineMode n k p)
      (fun p _ => mul_self_nonneg _) (mem_range.mpr (by omega))
  rw [sineMode_zero hn] at hsingle
  nlinarith

/-- The sine modes `j, ..., n - 1`. -/
def highModes (n j : ℕ) : Fin (n - j) → ℕ → ℝ :=
  fun m => sineMode n (j + m)

private theorem highModes_orthogonal {n j : ℕ} (hn : 2 ≤ n) {m m' : Fin (n - j)} (h : m ≠ m') :
    chainInner (n - 1) (highModes n j m) (highModes n j m') = 0 :=
  sineMode_orthogonal hn (by intro h'; exact h (Fin.ext (by omega))) (by omega) (by omega)

private theorem highModes_coeff {n j : ℕ} (hn : 2 ≤ n) (a : Fin (n - j) → ℝ) (m : Fin (n - j)) :
    chainInner (n - 1) (∑ m', a m' • highModes n j m') (highModes n j m) =
      a m * chainInner (n - 1) (highModes n j m) (highModes n j m) := by
  rw [chainInner_sum_left, Finset.sum_eq_single m]
  · intro m' _ hm'
    rw [highModes_orthogonal hn hm', mul_zero]
  · simp

private theorem highModes_linearIndependent {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) :
    LinearIndependent ℝ (highModes n j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg m
  have h := highModes_coeff hn g m
  rw [hg] at h
  have h0 : chainInner (n - 1) 0 (highModes n j m) = 0 := by simp [chainInner]
  rw [h0] at h
  have hpos : 0 < chainInner (n - 1) (highModes n j m) (highModes n j m) :=
    sineMode_norm_pos hn (by omega) (by omega)
  rcases mul_eq_zero.mp h.symm with h' | h'
  · exact h'
  · exact absurd h' hpos.ne'

private theorem sineValue_ge {n j : ℕ} (hn : 2 ≤ n) (hjn : j ≤ n) :
    4 * (j : ℝ) ^ 2 / n ^ 2 ≤ sineValue n j := by
  have hn' : (0 : ℝ) < n := by positivity
  set y := (j : ℝ) * Real.pi / (2 * n)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ Real.pi / 2 := by
    simp only [y]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (j : ℝ) ≤ n := by exact_mod_cast hjn
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin hy0 hy1
  have hjy : 2 / Real.pi * y = j / n := by
    simp only [y]
    field_simp
  rw [hjy] at hsin
  have hval : sineValue n j = 4 * Real.sin y ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, sineValue, show 2 * y = j * Real.pi / n by
      simp only [y]; field_simp]
    ring
  rw [hval]
  have hj0 : (0 : ℝ) ≤ j / n := by positivity
  have hsq : ((j : ℝ) / n) ^ 2 ≤ Real.sin y ^ 2 := pow_le_pow_left₀ hj0 hsin 2
  rw [div_pow] at hsq
  rw [mul_div_assoc]
  linarith

/-- Min-max for the Dirichlet difference form: on the span of the sine modes `j, ..., n - 1`,
of dimension `n - j` inside the finite-dimensional chain space, the form is at least
`4 j² / n²` times the squared norm. -/
theorem dirichlet_eigen_lower {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    ∃ J : Submodule ℝ (ℕ → ℝ), J ≤ chainSpace (n - 1) ∧ finrank ℝ J + (j - 1) = n - 1 ∧
      ∀ z ∈ J, 4 * (j : ℝ) ^ 2 / n ^ 2 * chainInner (n - 1) z z ≤ dirichletForm (n - 1) z z := by
  refine ⟨Submodule.span ℝ (Set.range (highModes n j)), ?_, ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact sineMode_mem n _
  · rw [finrank_span_eq_card (highModes_linearIndependent hn hj), Fintype.card_fin]
    omega
  · intro z hz
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    set z := ∑ m, a m • highModes n j m
    have hzN : z (n - 1) = 0 :=
      (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (sineMode_mem n _)) (n - 1) le_rfl
    have hcoeff (m : Fin (n - j)) : chainInner (n - 1) (highModes n j m) z =
        a m * chainInner (n - 1) (highModes n j m) (highModes n j m) := by
      rw [chainInner_comm]
      exact highModes_coeff hn a m
    have hD : dirichletForm (n - 1) z z = ∑ m : Fin (n - j), sineValue n (j + m) * (a m ^ 2 *
        chainInner (n - 1) (highModes n j m) (highModes n j m)) := by
      conv_lhs => rw [show z = ∑ m, a m • highModes n j m from rfl]
      rw [dirichletForm_sum_left]
      refine sum_congr rfl fun m _ => ?_
      rw [highModes, dirichletForm_sineMode hn _ hzN, ← highModes, hcoeff]
      ring
    have hI : chainInner (n - 1) z z = ∑ m : Fin (n - j), a m ^ 2 *
        chainInner (n - 1) (highModes n j m) (highModes n j m) := by
      conv_lhs => rw [show z = ∑ m, a m • highModes n j m from rfl]
      rw [chainInner_sum_left]
      refine sum_congr rfl fun m _ => ?_
      rw [hcoeff]
      ring
    rw [hD, hI, Finset.mul_sum]
    refine sum_le_sum fun m _ => ?_
    have hnorm : 0 ≤ a m ^ 2 * chainInner (n - 1) (highModes n j m) (highModes n j m) :=
      mul_nonneg (sq_nonneg _) (sum_nonneg fun p _ => mul_self_nonneg _)
    have hmono : sineValue n j ≤ sineValue n (j + m) := by
      rcases Nat.eq_zero_or_pos (m : ℕ) with h | h
      · rw [h, add_zero]
      · exact (sineValue_lt (by omega) (by omega)).le
    exact mul_le_mul_of_nonneg_right ((sineValue_ge hn (by omega)).trans hmono) hnorm

/-- The chain space is a copy of `Fin N → ℝ`. -/
def chainSpaceEquiv (N : ℕ) : chainSpace N ≃ₗ[ℝ] (Fin N → ℝ) :=
  { toFun := fun c i => (c : ℕ → ℝ) i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun y => ⟨fun p => if h : p < N then y ⟨p, h⟩ else 0, fun p hp => by
      simp [show ¬ p < N by omega]⟩
    left_inv := fun c => by
      ext p
      by_cases h : p < N
      · simp [h]
      · simp [h, c.2 p (by omega)]
    right_inv := fun y => by
      funext i
      simp [i.2] }

instance chainSpace_finiteDimensional (N : ℕ) : FiniteDimensional ℝ (chainSpace N) :=
  LinearEquiv.finiteDimensional (chainSpaceEquiv N).symm

/-- The chain space has dimension `N`. -/
theorem finrank_chainSpace (N : ℕ) : finrank ℝ (chainSpace N) = N := by
  rw [(chainSpaceEquiv N).finrank_eq, Module.finrank_fin_fun]

/-- Scaling `z ↦ √(2j - 1) z` from difference coordinates to mass coordinates. -/
def chainScaleEquiv {j₀ : ℕ} (hj : 2 ≤ j₀) : (ℕ → ℝ) ≃ₗ[ℝ] (ℕ → ℝ) :=
  LinearEquiv.piCongrRight fun p =>
    LinearEquiv.smulOfNeZero ℝ ℝ (chainScale j₀ p) (chainScale_pos hj p).ne'

private theorem chainScaleEquiv_apply {j₀ : ℕ} (hj : 2 ≤ j₀) (z : ℕ → ℝ) (p : ℕ) :
    chainScaleEquiv hj z p = chainScale j₀ p * z p := rfl

/-- Lower bound for the `j`-th eigenvalue of one physical parity chain: on a subspace of
codimension `j - 1` in the `(n - 1)`-dimensional chain space,
`cᵀ A c ≥ h² j² ‖c‖² / (n² (16n² - 1))`. The chain starts at degree `j₀ ∈ {2, 3, 4}`, so its
degrees stay at most `2n`. -/
theorem chain_eigen_lower (h : ℝ) {n j₀ j : ℕ} (hn : 2 ≤ n) (hj₀ : 2 ≤ j₀) (hj₀' : j₀ ≤ 4)
    (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    ∃ J : Submodule ℝ (ℕ → ℝ), J ≤ chainSpace (n - 1) ∧ finrank ℝ J + (j - 1) = n - 1 ∧
      ∀ c ∈ J, h ^ 2 * j ^ 2 / (n ^ 2 * (16 * n ^ 2 - 1)) * chainInner (n - 1) c c ≤
        chainMass h j₀ (n - 1) c := by
  obtain ⟨Z, hZ, hdim, hray⟩ := dirichlet_eigen_lower hn hj hjn
  refine ⟨Z.map (chainScaleEquiv hj₀ : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)), ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ p hp
    change chainScale j₀ p * z p = 0
    rw [hZ hz p hp, mul_zero]
  · rw [LinearEquiv.finrank_map_eq]
    exact hdim
  · rintro _ ⟨z, hz, rfl⟩
    set N := n - 1
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hNn : ((N : ℕ) : ℝ) = n - 1 := by
      simp only [N]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hj₀r : (j₀ : ℝ) ≤ 4 := by exact_mod_cast hj₀'
    have hj₀l : (2 : ℝ) ≤ j₀ := by exact_mod_cast hj₀
    set c : ℕ → ℝ := chainScaleEquiv hj₀ z
    change _ * chainInner N c c ≤ chainMass h j₀ N c
    have hc (p : ℕ) : c p / chainScale j₀ p = z p := by
      rw [show c p = chainScale j₀ p * z p from rfl,
        mul_div_cancel_left₀ _ (chainScale_pos hj₀ p).ne']
    have hcN : c N = 0 := by
      rw [show c N = chainScale j₀ N * z N from rfl, hZ hz N le_rfl, mul_zero]
    have hdeg (p : ℕ) (hp : p < N) : chainDegree j₀ p ≤ 2 * n := by
      have : (p : ℝ) ≤ N - 1 := by
        have : p + 1 ≤ N := hp
        have : ((p + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
        push_cast at this
        linarith
      unfold chainDegree
      rw [hNn] at this
      linarith
    have hW : (0 : ℝ) < 4 * n + 1 := by linarith
    rw [chainMass_eq_differenceSum h hj₀ N c hcN]
    simp only [hc]
    have hfirst : z 0 ^ 2 / (4 * n + 1) ≤ z 0 ^ 2 / (2 * chainDegree j₀ 0 - 3) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _)
      · unfold chainDegree
        push_cast
        linarith
      · unfold chainDegree
        push_cast
        linarith
    have hedges : ∑ p ∈ range N, (z p - z (p + 1)) ^ 2 / (4 * n + 1) ≤
        ∑ p ∈ range N, (z p - z (p + 1)) ^ 2 / (2 * chainDegree j₀ p + 1) := by
      refine sum_le_sum fun p hp => div_le_div_of_nonneg_left (sq_nonneg _) ?_ ?_
      · linarith [chainDegree_ge hj₀ p]
      · linarith [hdeg p (mem_range.mp hp)]
    have hD : dirichletForm N z z = z 0 ^ 2 + ∑ p ∈ range N, (z p - z (p + 1)) ^ 2 := by
      simp only [dirichletForm, sq]
    have hdiff : dirichletForm N z z / (4 * n + 1) ≤
        z 0 ^ 2 / (2 * chainDegree j₀ 0 - 3) +
          ∑ p ∈ range N, (z p - z (p + 1)) ^ 2 / (2 * chainDegree j₀ p + 1) := by
      rw [hD, add_div, Finset.sum_div]
      linarith
    have hnorm : chainInner N c c ≤ (4 * n - 1) * chainInner N z z := by
      rw [chainInner, chainInner, Finset.mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [show c p = chainScale j₀ p * z p from rfl]
      have hs := chainScale_sq hj₀ p
      have hle : 2 * chainDegree j₀ p - 1 ≤ 4 * n - 1 := by linarith [hdeg p (mem_range.mp hp)]
      nlinarith [sq_nonneg (z p)]
    have hray' := hray z hz
    have hzz : 0 ≤ chainInner N z z := sum_nonneg fun p _ => mul_self_nonneg _
    have hjn' : (j : ℝ) ≤ n := by
      have : j ≤ n := by omega
      exact_mod_cast this
    have hpos1 : (0 : ℝ) < 4 * n - 1 := by linarith
    have hn2 : (0 : ℝ) < n ^ 2 := by positivity
    have hfac : (16 * (n : ℝ) ^ 2 - 1) = (4 * n + 1) * (4 * n - 1) := by ring
    rw [hfac]
    have hh : 0 ≤ h ^ 2 / 4 := by positivity
    calc h ^ 2 * j ^ 2 / (n ^ 2 * ((4 * n + 1) * (4 * n - 1))) * chainInner N c c
        ≤ h ^ 2 * j ^ 2 / (n ^ 2 * ((4 * n + 1) * (4 * n - 1))) *
            ((4 * n - 1) * chainInner N z z) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = h ^ 2 / 4 * ((4 * j ^ 2 / n ^ 2 * chainInner N z z) / (4 * n + 1)) := by
          have hne : (n : ℝ) * 4 - 1 ≠ 0 := by linarith
          field_simp
      _ ≤ h ^ 2 / 4 * (dirichletForm N z z / (4 * n + 1)) := by
          gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff hh

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
