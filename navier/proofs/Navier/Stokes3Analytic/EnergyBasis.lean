import Navier.Stokes3Analytic.Energy
import Navier.Stokes3Analytic.SchurSparseDef
import Mathlib.Algebra.Order.Star.Real

/-! The integer transverse basis and the symbolic Schur matrix.

Conventions of `certificate/energy/basis.rs` and `schur.rs`. Under `Scaled L D c`,
`kappa L l = (pi / D) n` with the integer wave `n = c ⊙ l`; on the fixture torus `(2, 3, 5)`
`c = (15, 10, 6)`, `D = 15`. A pair `{p, -p}` has its representative `p = rep p` (first
nonzero component positive) and the integer transverse basis `b1 = n_j e_a - n_a e_j`
(`j` the first index of largest `|n_j|`, `a = j + 1`), `b2 = n × b1`. The basis field
`(σ, p, a)` is `ε b_a` at `p` and `conj ε b_a` at `-p`, `ε = 1` (cosine, the field
`2 b_a cos(kappa_p . x)`) or `ε = i` (sine, `-2 b_a sin(kappa_p . x)`): the Rust `x` and `y`
coordinates. The centre `sineRows l v` is `sum_j v_j sin(kappa_(l_j) . x)`, `-(i/2) v_j` at
`l_j` and `(i/2) v_j` at `-l_j`.

Normalisation. The forms of `Energy.lean` are coefficient sums over signed modes; Rust divides
the physical forms by `2 |T^3|`. Every Lean matrix here (`gramQ`, `viscousQ`, `strainQ`,
`projCrossQ`) is exactly twice its Rust counterpart, so the Lean Schur matrix is twice the Rust
`M`, block diagonal in the two sectors (the cross-sector entries vanish termwise).

Two cross Grams. `crossGram` of `Energy.lean` keeps the longitudinal part of each column;
`projGram` projects it transverse to `kappa k` (`leray`), which is the Rust
`F G_Q^-1 Fᵀ` with the transverse high basis. `coercive_of_schur_leray` is
`coercive_of_schur` with `projGram`; the projection is sound because the high field is
solenoidal. `schur_matrix_eq` and `schur_matrix_eq_leray` write both Schur matrices as
`pi^2 A2 + pi A1 + A0` with rational `A2`, `A1`, `A0` computed from the integer data, and
`posSemidef_of_enclosure` is the soundness of a Gershgorin residual check of an interval
enclosure against a witness `C`. -/

namespace Navier.Stokes3Analytic.EnergyBasis

open Bilinear Lattice Energy Matrix

/-! ### Integer waves -/

/-- `kappa L l = (pi / D) (c ⊙ l)`: `0 < D` and `c a L a = 2 D` for each axis. -/
def Scaled (L : Lengths) (D : ℕ) (c : Fin 3 → ℤ) : Prop :=
  0 < D ∧ ∀ a, (c a : ℝ) * L.L a = 2 * D

/-- The integer wave `n l = c ⊙ l`. -/
def wave (c : Fin 3 → ℤ) (l : Mode) : Fin 3 → ℤ := fun a => c a * l a

/-- Integer dot product. -/
def dotZ (a b : Fin 3 → ℤ) : ℤ := ∑ i, a i * b i

/-- Rational dot product. -/
def dotQ (a b : Fin 3 → ℚ) : ℚ := ∑ i, a i * b i

/-- `|n|^2`. -/
def normSq (n : Fin 3 → ℤ) : ℤ := dotZ n n

/-- Integer vectors as rational vectors. -/
def toQ (n : Fin 3 → ℤ) : Fin 3 → ℚ := fun i => n i

/-- The fixture scale: `n = (15 l1, 10 l2, 6 l3)`, `D = 15`. -/
def fixtureScale : Fin 3 → ℤ := ![15, 10, 6]

theorem fixture_scaled : Scaled fixtureLengths 15 fixtureScale := by
  refine ⟨by norm_num, fun a => ?_⟩
  fin_cases a <;> norm_num [fixtureScale, fixtureLengths]

theorem wave_neg (c : Fin 3 → ℤ) (l : Mode) : wave c (-l) = -wave c l := by
  funext a
  simp [wave]

theorem wave_add (c : Fin 3 → ℤ) (l m : Mode) : wave c (l + m) = wave c l + wave c m := by
  funext a
  simp [wave, mul_add]

theorem wave_sub (c : Fin 3 → ℤ) (l m : Mode) : wave c (l - m) = wave c l - wave c m := by
  funext a
  simp [wave, mul_sub]

theorem kappa_eq {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) (l : Mode)
    (a : Fin 3) : kappa L l a = Real.pi / D * (wave c l a : ℤ) := by
  have hL := (L.positive a).ne'
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast scaled.1.ne'
  have := scaled.2 a
  rw [kappa_apply, wave, Int.cast_mul, div_eq_iff hL, show Real.pi / D * ((c a : ℝ) * (l a : ℝ)) *
    L.L a = Real.pi * (l a : ℝ) * ((c a : ℝ) * L.L a) / D by ring, this]
  field_simp

/-- `kappa = (pi / 15) (15 l1, 10 l2, 6 l3)` on the fixture torus. -/
theorem fixture_kappa (l : Mode) (a : Fin 3) :
    kappa fixtureLengths l a = Real.pi / (15 : ℕ) * (wave fixtureScale l a : ℤ) :=
  kappa_eq fixture_scaled l a

theorem scale_ne_zero {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c)
    (a : Fin 3) : c a ≠ 0 := by
  intro h
  have := scaled.2 a
  rw [h, Int.cast_zero, zero_mul] at this
  have : (0 : ℝ) < 2 * D := by have := scaled.1; positivity
  linarith

theorem wave_ne_zero {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {l : Mode} (nonzero : l ≠ 0) : wave c l ≠ 0 := by
  intro h
  apply nonzero
  funext a
  have := congrFun h a
  simp only [wave, Pi.zero_apply, mul_eq_zero] at this
  rcases this with h' | h'
  · exact absurd h' (scale_ne_zero scaled a)
  · exact h'

theorem norm_kappa_sq {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) (l : Mode) :
    ‖kappa L l‖ ^ 2 = (Real.pi / D) ^ 2 * (normSq (wave c l) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, kappa_eq scaled, normSq, dotZ, Int.cast_sum,
    Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem norm_kappa_eq {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) (l : Mode) :
    ‖kappa L l‖ = Real.pi / D * √(normSq (wave c l) : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_kappa_sq scaled, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

/-! ### The cut in integers -/

/-- `|n|^2 <= F` with `F pi^2 <= (D N)^2` puts `l` at or below the cutoff. -/
theorem le_of_normSq_le {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {N : ℝ} (cutoff : 0 ≤ N) {F : ℤ} (threshold : (F : ℝ) * Real.pi ^ 2 ≤ (D * N) ^ 2)
    {l : Mode} (low : normSq (wave c l) ≤ F) : ‖kappa L l‖ ≤ N := by
  have hD : (0 : ℝ) < D := by exact_mod_cast scaled.1
  have sq : ‖kappa L l‖ ^ 2 ≤ N ^ 2 := by
    rw [norm_kappa_sq scaled, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (normSq (wave c l) : ℝ) ≤ F := by exact_mod_cast low
    nlinarith [Real.pi_pos, sq_nonneg Real.pi]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) cutoff two_ne_zero).mp sq

/-- `|n|^2 > F` with `(D N)^2 < (F + 1) pi^2` puts `l` above the cutoff. -/
theorem lt_of_lt_normSq {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {N : ℝ} {F : ℤ} (threshold : (D * N) ^ 2 < ((F : ℝ) + 1) * Real.pi ^ 2)
    {l : Mode} (high : F < normSq (wave c l)) : N < ‖kappa L l‖ := by
  have hD : (0 : ℝ) < D := by exact_mod_cast scaled.1
  have sq : N ^ 2 < ‖kappa L l‖ ^ 2 := by
    rw [norm_kappa_sq scaled, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    have : (F : ℝ) + 1 ≤ normSq (wave c l) := by exact_mod_cast high
    nlinarith [Real.pi_pos, sq_nonneg Real.pi]
  by_contra! le
  have := pow_le_pow_left₀ (norm_nonneg _) (le.trans (le_abs_self N)) 2
  rw [sq_abs] at this
  linarith

/-! ### Representatives -/

/-- First nonzero component positive. -/
def Positive (t : Mode) : Prop := 0 < t 0 ∨ (t 0 = 0 ∧ (0 < t 1 ∨ (t 1 = 0 ∧ 0 < t 2)))

instance (t : Mode) : Decidable (Positive t) := by unfold Positive; infer_instance

/-- The representative of `{t, -t}` with first nonzero component positive (`canonical` of
`basis.rs`). -/
def rep (t : Mode) : Mode := if Positive t then t else -t

theorem not_positive_neg {t : Mode} (pos : Positive t) : ¬Positive (-t) := by
  unfold Positive at *
  simp only [Pi.neg_apply, neg_pos, neg_eq_zero]
  omega

theorem positive_neg {t : Mode} (pos : ¬Positive t) (nonzero : t ≠ 0) : Positive (-t) := by
  have ne : ¬(t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0) := fun ⟨a, b, d⟩ =>
    nonzero (funext fun i => by fin_cases i <;> assumption)
  unfold Positive at *
  simp only [Pi.neg_apply, neg_pos, neg_eq_zero]
  omega

theorem rep_neg (t : Mode) : rep (-t) = rep t := by
  by_cases zero : t = 0
  · simp [zero]
  by_cases pos : Positive t
  · rw [rep, if_neg (not_positive_neg pos), neg_neg, rep, if_pos pos]
  · rw [rep, if_pos (positive_neg pos zero), rep, if_neg pos]

theorem eq_rep_or (t : Mode) : t = rep t ∨ t = -rep t := by
  unfold rep
  split_ifs <;> simp

/-! ### The transverse basis -/

/-- The first index of largest `|n_j|`. -/
def pivot (n : Fin 3 → ℤ) : Fin 3 :=
  if (n 0).natAbs < (n 1).natAbs then (if (n 1).natAbs < (n 2).natAbs then 2 else 1)
  else (if (n 0).natAbs < (n 2).natAbs then 2 else 0)

/-- `b1 = n_j e_a - n_a e_j`, `a = j + 1`. -/
def first (j : Fin 3) (n : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => if i = j + 1 then n j else if i = j then -n (j + 1) else 0

/-- The integer cross product. -/
def cross (a b : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => a (i + 1) * b (i + 2) - a (i + 2) * b (i + 1)

/-- `[b1, b2]` with `b2 = n × b1` (`TransverseBasis::new` of `basis.rs`). -/
def transverse (n : Fin 3 → ℤ) : Fin 2 → Fin 3 → ℤ :=
  ![first (pivot n) n, cross n (first (pivot n) n)]

theorem pivot_ne_zero {n : Fin 3 → ℤ} (nonzero : n ≠ 0) : n (pivot n) ≠ 0 := by
  have ne : ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) := fun ⟨a, b, d⟩ =>
    nonzero (funext fun i => by fin_cases i <;> assumption)
  unfold pivot
  split_ifs <;> omega

/-- The three facts per pivot, as ring identities. -/
theorem first_facts (j : Fin 3) (n : Fin 3 → ℤ) :
    dotZ (first j n) n = 0 ∧ dotZ (cross n (first j n)) n = 0 ∧
      dotZ (first j n) (cross n (first j n)) = 0 ∧
      normSq (cross n (first j n)) = normSq n * normSq (first j n) ∧
      first j n (j + 1) = n j := by
  fin_cases j <;>
    simp [dotZ, normSq, first, cross, Fin.sum_univ_three] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem transverse_dot_wave (n : Fin 3 → ℤ) (a : Fin 2) : dotZ (transverse n a) n = 0 := by
  fin_cases a
  · exact (first_facts _ n).1
  · exact (first_facts _ n).2.1

theorem transverse_orth (n : Fin 3 → ℤ) : dotZ (transverse n 0) (transverse n 1) = 0 :=
  (first_facts _ n).2.2.1

theorem normSq_pos {n : Fin 3 → ℤ} (nonzero : n ≠ 0) : 0 < normSq n := by
  have ne : ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) := fun ⟨a, b, d⟩ =>
    nonzero (funext fun i => by fin_cases i <;> assumption)
  unfold normSq dotZ
  rw [Fin.sum_univ_three]
  by_contra! h
  apply ne
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]

theorem normSq_first_pos {n : Fin 3 → ℤ} (nonzero : n ≠ 0) : 0 < normSq (first (pivot n) n) := by
  refine normSq_pos fun h => pivot_ne_zero nonzero ?_
  rw [← (first_facts (pivot n) n).2.2.2.2, h, Pi.zero_apply]

theorem normSq_transverse_pos {n : Fin 3 → ℤ} (nonzero : n ≠ 0) (a : Fin 2) :
    0 < normSq (transverse n a) := by
  fin_cases a
  · exact normSq_first_pos nonzero
  · show 0 < normSq (cross n (first (pivot n) n))
    rw [(first_facts _ n).2.2.2.1]
    exact mul_pos (normSq_pos nonzero) (normSq_first_pos nonzero)

theorem transverse_ne_zero {n : Fin 3 → ℤ} (nonzero : n ≠ 0) (a : Fin 2) : transverse n a ≠ 0 := by
  intro h
  have := normSq_transverse_pos nonzero a
  rw [h] at this
  simp [normSq, dotZ] at this

/-- The orthogonal decomposition: `|b1|^2 |n|^2 u = |n|^2 (b1 . u) b1 + (b2 . u) b2 +
|b1|^2 (n . u) n`, a polynomial identity per pivot. -/
theorem decompose_identity (j : Fin 3) (n : Fin 3 → ℤ) (u : Fin 3 → ℂ) (i : Fin 3) :
    ((normSq (first j n) * normSq n : ℤ) : ℂ) * u i =
      (normSq n : ℂ) * (∑ k, (first j n k : ℂ) * u k) * (first j n i : ℂ) +
      (∑ k, (cross n (first j n) k : ℂ) * u k) * (cross n (first j n) i : ℂ) +
      (normSq (first j n) : ℂ) * (∑ k, (n k : ℂ) * u k) * (n i : ℂ) := by
  fin_cases j <;> fin_cases i <;>
    simp [normSq, dotZ, first, cross, Fin.sum_univ_three] <;> ring

/-! ### Gaussian rationals -/

/-- `x.1 + i x.2`. -/
noncomputable def toC (x : ℚ × ℚ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * Complex.I

/-- `Re (conj (toC x) * toC y)`. -/
def gdot (x y : ℚ × ℚ) : ℚ := x.1 * y.1 + x.2 * y.2

/-- Gaussian conjugate. -/
def conjQ (x : ℚ × ℚ) : ℚ × ℚ := (x.1, -x.2)

/-- A rational vector in `ℂ^3`. -/
noncomputable def vecC (v : Fin 3 → ℚ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => (v i : ℂ)

/-- A Gaussian rational vector in `ℂ^3`. -/
noncomputable def gvecC (w : Fin 3 → ℚ × ℚ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => toC (w i)

theorem toC_zero : toC 0 = 0 := by simp [toC]

theorem toC_add (x y : ℚ × ℚ) : toC (x + y) = toC x + toC y := by
  simp only [toC, Prod.fst_add, Prod.snd_add, Rat.cast_add]
  ring

theorem toC_smul (q : ℚ) (x : ℚ × ℚ) : toC (q • x) = (q : ℂ) * toC x := by
  simp only [toC, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Rat.cast_mul]
  ring

theorem toC_sum {ι : Type*} (t : Finset ι) (f : ι → ℚ × ℚ) :
    toC (∑ i ∈ t, f i) = ∑ i ∈ t, toC (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [toC_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toC_add, ih]

theorem toC_sub (x y : ℚ × ℚ) : toC (x - y) = toC x - toC y := by
  simp only [toC, Prod.fst_sub, Prod.snd_sub, Rat.cast_sub]
  ring

theorem toC_conjQ (x : ℚ × ℚ) : toC (conjQ x) = starRingEnd ℂ (toC x) := by
  apply Complex.ext <;> simp [toC, conjQ]

theorem re_conj_toC_mul (x y : ℚ × ℚ) (r : ℝ) :
    (starRingEnd ℂ (toC x) * (toC y * (r : ℂ))).re = (gdot x y : ℝ) * r := by
  simp [toC, gdot, Complex.mul_re, Complex.mul_im]
  ring

theorem inner_vecC (U V : Fin 3 → ℚ) : inner ℂ (vecC U) (vecC V) = ((dotQ U V : ℚ) : ℂ) := by
  simp [vecC, dotQ, PiLp.inner_apply, mul_comm]

theorem re_inner_smul_vecC (a b : ℂ) (U V : Fin 3 → ℚ) :
    (inner ℂ (a • vecC U) (b • vecC V)).re = (starRingEnd ℂ a * b).re * (dotQ U V : ℝ) := by
  rw [inner_smul_left, inner_smul_right, inner_vecC, ← mul_assoc]
  simp [Complex.mul_re]

theorem re_inner_gvecC (w w' : Fin 3 → ℚ × ℚ) :
    (inner ℂ (gvecC w) (gvecC w')).re = ∑ i, (gdot (w i) (w' i) : ℝ) := by
  simp only [gvecC, PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [toC, gdot, Complex.mul_re, Complex.mul_im]
  ring

theorem gvecC_add (w w' : Fin 3 → ℚ × ℚ) : gvecC (w + w') = gvecC w + gvecC w' := by
  ext i
  simp [gvecC, toC_add]

theorem gvecC_sum {ι : Type*} (t : Finset ι) (f : ι → Fin 3 → ℚ × ℚ) :
    gvecC (∑ i ∈ t, f i) = ∑ i ∈ t, gvecC (f i) := by
  ext c
  simp [gvecC, Finset.sum_apply, toC_sum]

theorem dot_smul (L : Lengths) (m : Mode) (a : ℂ) (x : EuclideanSpace ℂ (Fin 3)) :
    dot L m (a • x) = a * dot L m x := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_vecC {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) (m : Mode)
    (V : Fin 3 → ℚ) :
    dot L m (vecC V) = ((Real.pi / D : ℝ) : ℂ) * ((dotQ (toQ (wave c m)) V : ℚ) : ℂ) := by
  simp only [dot, vecC, kappa_eq scaled, dotQ, toQ, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem kappaC_eq {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) (m : Mode) :
    kappaC L m = ((Real.pi / D : ℝ) : ℂ) • vecC (toQ (wave c m)) := by
  ext i
  simp [kappaC, vecC, kappa_eq scaled, toQ]

/-! ### Phase fields and sine rows -/

/-- The field with phase `α l` along the constant rational vector `U`. -/
noncomputable def field (α : Mode → ℚ × ℚ) (U : Fin 3 → ℚ) : Coeff := fun l => toC (α l) • vecC U

/-- The row amplitude `i t v`. -/
noncomputable def rowAmp (t : ℚ) (v : Fin 3 → ℚ) : EuclideanSpace ℂ (Fin 3) :=
  (Complex.I * (t : ℂ)) • vecC v

/-- One centre mode `y` at `m0`. -/
noncomputable def single (m0 : Mode) (y : EuclideanSpace ℂ (Fin 3)) : Coeff :=
  fun m => if m = m0 then y else 0

/-- The centre of sine rows `v_j sin(kappa_(l_j) . x)`: `-(i/2) v_j` at `l_j` and `(i/2) v_j`
at `-l_j`, summed over the rows. -/
noncomputable def sineRows {r : ℕ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) : Coeff :=
  ∑ j, (single (l j) (rowAmp (-1 / 2) (v j)) + single (-l j) (rowAmp (1 / 2) (v j)))

/-- The modes `± l_j`. -/
def centreSupport {r : ℕ} (l : Fin r → Mode) : Finset Mode :=
  Finset.univ.image l ∪ Finset.univ.image fun j => -l j

theorem mem_centreSupport {r : ℕ} (l : Fin r → Mode) (j : Fin r) :
    l j ∈ centreSupport l ∧ -l j ∈ centreSupport l :=
  ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => -l j) (Finset.mem_univ _))⟩

theorem sineRows_apply {r : ℕ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) (m : Mode) :
    sineRows l v m = ∑ j, ((if m = l j then rowAmp (-1 / 2) (v j) else 0) +
      (if m = -l j then rowAmp (1 / 2) (v j) else 0)) := by
  simp [sineRows, Finset.sum_apply, single]

theorem sineRows_finiteSupport {r : ℕ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) :
    FiniteSupport (centreSupport l) (sineRows l v) := by
  intro m hm
  rw [sineRows_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : m ≠ l j := fun h => hm (h ▸ (mem_centreSupport l j).1)
  have h2 : m ≠ -l j := fun h => hm (h ▸ (mem_centreSupport l j).2)
  simp [h1, h2]

theorem sineRows_coord {r : ℕ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) (m : Mode)
    (i : Fin 3) : sineRows l v m i = ∑ j, ((if m = l j then Complex.I * (-1 / 2 : ℚ) else 0) +
      (if m = -l j then Complex.I * (1 / 2 : ℚ) else 0)) * (v j i : ℂ) := by
  rw [sineRows_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [rowAmp, vecC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  all_goals simp [rowAmp, vecC]

theorem sineRows_isReal {r : ℕ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) :
    IsReal (sineRows l v) := by
  intro m i
  rw [sineRows_coord, sineRows_coord, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (-m = l j) ↔ (m = -l j) := neg_eq_iff_eq_neg
  have e2 : (-m = -l j) ↔ (m = l j) := neg_inj
  simp only [e1, e2]
  by_cases h1 : m = l j <;> by_cases h2 : m = -l j
  · simp only [if_pos h1, if_pos h2]
    apply Complex.ext <;> norm_num [map_ofNat]
  · simp only [if_pos h1, if_neg h2]
    apply Complex.ext <;> norm_num [map_ofNat]
  · simp only [if_neg h1, if_pos h2]
    apply Complex.ext <;> norm_num [map_ofNat]
  · simp only [if_neg h1, if_neg h2]
    simp

theorem sineRows_meanZero {r : ℕ} {l : Fin r → Mode} (v : Fin r → Fin 3 → ℚ)
    (nonzero : ∀ j, l j ≠ 0) : MeanZero (sineRows l v) := by
  rw [MeanZero, sineRows_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : (0 : Mode) ≠ l j := (nonzero j).symm
  have h2 : (0 : Mode) ≠ -l j := fun h => nonzero j (neg_eq_zero.mp h.symm)
  simp [h1, h2]

/-- Solenoidal rows: `n(l_j) . v_j = 0`, decidable on the integer data. -/
theorem sineRows_solenoidal {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c)
    {r : ℕ} {l : Fin r → Mode} {v : Fin r → Fin 3 → ℚ}
    (divergence : ∀ j, dotQ (toQ (wave c (l j))) (v j) = 0) : Solenoidal L (sineRows l v) := by
  intro m
  have key : ∀ j, ∑ i, ((kappa L m i : ℝ) : ℂ) * (v j i : ℂ) = 0 ∨ (m ≠ l j ∧ m ≠ -l j) := by
    intro j
    by_cases h1 : m = l j
    · left
      have := dot_vecC scaled (l j) (v j)
      rw [divergence j, Rat.cast_zero, mul_zero] at this
      rw [← this, h1]
      simp [dot, vecC]
    by_cases h2 : m = -l j
    · left
      have := dot_vecC scaled (l j) (v j)
      rw [divergence j, Rat.cast_zero, mul_zero] at this
      rw [h2, kappa_neg]
      simp only [PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
      rw [← this]
      simp [dot, vecC]
    · exact Or.inr ⟨h1, h2⟩
  simp only [sineRows_coord, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases key j with zero | ⟨h1, h2⟩
  · have : ∀ i, ((kappa L m i : ℝ) : ℂ) * (((if m = l j then Complex.I * (-1 / 2 : ℚ) else 0) +
        (if m = -l j then Complex.I * (1 / 2 : ℚ) else 0)) * (v j i : ℂ)) =
        ((if m = l j then Complex.I * (-1 / 2 : ℚ) else 0) +
        (if m = -l j then Complex.I * (1 / 2 : ℚ) else 0)) * (((kappa L m i : ℝ) : ℂ) *
          (v j i : ℂ)) := fun i => by ring
    simp only [this, ← Finset.mul_sum, zero, mul_zero]
  · simp [h1, h2]

/-! ### The basis family -/

deriving instance Fintype for Sector

/-- The phase at the representative: `1` (cosine) or `i` (sine). -/
def Sector.phase : Sector → ℚ × ℚ
  | .cosine => (1, 0)
  | .sine => (0, 1)

/-- Coordinates `(sector, pair, axis)`. -/
abbrev Index (k : ℕ) := Sector × Fin k × Fin 2

/-- The phase of basis field `i` at mode `l`: `ε` at the representative, `conj ε` at its
negative. -/
def phase {k : ℕ} (reps : Fin k → Mode) (i : Index k) (l : Mode) : ℚ × ℚ :=
  if l = reps i.2.1 then i.1.phase else if l = -reps i.2.1 then conjQ i.1.phase else 0

/-- The integer transverse vector `b_a` of the pair of `i`. -/
def vector {k : ℕ} (c : Fin 3 → ℤ) (reps : Fin k → Mode) (i : Index k) : Fin 3 → ℤ :=
  transverse (wave c (reps i.2.1)) i.2.2

/-- The basis field `i = (σ, p, a)`: `ε b_a` at `p`, `conj ε b_a` at `-p`; the field
`2 b_a cos(kappa_p . x)` (cosine) or `-2 b_a sin(kappa_p . x)` (sine). -/
noncomputable def basis {k : ℕ} (c : Fin 3 → ℤ) (reps : Fin k → Mode) (i : Index k) : Coeff :=
  field (phase reps i) (toQ (vector c reps i))

/-- Admitted representatives: nonzero, canonical, distinct. -/
structure Admitted {k : ℕ} (reps : Fin k → Mode) : Prop where
  nonzero : ∀ p, reps p ≠ 0
  canonical : ∀ p, rep (reps p) = reps p
  injective : Function.Injective reps

/-- The low support `± reps`. -/
def lowSupport {k : ℕ} (reps : Fin k → Mode) : Finset Mode :=
  Finset.univ.image reps ∪ Finset.univ.image fun p => -reps p

theorem neg_ne_self {p : Mode} (nonzero : p ≠ 0) : -p ≠ p := fun h =>
  nonzero (by
    funext i
    have := congrFun h i
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]
    omega)

theorem Admitted.ne_neg {k : ℕ} {reps : Fin k → Mode} (adm : Admitted reps) (p q : Fin k) :
    reps q ≠ -reps p := by
  intro h
  have : reps q = reps p := by rw [← adm.canonical q, h, rep_neg, adm.canonical p]
  rw [this] at h
  exact neg_ne_self (adm.nonzero p) h.symm

theorem phase_rep {k : ℕ} {reps : Fin k → Mode} (adm : Admitted reps) (i : Index k) (q : Fin k) :
    phase reps i (reps q) = if q = i.2.1 then i.1.phase else 0 := by
  unfold phase
  by_cases h : q = i.2.1
  · simp [h]
  · have : reps q ≠ reps i.2.1 := fun e => h (adm.injective e)
    simp [h, this, adm.ne_neg i.2.1 q]

theorem phase_neg_rep {k : ℕ} {reps : Fin k → Mode} (adm : Admitted reps) (i : Index k)
    (q : Fin k) : phase reps i (-reps q) = if q = i.2.1 then conjQ i.1.phase else 0 := by
  unfold phase
  have h1 : -reps q ≠ reps i.2.1 := fun e => adm.ne_neg q i.2.1 e.symm
  by_cases h : q = i.2.1
  · rw [if_neg h1, h, if_pos rfl, if_pos rfl]
  · have : -reps q ≠ -reps i.2.1 := fun e => h (adm.injective (neg_inj.mp e))
    simp [h1, h, this]

theorem phase_off {k : ℕ} (reps : Fin k → Mode) (i : Index k) {l : Mode}
    (off : ∀ q, l ≠ reps q ∧ l ≠ -reps q) : phase reps i l = 0 := by
  simp [phase, (off i.2.1).1, (off i.2.1).2]

theorem phase_neg {k : ℕ} {reps : Fin k → Mode} (nonzero : ∀ p, reps p ≠ 0) (i : Index k)
    (l : Mode) : phase reps i (-l) = conjQ (phase reps i l) := by
  unfold phase
  have hn := neg_ne_self (nonzero i.2.1)
  by_cases h1 : l = reps i.2.1
  · rw [h1, if_neg hn, if_pos rfl, if_pos rfl]
  by_cases h2 : l = -reps i.2.1
  · rw [h2, neg_neg, if_pos rfl, if_neg hn, if_pos rfl]
    simp [conjQ]
  · have e1 : -l ≠ reps i.2.1 := fun e => h2 (by rw [← e, neg_neg])
    have e2 : -l ≠ -reps i.2.1 := fun e => h1 (neg_inj.mp e)
    rw [if_neg e1, if_neg e2, if_neg h1, if_neg h2]
    ext <;> simp [conjQ]

theorem basis_finiteSupport {k : ℕ} (c : Fin 3 → ℤ) (reps : Fin k → Mode) (i : Index k) :
    FiniteSupport {reps i.2.1, -reps i.2.1} (basis c reps i) := by
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  simp [basis, field, phase, hl.1, hl.2, toC_zero]

theorem basis_lowSupport {k : ℕ} (c : Fin 3 → ℤ) (reps : Fin k → Mode) (i : Index k) :
    FiniteSupport (lowSupport reps) (basis c reps i) :=
  (basis_finiteSupport c reps i).mono fun l hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p => -reps p)
        (Finset.mem_univ _))

theorem basis_isReal {k : ℕ} (c : Fin 3 → ℤ) {reps : Fin k → Mode} (nonzero : ∀ p, reps p ≠ 0)
    (i : Index k) : IsReal (basis c reps i) := by
  intro l a
  simp only [basis, field, phase_neg nonzero, toC_conjQ, PiLp.smul_apply, smul_eq_mul, map_mul]
  simp [vecC]

theorem basis_meanZero {k : ℕ} (c : Fin 3 → ℤ) {reps : Fin k → Mode} (nonzero : ∀ p, reps p ≠ 0)
    (i : Index k) : MeanZero (basis c reps i) := by
  have h1 : (0 : Mode) ≠ reps i.2.1 := (nonzero _).symm
  have h2 : (0 : Mode) ≠ -reps i.2.1 := fun h => nonzero _ (neg_eq_zero.mp h.symm)
  simp [MeanZero, basis, field, phase, h1, h2, toC_zero]

theorem dotQ_toQ (a b : Fin 3 → ℤ) : dotQ (toQ a) (toQ b) = dotZ a b := by
  simp [dotQ, toQ, dotZ]

theorem sum_kappa_eq_dot (L : Lengths) (m : Mode) (V : Fin 3 → ℚ) :
    ∑ a, ((kappa L m a : ℝ) : ℂ) * (V a : ℂ) = dot L m (vecC V) := by
  simp [dot, vecC]

theorem dot_vector {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {k : ℕ}
    (reps : Fin k → Mode) (i : Index k) : dot L (reps i.2.1) (vecC (toQ (vector c reps i))) = 0 := by
  rw [dot_vecC scaled, dotQ_toQ]
  have z : dotZ (wave c (reps i.2.1)) (vector c reps i) = 0 := by
    have := transverse_dot_wave (wave c (reps i.2.1)) i.2.2
    rw [dotZ] at this ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp [z]

theorem basis_solenoidal {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {k : ℕ}
    (reps : Fin k → Mode) (i : Index k) : Solenoidal L (basis c reps i) := by
  intro l
  have expand : ∑ a, ((kappa L l a : ℝ) : ℂ) * basis c reps i l a =
      toC (phase reps i l) * dot L l (vecC (toQ (vector c reps i))) := by
    rw [← sum_kappa_eq_dot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [basis, field, PiLp.smul_apply, smul_eq_mul, vecC]
    ring
  rw [expand]
  by_cases h1 : l = reps i.2.1
  · rw [h1, dot_vector scaled, mul_zero]
  by_cases h2 : l = -reps i.2.1
  · rw [h2, ← sum_kappa_eq_dot, kappa_neg]
    simp only [PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
    rw [sum_kappa_eq_dot, dot_vector scaled, neg_zero, mul_zero]
  · simp [phase, h1, h2, toC_zero]

theorem toC_phase_ne_zero (σ : Sector) : toC σ.phase ≠ 0 := by
  cases σ <;> simp [Sector.phase, toC]

/-- Each basis field is nonzero at its representative. -/
theorem basis_ne_zero {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {k : ℕ}
    {reps : Fin k → Mode} (nonzero : ∀ p, reps p ≠ 0) (i : Index k) :
    basis c reps i (reps i.2.1) ≠ 0 := by
  have hB := transverse_ne_zero (wave_ne_zero scaled (nonzero i.2.1)) i.2.2
  obtain ⟨a, ha⟩ : ∃ a, vector c reps i a ≠ 0 := by
    by_contra! h
    exact hB (funext h)
  intro h
  have hp : phase reps i (reps i.2.1) = i.1.phase := if_pos rfl
  have := congrArg (fun x : EuclideanSpace ℂ (Fin 3) => x a) h
  simp only [basis, field, hp, PiLp.smul_apply, smul_eq_mul, vecC, toQ, PiLp.zero_apply,
    mul_eq_zero] at this
  rcases this with h | h
  · exact toC_phase_ne_zero _ h
  · exact ha (by exact_mod_cast h)

/-! ### The centre norm -/

theorem norm_vecC (v : Fin 3 → ℚ) : ‖vecC v‖ = √(dotQ v v : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [vecC, dotQ, sq]

theorem norm_rowAmp (t : ℚ) (v : Fin 3 → ℚ) : ‖rowAmp t v‖ = |(t : ℝ)| * ‖vecC v‖ := by
  rw [rowAmp, norm_smul, norm_mul, Complex.norm_I, one_mul]
  simp

theorem sineRows_at {r : ℕ} {l : Fin r → Mode} (v : Fin r → Fin 3 → ℚ)
    (nonzero : ∀ j, l j ≠ 0) (distinct : ∀ j j', j ≠ j' → l j ≠ l j' ∧ l j ≠ -l j') (j : Fin r) :
    sineRows l v (l j) = rowAmp (-1 / 2) (v j) := by
  rw [sineRows_apply, Finset.sum_eq_single j]
  · simp [neg_ne_self (nonzero j) |>.symm]
  · intro j' _ hj
    simp [(distinct j j' (Ne.symm hj)).1, (distinct j j' (Ne.symm hj)).2]
  · simp

theorem sineRows_at_neg {r : ℕ} {l : Fin r → Mode} (v : Fin r → Fin 3 → ℚ)
    (nonzero : ∀ j, l j ≠ 0) (distinct : ∀ j j', j ≠ j' → l j ≠ l j' ∧ l j ≠ -l j') (j : Fin r) :
    sineRows l v (-l j) = rowAmp (1 / 2) (v j) := by
  rw [sineRows_apply, Finset.sum_eq_single j]
  · simp [neg_ne_self (nonzero j)]
  · intro j' _ hj
    have h1 : -l j ≠ l j' := fun e => (distinct j' j hj).2 e.symm
    have h2 : -l j ≠ -l j' := fun e => (distinct j j' (Ne.symm hj)).1 (neg_inj.mp e)
    simp [h1, h2]
  · simp

/-- `H₀` of distinct nonzero sine rows: `(pi / D) sum_j |n(l_j)| |v_j|`. -/
theorem H_sineRows {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {r : ℕ}
    {l : Fin r → Mode} (v : Fin r → Fin 3 → ℚ) (nonzero : ∀ j, l j ≠ 0)
    (distinct : ∀ j j', j ≠ j' → l j ≠ l j' ∧ l j ≠ -l j') :
    H 0 L (sineRows l v) =
      Real.pi / D * ∑ j, √(normSq (wave c (l j)) : ℝ) * √(dotQ (v j) (v j) : ℝ) := by
  set g : Fin r → ℝ := fun j => ‖kappa L (l j)‖ * (‖vecC (v j)‖ / 2)
  have point : ∀ m, ‖kappa L m‖ * ‖sineRows l v m‖ =
      ∑ j, ((if m = l j then g j else 0) + (if m = -l j then g j else 0)) := by
    intro m
    by_cases h : ∃ j, m = l j ∨ m = -l j
    · obtain ⟨j, hj⟩ := h
      rw [Finset.sum_eq_single j]
      · rcases hj with rfl | rfl
        · rw [sineRows_at v nonzero distinct, norm_rowAmp, if_pos rfl,
            if_neg (neg_ne_self (nonzero j)).symm,
            show |((-1 / 2 : ℚ) : ℝ)| = 1 / 2 by norm_num [abs_div]]
          simp only [g]
          ring
        · rw [sineRows_at_neg v nonzero distinct, norm_rowAmp, if_pos rfl,
            if_neg (neg_ne_self (nonzero j)), norm_kappa_neg,
            show |((1 / 2 : ℚ) : ℝ)| = 1 / 2 by norm_num [abs_div]]
          simp only [g]
          ring
      · intro j' _ hj'
        rcases hj with rfl | rfl
        · simp [(distinct j j' (Ne.symm hj')).1, (distinct j j' (Ne.symm hj')).2]
        · have h1 : -l j ≠ l j' := fun e => (distinct j' j hj').2 e.symm
          have h2 : -l j ≠ -l j' := fun e => (distinct j j' (Ne.symm hj')).1 (neg_inj.mp e)
          simp [h1, h2]
      · simp
    · simp only [not_exists, not_or] at h
      rw [Finset.sum_eq_zero (fun j _ => (by simp [(h j).1, (h j).2] :
        ((if m = l j then g j else 0) + (if m = -l j then g j else 0)) = 0))]
      have : sineRows l v m = 0 := by
        rw [sineRows_apply]
        exact Finset.sum_eq_zero fun j _ => by simp [(h j).1, (h j).2]
      simp [this]
  rw [H_zero_eq_sum (sineRows_finiteSupport l v)]
  simp only [point]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_centreSupport l, if_true, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [g, norm_kappa_eq scaled, norm_vecC]
  ring

/-! ### Single centre modes -/

theorem term_sum_centre {ι : Type*} (t : Finset ι) (L : Lengths) (u : Coeff) (z : ι → Coeff)
    (k m : Mode) : term L u (∑ j ∈ t, z j) k m = ∑ j ∈ t, term L u (z j) k m := by
  simp [term, Finset.sum_apply, Finset.smul_sum]

theorem term_add_centre (L : Lengths) (u z z' : Coeff) (k m : Mode) :
    term L u (z + z') k m = term L u z k m + term L u z' k m := by
  simp [term, smul_add]

theorem adjointTerm_sum_centre {ι : Type*} (t : Finset ι) (L : Lengths)
    (a : EuclideanSpace ℂ (Fin 3)) (y : ι → EuclideanSpace ℂ (Fin 3)) (m : Mode) :
    adjointTerm L a (∑ j ∈ t, y j) m = ∑ j ∈ t, adjointTerm L a (y j) m := by
  simp [adjointTerm, inner_sum, Finset.mul_sum, Finset.sum_smul]

theorem adjointTerm_add_centre (L : Lengths) (a y y' : EuclideanSpace ℂ (Fin 3)) (m : Mode) :
    adjointTerm L a (y + y') m = adjointTerm L a y m + adjointTerm L a y' m := by
  simp [adjointTerm, inner_add_right, mul_add, add_smul]

theorem single_self (m0 : Mode) (y : EuclideanSpace ℂ (Fin 3)) : single m0 y m0 = y := if_pos rfl

theorem term_single (L : Lengths) (u : Coeff) (m0 : Mode) (y : EuclideanSpace ℂ (Fin 3))
    (k m : Mode) : term L u (single m0 y) k m = if m = m0 then term L u (single m0 y) k m0 else 0 := by
  by_cases h : m = m0
  · rw [if_pos h, h]
  · simp [term, single, h]

/-- The term of a row centre on a phase field: `-t (pi / D) (n(m0) . V) beta(x - m0) w`. -/
theorem term_row {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c)
    (β : Mode → ℚ × ℚ) (V : Fin 3 → ℚ) (m0 : Mode) (t : ℚ) (w : Fin 3 → ℚ) (x : Mode) :
    term L (field β V) (single m0 (rowAmp t w)) x m0 =
      ((((-t * dotQ (toQ (wave c m0)) V : ℚ) : ℝ) * (Real.pi / D) : ℝ) * toC (β (x - m0))) •
        vecC w := by
  rw [term, single_self]
  simp only [field, dot_smul, dot_vecC scaled, rowAmp, smul_smul]
  congr 1
  push_cast
  linear_combination (toC (β (x - m0)) * (Real.pi / D : ℂ) * (dotQ (toQ (wave c m0)) V : ℂ) *
    (t : ℂ)) * Complex.I_sq

/-- The adjoint term of a row centre on a phase field. -/
theorem adjointTerm_row {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c)
    (a : ℚ × ℚ) (U : Fin 3 → ℚ) (m0 : Mode) (t : ℚ) (w : Fin 3 → ℚ) :
    adjointTerm L (toC a • vecC U) (rowAmp t w) m0 =
      ((((-t * dotQ U w : ℚ) : ℝ) * (Real.pi / D) : ℝ) * toC a) •
        vecC (toQ (wave c m0)) := by
  rw [adjointTerm, kappaC_eq scaled, smul_smul, rowAmp, inner_smul_left, inner_smul_right,
    inner_vecC]
  congr 1
  have conj_toC : starRingEnd ℂ (starRingEnd ℂ (toC a)) = toC a := Complex.conj_conj _
  simp only [map_mul, Complex.conj_I, conj_toC, map_ratCast]
  push_cast
  linear_combination (toC a * (t : ℂ) * (dotQ U w : ℂ) * (Real.pi / D : ℂ)) * Complex.I_sq

/-! ### The rational strain -/

/-- One row's strain summand at output mode `x`: `-t/D gdot(α x, β(x - m0)) (n(m0) . V) (U . w)`. -/
def rowStrain (D : ℕ) (c : Fin 3 → ℤ) (α β : Mode → ℚ × ℚ) (U V : Fin 3 → ℚ) (t : ℚ) (m0 : Mode)
    (w : Fin 3 → ℚ) (x : Mode) : ℚ :=
  -t / D * gdot (α x) (β (x - m0)) * dotQ (toQ (wave c m0)) V * dotQ U w

/-- `strainPair (sineRows l v) (field α U) (field β V) / pi` for `field α U` supported on `S`. -/
def strainField (D : ℕ) (c : Fin 3 → ℤ) {r : ℕ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ)
    (α β : Mode → ℚ × ℚ) (U V : Fin 3 → ℚ) (S : Finset Mode) : ℚ :=
  ∑ x ∈ S, ∑ j, (rowStrain D c α β U V (-1 / 2) (l j) (v j) x +
    rowStrain D c α β U V (1 / 2) (-l j) (v j) x)

theorem pairTerm_row {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c)
    (α β : Mode → ℚ × ℚ) (U V : Fin 3 → ℚ) (m0 : Mode) (t : ℚ) (w : Fin 3 → ℚ) (x : Mode) :
    pairTerm L (single m0 (rowAmp t w)) (field α U) (field β V) m0 x =
      Real.pi * rowStrain D c α β U V t m0 w x := by
  rw [pairTerm, term_row scaled, field, re_inner_smul_vecC, mul_comm _ (toC (β (x - m0))),
    re_conj_toC_mul, rowStrain]
  push_cast
  have : (D : ℝ) ≠ 0 := by exact_mod_cast scaled.1.ne'
  field_simp

theorem pairTerm_sineRows (L : Lengths) {r : ℕ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ)
    (u u' : Coeff) (m x : Mode) :
    pairTerm L (sineRows l v) u u' m x = ∑ j,
      ((if m = l j then pairTerm L (single (l j) (rowAmp (-1 / 2) (v j))) u u' (l j) x else 0) +
      (if m = -l j then pairTerm L (single (-l j) (rowAmp (1 / 2) (v j))) u u' (-l j) x else 0)) := by
  simp only [pairTerm, sineRows, term_sum_centre, term_add_centre, inner_sum, inner_add_right,
    Complex.re_sum, Complex.add_re]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [term_single, term_single (m0 := -l j)]
  split_ifs <;> simp

/-- The strain pairing of two phase fields against sine rows is `pi` times a rational. -/
theorem strainPair_field {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {r : ℕ}
    (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) (α β : Mode → ℚ × ℚ) (U V : Fin 3 → ℚ)
    {S : Finset Mode} (support : FiniteSupport S (field α U)) :
    strainPair L (sineRows l v) (field α U) (field β V) =
      Real.pi * (strainField D c l v α β U V S : ℝ) := by
  rw [strainPair_eq_finite (sineRows_finiteSupport l v) support, strainField]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [pairTerm_sineRows]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_centreSupport l, if_true, pairTerm_row scaled, Finset.mul_sum, mul_add]

/-! ### The rational cross coefficients -/

/-- One row's cross coefficient at high mode `k`, without `pi / D`. -/
def rowCross (c : Fin 3 → ℤ) (α : Mode → ℚ × ℚ) (U : Fin 3 → ℚ) (t : ℚ) (m0 : Mode)
    (w : Fin 3 → ℚ) (k : Mode) : Fin 3 → ℚ × ℚ :=
  fun a => (-t * dotQ (toQ (wave c m0)) U * w a) • α (k - m0) +
    (-t * dotQ U w * (wave c m0 a : ℚ)) • α (k + m0)

/-- `crossCoeff (sineRows l v) (field α U) k / (pi / D)`. -/
def crossField (c : Fin 3 → ℤ) {r : ℕ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ)
    (α : Mode → ℚ × ℚ) (U : Fin 3 → ℚ) (k : Mode) : Fin 3 → ℚ × ℚ :=
  ∑ j, (rowCross c α U (-1 / 2) (l j) (v j) k + rowCross c α U (1 / 2) (-l j) (v j) k)

theorem adjointTerm_single (L : Lengths) (a : EuclideanSpace ℂ (Fin 3)) (m0 : Mode)
    (y : EuclideanSpace ℂ (Fin 3)) (m : Mode) :
    adjointTerm L a (single m0 y m) m = if m = m0 then adjointTerm L a y m0 else 0 := by
  by_cases h : m = m0
  · rw [if_pos h, h, single_self]
  · simp [single, h, adjointTerm]

theorem crossCoeff_row {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c)
    (α : Mode → ℚ × ℚ) (U : Fin 3 → ℚ) (m0 : Mode) (t : ℚ) (w : Fin 3 → ℚ) (k : Mode) :
    term L (field α U) (single m0 (rowAmp t w)) k m0 +
      adjointTerm L (field α U (k + m0)) (rowAmp t w) m0 =
      ((Real.pi / D : ℝ) : ℂ) • gvecC (rowCross c α U t m0 w k) := by
  rw [term_row scaled, field, adjointTerm_row scaled]
  ext a
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gvecC, rowCross, toC_add, toC_smul,
    vecC, toQ]
  push_cast
  ring

theorem crossSummand_sineRows (L : Lengths) {r : ℕ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ)
    (u : Coeff) (k m : Mode) :
    term L u (sineRows l v) k m + adjointTerm L (u (k + m)) (sineRows l v m) m = ∑ j,
      ((if m = l j then term L u (single (l j) (rowAmp (-1 / 2) (v j))) k (l j) +
          adjointTerm L (u (k + l j)) (rowAmp (-1 / 2) (v j)) (l j) else 0) +
      (if m = -l j then term L u (single (-l j) (rowAmp (1 / 2) (v j))) k (-l j) +
          adjointTerm L (u (k + -l j)) (rowAmp (1 / 2) (v j)) (-l j) else 0)) := by
  rw [sineRows, term_sum_centre, Finset.sum_apply, adjointTerm_sum_centre, ←
    Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [term_add_centre, Pi.add_apply, adjointTerm_add_centre, term_single, term_single (m0 := -l j),
    adjointTerm_single, adjointTerm_single]
  split_ifs with h1 h2 h2
  · subst h1
    rw [show k + -l j = k + l j by rw [← h2]]
    abel
  · subst h1
    abel
  · subst h2
    abel
  · simp

/-- The cross coefficient of a phase field against sine rows is `pi / D` times a Gaussian
rational vector. -/
theorem crossCoeff_field {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {r : ℕ}
    (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) (α : Mode → ℚ × ℚ) (U : Fin 3 → ℚ) (k : Mode) :
    crossCoeff L (centreSupport l) (sineRows l v) (field α U) k =
      ((Real.pi / D : ℝ) : ℂ) • gvecC (crossField c l v α U k) := by
  rw [crossCoeff]
  simp only [crossSummand_sineRows]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_centreSupport l, if_true,
    crossCoeff_row scaled, crossField, gvecC_sum, gvecC_add, Finset.smul_sum, smul_add]

theorem re_inner_real_smul (K : ℝ) (x y : EuclideanSpace ℂ (Fin 3)) :
    (inner ℂ ((K : ℂ) • x) ((K : ℂ) • y)).re = K ^ 2 * (inner ℂ x y).re := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, sq]

/-! ### The symbolic matrices -/

/-- `lowGram` of the basis over `ℚ`: diagonal `2 |b_a|^2` (twice the Rust `G`, which omits the
conjugate pair). -/
def gramQ {k : ℕ} (c : Fin 3 → ℤ) (reps : Fin k → Mode) : Matrix (Index k) (Index k) ℚ :=
  Matrix.of fun i j => if i = j then 2 * (normSq (vector c reps i) : ℚ) else 0

/-- The viscous block over `ℚ` after `pi^2`: diagonal `2 ν |n_p|^2 |b_a|^2 / D^2`. -/
def viscousQ {k : ℕ} (ν : ℚ) (D : ℕ) (c : Fin 3 → ℤ) (reps : Fin k → Mode) :
    Matrix (Index k) (Index k) ℚ :=
  Matrix.of fun i j => if i = j then
    2 * ν * (normSq (wave c (reps i.2.1)) : ℚ) * (normSq (vector c reps i) : ℚ) / (D : ℚ) ^ 2
  else 0

/-- `strainPair (b i) (b j) / pi` over `ℚ`. -/
def strainS {k r : ℕ} (D : ℕ) (c : Fin 3 → ℤ) (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ)
    (reps : Fin k → Mode) (i j : Index k) : ℚ :=
  strainField D c l v (phase reps i) (phase reps j) (toQ (vector c reps i)) (toQ (vector c reps j))
    {reps i.2.1, -reps i.2.1}

/-- The strain block over `ℚ` after `pi`, symmetrised. -/
def strainQ {k r : ℕ} (D : ℕ) (c : Fin 3 → ℤ) (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ)
    (reps : Fin k → Mode) : Matrix (Index k) (Index k) ℚ :=
  Matrix.of fun i j => (strainS D c l v reps i j + strainS D c l v reps j i) / 2

/-- The cross Gram over `ℚ` after `pi^2`, on the high columns `T`. -/
def crossQ {k r : ℕ} (D : ℕ) (c : Fin 3 → ℤ) (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ)
    (reps : Fin k → Mode) (T : Finset Mode) : Matrix (Index k) (Index k) ℚ :=
  Matrix.of fun i j => 1 / (4 * (D : ℚ) ^ 2) * ∑ q ∈ T, ∑ a,
    gdot (crossField c l v (phase reps i) (toQ (vector c reps i)) q a)
      (crossField c l v (phase reps j) (toQ (vector c reps j)) q a)

theorem gdot_phase (σ τ : Sector) :
    gdot σ.phase τ.phase = (if σ = τ then 1 else 0) ∧
      gdot (conjQ σ.phase) (conjQ τ.phase) = (if σ = τ then 1 else 0) := by
  cases σ <;> cases τ <;> simp [gdot, Sector.phase, conjQ]

theorem dotQ_vector {k : ℕ} (c : Fin 3 → ℤ) (reps : Fin k → Mode) (i j : Index k)
    (same : i.2.1 = j.2.1) : dotQ (toQ (vector c reps i)) (toQ (vector c reps j)) =
      if i.2.2 = j.2.2 then (normSq (vector c reps i) : ℚ) else 0 := by
  rw [dotQ_toQ, vector, vector, same]
  have orth := transverse_orth (wave c (reps j.2.1))
  have comm : dotZ (transverse (wave c (reps j.2.1)) 1) (transverse (wave c (reps j.2.1)) 0) = 0 := by
    rw [← orth, dotZ, dotZ]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  generalize i.2.2 = a
  generalize j.2.2 = b
  fin_cases a <;> fin_cases b <;> simp [normSq, orth, comm]

theorem re_inner_basis {k : ℕ} (c : Fin 3 → ℤ) (reps : Fin k → Mode) (i j : Index k) (x : Mode) :
    (inner ℂ (basis c reps i x) (basis c reps j x)).re =
      (gdot (phase reps i x) (phase reps j x) : ℝ) *
        (dotQ (toQ (vector c reps i)) (toQ (vector c reps j)) : ℝ) := by
  rw [basis, basis, field, field, re_inner_smul_vecC]
  congr 1
  have := re_conj_toC_mul (phase reps i x) (phase reps j x) 1
  simpa using this

/-- The weighted pairing of two basis fields over the pair of `i`. -/
theorem weighted_pair {k : ℕ} (c : Fin 3 → ℤ) {reps : Fin k → Mode} (adm : Admitted reps)
    (w : Mode → ℝ) (i j : Index k) :
    ∑ x ∈ {reps i.2.1, -reps i.2.1}, w x * (inner ℂ (basis c reps i x) (basis c reps j x)).re =
      if i = j then (w (reps i.2.1) + w (-reps i.2.1)) * (normSq (vector c reps i) : ℝ) else 0 := by
  rw [Finset.sum_pair (neg_ne_self (adm.nonzero i.2.1)).symm, re_inner_basis, re_inner_basis,
    phase_rep adm, phase_rep adm, phase_neg_rep adm, phase_neg_rep adm, if_pos rfl, if_pos rfl]
  by_cases hp : i.2.1 = j.2.1
  · rw [if_pos hp, if_pos hp, dotQ_vector c reps i j hp, (gdot_phase _ _).1,
      (gdot_phase _ _).2]
    by_cases hs : i.1 = j.1
    · by_cases ha : i.2.2 = j.2.2
      · have : i = j := Prod.ext hs (Prod.ext hp ha)
        subst this
        simp only [if_true]
        push_cast
        ring
      · have : i ≠ j := fun e => ha (by rw [e])
        simp [ha, this]
    · have : i ≠ j := fun e => hs (by rw [e])
      simp [hs, this]
  · have : i ≠ j := fun e => hp (by rw [e])
    rw [if_neg hp, if_neg hp, if_neg this]
    simp [gdot]

/-- `lowGram b = gramQ`, entrywise cast. -/
theorem lowGram_eq {k : ℕ} (c : Fin 3 → ℤ) {reps : Fin k → Mode} (adm : Admitted reps) :
    lowGram (basis c reps) = (gramQ c reps).map (fun q : ℚ => (q : ℝ)) := by
  ext i j
  rw [lowGram, Matrix.of_apply, energyPair_eq_sum (basis_finiteSupport c reps i)]
  have := weighted_pair c adm (fun _ => 1) i j
  simp only [one_mul] at this
  rw [this, Matrix.map_apply, gramQ, Matrix.of_apply]
  split_ifs <;> push_cast <;> ring

theorem enstrophyPair_eq {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {k : ℕ}
    {reps : Fin k → Mode} (adm : Admitted reps) (i j : Index k) :
    enstrophyPair L (basis c reps i) (basis c reps j) = Real.pi ^ 2 *
      (if i = j then 2 * (normSq (wave c (reps i.2.1)) : ℝ) * (normSq (vector c reps i) : ℝ) /
        (D : ℝ) ^ 2 else 0) := by
  rw [enstrophyPair_eq_sum L (basis_finiteSupport c reps i), weighted_pair c adm]
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast scaled.1.ne'
  split_ifs
  · rw [norm_kappa_neg, norm_kappa_sq scaled]
    field_simp
    ring
  · ring

theorem strainPair_basis {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c)
    {k r : ℕ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) (reps : Fin k → Mode) (i j : Index k) :
    strainPair L (sineRows l v) (basis c reps i) (basis c reps j) =
      Real.pi * (strainS D c l v reps i j : ℝ) :=
  strainPair_field scaled l v _ _ _ _ (basis_finiteSupport c reps i)

/-- `lowMatrix ν z b = pi^2 viscousQ + pi strainQ` for sine rows `z`. -/
theorem lowMatrix_eq {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {k r : ℕ}
    (ν : ℚ) (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) {reps : Fin k → Mode}
    (adm : Admitted reps) :
    lowMatrix (ν : ℝ) L (sineRows l v) (basis c reps) =
      Real.pi ^ 2 • (viscousQ ν D c reps).map (fun q : ℚ => (q : ℝ)) +
        Real.pi • (strainQ D c l v reps).map (fun q : ℚ => (q : ℝ)) := by
  ext i j
  rw [lowMatrix, Matrix.of_apply, enstrophyPair_eq scaled adm, strainPair_basis scaled,
    strainPair_basis scaled]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, viscousQ, strainQ,
    Matrix.of_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- `crossGram = pi^2 crossQ` once the high columns are `T`. -/
theorem crossGram_eq {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {k r : ℕ}
    {N : ℝ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) (reps : Fin k → Mode) {P T : Finset Mode}
    (columns : crossColumns L N P (centreSupport l) = T) :
    crossGram L N (centreSupport l) P (sineRows l v) (basis c reps) =
      Real.pi ^ 2 • (crossQ D c l v reps T).map (fun q : ℚ => (q : ℝ)) := by
  ext i j
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast scaled.1.ne'
  rw [crossGram, Matrix.of_apply, columns]
  simp only [basis, crossCoeff_field scaled, re_inner_real_smul, re_inner_gvecC, Matrix.smul_apply,
    Matrix.map_apply, crossQ, Matrix.of_apply, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  field_simp

/-- The Schur matrix of `coercive_of_schur` for sine rows and the transverse basis, as a
polynomial in `pi` with rational coefficient matrices. -/
theorem schur_matrix_eq {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {k r : ℕ}
    (ν : ℚ) {N α d : ℝ} (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) {reps : Fin k → Mode}
    (adm : Admitted reps) {T : Finset Mode}
    (columns : crossColumns L N (lowSupport reps) (centreSupport l) = T) :
    lowMatrix (ν : ℝ) L (sineRows l v) (basis c reps) - α • lowGram (basis c reps) -
        (d - α)⁻¹ • crossGram L N (centreSupport l) (lowSupport reps) (sineRows l v)
          (basis c reps) =
      Real.pi ^ 2 • ((viscousQ ν D c reps).map (fun q : ℚ => (q : ℝ)) -
          (d - α)⁻¹ • (crossQ D c l v reps T).map (fun q : ℚ => (q : ℝ))) +
        Real.pi • (strainQ D c l v reps).map (fun q : ℚ => (q : ℝ)) -
        α • (gramQ c reps).map (fun q : ℚ => (q : ℝ)) := by
  rw [lowMatrix_eq scaled ν l v adm, lowGram_eq c adm, crossGram_eq scaled l v reps columns,
    smul_sub, smul_comm (Real.pi ^ 2) ((d - α)⁻¹)]
  abel

/-- The high columns from integer thresholds: `F_hi pi^2 <= (D N)^2 < (F_lo + 1) pi^2` and no
reachable mode with `F_hi < |n|^2 <= F_lo`. -/
theorem crossColumns_eq_filter {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c)
    {N : ℝ} (cutoff : 0 ≤ N) {Fhi Flo : ℤ} (low : (Fhi : ℝ) * Real.pi ^ 2 ≤ (D * N) ^ 2)
    (high : (D * N) ^ 2 < ((Flo : ℝ) + 1) * Real.pi ^ 2) {P s : Finset Mode}
    (gap : ∀ q ∈ crossSupport P s, normSq (wave c q) ≤ Fhi ∨ Flo < normSq (wave c q)) :
    crossColumns L N P s = (crossSupport P s).filter fun q => Flo < normSq (wave c q) := by
  ext q
  rw [mem_crossColumns, Finset.mem_filter]
  constructor
  · rintro ⟨mem, hq⟩
    refine ⟨mem, ?_⟩
    rcases gap q mem with h | h
    · exact absurd (le_of_normSq_le scaled cutoff low h) (not_le.mpr hq)
    · exact h
  · rintro ⟨mem, hq⟩
    exact ⟨mem, lt_of_lt_normSq scaled high hq⟩

/-! ### The span hypothesis -/

/-- `b1`, `b2`, `n` decompose any vector orthogonal to `n` (bilinear, `n` real). -/
theorem decompose {n : Fin 3 → ℤ} (nonzero : n ≠ 0) (u : EuclideanSpace ℂ (Fin 3))
    (sol : ∑ q, (n q : ℂ) * u q = 0) :
    u = ∑ a, ((∑ q, (transverse n a q : ℂ) * u q) / (normSq (transverse n a) : ℂ)) •
      vecC (toQ (transverse n a)) := by
  ext i
  have id := decompose_identity (pivot n) n (fun q => u q) i
  simp only at id
  rw [sol, mul_zero, zero_mul, add_zero] at id
  have h1 : (normSq (first (pivot n) n) : ℂ) ≠ 0 := by exact_mod_cast (normSq_first_pos nonzero).ne'
  have h3 : (normSq n : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos nonzero).ne'
  have h2 := (first_facts (pivot n) n).2.2.2.1
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two]
  simp only [transverse, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul,
    vecC, toQ, Rat.cast_intCast, h2]
  push_cast at id ⊢
  field_simp
  linear_combination id

theorem sum_index {k : ℕ} {M : Type*} [AddCommMonoid M] (F : Index k → M) :
    ∑ i, F i = ∑ p, ∑ a, (F (.cosine, p, a) + F (.sine, p, a)) := by
  have univ : (Finset.univ : Finset Sector) = {.cosine, .sine} := by
    ext σ
    cases σ <;> simp
  rw [Fintype.sum_prod_type, univ, Finset.sum_pair (by decide), Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_add_distrib.symm

/-- The coordinate of `u (reps p)` along `b_a`. -/
noncomputable def coord {k : ℕ} (c : Fin 3 → ℤ) (reps : Fin k → Mode) (u : Coeff) (p : Fin k)
    (a : Fin 2) : ℂ :=
  (∑ q, (transverse (wave c (reps p)) a q : ℂ) * u (reps p) q) /
    (normSq (transverse (wave c (reps p)) a) : ℂ)

/-- The real coordinates: real parts in the cosine sector, imaginary parts in the sine sector. -/
noncomputable def coords {k : ℕ} (c : Fin 3 → ℤ) (reps : Fin k → Mode) (u : Coeff) :
    Index k → ℝ := fun i =>
  match i.1 with
  | .cosine => (coord c reps u i.2.1 i.2.2).re
  | .sine => (coord c reps u i.2.1 i.2.2).im

theorem combo_basis {k : ℕ} (c : Fin 3 → ℤ) (reps : Fin k → Mode) (x : Index k → ℝ) (l : Mode) :
    combo (basis c reps) x l = ∑ p, ∑ a,
      (((x (.cosine, p, a) : ℂ) * toC (phase reps (.cosine, p, a) l) +
        (x (.sine, p, a) : ℂ) * toC (phase reps (.sine, p, a) l)) •
          vecC (toQ (transverse (wave c (reps p)) a))) := by
  rw [combo, sum_index]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [basis, field, vector, smul_smul, add_smul]

theorem combo_rep {k : ℕ} (c : Fin 3 → ℤ) {reps : Fin k → Mode} (adm : Admitted reps)
    (x : Index k → ℝ) (p0 : Fin k) : combo (basis c reps) x (reps p0) = ∑ a,
      ((x (.cosine, p0, a) : ℂ) + (x (.sine, p0, a) : ℂ) * Complex.I) •
        vecC (toQ (transverse (wave c (reps p0)) a)) := by
  rw [combo_basis]
  simp only [phase_rep adm]
  rw [Finset.sum_eq_single p0]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [Sector.phase, toC]
  · intro p _ hp
    exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hp, toC_zero]
  · simp

theorem combo_neg_rep {k : ℕ} (c : Fin 3 → ℤ) {reps : Fin k → Mode} (adm : Admitted reps)
    (x : Index k → ℝ) (p0 : Fin k) : combo (basis c reps) x (-reps p0) = ∑ a,
      ((x (.cosine, p0, a) : ℂ) - (x (.sine, p0, a) : ℂ) * Complex.I) •
        vecC (toQ (transverse (wave c (reps p0)) a)) := by
  rw [combo_basis]
  simp only [phase_neg_rep adm]
  rw [Finset.sum_eq_single p0]
  · refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    simp [Sector.phase, toC, conjQ]
    ring
  · intro p _ hp
    exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hp, toC_zero]
  · simp

theorem combo_off {k : ℕ} (c : Fin 3 → ℤ) (reps : Fin k → Mode) (x : Index k → ℝ) {l : Mode}
    (off : ∀ q, l ≠ reps q ∧ l ≠ -reps q) : combo (basis c reps) x l = 0 := by
  rw [combo_basis]
  simp [phase_off reps _ off, toC_zero]

/-- The `span` hypothesis of `coercive_of_schur`: if every nonzero module mode at or below the
cutoff has its representative among `reps`, the real combinations of the basis exhaust the
admissible fields with no mode above `N`. -/
theorem span_basis {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {k : ℕ}
    {reps : Fin k → Mode} (adm : Admitted reps) {Λ : AddSubgroup Mode} {N : ℝ} {u : Coeff}
    (hu : Admissible Λ L u) (high : ∀ l, N < ‖kappa L l‖ → u l = 0)
    (complete : ∀ l ∈ Λ, l ≠ 0 → ‖kappa L l‖ ≤ N → ∃ p, reps p = rep l) :
    ∃ x, u = combo (basis c reps) x := by
  obtain ⟨supp, real, mean, sol, -, -⟩ := hu
  have hD : (Real.pi / D : ℝ) ≠ 0 := div_ne_zero Real.pi_pos.ne' (by exact_mod_cast scaled.1.ne')
  have decomp : ∀ p, u (reps p) = ∑ a, coord c reps u p a •
      vecC (toQ (transverse (wave c (reps p)) a)) := by
    intro p
    refine decompose (wave_ne_zero scaled (adm.nonzero p)) _ ?_
    have := sol (reps p)
    have scaled_sum : ((Real.pi / D : ℝ) : ℂ) * ∑ q, (wave c (reps p) q : ℂ) * u (reps p) q = 0 := by
      rw [← this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [kappa_eq scaled]
      push_cast
      ring
    rcases mul_eq_zero.mp scaled_sum with h | h
    · exact absurd (Complex.ofReal_eq_zero.mp h) hD
    · exact h
  have re_im : ∀ p a, ((coords c reps u (.cosine, p, a) : ℝ) : ℂ) +
      ((coords c reps u (.sine, p, a) : ℝ) : ℂ) * Complex.I = coord c reps u p a := fun p a =>
    Complex.re_add_im _
  refine ⟨coords c reps u, funext fun l => ?_⟩
  by_cases on : ∃ q, l = reps q ∨ l = -reps q
  · obtain ⟨q, rfl | rfl⟩ := on
    · rw [combo_rep c adm, decomp q]
      simp only [re_im]
    · rw [combo_neg_rep c adm]
      ext i
      rw [real (reps q) i, decomp q, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply,
        Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [PiLp.smul_apply, smul_eq_mul, map_mul, vecC, map_ratCast, ← re_im]
      congr 1
      simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
  · simp only [not_exists, not_or] at on
    rw [combo_off c reps _ fun q => on q]
    by_cases zero : l = 0
    · rw [zero]
      exact mean
    by_cases member : l ∈ Λ
    · by_cases low : ‖kappa L l‖ ≤ N
      · obtain ⟨p, hp⟩ := complete l member zero low
        rcases eq_rep_or l with h | h
        · exact absurd (h.trans hp.symm) (on p).1
        · exact absurd (h.trans (by rw [hp])) (on p).2
      · exact high l (not_le.mp low)
    · exact supp l member

/-- `coercive_of_schur` for sine rows and the transverse basis, with the Schur matrix in its
symbolic form. -/
theorem coercive_of_sineRows {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c)
    {k r : ℕ} {ν : ℚ} {N Hs d α : ℝ} {Λ : AddSubgroup Mode} {l : Fin r → Mode}
    {v : Fin r → Fin 3 → ℚ} {reps : Fin k → Mode} {T : Finset Mode} (viscosity : 0 ≤ ν)
    (cutoff : 0 ≤ N) (divergence : ∀ j, dotQ (toQ (wave c (l j))) (v j) = 0)
    (bound : H 0 L (sineRows l v) ≤ Hs) (tail : d ≤ ν * N ^ 2 - Hs / 2) (gap : α < d)
    (adm : Admitted reps)
    (complete : ∀ m ∈ Λ, m ≠ 0 → ‖kappa L m‖ ≤ N → ∃ p, reps p = rep m)
    (columns : crossColumns L N (lowSupport reps) (centreSupport l) = T)
    (schur : (Real.pi ^ 2 • ((viscousQ ν D c reps).map (fun q : ℚ => (q : ℝ)) -
          (d - α)⁻¹ • (crossQ D c l v reps T).map (fun q : ℚ => (q : ℝ))) +
        Real.pi • (strainQ D c l v reps).map (fun q : ℚ => (q : ℝ)) -
        α • (gramQ c reps).map (fun q : ℚ => (q : ℝ))).PosSemidef) :
    Coercive (ν : ℝ) L Λ (sineRows l v) α := by
  refine coercive_of_schur (basis c reps) (by exact_mod_cast viscosity) cutoff
    (sineRows_finiteSupport l v) (sineRows_solenoidal scaled divergence) bound tail gap
    (basis_lowSupport c reps) (fun u hu high => span_basis scaled adm hu high complete) ?_
  rw [schur_matrix_eq scaled ν l v adm columns]
  exact schur

/-! ### Positive semidefiniteness from a residual witness -/

/-- Gershgorin: a symmetric real matrix with `A i i ≥ ∑_(j ≠ i) |A i j|` is positive
semidefinite. -/
theorem posSemidef_of_diagonally_dominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (symm : Aᵀ = A)
    (dominant : ∀ i, ∑ j, (if j = i then 0 else |A i j|) ≤ A i i) : A.PosSemidef := by
  have herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, symm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg herm fun x => ?_
  rw [star_trivial, quadratic_eq]
  set off : ι → ι → ℝ := fun i j => if j = i then 0 else |A i j| with off_def
  have sym : ∀ i j, off i j = off j i := by
    intro i j
    have : A j i = A i j := by rw [← Matrix.transpose_apply A j i, symm]
    by_cases h : j = i
    · rw [h]
    · simp only [off_def, if_neg h, if_neg (Ne.symm h), this]
  have term : ∀ i j, (if j = i then x i ^ 2 * A i i else 0) - off i j * (x i ^ 2 + x j ^ 2) / 2 ≤
      x i * x j * A i j := by
    intro i j
    by_cases h : j = i
    · rw [h]
      simp [off_def, sq]
    · simp only [off_def, if_neg h, zero_sub]
      have h1 : |x i * x j * A i j| ≤ |A i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
        rw [abs_mul, abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      have := neg_abs_le (x i * x j * A i j)
      linarith
  have row : ∀ i, ∑ j, ((if j = i then x i ^ 2 * A i i else 0) -
      off i j * (x i ^ 2 + x j ^ 2) / 2) =
      x i ^ 2 * A i i - (x i ^ 2 * ∑ j, off i j + ∑ j, off i j * x j ^ 2) / 2 := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have swap : ∑ i, ∑ j, off i j * x j ^ 2 = ∑ i, x i ^ 2 * ∑ j, off i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [sym]; ring
  have total : ∑ i, ∑ j, ((if j = i then x i ^ 2 * A i i else 0) -
      off i j * (x i ^ 2 + x j ^ 2) / 2) = ∑ i, x i ^ 2 * (A i i - ∑ j, off i j) := by
    simp only [row, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, swap,
      mul_sub]
    ring
  have nonneg : 0 ≤ ∑ i, x i ^ 2 * (A i i - ∑ j, off i j) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dominant i))
  rw [← total] at nonneg
  exact nonneg.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j)

/-- `M = (M - C Cᵀ) + C Cᵀ`: a dominated residual against any real `C` certifies `M`. -/
theorem posSemidef_of_residual {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (C : Matrix ι ι ℝ) (residual : (M - C * Cᵀ).PosSemidef) : M.PosSemidef := by
  have psd : (C * Cᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose C
  simpa using residual.add psd

/-- The replay's soundness: an entrywise enclosure `Mlo ≤ M ≤ Mhi` of a symmetric `M` and a real
`C` with `Mlo i i - (C Cᵀ) i i ≥ ∑_(j ≠ i) max |Mlo i j - (C Cᵀ) i j| |Mhi i j - (C Cᵀ) i j|`
give `M.PosSemidef`. -/
theorem posSemidef_of_enclosure {ι : Type*} [Fintype ι] [DecidableEq ι] {M Mlo Mhi : Matrix ι ι ℝ}
    (C : Matrix ι ι ℝ) (symm : Mᵀ = M) (lo : ∀ i j, Mlo i j ≤ M i j) (hi : ∀ i j, M i j ≤ Mhi i j)
    (dominant : ∀ i, ∑ j, (if j = i then 0 else
      max |Mlo i j - (C * Cᵀ) i j| |Mhi i j - (C * Cᵀ) i j|) ≤ Mlo i i - (C * Cᵀ) i i) :
    M.PosSemidef := by
  refine posSemidef_of_residual C (posSemidef_of_diagonally_dominant ?_ fun i => ?_)
  · rw [Matrix.transpose_sub, symm, Matrix.transpose_mul, Matrix.transpose_transpose]
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((dominant i).trans ?_)
    · split_ifs
      · rfl
      · rw [Matrix.sub_apply]
        exact abs_le_max_abs_abs (by linarith [lo i j]) (by linarith [hi i j])
    · rw [Matrix.sub_apply]
      linarith [lo i i]

/-- Entrywise enclosure of `a t^2 + b t + e` for `0 ≤ lo ≤ t ≤ hi`. -/
theorem quadratic_mem {lo hi t a b e : ℝ} (nonneg : 0 ≤ lo) (htl : lo ≤ t) (hth : t ≤ hi) :
    min (a * lo ^ 2) (a * hi ^ 2) + min (b * lo) (b * hi) + e ≤ a * t ^ 2 + b * t + e ∧
      a * t ^ 2 + b * t + e ≤ max (a * lo ^ 2) (a * hi ^ 2) + max (b * lo) (b * hi) + e := by
  have s1 : lo ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ nonneg htl 2
  have s2 : t ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ (nonneg.trans htl) hth 2
  have qa : min (a * lo ^ 2) (a * hi ^ 2) ≤ a * t ^ 2 ∧ a * t ^ 2 ≤ max (a * lo ^ 2) (a * hi ^ 2) := by
    rcases le_total 0 a with ha | ha
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left s1 ha),
        (mul_le_mul_of_nonneg_left s2 ha).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left s2 ha),
        (mul_le_mul_of_nonpos_left s1 ha).trans (le_max_left _ _)⟩
  have qb : min (b * lo) (b * hi) ≤ b * t ∧ b * t ≤ max (b * lo) (b * hi) := by
    rcases le_total 0 b with hb | hb
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left htl hb),
        (mul_le_mul_of_nonneg_left hth hb).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hth hb),
        (mul_le_mul_of_nonpos_left htl hb).trans (le_max_left _ _)⟩
  constructor <;> linarith [qa.1, qa.2, qb.1, qb.2]

/-! ### The projected cross term -/

/-- `crossGram` with every column projected transverse to its wave (`leray`), the Rust
`F G_Q^-1 Fᵀ` with the transverse high basis. -/
noncomputable def projGram {ι : Type*} (L : Lengths) (N : ℝ) (s P : Finset Mode) (z : Coeff)
    (b : ι → Coeff) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (1 / 4) * ∑ k ∈ crossColumns L N P s,
    (inner ℂ (leray L k (crossCoeff L s z (b i) k)) (leray L k (crossCoeff L s z (b j) k))).re

theorem inner_leray_of_orth {L : Lengths} {k : Mode} (nonzero : k ≠ 0)
    {y : EuclideanSpace ℂ (Fin 3)} (orth : inner ℂ y (kappaC L k) = 0)
    (x : EuclideanSpace ℂ (Fin 3)) : inner ℂ y (leray L k x) = inner ℂ y x := by
  simp [leray, nonzero, inner_sub_right, inner_smul_right, orth]

theorem inner_kappaC_of_solenoidal {L : Lengths} {w : Coeff} (solenoidal : Solenoidal L w)
    (l : Mode) : inner ℂ (w l) (kappaC L l) = 0 := by
  rw [← inner_conj_symm, ← dot_eq_inner]
  simp [dot, solenoidal l]

theorem leray_combo {ι : Type*} [Fintype ι] (L : Lengths) (k : Mode)
    (c : ι → EuclideanSpace ℂ (Fin 3)) (x : ι → ℝ) :
    leray L k (∑ i, ((x i : ℝ) : ℂ) • c i) = ∑ i, ((x i : ℝ) : ℂ) • leray L k (c i) := by
  by_cases zero : k = 0
  · simp [leray, zero]
  · simp only [leray_eq_starProjection L zero, map_sum, map_smul]

theorem nonzero_of_column {L : Lengths} {N : ℝ} (cutoff : 0 ≤ N) {P s : Finset Mode} {k : Mode}
    (hk : k ∈ crossColumns L N P s) : k ≠ 0 := by
  rintro rfl
  have := (mem_crossColumns.mp hk).2
  rw [kappa_zero, norm_zero] at this
  linarith

theorem quadratic_projGram {ι : Type*} [Fintype ι] (L : Lengths) (N : ℝ) (s P : Finset Mode)
    (z : Coeff) (b : ι → Coeff) (x : ι → ℝ) :
    x ⬝ᵥ (projGram L N s P z b *ᵥ x) =
      (1 / 4) * ∑ k ∈ crossColumns L N P s, ‖leray L k (crossCoeff L s z (combo b x) k)‖ ^ 2 := by
  have expand : ∀ k, ‖leray L k (crossCoeff L s z (combo b x) k)‖ ^ 2 = ∑ i, ∑ j, x i * x j *
      (inner ℂ (leray L k (crossCoeff L s z (b i) k))
        (leray L k (crossCoeff L s z (b j) k))).re := fun k => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), crossCoeff_combo, leray_combo]
    exact re_inner_sum_sum _ _ x x
  rw [quadratic_eq]
  simp only [expand]
  rw [sum_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [projGram, Matrix.of_apply]
  ring

/-- Cauchy-Schwarz for a finite cross term with any coefficients `g`. -/
theorem cross_lower_of {T : Finset Mode} {v : Coeff} (g : Coeff) (hv : InE v) :
    -(2 * (√((1 / 4) * ∑ k ∈ T, ‖g k‖ ^ 2) * √(energy v))) ≤
      ∑ k ∈ T, (inner ℂ (v k) (g k)).re := by
  set S := ∑ k ∈ T, ‖g k‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have quarter : √((1 / 4) * S) = √S / 2 := by
    rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  have restrict : ∑ k ∈ T, ‖v k‖ ^ 2 ≤ energy v :=
    Summable.sum_le_tsum T (fun _ _ => by positivity) hv
  have cs : ∑ k ∈ T, ‖v k‖ * ‖g k‖ ≤ √(energy v) * √S :=
    (Real.sum_mul_le_sqrt_mul_sqrt T _ _).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt restrict) (Real.sqrt_nonneg _))
  have termwise : -(∑ k ∈ T, ‖v k‖ * ‖g k‖) ≤ ∑ k ∈ T, (inner ℂ (v k) (g k)).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have := (Complex.abs_re_le_norm (inner ℂ (v k) (g k))).trans (norm_inner_le_norm (v k) (g k))
    linarith [neg_abs_le (inner ℂ (v k) (g k)).re]
  rw [quarter]
  nlinarith

/-- `coercive_of_schur` with the projected cross Gram: the high field is solenoidal, so each
cross column may be replaced by its part transverse to `kappa k`. -/
theorem coercive_of_schur_leray {ι : Type*} [Fintype ι] {ν N Hs d α : ℝ} {L : Lengths}
    {Λ : AddSubgroup Mode} {z : Coeff} {s P : Finset Mode} (b : ι → Coeff)
    (viscosity : 0 ≤ ν) (cutoff : 0 ≤ N) (centre : FiniteSupport s z)
    (solenoidal : Solenoidal L z) (bound : H 0 L z ≤ Hs) (tail : d ≤ ν * N ^ 2 - Hs / 2)
    (gap : α < d) (basis : ∀ i, FiniteSupport P (b i))
    (span : ∀ u, Admissible Λ L u → (∀ l, N < ‖kappa L l‖ → u l = 0) → ∃ x, u = combo b x)
    (schur : (lowMatrix ν L z b - α • lowGram b -
      (d - α)⁻¹ • projGram L N s P z b).PosSemidef) :
    Coercive ν L Λ z α := by
  rintro w ⟨supp, real, mean, sol, hE, hD⟩
  set u := lowPart L N w with u_def
  set v := highPart L N w with v_def
  have huE : InE u := hE.lowPart
  have hvE : InE v := hE.highPart
  obtain ⟨x, hx⟩ := span u ⟨supported_lowPart supp, isReal_lowPart real, meanZero_lowPart mean,
    solenoidal_lowPart sol, huE, hD.lowPart⟩ fun l hl => lowPart_high hl
  have huP : FiniteSupport P u := hx ▸ combo_finiteSupport basis x
  have split : energyForm ν L z w = (ν * enstrophy L u + strain L z u) +
      (strainPair L z u v + strainPair L z v u) + (ν * enstrophy L v + strain L z v) := by
    have hw : strain L z w = strain L z (u + v) :=
      congrArg (strain L z) (lowPart_add_highPart L N w).symm
    rw [energyForm, enstrophy_split hD, hw, strain_add centre huE hvE]
    ring
  have highBound : d * energy v ≤ ν * enstrophy L v + strain L z v := by
    have h1 := enstrophy_highPart viscosity cutoff hE hD
    have h2 := strain_le centre solenoidal (isReal_highPart real) hvE
    have h3 : H 0 L z / 2 * energy v ≤ Hs / 2 * energy v :=
      mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg v)
    have h4 : d * energy v ≤ (ν * N ^ 2 - Hs / 2) * energy v :=
      mul_le_mul_of_nonneg_right tail (energy_nonneg v)
    have h5 := neg_abs_le (strain L z v)
    rw [← v_def] at h1
    linarith
  have cross := cross_eq (L := L) (N := N) (v := v) centre huP
    (fun k hk => highPart_low (w := w) hk)
  have project : ∑ k ∈ crossColumns L N P s, (inner ℂ (v k) (crossCoeff L s z u k)).re =
      ∑ k ∈ crossColumns L N P s, (inner ℂ (v k) (leray L k (crossCoeff L s z u k))).re :=
    Finset.sum_congr rfl fun k hk => by
      rw [inner_leray_of_orth (nonzero_of_column cutoff hk)
        (inner_kappaC_of_solenoidal (solenoidal_highPart sol) k)]
  have lower := cross_lower_of (T := crossColumns L N P s)
    (fun k => leray L k (crossCoeff L s z u k)) hvE
  have quadM := quadratic_lowMatrix (ν := ν) (L := L) centre basis x
  have quadG := energy_combo basis x
  have quadC := quadratic_projGram L N s P z b x
  rw [← hx] at quadM quadG quadC
  have psd := schur.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at psd
  rw [sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, quadM, ← quadG] at psd
  have result := schur_scalar (A := ν * enstrophy L u + strain L z u) (G := energy u)
    (X := strainPair L z u v + strainPair L z v u) gap
    (V := x ⬝ᵥ (projGram L N s P z b *ᵥ x)) (by rw [quadC]; positivity) (energy_nonneg v)
    (by linarith) (by rw [quadC, cross, project]; exact lower) highBound
  rw [energy_split (N := N) hE, split]
  exact result

/-- The transverse part `C - ((n . C) / |n|^2) n` of a Gaussian rational vector. -/
def transversePart (n : Fin 3 → ℤ) (C : Fin 3 → ℚ × ℚ) : Fin 3 → ℚ × ℚ :=
  fun a => C a - ((n a : ℚ) / (normSq n : ℚ)) • ∑ b, (n b : ℚ) • C b

theorem leray_gvecC {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {k : Mode}
    (nonzero : k ≠ 0) (C : Fin 3 → ℚ × ℚ) :
    leray L k (((Real.pi / D : ℝ) : ℂ) • gvecC C) =
      ((Real.pi / D : ℝ) : ℂ) • gvecC (transversePart (wave c k) C) := by
  have hn : (normSq (wave c k) : ℝ) ≠ 0 := by
    exact_mod_cast (normSq_pos (wave_ne_zero scaled nonzero)).ne'
  have hK : (Real.pi / D : ℝ) ≠ 0 := div_ne_zero Real.pi_pos.ne' (by exact_mod_cast scaled.1.ne')
  have hsq : ‖kappaC L k‖ ^ 2 = (Real.pi / D) ^ 2 * (normSq (wave c k) : ℝ) := by
    rw [norm_kappaC, norm_kappa_sq scaled]
  rw [leray, if_neg nonzero, hsq, kappaC_eq scaled, inner_smul_left, inner_smul_right]
  ext a
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gvecC, transversePart, vecC, toQ,
    Complex.conj_ofReal, PiLp.inner_apply, RCLike.inner_apply, toC_sub, toC_smul,
    Fin.sum_univ_three, map_intCast, Rat.cast_intCast, toC_add]
  push_cast
  field_simp

/-- The projected cross Gram over `ℚ` after `pi^2`, on the high columns `T`: twice the Rust
`F G_Q^-1 Fᵀ` without `(pi/(4D))^2`. -/
def projCrossQ {k r : ℕ} (D : ℕ) (c : Fin 3 → ℤ) (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ)
    (reps : Fin k → Mode) (T : Finset Mode) : Matrix (Index k) (Index k) ℚ :=
  Matrix.of fun i j => 1 / (4 * (D : ℚ) ^ 2) * ∑ q ∈ T, ∑ a,
    gdot (transversePart (wave c q) (crossField c l v (phase reps i) (toQ (vector c reps i)) q) a)
      (transversePart (wave c q) (crossField c l v (phase reps j) (toQ (vector c reps j)) q) a)

/-- `projGram = pi^2 projCrossQ` once the high columns are `T`. -/
theorem projGram_eq {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c) {k r : ℕ}
    {N : ℝ} (cutoff : 0 ≤ N) (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ) (reps : Fin k → Mode)
    {P T : Finset Mode} (columns : crossColumns L N P (centreSupport l) = T) :
    projGram L N (centreSupport l) P (sineRows l v) (basis c reps) =
      Real.pi ^ 2 • (projCrossQ D c l v reps T).map (fun q : ℚ => (q : ℝ)) := by
  ext i j
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast scaled.1.ne'
  rw [projGram, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, projCrossQ, Matrix.of_apply,
    smul_eq_mul, ← columns]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 := nonzero_of_column cutoff hq
  simp only [basis, crossCoeff_field scaled, leray_gvecC scaled hq0, re_inner_real_smul,
    re_inner_gvecC]
  field_simp

/-- `schur_matrix_eq` with the projected cross Gram. -/
theorem schur_matrix_eq_leray {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c)
    {k r : ℕ} (ν : ℚ) {N α d : ℝ} (cutoff : 0 ≤ N) (l : Fin r → Mode) (v : Fin r → Fin 3 → ℚ)
    {reps : Fin k → Mode} (adm : Admitted reps) {T : Finset Mode}
    (columns : crossColumns L N (lowSupport reps) (centreSupport l) = T) :
    lowMatrix (ν : ℝ) L (sineRows l v) (basis c reps) - α • lowGram (basis c reps) -
        (d - α)⁻¹ • projGram L N (centreSupport l) (lowSupport reps) (sineRows l v)
          (basis c reps) =
      Real.pi ^ 2 • ((viscousQ ν D c reps).map (fun q : ℚ => (q : ℝ)) -
          (d - α)⁻¹ • (projCrossQ D c l v reps T).map (fun q : ℚ => (q : ℝ))) +
        Real.pi • (strainQ D c l v reps).map (fun q : ℚ => (q : ℝ)) -
        α • (gramQ c reps).map (fun q : ℚ => (q : ℝ)) := by
  rw [lowMatrix_eq scaled ν l v adm, lowGram_eq c adm, projGram_eq scaled cutoff l v reps columns,
    smul_sub, smul_comm (Real.pi ^ 2) ((d - α)⁻¹)]
  abel

/-- `coercive_of_sineRows` with the projected cross Gram, the form the Rust certificate checks. -/
theorem coercive_of_sineRows_leray {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ} (scaled : Scaled L D c)
    {k r : ℕ} {ν : ℚ} {N Hs d α : ℝ} {Λ : AddSubgroup Mode} {l : Fin r → Mode}
    {v : Fin r → Fin 3 → ℚ} {reps : Fin k → Mode} {T : Finset Mode} (viscosity : 0 ≤ ν)
    (cutoff : 0 ≤ N) (divergence : ∀ j, dotQ (toQ (wave c (l j))) (v j) = 0)
    (bound : H 0 L (sineRows l v) ≤ Hs) (tail : d ≤ ν * N ^ 2 - Hs / 2) (gap : α < d)
    (adm : Admitted reps)
    (complete : ∀ m ∈ Λ, m ≠ 0 → ‖kappa L m‖ ≤ N → ∃ p, reps p = rep m)
    (columns : crossColumns L N (lowSupport reps) (centreSupport l) = T)
    (schur : (Real.pi ^ 2 • ((viscousQ ν D c reps).map (fun q : ℚ => (q : ℝ)) -
          (d - α)⁻¹ • (projCrossQ D c l v reps T).map (fun q : ℚ => (q : ℝ))) +
        Real.pi • (strainQ D c l v reps).map (fun q : ℚ => (q : ℝ)) -
        α • (gramQ c reps).map (fun q : ℚ => (q : ℝ))).PosSemidef) :
    Coercive (ν : ℝ) L Λ (sineRows l v) α := by
  refine coercive_of_schur_leray (basis c reps) (by exact_mod_cast viscosity) cutoff
    (sineRows_finiteSupport l v) (sineRows_solenoidal scaled divergence) bound tail gap
    (basis_lowSupport c reps) (fun u hu high => span_basis scaled adm hu high complete) ?_
  rw [schur_matrix_eq_leray scaled ν cutoff l v adm columns]
  exact schur

end Navier.Stokes3Analytic.EnergyBasis

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.fixture_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.fixture_scaled

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.wave_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.wave_neg

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.wave_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.wave_add

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.wave_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.wave_sub

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.kappa_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.kappa_eq

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.fixture_kappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.fixture_kappa

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.scale_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.scale_ne_zero

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.wave_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.wave_ne_zero

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.norm_kappa_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.norm_kappa_sq

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.norm_kappa_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.norm_kappa_eq

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.le_of_normSq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.le_of_normSq_le

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.lt_of_lt_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.lt_of_lt_normSq

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.not_positive_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.not_positive_neg

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.positive_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.positive_neg

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.rep_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.rep_neg

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.eq_rep_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.eq_rep_or

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.pivot_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.pivot_ne_zero

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.first_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.first_facts

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.transverse_dot_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.transverse_dot_wave

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.transverse_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.transverse_orth

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.normSq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.normSq_pos

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.normSq_first_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.normSq_first_pos

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.normSq_transverse_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.normSq_transverse_pos

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.transverse_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.transverse_ne_zero

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.decompose_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.decompose_identity

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.toC_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.toC_zero

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.toC_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.toC_add

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.toC_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.toC_smul

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.toC_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.toC_sum

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.toC_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.toC_sub

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.toC_conjQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.toC_conjQ

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.re_conj_toC_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.re_conj_toC_mul

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.inner_vecC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.inner_vecC

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.re_inner_smul_vecC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.re_inner_smul_vecC

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.re_inner_gvecC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.re_inner_gvecC

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.gvecC_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.gvecC_add

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.gvecC_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.gvecC_sum

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.dot_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.dot_smul

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.dot_vecC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.dot_vecC

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.kappaC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.kappaC_eq

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.mem_centreSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.mem_centreSupport

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.sineRows_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.sineRows_apply

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.sineRows_finiteSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.sineRows_finiteSupport

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.sineRows_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.sineRows_coord

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.sineRows_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.sineRows_isReal

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.sineRows_meanZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.sineRows_meanZero

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.sineRows_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.sineRows_solenoidal

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.neg_ne_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.neg_ne_self

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.Admitted.ne_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.Admitted.ne_neg

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.phase_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.phase_rep

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.phase_neg_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.phase_neg_rep

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.phase_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.phase_off

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.phase_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.phase_neg

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.basis_finiteSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.basis_finiteSupport

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.basis_lowSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.basis_lowSupport

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.basis_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.basis_isReal

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.basis_meanZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.basis_meanZero

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.dotQ_toQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.dotQ_toQ

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.sum_kappa_eq_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.sum_kappa_eq_dot

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.dot_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.dot_vector

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.basis_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.basis_solenoidal

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.toC_phase_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.toC_phase_ne_zero

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.basis_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.basis_ne_zero

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.norm_vecC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.norm_vecC

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.norm_rowAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.norm_rowAmp

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.sineRows_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.sineRows_at

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.sineRows_at_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.sineRows_at_neg

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.H_sineRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.H_sineRows

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.term_sum_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.term_sum_centre

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.term_add_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.term_add_centre

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.adjointTerm_sum_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.adjointTerm_sum_centre

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.adjointTerm_add_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.adjointTerm_add_centre

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.single_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.single_self

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.term_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.term_single

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.term_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.term_row

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.adjointTerm_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.adjointTerm_row

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.pairTerm_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.pairTerm_row

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.pairTerm_sineRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.pairTerm_sineRows

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.strainPair_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.strainPair_field

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.adjointTerm_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.adjointTerm_single

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.crossCoeff_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.crossCoeff_row

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.crossSummand_sineRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.crossSummand_sineRows

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.crossCoeff_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.crossCoeff_field

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.re_inner_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.re_inner_real_smul

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.gdot_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.gdot_phase

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.dotQ_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.dotQ_vector

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.re_inner_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.re_inner_basis

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.weighted_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.weighted_pair

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.lowGram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.lowGram_eq

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.enstrophyPair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.enstrophyPair_eq

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.strainPair_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.strainPair_basis

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.lowMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.lowMatrix_eq

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.crossGram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.crossGram_eq

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.schur_matrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.schur_matrix_eq

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.crossColumns_eq_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.crossColumns_eq_filter

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.decompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.decompose

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.sum_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.sum_index

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.combo_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.combo_basis

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.combo_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.combo_rep

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.combo_neg_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.combo_neg_rep

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.combo_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.combo_off

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.span_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.span_basis

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.coercive_of_sineRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.coercive_of_sineRows

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.posSemidef_of_diagonally_dominant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.posSemidef_of_diagonally_dominant

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.posSemidef_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.posSemidef_of_residual

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.posSemidef_of_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.posSemidef_of_enclosure

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.quadratic_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.quadratic_mem

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.inner_leray_of_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.inner_leray_of_orth

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.inner_kappaC_of_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.inner_kappaC_of_solenoidal

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.leray_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.leray_combo

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.nonzero_of_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.nonzero_of_column

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.quadratic_projGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.quadratic_projGram

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.cross_lower_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.cross_lower_of

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.coercive_of_schur_leray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.coercive_of_schur_leray

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.leray_gvecC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.leray_gvecC

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.projGram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.projGram_eq

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.schur_matrix_eq_leray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.schur_matrix_eq_leray

/-- info: 'Navier.Stokes3Analytic.EnergyBasis.coercive_of_sineRows_leray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyBasis.coercive_of_sineRows_leray
