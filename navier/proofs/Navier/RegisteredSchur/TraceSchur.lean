import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High trace moments for the scalar Schur block

The thirty-two scalar edge coefficients comprise thirteen ordinary pairs, one
coherent coarse pair, and two auxiliary half-side pairs. The full hanging
trace is the sum of the coherent trace and the two half-side traces. Projecting
onto the two highest modes on each half gives a small affine restriction of
the coherent pair. Projecting the auxiliary traces onto the two full-side
modes may mix them. A Bessel bound on this reverse coupling suffices.

The complete physical readout uses these hanging block identities and
includes the coherent midpoint contribution to the horizontal fine interface.
The physical registration also couples the coherent midpoint into one
ordinary horizontal side. `RegisteredTrace.registered_read_floor` includes that coupling.
-/

namespace Navier.RegisteredSchur.TraceSchur

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators RealInnerProductSpace

noncomputable section

abbrev Pair := ℝ × ℝ
abbrev Halves := Pair × Pair

def pairSq (v : Pair) : ℝ := v.1 ^ 2 + v.2 ^ 2

def halvesSq (v : Halves) : ℝ := pairSq v.1 + pairSq v.2

/-- Nine exterior pairs and four ordinary interior pairs precede the hanging block. -/
structure EdgeData where
  ordinary : Fin 13 → Pair
  coarse : Pair
  halves : Halves

def edgeSq (e : EdgeData) : ℝ :=
  (∑ i, pairSq (e.ordinary i)) + pairSq e.coarse + halvesSq e.halves

/-- Highest two Legendre coefficients of the coherent trace on the lower and
upper halves, in the east/north orientation of the registration. -/
def restrictTop (p : ℕ) (v : Pair) : Halves :=
  let s := (1 / 2 : ℝ) ^ p
  let t := (2 * (p : ℝ) + 1) * s / 2
  ((s * v.1 - t * v.2, s / 2 * v.2), (s * v.1 + t * v.2, s / 2 * v.2))

open Polynomial in
/-- The registered increasing shifted Legendre convention is `P_n(2t-1)`. -/
def mode (n : ℕ) : ℝ[X] := C ((-1:ℝ) ^ n) * (shiftedLegendre n).map (Int.castRingHom ℝ)

open Polynomial

def edgeMode (n : ℕ) : ℝ[X] := mode n - mode (n - 2)

def coherentTrace (p : ℕ) (v : Pair) : ℝ[X] :=
  C v.1 * edgeMode p + C v.2 * edgeMode (p+1)

private theorem mode_coeff (n k : ℕ) :
    (mode n).coeff k = (-1:ℝ)^n * ((-1:ℝ)^k * n.choose k * (n+k).choose n) := by
  rw [mode, coeff_C_mul, coeff_map, coeff_shiftedLegendre]
  simp

private theorem mode_at_zero (n : ℕ) : (mode n).eval 0 = (-1 : ℝ)^n := by
  rw [← coeff_zero_eq_eval_zero, mode_coeff]
  simp

private theorem mode_at_one (n : ℕ) : (mode n).eval 1 = 1 := by
  let f := (shiftedLegendre n).map (Int.castRingHom ℝ)
  have cast_eval (x : ℝ) : aeval x (shiftedLegendre n) = f.eval x := by
    rw [aeval_def, eval_map]
    rfl
  have f0 : f.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_shiftedLegendre]
    simp
  have h := shiftedLegendre_eval_symm n (1:ℝ)
  rw [cast_eval, sub_self, cast_eval, f0, mul_one] at h
  change (C ((-1:ℝ)^n) * f).eval 1 = 1
  rw [eval_mul, eval_C, h, ← mul_pow]
  norm_num

theorem edgeMode_at_endpoints {n : ℕ} (hn : 2 ≤ n) :
    (edgeMode n).eval 0 = 0 ∧ (edgeMode n).eval 1 = 0 := by
  have parity : (-1:ℝ)^n = (-1)^(n-2) := calc
    _ = (-1:ℝ)^(n-2+2) := by rw [Nat.sub_add_cancel hn]
    _ = _ := by rw [pow_add]; ring
  simp [edgeMode, mode_at_zero, mode_at_one, parity]

private theorem mode_degree (n : ℕ) : (mode n).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp [mode_coeff, Nat.choose_eq_zero_of_lt hk]

private theorem mode_lead (n : ℕ) : (mode n).coeff n = (n.centralBinom : ℝ) := by
  have sign : (-1:ℝ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  simp only [mode_coeff, Nat.choose_self, Nat.cast_one, mul_one, ← mul_assoc, sign, one_mul,
    Nat.centralBinom, ← two_mul]

private theorem mode_sublead (p : ℕ) :
    (mode (p+1)).coeff p = -((p:ℝ)+1)/2 * (p+1).centralBinom := by
  have symmetric : (2*p+1).choose p = (2*p+1).choose (p+1) := by
    simpa only [show 2*p+1-p=p+1 by omega] using (Nat.choose_symm (show p ≤ 2*p+1 by omega)).symm
  have half : (p+1).centralBinom = 2 * (2*p+1).choose (p+1) := by
    rw [Nat.centralBinom, show 2*(p+1) = 2*p+1+1 by omega, Nat.choose_succ_succ, symmetric]
    simp only [Nat.succ_eq_add_one, two_mul]
  have sign : (-1:ℝ)^p * (-1)^p = 1 := by rw [← mul_pow]; norm_num
  rw [mode_coeff, Nat.choose_succ_self_right, show p+1+p=2*p+1 by omega, half, pow_succ]
  push_cast
  linear_combination -((p:ℝ)+1) * ((2*p+1).choose (p+1) : ℝ) * sign

/-- Recover the highest two Legendre coefficients from the two highest powers
of a polynomial of degree at most `p+1`. -/
def topCoordinates (p : ℕ) (f : ℝ[X]) : Pair :=
  ((f.coeff p + ((p:ℝ)+1)/2 * f.coeff (p+1)) / p.centralBinom,
    f.coeff (p+1) / (p+1).centralBinom)

private theorem coherent_powers {p : ℕ} (hp : 4 ≤ p) (v : Pair) :
    (coherentTrace p v).coeff p =
      v.1 * p.centralBinom - v.2 * (((p:ℝ)+1)/2) * (p+1).centralBinom ∧
    (coherentTrace p v).coeff (p+1) = v.2 * (p+1).centralBinom := by
  have zero (n k : ℕ) (h : n < k) : (mode n).coeff k = 0 :=
    coeff_eq_zero_of_natDegree_lt ((mode_degree n).trans_lt h)
  simp only [coherentTrace, edgeMode, coeff_add, coeff_C_mul, coeff_sub, mode_lead, mode_sublead,
    zero (p-2) p (by omega), zero (p+1-2) p (by omega), zero p (p+1) (by omega),
    zero (p-2) (p+1) (by omega), zero (p+1-2) (p+1) (by omega)]
  constructor <;> ring

private theorem coherent_degree (p : ℕ) (v : Pair) : (coherentTrace p v).natDegree ≤ p+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have z (n : ℕ) (hn : n ≤ p+1) : (mode n).coeff k = 0 :=
    coeff_eq_zero_of_natDegree_lt ((mode_degree n).trans_lt (hn.trans_lt hk))
  simp [coherentTrace, edgeMode, coeff_C_mul, z p (by omega), z (p-2) (by omega),
    z (p+1) le_rfl, z (p-1) (by omega)]

/-- Arbitrary lower coefficients do not alter the two coordinates being extracted. -/
theorem coherent_coordinates_add_lower {p : ℕ} (hp : 4 ≤ p) (v : Pair) (f : ℝ[X])
    (hf : f.natDegree < p) : topCoordinates p (coherentTrace p v + f) = v := by
  obtain ⟨a, b⟩ := coherent_powers hp v
  have nz₀ : (p.centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero p
  have nz₁ : ((p+1).centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (p+1)
  apply Prod.ext
  · simp only [topCoordinates, coeff_add, a, b, coeff_eq_zero_of_natDegree_lt hf,
      coeff_eq_zero_of_natDegree_lt (lt_trans hf (Nat.lt_succ_self p)), add_zero]
    field_simp
    ring
  · simp [topCoordinates, b, coeff_eq_zero_of_natDegree_lt (lt_trans hf (Nat.lt_succ_self p)), nz₁]

/-- Removing the two extracted high coordinates leaves a polynomial of degree below
`p`, including after a registered affine side restriction. -/
theorem coherent_remainder_low {p : ℕ} (hp : 4 ≤ p) (f : ℝ[X]) (hf : f.natDegree ≤ p+1) :
    (f - coherentTrace p (topCoordinates p f)).natDegree < p := by
  let c := topCoordinates p f
  have hr : (f - coherentTrace p c).natDegree ≤ p-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub]
    obtain ⟨a,b⟩ := coherent_powers hp c
    have nz₀ : (p.centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero p
    have nz₁ : ((p+1).centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (p+1)
    rcases show j=p ∨ j=p+1 ∨ p+1<j by omega with h | h | h
    · subst j
      rw [a]
      simp only [c,topCoordinates]
      field_simp
      ring
    · subst j
      rw [b]
      simp [c,topCoordinates,nz₁]
    · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt h),
        coeff_eq_zero_of_natDegree_lt ((coherent_degree p c).trans_lt h), sub_self]
  exact hr.trans_lt (by omega)

private theorem translate_top {p : ℕ} (f : ℝ[X]) (hf : f.natDegree ≤ p+1) :
    (taylor 1 f).coeff p = f.coeff p + ((p:ℝ)+1)*f.coeff (p+1) ∧
    (taylor 1 f).coeff (p+1) = f.coeff (p+1) := by
  have expanded (j : ℕ) : (taylor 1 f).coeff j =
      ∑ i ∈ Finset.range (p+2), (i.choose j : ℝ) * f.coeff i := by
    rw [taylor_coeff, hasseDeriv_apply]
    simp only [Polynomial.sum_def, eval_finsetSum, eval_monomial, one_pow, mul_one]
    apply Finset.sum_subset
    · intro i hi
      exact Finset.mem_range.mpr (by have := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hf; omega)
    · intro i _ hi
      rw [notMem_support_iff.mp hi, mul_zero]
  have vanish (j : ℕ) (hj : p ≤ j) :
      (∑ i ∈ Finset.range p, (i.choose j : ℝ) * f.coeff i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hi).trans_le hj), Nat.cast_zero, zero_mul]
  rw [expanded, expanded]
  simp [Finset.sum_range_succ, vanish p le_rfl, vanish (p+1) (by omega),
    Nat.choose_succ_self_right]

/-- Certificates for both orientations computed on the full coherent polynomial.
The upper half is the translate by one of the lower half in its local coordinate. -/
theorem coherent_half_coordinates {p : ℕ} (hp : 4 ≤ p) (v : Pair) :
    let lower := (coherentTrace p v).comp (C (1/2) * X)
    (topCoordinates p lower, topCoordinates p (taylor 1 lower)) = restrictTop p v := by
  let lower := (coherentTrace p v).comp (C (1/2) * X)
  change (topCoordinates p lower, topCoordinates p (taylor 1 lower)) = restrictTop p v
  have deg : lower.natDegree ≤ p+1 := by
    rw [show lower.natDegree = (coherentTrace p v).natDegree by
      simp only [lower, natDegree_comp, natDegree_C_mul_X _ (by norm_num : (1/2:ℝ) ≠ 0), mul_one]]
    exact coherent_degree p v
  obtain ⟨h₀, h₁⟩ := coherent_powers hp v
  obtain ⟨u₀, u₁⟩ := translate_top lower deg
  have l₀ : lower.coeff p = (v.1 * p.centralBinom -
      v.2 * (((p:ℝ)+1)/2) * (p+1).centralBinom) * (1/2:ℝ)^p := by
    rw [show lower.coeff p = _ by exact comp_C_mul_X_coeff, h₀]
  have l₁ : lower.coeff (p+1) = v.2 * (p+1).centralBinom * ((1/2:ℝ)^p/2) := by
    dsimp only [lower]
    rw [comp_C_mul_X_coeff, h₁, pow_succ]
    ring
  have relation : ((p:ℝ)+1) * (p+1).centralBinom =
      2 * (2*(p:ℝ)+1) * p.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ p
  have nz₀ : (p.centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero p
  have nz₁ : ((p+1).centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (p+1)
  simp only [topCoordinates, restrictTop, u₀, u₁, l₀, l₁, Prod.mk.injEq]
  constructor <;> constructor
  · apply (div_eq_iff nz₀).2
    linear_combination -(v.2 * (1/2:ℝ)^p / 4) * relation
  · field_simp
  · apply (div_eq_iff nz₀).2
    linear_combination (v.2 * (1/2:ℝ)^p / 4) * relation
  · field_simp

theorem restrictTop_sq (p : ℕ) (v : Pair) :
    halvesSq (restrictTop p v) =
      2 * ((1 / 2 : ℝ) ^ p) ^ 2 * v.1 ^ 2 +
      (((2 * (p : ℝ) + 1) ^ 2 + 1) / 2) * ((1 / 2 : ℝ) ^ p) ^ 2 * v.2 ^ 2 := by
  simp only [halvesSq, restrictTop, pairSq]
  ring

private theorem decay {p : ℕ} (hp : 4 ≤ p) :
    (1 / 2 : ℝ) ^ p ≤ 1 / 16 ∧ (2 * (p : ℝ) + 1) * (1 / 2 : ℝ) ^ p ≤ 9 / 16 := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have hsmall := ih.1
    have hweighted := ih.2
    rw [pow_succ, Nat.cast_succ]
    constructor <;> linarith

theorem restrictTop_small {p : ℕ} (hp : 4 ≤ p) (v : Pair) :
    halvesSq (restrictTop p v) ≤ pairSq v / 6 := by
  obtain ⟨hs, ht⟩ := decay hp
  have s0 : 0 ≤ (1 / 2 : ℝ) ^ p := by positivity
  have t0 : 0 ≤ (2 * (p : ℝ) + 1) * (1 / 2 : ℝ) ^ p := by positivity
  have hs2 := pow_le_pow_left₀ s0 hs 2
  have ht2 := pow_le_pow_left₀ t0 ht 2
  have hlow : 2 * ((1 / 2 : ℝ) ^ p) ^ 2 ≤ 1 / 6 := by nlinarith only [hs2]
  have hhigh : (((2 * (p : ℝ) + 1) ^ 2 + 1) / 2) * ((1 / 2 : ℝ) ^ p) ^ 2 ≤ 1 / 6 := by
    nlinarith only [hs2, ht2]
  rw [restrictTop_sq, pairSq]
  linarith only [mul_le_mul_of_nonneg_right hlow (sq_nonneg v.1),
    mul_le_mul_of_nonneg_right hhigh (sq_nonneg v.2)]

/-- The reverse projection `B` retains all coefficients of the two auxiliary
half traces. The small forward coupling only uses the top two coefficients. -/
def readTop (p : ℕ) (B : Halves → Pair) (e : EdgeData) : EdgeData :=
  ⟨e.ordinary, e.coarse + B e.halves, e.halves + restrictTop p e.coarse⟩

private theorem pair_young (v w : Pair) :
    pairSq v ≤ 3 * pairSq (v + w) + (3 / 2) * pairSq w := by
  rcases v with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  change a^2 + b^2 ≤ 3 * ((a+c)^2+(b+d)^2) + 3/2*(c^2+d^2)
  nlinarith only [sq_nonneg (2*a+3*c), sq_nonneg (2*b+3*d)]

private theorem halves_young (v w : Halves) :
    halvesSq v ≤ 3 * halvesSq (v + w) + (3 / 2) * halvesSq w := by
  change pairSq v.1 + pairSq v.2 ≤ 3 * (pairSq (v.1 + w.1) + pairSq (v.2 + w.2)) +
    (3 / 2) * (pairSq w.1 + pairSq w.2)
  linarith only [pair_young v.1 w.1, pair_young v.2 w.2]

theorem hanging_recovery {p : ℕ} (hp : 4 ≤ p) (B : Halves → Pair)
    (reverse_bound : ∀ y, pairSq (B y) ≤ 2 * halvesSq y) (x : Pair) (y : Halves) :
    pairSq x + halvesSq y ≤ 48 * (pairSq (x + B y) + halvesSq (y + restrictTop p x)) := by
  have gpos : 0 ≤ pairSq (x + B y) := by unfold pairSq; positivity
  linarith only [pair_young x (B y), halves_young y (restrictTop p x),
    reverse_bound y, restrictTop_small hp x, gpos]

/-- Pair on the unit interval. -/
def intervalPair (a b : Polynomial ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, a.eval x * b.eval x

/-- Physical subinterval pair, used on the auxiliary quarter rectangles. -/
def pairOn (lo hi : ℝ) (a b : Polynomial ℝ) : ℝ := ∫ x in lo..hi, a.eval x * b.eval x

theorem pair_by_parts (lo hi : ℝ) (a b : Polynomial ℝ) :
    pairOn lo hi a.derivative b + pairOn lo hi a b.derivative =
      a.eval hi * b.eval hi - a.eval lo * b.eval lo := by
  unfold pairOn
  rw [← intervalIntegral.integral_add (μ := MeasureTheory.volume)
    (f := fun x : ℝ => a.derivative.eval x * b.eval x)
    (g := fun x : ℝ => a.eval x * b.derivative.eval x)
    ((a.derivative.continuous.mul b.continuous).intervalIntegrable lo hi)
    ((a.continuous.mul b.derivative.continuous).intervalIntegrable lo hi)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => a.eval x * b.eval x)
  · intro x _
    exact (a.hasDerivAt x).mul (b.hasDerivAt x)
  · exact ((a.derivative.continuous.mul b.continuous).add
      (a.continuous.mul b.derivative.continuous)).intervalIntegrable lo hi

/-- Work of the gradient of `a(s)b(t)` against the curl of `normal(s)primitive(t)`.
The normal component of the curl is `normal(s) primitive'(t)`. -/
def curlWork (a b normal primitive : Polynomial ℝ) : ℝ :=
  intervalPair a.derivative normal * intervalPair b primitive.derivative -
    intervalPair a normal.derivative * intervalPair b.derivative primitive

/-- Green's identity on the unit square. Endpoint-vanishing tangential primitives
isolate the east trace, including all modes of the polynomial being measured. -/
theorem east_curl_extracts (a b normal primitive : Polynomial ℝ)
    (west : normal.eval 0 = 0) (east : normal.eval 1 = 1)
    (south : primitive.eval 0 = 0) (north : primitive.eval 1 = 0) :
    curlWork a b normal primitive = a.eval 1 * intervalPair b primitive.derivative := by
  have hn := pair_by_parts 0 1 a normal
  have ht := pair_by_parts 0 1 b primitive
  change intervalPair a.derivative normal + intervalPair a normal.derivative = _ at hn
  change intervalPair b.derivative primitive + intervalPair b primitive.derivative = _ at ht
  simp only [west, east, mul_one, mul_zero, sub_zero] at hn
  simp only [south, north, mul_zero, sub_zero] at ht
  unfold curlWork
  rw [show intervalPair b.derivative primitive = -intervalPair b primitive.derivative by linarith,
    ← hn]
  ring

/-- A finite polynomial expansion gives the same Green identity term by term. -/
theorem east_tensor_sum {ι : Type*} (s : Finset ι) (a b : ι → Polynomial ℝ)
    (normal primitive : Polynomial ℝ) (west : normal.eval 0 = 0) (east : normal.eval 1 = 1)
    (south : primitive.eval 0 = 0) (north : primitive.eval 1 = 0) :
    ∑ i ∈ s, curlWork (a i) (b i) normal primitive =
      ∑ i ∈ s, (a i).eval 1 * intervalPair (b i) primitive.derivative :=
  Finset.sum_congr rfl fun i _ => east_curl_extracts (a i) (b i) _ _ west east south north

/-- An auxiliary quarter contributes its entire half-trace to a full-side curl
test. Its west, north, and south seams give zero because the auxiliary
potential vanishes there. The measuring primitive may be nonzero on those seams. -/
theorem auxiliary_quarter_curl {bot top : ℝ} (a b normal primitive : Polynomial ℝ)
    (west_aux : a.eval (1/2) = 0) (south_aux : b.eval bot = 0) (north_aux : b.eval top = 0)
    (east : normal.eval 1 = 1) :
    pairOn (1/2) 1 a.derivative normal * pairOn bot top b primitive.derivative -
      pairOn (1/2) 1 a normal.derivative * pairOn bot top b.derivative primitive =
      a.eval 1 * pairOn bot top b primitive.derivative := by
  have hn := pair_by_parts (1/2) 1 a normal
  have ht := pair_by_parts bot top b primitive
  simp only [west_aux, east, mul_one, zero_mul, sub_zero] at hn
  simp only [south_aux, north_aux, zero_mul, sub_zero] at ht
  rw [show pairOn bot top b.derivative primitive = -pairOn bot top b primitive.derivative by linarith,
    ← hn]
  ring

/-- The registered auxiliary normal power and the full half-side polynomial
discharge all three seam conditions. The lower and upper supports use
`k = 0` and `k = 1` respectively. -/
theorem registered_quarter_curl {p j : ℕ} (hp : 4 ≤ p) (hj : 2 ≤ j)
    (k : ℝ) (primitive : ℝ[X]) :
    let a := (C 2 * X - 1 : ℝ[X]) ^ (3*p)
    let b := (edgeMode j).comp (C 2 * X - C k)
    let normal : ℝ[X] := X ^ (3*p)
    pairOn (1/2) 1 a.derivative normal * pairOn (k/2) ((k+1)/2) b primitive.derivative -
      pairOn (1/2) 1 a normal.derivative * pairOn (k/2) ((k+1)/2) b.derivative primitive =
      pairOn (k/2) ((k+1)/2) b primitive.derivative := by
  dsimp only
  have hpos : 3*p ≠ 0 := by omega
  have hz : ((C 2 * X - 1 : ℝ[X]) ^ (3*p)).eval (1/2) = 0 := by
    norm_num [eval_pow, eval_sub, eval_mul, eval_C, eval_X, hpos]
  have ho : ((C 2 * X - 1 : ℝ[X]) ^ (3*p)).eval 1 = 1 := by
    norm_num [eval_pow, eval_sub, eval_mul, eval_C, eval_X]
  have bot : ((edgeMode j).comp (C 2 * X - C k)).eval (k/2) = 0 := by
    rw [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_C,
      show 2*(k/2)-k=0 by ring, (edgeMode_at_endpoints hj).1]
  have top : ((edgeMode j).comp (C 2 * X - C k)).eval ((k+1)/2) = 0 := by
    rw [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_C,
      show 2*((k+1)/2)-k=1 by ring, (edgeMode_at_endpoints hj).2]
  rw [auxiliary_quarter_curl _ _ _ _ hz bot top (by simp), ho, one_mul]

/-- Squared norm of the unit-square curl of `s^(3p) J_(n+1)(t)/2` obtained
from the one-dimensional scalar Grams. The two selected orders are `p,p+1`. -/
def curlEnergy (p n : ℕ) : ℝ :=
  ((3 * (p : ℝ)) ^ 2 / (6 * p - 1)) * (1 / (2 * n + 3) + 1 / (2 * n - 1)) / 4 +
    (2 * (n : ℝ) + 1) / (6 * p + 1)

theorem curlEnergy_le_one {p n : ℕ} (hp : 4 ≤ p) (hn : p ≤ n) (hn' : n ≤ p + 1) :
    curlEnergy p n ≤ 1 := by
  have pr : 4 ≤ (p : ℝ) := by exact_mod_cast hp
  have nr : (p : ℝ) ≤ n := by exact_mod_cast hn
  have nr' : (n : ℝ) ≤ p + 1 := by exact_mod_cast hn'
  have low : 0 < 2 * (n : ℝ) - 1 := by linarith
  have norm_pos : 0 < 6 * (p : ℝ) - 1 := by linarith
  have normal : (3 * (p : ℝ)) ^ 2 / (6 * p - 1) ≤ 2 * n - 1 := by
    apply (div_le_iff₀ norm_pos).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr nr) norm_pos.le,
      mul_nonneg (sub_nonneg.mpr pr) (show (0:ℝ) ≤ p by positivity), pr]
  have mass : 1 / (2 * (n : ℝ) + 3) + 1 / (2 * n - 1) ≤ 2 / (2 * n - 1) := by
    rw [show (2:ℝ) / (2*n-1) = 1/(2*n-1) + 1/(2*n-1) by ring]
    exact add_le_add (one_div_le_one_div_of_le low (show 2 * (n:ℝ) - 1 ≤ 2*n+3 by linarith))
      (le_refl _)
  have one : ((3 * (p : ℝ)) ^ 2 / (6 * p - 1)) *
      (1 / (2 * n + 3) + 1 / (2 * n - 1)) ≤ 2 := by
    calc
      _ ≤ (2 * (n : ℝ) - 1) * (2 / (2 * n - 1)) := mul_le_mul normal mass (by positivity) low.le
      _ = 2 := by field_simp
  have last : (2 * (n : ℝ) + 1) / (6 * p + 1) ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  unfold curlEnergy
  linarith only [one, last]

abbrev RowIndex := (Fin 13 × Bool) ⊕ (Bool ⊕ (Bool × Bool))

private def selectPair (v : Pair) (high : Bool) : ℝ := if high then v.2 else v.1

def EdgeData.value (e : EdgeData) : RowIndex → ℝ
  | .inl (i,h) => selectPair (e.ordinary i) h
  | .inr (.inl h) => selectPair e.coarse h
  | .inr (.inr (upper,h)) => selectPair (if upper then e.halves.2 else e.halves.1) h

end
end Navier.RegisteredSchur.TraceSchur

/-- info: 'Navier.RegisteredSchur.TraceSchur.coherent_half_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.TraceSchur.coherent_half_coordinates
