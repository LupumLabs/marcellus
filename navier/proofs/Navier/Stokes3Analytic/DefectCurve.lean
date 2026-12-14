import Navier.Stokes3Analytic.DefectSpec
import Navier.Stokes3Analytic.TubeEnergy
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The reference curve that a Bernstein record encodes (`bernstein.rs`, `codec.rs`).

Row `r` with frequency `l` stands for `2 b_l sin(kappa_l . x)`, `b_l` real, so in the `e^(i kappa
. x)` coefficients of `Coeff` the signed input `i` (the row for `i < R`, its conjugate `-l`
carrying `-b_l` above) puts `-i sgn_i b` at `toMode (sig i)` (`sre`, `sfield`); the field is odd
in the mode, hence real and mean zero, whatever the rows. Control `k` of cell `c` is the packed
`m 2^e/d` of `mant c k`, one scale for every component (`amp`, `control`). Cell `c` is `[c h, (c + 1)
h]`, `s = (t - c h)/h`, and the curve is `sum_(k <= 6) B_k^6(s) control c k` (`poly`); cell `c + 1`
reads control `6 (c + 1) = 6 c + 6`, so consecutive cells share the end control by the layout and
the curve is continuous (`poly_one`, `poly_zero`). `curve` picks the cell `min (floor (t/h)) (C -
1)`; the empty record has the zero curve. The derivative on cell `c` is `rate`, `(6/h) sum_(k < 6)
B_k^5(s) (control c (k + 1) - control c k)`.

`curve_reference`: `0 < h` and `solOk` on every cell give `Reference fixtureLengths s0 (C h) curve`
for the signed rows `s0`; `curve_cell`: they give `Cell s0 (C h) curve (rate c) (c h) ((c + 1) h)`
for `c < C`. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Finset Lattice Energy TubeEnergy

/-! ### Modes of triples -/

/-- The triple of a mode. -/
def ofMode (μ : Mode) : Z3 := (μ 0, μ 1, μ 2)

theorem ofMode_toMode (l : Z3) : ofMode (toMode l) = l := by
  obtain ⟨a, b, c⟩ := l
  rfl

theorem toMode_ofMode (μ : Mode) : toMode (ofMode μ) = μ := by
  funext i
  fin_cases i <;> rfl

theorem toMode_injective : Function.Injective toMode := fun a b h => by
  rw [← ofMode_toMode a, h, ofMode_toMode]

theorem toMode_add3 (a b : Z3) : toMode (add3 a b) = toMode a + toMode b := by
  funext i
  fin_cases i <;> simp [toMode, add3]

theorem neg3_neg3 (a : Z3) : neg3 (neg3 a) = a := by
  obtain ⟨a, b, c⟩ := a
  simp [neg3]

theorem toMode_neg3 (a : Z3) : toMode (neg3 a) = -toMode a := by
  funext i
  fin_cases i <;> simp [toMode, neg3]

theorem cmp_wave_neg3 (l : Z3) (a : ℕ) : cmp (wave (neg3 l)) a = -cmp (wave l) a := by
  rcases a with _ | _ | a <;> simp [cmp, wave, neg3]

/-- `B_k^n(s)`. -/
noncomputable def bp (n k : ℕ) (s : ℝ) : ℝ := (bernsteinPolynomial ℝ n k).eval s

namespace BRecord

variable (B : BRecord)

/-! ### Signed inputs -/

/-- The conjugate signed input. -/
def cj (i : ℕ) : ℕ := if i < B.R then i + B.R else i - B.R

theorem base_lt {i : ℕ} (h : i < 2 * B.R) : B.base i < B.R := by
  unfold base
  split_ifs <;> omega

theorem sig_eq {i : ℕ} : B.sig i = B.row (B.base i) ∨ B.sig i = neg3 (B.row (B.base i)) := by
  unfold sig base
  split_ifs <;> simp

theorem cmp_wave_sig (i a : ℕ) :
    cmp (wave (B.sig i)) a = B.sgn i * cmp (wave (B.row (B.base i))) a := by
  unfold sig sgn base
  split_ifs <;> simp [cmp_wave_neg3]

theorem cj_lt {i : ℕ} (h : i < 2 * B.R) : B.cj i < 2 * B.R := by
  unfold cj
  split_ifs <;> omega

theorem cj_cj {i : ℕ} (h : i < 2 * B.R) : B.cj (B.cj i) = i := by
  unfold cj
  split_ifs <;> omega

theorem sig_cj {i : ℕ} (h : i < 2 * B.R) : B.sig (B.cj i) = neg3 (B.sig i) := by
  unfold sig cj
  split_ifs <;> first | omega | simp [neg3_neg3]

theorem sgn_cj {i : ℕ} (h : i < 2 * B.R) : B.sgn (B.cj i) = -B.sgn i := by
  unfold sgn cj
  split_ifs <;> omega

theorem base_cj {i : ℕ} (h : i < 2 * B.R) : B.base (B.cj i) = B.base i := by
  unfold base cj
  split_ifs <;> omega

/-- Conjugation permutes the signed inputs. -/
theorem sum_cj {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ range (2 * B.R), f (B.cj i) = ∑ i ∈ range (2 * B.R), f i :=
  sum_nbij' B.cj B.cj (fun _ hi => mem_range.2 (B.cj_lt (mem_range.1 hi)))
    (fun _ hi => mem_range.2 (B.cj_lt (mem_range.1 hi)))
    (fun _ hi => B.cj_cj (mem_range.1 hi)) (fun _ hi => B.cj_cj (mem_range.1 hi))
    fun _ _ => rfl

/-! ### Sine fields -/

/-- The signed modes. -/
def s0 : Finset Mode := (range (2 * B.R)).image fun i => toMode (B.sig i)

/-- The real amplitude at `μ` of the row amplitudes `A`: `sgn_i A (base i)` over `sig i = μ`. -/
noncomputable def sre (A : ℕ → ℕ → ℝ) (μ : Mode) (a : ℕ) : ℝ :=
  ∑ i ∈ range (2 * B.R), if toMode (B.sig i) = μ then (B.sgn i : ℝ) * A (B.base i) a else 0

/-- The field `-i sre`: row amplitude `b` stands for `2 b sin(kappa . x)`. -/
noncomputable def sfield (A : ℕ → ℕ → ℝ) : Coeff := fun μ =>
  WithLp.toLp 2 fun a : Fin 3 => -Complex.I * (B.sre A μ a : ℂ)

theorem sfield_apply (A : ℕ → ℕ → ℝ) (μ : Mode) (a : Fin 3) :
    B.sfield A μ a = -Complex.I * (B.sre A μ a : ℂ) := rfl

theorem sre_neg (A : ℕ → ℕ → ℝ) (μ : Mode) (a : ℕ) : B.sre A (-μ) a = -B.sre A μ a := by
  unfold sre
  rw [← B.sum_cj, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  simp only [B.sig_cj hi, B.sgn_cj hi, B.base_cj hi, toMode_neg3, neg_inj]
  split_ifs <;> push_cast <;> ring

theorem sre_out (A : ℕ → ℕ → ℝ) {μ : Mode} (h : μ ∉ B.s0) (a : ℕ) : B.sre A μ a = 0 :=
  sum_eq_zero fun i hi => if_neg fun e => h (mem_image.2 ⟨i, hi, e⟩)

theorem sre_sum {ι : Type*} (S : Finset ι) (w : ι → ℝ) (A : ι → ℕ → ℕ → ℝ) (μ : Mode) (a : ℕ) :
    B.sre (fun r a => ∑ k ∈ S, w k * A k r a) μ a = ∑ k ∈ S, w k * B.sre (A k) μ a := by
  unfold sre
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · exact sum_congr rfl fun k _ => by ring
  · simp

theorem sre_sub (A A' : ℕ → ℕ → ℝ) (μ : Mode) (a : ℕ) :
    B.sre (fun r a => A r a - A' r a) μ a = B.sre A μ a - B.sre A' μ a := by
  unfold sre
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem sfield_finite (A : ℕ → ℕ → ℝ) : FiniteSupport B.s0 (B.sfield A) := fun μ h => by
  ext a
  simp [sfield_apply, B.sre_out A h]

theorem sfield_real (A : ℕ → ℕ → ℝ) : IsReal (B.sfield A) := fun μ a => by
  rw [sfield_apply, sfield_apply, B.sre_neg]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

theorem sfield_mean (A : ℕ → ℕ → ℝ) : MeanZero (B.sfield A) := by
  ext a
  have h := B.sre_neg A 0 a
  rw [neg_zero] at h
  simp [sfield_apply, show B.sre A 0 a = 0 by linarith]

/-- Solenoidal row amplitudes give a solenoidal field. -/
theorem sfield_solenoidal (A : ℕ → ℕ → ℝ)
    (hA : ∀ r < B.R, ∑ a ∈ range 3, (cmp (wave (B.row r)) a : ℝ) * A r a = 0) :
    Solenoidal fixtureLengths (B.sfield A) := fun μ => by
  have key : ∑ a ∈ range 3, Real.pi / (problem.D : ℝ) * cmp (wave (ofMode μ)) a * B.sre A μ a =
      0 := by
    unfold sre
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    have hb := B.base_lt (mem_range.1 hi)
    by_cases e : toMode (B.sig i) = μ
    · subst e
      simp only [if_pos, ofMode_toMode, B.cmp_wave_sig]
      have h0 := hA _ hb
      have : ∀ a, Real.pi / (problem.D : ℝ) * ((B.sgn i : ℤ) * cmp (wave (B.row (B.base i))) a : ℤ) *
          ((B.sgn i : ℝ) * A (B.base i) a) = Real.pi / (problem.D : ℝ) * (B.sgn i : ℝ) ^ 2 *
          ((cmp (wave (B.row (B.base i))) a : ℝ) * A (B.base i) a) := fun a => by push_cast; ring
      simp only [this, ← mul_sum, h0, mul_zero]
    · simp [e]
  have hk : ∀ i : Fin 3, kappa fixtureLengths μ i =
      Real.pi / (problem.D : ℝ) * cmp (wave (ofMode μ)) i := fun i => by
    rw [← kappa_wave, toMode_ofMode]
  simp only [sfield_apply, hk, Fin.sum_univ_three]
  simp only [sum_range_succ, sum_range_zero, zero_add] at key
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  have key' := congrArg (fun x : ℝ => (x : ℂ)) key
  push_cast at key' ⊢
  linear_combination (-Complex.I) * key'

/-! ### The curve -/

/-- Component `a` of control `k` of cell `c`, row `r`: `m 2^e/d`. -/
noncomputable def amp (c k r a : ℕ) : ℝ := B.sigma * B.mant c k r a

/-- Control `k` of cell `c`. -/
noncomputable def control (c k : ℕ) : Coeff := B.sfield (B.amp c k)

/-- Node `c`: `c h`. -/
noncomputable def τ (c : ℕ) : ℝ := c * B.h

/-- The horizon `C h`. -/
noncomputable def span : ℝ := B.cells * B.h

/-- The cell coordinate `(t - c h)/h`. -/
noncomputable def coord (c : ℕ) (t : ℝ) : ℝ := (t - B.τ c) / B.h

/-- The cell of `t`: `min (floor (t/h)) (C - 1)`. -/
noncomputable def cellOf (t : ℝ) : ℕ := min ⌊t / B.h⌋₊ (B.cells - 1)

/-- The row amplitudes of cell `c` at `s`. -/
noncomputable def pamp (c : ℕ) (s : ℝ) (r a : ℕ) : ℝ := ∑ k ∈ range 7, bp 6 k s * B.amp c k r a

/-- The row amplitudes of the derivative on cell `c` at `s`. -/
noncomputable def ramp (c : ℕ) (s : ℝ) (r a : ℕ) : ℝ :=
  ∑ k ∈ range 6, 6 / B.h * bp 5 k s * (B.amp c (k + 1) r a - B.amp c k r a)

/-- `sum_k B_k^6(s) control c k`. -/
noncomputable def poly (c : ℕ) (s : ℝ) : Coeff := B.sfield (B.pamp c s)

/-- The recorded reference curve. -/
noncomputable def curve (t : ℝ) : Coeff :=
  if B.cells = 0 then 0 else B.poly (B.cellOf t) (B.coord (B.cellOf t) t)

/-- Its derivative on cell `c`. -/
noncomputable def rate (c : ℕ) (t : ℝ) : Coeff := B.sfield (B.ramp c (B.coord c t))

/-! ### Bernstein facts -/

end BRecord

theorem continuous_bp (n k : ℕ) : Continuous (bp n k) :=
  (Polynomial.differentiable _).continuous

theorem bp_zero (n k : ℕ) : bp n k 0 = if k = 0 then 1 else 0 := bernsteinPolynomial.eval_at_0 ℝ n k

theorem bp_one (n k : ℕ) : bp n k 1 = if k = n then 1 else 0 := bernsteinPolynomial.eval_at_1 ℝ n k

/-- `d/ds B_k^6 = 6 (B_(k-1)^5 - B_k^5)`, `B_(-1)^5 = 0`. -/
noncomputable def d6 (k : ℕ) (s : ℝ) : ℝ := 6 * ((if k = 0 then 0 else bp 5 (k - 1) s) - bp 5 k s)

theorem hasDerivAt_bp6 (k : ℕ) (s : ℝ) : HasDerivAt (bp 6 k) (d6 k s) s := by
  refine (Polynomial.hasDerivAt (bernsteinPolynomial ℝ 6 k) s).congr_deriv ?_
  rcases k with _ | k
  · simp [bernsteinPolynomial.derivative_zero, d6, bp]
  · rw [bernsteinPolynomial.derivative_succ]
    simp [d6, bp]

/-- Summation by parts of the derivative. -/
theorem d6_sum {E : Type*} [AddCommGroup E] [Module ℂ E] (X : ℕ → E) (w s : ℝ) :
    ∑ k ∈ range 7, ((d6 k s * w : ℝ) : ℂ) • X k =
      ∑ k ∈ range 6, ((w * 6 * bp 5 k s : ℝ) : ℂ) • (X (k + 1) - X k) := by
  have h6 : bp 5 6 s = 0 := by simp [bp, bernsteinPolynomial.eq_zero_of_lt]
  simp only [sum_range_succ, sum_range_zero, d6, h6]
  norm_num
  module

namespace BRecord

variable (B : BRecord)

/-! ### The curve on a cell -/

theorem sfield_sum (S : Finset ℕ) (w : ℕ → ℝ) (A : ℕ → ℕ → ℕ → ℝ) (μ : Mode) :
    B.sfield (fun r a => ∑ k ∈ S, w k * A k r a) μ = ∑ k ∈ S, ((w k : ℝ) : ℂ) • B.sfield (A k) μ := by
  ext a
  rw [sfield_apply, B.sre_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, sfield_apply, smul_eq_mul]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem poly_eq (c : ℕ) (s : ℝ) (μ : Mode) :
    B.poly c s μ = ∑ k ∈ range 7, ((bp 6 k s : ℝ) : ℂ) • B.control c k μ :=
  B.sfield_sum _ _ (fun k => B.amp c k) μ

theorem rate_eq (c : ℕ) (t : ℝ) (μ : Mode) :
    B.rate c t μ = ∑ k ∈ range 6, ((6 / B.h * bp 5 k (B.coord c t) : ℝ) : ℂ) •
      (B.control c (k + 1) μ - B.control c k μ) := by
  have hr : B.ramp c (B.coord c t) = fun r a => ∑ k ∈ range 6,
      6 / B.h * bp 5 k (B.coord c t) * (B.amp c (k + 1) r a - B.amp c k r a) := rfl
  rw [rate, hr, B.sfield_sum _ _ (fun k r a => B.amp c (k + 1) r a - B.amp c k r a)]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  ext a
  simp only [sfield_apply, B.sre_sub, PiLp.sub_apply, control]
  push_cast
  ring

theorem pamp_zero (c : ℕ) : B.pamp c 0 = B.amp c 0 := by
  funext r a
  simp [pamp, bp_zero]

theorem pamp_one (c : ℕ) : B.pamp c 1 = B.amp c 6 := by
  funext r a
  simp [pamp, bp_one]

/-- Consecutive cells share the end control: control `6 (c + 1)` is control `6 c + 6`. -/
theorem amp_join (c : ℕ) : B.amp (c + 1) 0 = B.amp c 6 := by
  funext r a
  simp only [amp, mant, show 6 * (c + 1) + 0 = 6 * c + 6 by ring]

theorem poly_zero (c : ℕ) : B.poly c 0 = B.control c 0 := by rw [poly, pamp_zero, control]

theorem poly_one (c : ℕ) : B.poly c 1 = B.control c 6 := by rw [poly, pamp_one, control]

theorem poly_join (c : ℕ) : B.poly (c + 1) 0 = B.poly c 1 := by
  rw [poly_zero, poly_one, control, control, amp_join]

/-- The derivative of the cell polynomial in `t` is the rate. -/
theorem hasDerivAt_poly (hh : 0 < (B.h : ℝ)) (c : ℕ) (μ : Mode) (t : ℝ) :
    HasDerivAt (fun t => B.poly c (B.coord c t) μ) (B.rate c t μ) t := by
  simp only [poly_eq, rate_eq]
  have hs : HasDerivAt (B.coord c) (1 / B.h) t := ((hasDerivAt_id t).sub_const _).div_const _
  have each : ∀ k ∈ range 7, HasDerivAt (fun t => ((bp 6 k (B.coord c t) : ℝ) : ℂ) • B.control c k μ)
      (((d6 k (B.coord c t) * (1 / B.h) : ℝ) : ℂ) • B.control c k μ) t := fun k _ =>
    (((hasDerivAt_bp6 k _).comp t hs).ofReal_comp).smul_const _
  refine (HasDerivAt.fun_sum each).congr_deriv ?_
  rw [d6_sum]
  refine sum_congr rfl fun k _ => ?_
  congr 2
  field_simp

theorem continuous_poly (hh : 0 < (B.h : ℝ)) (c : ℕ) (μ : Mode) :
    Continuous fun t => B.poly c (B.coord c t) μ :=
  continuous_iff_continuousAt.2 fun t => (B.hasDerivAt_poly hh c μ t).continuousAt

theorem continuous_rate (c : ℕ) (μ : Mode) : Continuous fun t => B.rate c t μ := by
  simp only [rate_eq, coord]
  have := continuous_bp 5
  fun_prop

theorem cellOf_eq {c : ℕ} {t : ℝ} (hh : 0 < (B.h : ℝ)) (hc : c < B.cells) (h1 : B.τ c ≤ t)
    (h2 : t < B.τ (c + 1)) : B.cellOf t = c := by
  have hf : ⌊t / B.h⌋₊ = c := by
    have h0 : 0 ≤ t / B.h := div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans h1) hh.le
    rw [Nat.floor_eq_iff h0, le_div_iff₀ hh, div_lt_iff₀ hh]
    simp only [τ] at h1 h2
    push_cast at h2
    exact ⟨h1, h2⟩
  rw [cellOf, hf]
  omega

theorem floor_node {c : ℕ} (hh : 0 < (B.h : ℝ)) : ⌊B.τ c / B.h⌋₊ = c := by
  rw [τ, mul_div_assoc, div_self hh.ne', mul_one, Nat.floor_natCast]

theorem coord_self (c : ℕ) : B.coord c (B.τ c) = 0 := by simp [coord]

theorem coord_succ (hh : 0 < (B.h : ℝ)) (c : ℕ) : B.coord c (B.τ (c + 1)) = 1 := by
  rw [coord, τ, τ]
  push_cast
  field_simp
  ring

/-- On cell `c`, closed, the curve is the cell polynomial. -/
theorem curve_eq {c : ℕ} {t : ℝ} (hh : 0 < (B.h : ℝ)) (hc : c < B.cells)
    (ht : t ∈ Set.Icc (B.τ c) (B.τ (c + 1))) : B.curve t = B.poly c (B.coord c t) := by
  have hne : B.cells ≠ 0 := by omega
  rw [curve, if_neg hne]
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [B.cellOf_eq hh hc ht.1 hlt]
  · by_cases hc1 : c + 1 < B.cells
    · have : B.cellOf (B.τ (c + 1)) = c + 1 := by
        rw [cellOf, B.floor_node hh]
        omega
      rw [this, coord_self, poly_join, B.coord_succ hh]
    · have : B.cellOf (B.τ (c + 1)) = c := by
        rw [cellOf, B.floor_node hh]
        omega
      rw [this]

theorem tau_mono (hh : 0 < (B.h : ℝ)) (c : ℕ) : B.τ c ≤ B.τ (c + 1) := by
  simp only [τ]
  push_cast
  nlinarith

theorem curve_continuousOn (hh : 0 < (B.h : ℝ)) (μ : Mode) :
    ContinuousOn (fun t => B.curve t μ) (Set.Icc 0 B.span) := by
  by_cases h0 : B.cells = 0
  · have : (fun t => B.curve t μ) = fun _ => 0 := by
      funext t
      simp [curve, h0]
    rw [this]
    exact continuousOn_const
  have step : ∀ n ≤ B.cells, ContinuousOn (fun t => B.curve t μ) (Set.Icc 0 (B.τ n)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [τ, Nat.cast_zero, zero_mul, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ n ih =>
      intro hn
      have hτ : 0 ≤ B.τ n := mul_nonneg (Nat.cast_nonneg _) hh.le
      rw [← Set.Icc_union_Icc_eq_Icc hτ (B.tau_mono hh n)]
      refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      exact (B.continuous_poly hh n μ).continuousOn.congr fun t ht => by
        rw [B.curve_eq hh (by omega) ht]
  exact step _ le_rfl

/-! ### Reference and cells -/

theorem amp_solenoidal {c : ℕ} (hsol : B.solOk c = true) {k : ℕ} (hk : k < 7) {r : ℕ}
    (hr : r < B.R) : ∑ a ∈ range 3, (cmp (wave (B.row r)) a : ℝ) * B.amp c k r a = 0 := by
  simp only [solOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hsol
  have h := congrArg (fun x : ℤ => B.sigma * (x : ℝ)) (hsol k hk r hr)
  simp only [dot3, m3, mul_zero, Int.cast_zero] at h
  simp only [sum_range_succ, sum_range_zero, amp, cmp]
  push_cast at h
  linear_combination h

theorem pamp_solenoidal {c : ℕ} (hsol : B.solOk c = true) (s : ℝ) {r : ℕ} (hr : r < B.R) :
    ∑ a ∈ range 3, (cmp (wave (B.row r)) a : ℝ) * B.pamp c s r a = 0 := by
  simp only [pamp, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  have := B.amp_solenoidal hsol (mem_range.1 hk) hr
  simp only [mul_left_comm _ (bp 6 k s), ← mul_sum, this, mul_zero]

theorem cellOf_lt (h0 : B.cells ≠ 0) (t : ℝ) : B.cellOf t < B.cells := by
  unfold cellOf
  omega

/-- The recorded curve is a reference on `[0, C h]`. -/
theorem curve_reference (hh : 0 < (B.h : ℝ)) (hsol : ∀ c < B.cells, B.solOk c = true) :
    Reference fixtureLengths B.s0 B.span B.curve := by
  have cases : ∀ r, B.curve r = 0 ∨ ∃ c < B.cells, ∃ s, B.curve r = B.poly c s := fun r => by
    by_cases h0 : B.cells = 0
    · left
      simp [curve, h0]
    · exact Or.inr ⟨_, B.cellOf_lt h0 r, _, by rw [curve, if_neg h0]⟩
  refine ⟨fun r => ?_, B.curve_continuousOn hh, fun r _ => ?_, fun r _ => ?_, fun r _ => ?_⟩
  · rcases cases r with h | ⟨c, -, s, h⟩ <;> rw [h]
    · exact fun _ _ => rfl
    · exact B.sfield_finite _
  · rcases cases r with h | ⟨c, hc, s, h⟩ <;> rw [h]
    · exact fun l => by simp
    · exact B.sfield_solenoidal _ fun r hr => B.pamp_solenoidal (hsol c hc) s hr
  · rcases cases r with h | ⟨c, -, s, h⟩ <;> rw [h]
    · exact fun l i => by simp
    · exact B.sfield_real _
  · rcases cases r with h | ⟨c, -, s, h⟩ <;> rw [h]
    · rfl
    · exact B.sfield_mean _

/-- Cell `c < C` of the recorded curve, with the derivative `rate c`. -/
theorem curve_cell (hh : 0 < (B.h : ℝ)) {c : ℕ} (hc : c < B.cells) :
    Cell B.s0 B.span B.curve (B.rate c) (B.τ c) (B.τ (c + 1)) where
  start := mul_nonneg (Nat.cast_nonneg _) hh.le
  order := B.tau_mono hh c
  stop := by
    simp only [τ, span]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh.le
  finite r := B.sfield_finite _
  continuous l := (B.continuous_rate c l).continuousOn
  deriv l r hr := by
    refine (B.hasDerivAt_poly hh c l r).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    rw [B.curve_eq hh hc (Set.Ioo_subset_Icc_self ht)]

end BRecord

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.sfield_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.sfield_real

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.sfield_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.sfield_solenoidal

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.hasDerivAt_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.hasDerivAt_poly

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.curve_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.curve_eq

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.curve_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.curve_reference

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.curve_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.curve_cell
