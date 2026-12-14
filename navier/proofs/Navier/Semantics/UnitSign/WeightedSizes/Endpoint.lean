import Navier.Semantics.UnitSign.WeightedSizes.Basic
import Mathlib.Tactic.LinearCombination

/-! A negative endpoint slope forces a large square coefficient.

Let `p : ℤ[X]` have `p₀ = p(0) > 0`, `p₁ = p'(0) < 0` and `p(1) ≠ 0`, and let an integral
certificate for `p` have a constant square. Then `α = β = 0` and the core `R` is a positive
rational multiple of `p`, so `p₀ R₁ = p₁ R₀` and `R₀ > 0`, where `R₀, R₁` are its coefficients `0`
and `1`. Write `a, b` for the coefficients `0` and `1` of a square polynomial.

* Even core: `R₀ = E + ∑ C a²`, `R₁ = ∑ 2 C a b + ∑ D g₀²`. For integers `a b ≥ -|b| a²`, so if
  every active first-group square had `2 |b| p₀ + t ≤ -p₁` then
  `0 = p₀ R₁ - p₁ R₀ ≥ t ∑ C a² + E`. With `t = 1` this contradicts `R₀ > 0`; with `t = 0` it
  contradicts `E > 0`.
* Odd core: the `1 - X` group has `R₀ = E + ∑ D g₀²` and slope `∑ D (2 g₀ g₁ - g₀²)`; the same
  argument with `(2 |g₁| + 1) p₀`.

`weighted_endpoint_slope` states both forms, weak (any `E ≥ 0`) and strict (`E > 0`).
`weighted_endpoint_obstruction` specializes to `h_A = (A X - 1)^2 + 1` and `h_A + X^n`, `A ≥ 1`,
`n ≥ 3` (`p₀ = 2`, `p₁ = -2A`): some active square has `A ≤ 2 |b|` (even core) or
`A ≤ 2 |b| + 1` (odd core), any number of terms, any scale; strictly so when `E > 0`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial Weighted

set_option autoImplicit false

noncomputable section

namespace WeightedSizes

theorem coeff_zero_sumSq (l : List (ℤ × ℤ[X])) :
    (sumSq l).coeff 0 = (l.map fun e => e.1 * e.2.coeff 0 ^ 2).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp [sumSq_cons, ih, sq, mul_coeff_zero]

theorem coeff_one_sq (F : ℤ[X]) : (F ^ 2).coeff 1 = 2 * F.coeff 0 * F.coeff 1 := by
  rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self]
  ring

theorem coeff_one_sumSq (l : List (ℤ × ℤ[X])) :
    (sumSq l).coeff 1 = (l.map fun e => e.1 * (2 * e.2.coeff 0 * e.2.coeff 1)).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [sumSq_cons, coeff_add, ih, List.map_cons, List.sum_cons, coeff_C_mul, coeff_one_sq]

theorem coeff_zero_sumSq_nonneg {l : List (ℤ × ℤ[X])} (hl : Weights l) :
    0 ≤ (sumSq l).coeff 0 := by
  rw [coeff_zero_sumSq]
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := ih fun e' h => hl e' (List.mem_cons_of_mem _ h)
    have := mul_nonneg (hl e (List.mem_cons_self ..)) (sq_nonneg (e.2.coeff 0))
    linarith

theorem int_abs_le_sq (a : ℤ) : |a| ≤ a ^ 2 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · have : 1 ≤ |a| := Int.one_le_abs h
    nlinarith [sq_abs a, abs_nonneg a]

/-- `p₀ (2 a b) ≥ -2 p₀ |b| a²` for integers. -/
theorem slope_product {p0 a b : ℤ} (hp0 : 0 ≤ p0) :
    -(2 * p0 * |b| * a ^ 2) ≤ p0 * (2 * a * b) := by
  have hab : -(|a| * |b|) ≤ a * b := by rw [← abs_mul]; exact neg_abs_le _
  have i1 : 2 * p0 * (|a| * |b|) ≤ 2 * p0 * |b| * a ^ 2 := by
    have := mul_le_mul_of_nonneg_left (int_abs_le_sq a) (by positivity : 0 ≤ 2 * p0 * |b|)
    linarith
  have i2 := mul_le_mul_of_nonneg_left hab (by positivity : (0 : ℤ) ≤ 2 * p0)
  linarith

theorem slope_entry_even {p0 p1 t w a b : ℤ} (hp0 : 0 ≤ p0) (hw : 0 ≤ w)
    (h : 0 < w → 2 * |b| * p0 + t ≤ -p1) :
    t * (w * a ^ 2) ≤ p0 * (w * (2 * a * b)) - p1 * (w * a ^ 2) := by
  rcases eq_or_lt_of_le hw with rfl | hw
  · simp
  have i1 := slope_product (a := a) (b := b) hp0
  have i3 := mul_le_mul_of_nonneg_right (h hw) (sq_nonneg a)
  have key : t * a ^ 2 ≤ p0 * (2 * a * b) - p1 * a ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left key hw.le
  linarith

theorem slope_entry_odd {p0 p1 t w g h : ℤ} (hp0 : 0 ≤ p0) (hw : 0 ≤ w)
    (hh : 0 < w → (2 * |h| + 1) * p0 + t ≤ -p1) :
    t * (w * g ^ 2) ≤ p0 * (w * (2 * g * h) - w * g ^ 2) - p1 * (w * g ^ 2) := by
  rcases eq_or_lt_of_le hw with rfl | hw
  · simp
  have i1 := slope_product (a := g) (b := h) hp0
  have i3 := mul_le_mul_of_nonneg_right (hh hw) (sq_nonneg g)
  have key : t * g ^ 2 ≤ p0 * (2 * g * h - g ^ 2) - p1 * g ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left key hw.le
  linarith

theorem slope_list_even {p0 p1 t : ℤ} (hp0 : 0 ≤ p0) {l : List (ℤ × ℤ[X])} (hl : Weights l)
    (h : ∀ e ∈ l, 0 < e.1 → 2 * |e.2.coeff 1| * p0 + t ≤ -p1) :
    t * (sumSq l).coeff 0 ≤ p0 * (sumSq l).coeff 1 - p1 * (sumSq l).coeff 0 := by
  rw [coeff_zero_sumSq, coeff_one_sumSq]
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := slope_entry_even (p1 := p1) (t := t) (a := e.2.coeff 0) hp0
      (hl e (List.mem_cons_self ..)) (h e (List.mem_cons_self ..))
    have h2 := ih (fun e' h' => hl e' (List.mem_cons_of_mem _ h'))
      (fun e' h' => h e' (List.mem_cons_of_mem _ h'))
    linarith

theorem slope_list_odd {p0 p1 t : ℤ} (hp0 : 0 ≤ p0) {l : List (ℤ × ℤ[X])} (hl : Weights l)
    (h : ∀ e ∈ l, 0 < e.1 → (2 * |e.2.coeff 1| + 1) * p0 + t ≤ -p1) :
    t * (sumSq l).coeff 0 ≤
      p0 * ((sumSq l).coeff 1 - (sumSq l).coeff 0) - p1 * (sumSq l).coeff 0 := by
  rw [coeff_zero_sumSq, coeff_one_sumSq]
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := slope_entry_odd (p1 := p1) (t := t) (g := e.2.coeff 0) hp0
      (hl e (List.mem_cons_self ..)) (h e (List.mem_cons_self ..))
    have h2 := ih (fun e' h' => hl e' (List.mem_cons_of_mem _ h'))
      (fun e' h' => h e' (List.mem_cons_of_mem _ h'))
    linarith

theorem core_coeff_even {n : ℕ} (hn : n % 2 = 0) (E : ℤ) (f s : List (ℤ × ℤ[X])) :
    (core n E f s).coeff 0 = E + (sumSq f).coeff 0 ∧
      (core n E f s).coeff 1 = (sumSq f).coeff 1 + (sumSq s).coeff 0 := by
  unfold core
  rw [if_pos hn]
  constructor
  · simp [mul_assoc, mul_coeff_zero]
  · rw [coeff_add, coeff_add, coeff_C, mul_assoc, show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul,
      mul_coeff_zero]
    simp

theorem core_coeff_odd {n : ℕ} (hn : n % 2 = 1) (E : ℤ) (f s : List (ℤ × ℤ[X])) :
    (core n E f s).coeff 0 = E + (sumSq s).coeff 0 ∧
      (core n E f s).coeff 1 = (sumSq f).coeff 0 + ((sumSq s).coeff 1 - (sumSq s).coeff 0) := by
  unfold core
  rw [if_neg (by omega)]
  constructor
  · simp [mul_coeff_zero]
  · rw [coeff_add, coeff_add, coeff_C, show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, sub_mul,
      one_mul, coeff_sub, coeff_X_mul]
    simp

/-- The core is a positive multiple of `p` at its two lowest coefficients. -/
theorem slope_core {p : ℤ[X]} {c : IntWeightedCertificate} (hc : c.Valid p)
    (hS : c.square.natDegree = 0) (h0 : 0 < p.coeff 0) (hp1 : p.eval 1 ≠ 0) :
    p.coeff 0 * (core (c.coreDegree p) c.offset c.first c.second).coeff 1 =
        p.coeff 1 * (core (c.coreDegree p) c.offset c.first c.second).coeff 0 ∧
      0 < (core (c.coreDegree p) c.offset c.first c.second).coeff 0 := by
  have hK := hc.scale_pos
  have hid := hc.identity
  have hα : c.alpha = 0 := by
    by_contra h
    have := congrArg (eval 0) hid
    simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow h, zero_mul] at this
    rw [← coeff_zero_eq_eval_zero] at this
    exact (mul_pos hK h0).ne' this
  have hβ : c.beta = 0 := by
    by_contra h
    have := congrArg (eval 1) hid
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, sub_self, zero_pow h,
      mul_zero, zero_mul] at this
    exact (mul_ne_zero hK.ne' hp1) this
  have hs : c.square.coeff 0 ≠ 0 := by
    intro h0'
    apply hc.square_ne
    rw [eq_C_of_natDegree_eq_zero hS, h0', C_0]
  rw [eq_C_of_natDegree_eq_zero hS, hα, hβ, pow_zero, pow_zero, one_mul, one_mul, ← C_pow] at hid
  set R := core (c.coreDegree p) c.offset c.first c.second
  have e0 := congrArg (coeff · 0) hid
  have e1 := congrArg (coeff · 1) hid
  simp only [coeff_C_mul] at e0 e1
  have hs2 : 0 < c.square.coeff 0 ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have : c.square.coeff 0 ^ 2 * (p.coeff 0 * R.coeff 1 - p.coeff 1 * R.coeff 0) = 0 := by
      linear_combination p.coeff 1 * e0 - p.coeff 0 * e1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs2.ne'
    · linarith
  · have : 0 < c.square.coeff 0 ^ 2 * R.coeff 0 := by rw [← e0]; positivity
    exact pos_of_mul_pos_right this hs2.le

end WeightedSizes

open WeightedSizes

/-- S5, general form. Let `p : ℤ[X]` have `p(0) > 0`, coefficient `1` negative and `p(1) ≠ 0`,
and let `c` be a valid integral certificate for `p` with a constant square (any number of terms,
any scale). In even core degree some first-group square of positive weight has
`-p₁ ≤ 2 |b| p₀`, `b` its coefficient `1`; in odd core degree some second-group (`1 - X`) square
of positive weight has `-p₁ ≤ (2 |b| + 1) p₀`. With `E > 0` both inequalities are strict. -/
theorem weighted_endpoint_slope {p : ℤ[X]} {c : IntWeightedCertificate} (hc : c.Valid p)
    (hS : c.square.natDegree = 0) (h0 : 0 < p.coeff 0) (h1 : p.coeff 1 < 0)
    (hp1 : p.eval 1 ≠ 0) :
    (c.coreDegree p % 2 = 0 →
      (∃ e ∈ c.first, 0 < e.1 ∧ -p.coeff 1 ≤ 2 * |e.2.coeff 1| * p.coeff 0) ∧
      (0 < c.offset → ∃ e ∈ c.first, 0 < e.1 ∧ -p.coeff 1 < 2 * |e.2.coeff 1| * p.coeff 0)) ∧
    (c.coreDegree p % 2 = 1 →
      (∃ e ∈ c.second, 0 < e.1 ∧ -p.coeff 1 ≤ (2 * |e.2.coeff 1| + 1) * p.coeff 0) ∧
      (0 < c.offset →
        ∃ e ∈ c.second, 0 < e.1 ∧ -p.coeff 1 < (2 * |e.2.coeff 1| + 1) * p.coeff 0)) := by
  obtain ⟨hR, hR0⟩ := slope_core hc hS h0 hp1
  have hE := hc.offset_nonneg
  have hp0 := h0.le
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨c0, c1⟩ := core_coeff_even hn c.offset c.first c.second
    rw [c0, c1] at hR
    rw [c0] at hR0
    have hQ := coeff_zero_sumSq_nonneg hc.second_nonneg
    have key (t : ℤ) (h : ∀ e ∈ c.first, 0 < e.1 → 2 * |e.2.coeff 1| * p.coeff 0 + t ≤
        -p.coeff 1) : t * (sumSq c.first).coeff 0 + c.offset ≤ 0 := by
      have := slope_list_even hp0 hc.first_nonneg h
      nlinarith
    refine ⟨?_, fun hEpos => ?_⟩
    · by_contra hne
      push Not at hne
      have := key 1 fun e he hw => by have := hne e he hw; omega
      linarith
    · by_contra hne
      push Not at hne
      have := key 0 fun e he hw => by have := hne e he hw; omega
      linarith
  · obtain ⟨c0, c1⟩ := core_coeff_odd hn c.offset c.first c.second
    rw [c0, c1] at hR
    rw [c0] at hR0
    have hP := coeff_zero_sumSq_nonneg hc.first_nonneg
    have key (t : ℤ) (h : ∀ e ∈ c.second, 0 < e.1 → (2 * |e.2.coeff 1| + 1) * p.coeff 0 + t ≤
        -p.coeff 1) : t * (sumSq c.second).coeff 0 + c.offset ≤ 0 := by
      have := slope_list_odd hp0 hc.second_nonneg h
      nlinarith
    refine ⟨?_, fun hEpos => ?_⟩
    · by_contra hne
      push Not at hne
      have := key 1 fun e he hw => by have := hne e he hw; omega
      linarith
    · by_contra hne
      push Not at hne
      have := key 0 fun e he hw => by have := hne e he hw; omega
      linarith

namespace WeightedSizes

/-- `h_A = (A X - 1)^2 + 1`. -/
abbrev endpointH (A : ℕ) : ℤ[X] := (C (A : ℤ) * X - 1) ^ 2 + 1

theorem endpointH_eq (A : ℕ) :
    endpointH A = C ((A : ℤ) ^ 2) * X ^ 2 + C (-2 * (A : ℤ)) * X + C 2 := by
  simp only [endpointH, map_pow, map_mul, map_neg, map_ofNat]
  ring

theorem endpointH_coeff (A : ℕ) :
    (endpointH A).coeff 0 = 2 ∧ (endpointH A).coeff 1 = -2 * (A : ℤ) ∧
      (endpointH A).eval 1 = ((A : ℤ) - 1) ^ 2 + 1 := by
  refine ⟨?_, ?_, by simp [endpointH]⟩ <;>
    rw [endpointH_eq, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X,
      coeff_C] <;> norm_num

theorem endpointH_natDegree {A : ℕ} (hA : 1 ≤ A) : (endpointH A).natDegree = 2 := by
  rw [endpointH_eq]
  compute_degree!
  omega

theorem endpointH_pow_coeff (A : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (endpointH A + X ^ n).coeff 0 = 2 ∧ (endpointH A + X ^ n).coeff 1 = -2 * (A : ℤ) ∧
      (endpointH A + X ^ n).eval 1 = ((A : ℤ) - 1) ^ 2 + 2 := by
  obtain ⟨h0, h1, -⟩ := endpointH_coeff A
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_add, h0, coeff_X_pow, if_neg (by omega), add_zero]
  · rw [coeff_add, h1, coeff_X_pow, if_neg (by omega), add_zero]
  · simp only [eval_add, eval_pow, eval_X, one_pow, endpointH, eval_sub, eval_mul, eval_C,
      eval_one]
    ring

theorem endpointH_pow_natDegree (A : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    (endpointH A + X ^ n).natDegree = n := by
  have h2 : (endpointH A).natDegree ≤ 2 := by
    rw [endpointH_eq]
    compute_degree
  rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
    natDegree_X_pow]

theorem coreDegree_of_const {c : IntWeightedCertificate} {p : ℤ[X]} (hc : c.Valid p)
    (hS : c.square.natDegree = 0) (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) :
    c.coreDegree p = p.natDegree := by
  have hK := hc.scale_pos
  have hα : c.alpha = 0 := by
    by_contra h
    have := congrArg (eval 0) hc.identity
    simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow h, zero_mul] at this
    exact (mul_ne_zero hK.ne' h0) this
  have hβ : c.beta = 0 := by
    by_contra h
    have := congrArg (eval 1) hc.identity
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, sub_self, zero_pow h,
      mul_zero, zero_mul] at this
    exact (mul_ne_zero hK.ne' h1) this
  simp [IntWeightedCertificate.coreDegree, hα, hβ, hS]

end WeightedSizes

open WeightedSizes

/-- S5 on `h_A = (A X - 1)^2 + 1` and `h_A + X^n`, `n ≥ 3`, `A ≥ 1`: every valid integral
certificate with a constant square, any number of terms and any scale, has a square of positive
weight whose coefficient `1` is large: in even core degree (`h_A`, and `h_A + X^n` for even `n`)
a first-group square with `A ≤ 2 |b|`, in odd core degree a second-group square with
`A ≤ 2 |b| + 1`. With `E > 0` the inequalities are strict. -/
theorem weighted_endpoint_obstruction {A : ℕ} (hA : 1 ≤ A) :
    (∀ c : IntWeightedCertificate, c.Valid ((C (A : ℤ) * X - 1) ^ 2 + 1) →
      c.square.natDegree = 0 →
      (∃ e ∈ c.first, 0 < e.1 ∧ (A : ℤ) ≤ 2 * |e.2.coeff 1|) ∧
      (0 < c.offset → ∃ e ∈ c.first, 0 < e.1 ∧ (A : ℤ) < 2 * |e.2.coeff 1|)) ∧
    (∀ n, 3 ≤ n → ∀ c : IntWeightedCertificate,
      c.Valid ((C (A : ℤ) * X - 1) ^ 2 + 1 + X ^ n) → c.square.natDegree = 0 →
      (n % 2 = 0 →
        (∃ e ∈ c.first, 0 < e.1 ∧ (A : ℤ) ≤ 2 * |e.2.coeff 1|) ∧
        (0 < c.offset → ∃ e ∈ c.first, 0 < e.1 ∧ (A : ℤ) < 2 * |e.2.coeff 1|)) ∧
      (n % 2 = 1 →
        (∃ e ∈ c.second, 0 < e.1 ∧ (A : ℤ) ≤ 2 * |e.2.coeff 1| + 1) ∧
        (0 < c.offset → ∃ e ∈ c.second, 0 < e.1 ∧ (A : ℤ) < 2 * |e.2.coeff 1| + 1))) := by
  have hA' : (1 : ℤ) ≤ A := by exact_mod_cast hA
  have scale {P : ℤ → Prop} {x y : ℤ} (h : P x) (hxy : x = y) : P y := hxy ▸ h
  refine ⟨fun c hc hS => ?_, fun n hn c hc hS => ?_⟩
  · obtain ⟨h0, h1, he⟩ := endpointH_coeff A
    have hp1 : (endpointH A).eval 1 ≠ 0 := by rw [he]; positivity
    have hcd := coreDegree_of_const hc hS (by rw [← coeff_zero_eq_eval_zero, h0]; norm_num) hp1
    rw [endpointH_natDegree hA] at hcd
    obtain ⟨hev, -⟩ := weighted_endpoint_slope hc hS (by rw [h0]; norm_num)
      (by rw [h1]; linarith) hp1
    obtain ⟨⟨e, he, hw, hb⟩, hstr⟩ := hev (by rw [hcd])
    rw [h0, h1] at hb
    refine ⟨⟨e, he, hw, by linarith⟩, fun hE => ?_⟩
    obtain ⟨e, he, hw, hb⟩ := hstr hE
    rw [h0, h1] at hb
    exact ⟨e, he, hw, by linarith⟩
  · obtain ⟨h0, h1, he⟩ := endpointH_pow_coeff A (by omega : 2 ≤ n)
    have hp1 : (endpointH A + X ^ n).eval 1 ≠ 0 := by rw [he]; positivity
    have hcd := coreDegree_of_const hc hS (by rw [← coeff_zero_eq_eval_zero, h0]; norm_num) hp1
    rw [endpointH_pow_natDegree A hn] at hcd
    obtain ⟨hev, hod⟩ := weighted_endpoint_slope hc hS (by rw [h0]; norm_num)
      (by rw [h1]; linarith) hp1
    refine ⟨fun hpar => ?_, fun hpar => ?_⟩
    · obtain ⟨⟨e, he, hw, hb⟩, hstr⟩ := hev (by rw [hcd]; exact hpar)
      rw [h0, h1] at hb
      refine ⟨⟨e, he, hw, by linarith⟩, fun hE => ?_⟩
      obtain ⟨e, he, hw, hb⟩ := hstr hE
      rw [h0, h1] at hb
      exact ⟨e, he, hw, by linarith⟩
    · obtain ⟨⟨e, he, hw, hb⟩, hstr⟩ := hod (by rw [hcd]; exact hpar)
      rw [h0, h1] at hb
      refine ⟨⟨e, he, hw, by linarith⟩, fun hE => ?_⟩
      obtain ⟨e, he, hw, hb⟩ := hstr hE
      rw [h0, h1] at hb
      exact ⟨e, he, hw, by linarith⟩

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.weighted_endpoint_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_endpoint_slope

/-- info: 'Navier.Semantics.UnitSign.weighted_endpoint_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_endpoint_obstruction
