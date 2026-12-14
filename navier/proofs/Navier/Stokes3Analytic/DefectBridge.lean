import Navier.Stokes3Analytic.DefectCurve
import Navier.Stokes3Analytic.DefectAllSound

/-! The analytic bridge of route B: the per-cell defect specification bounds the strong defect of
the recorded curve.

At a positive output `l` the curve of cell `c` at `s` is `-i` times real row amplitudes, so its
strong defect `v' + ν A v + B(v, v) - ν A U` (`U = control 0 0`, `ν = 1/20`) is `-i` times the
derivative, the viscous difference and the Leray projection of the convolution over ordered
signed pairs (`convolve_sfield`, `cv`). Each piece elevates to degree 12 with the kernel's
integer coefficients: `derivT_elev`, `elev_elev`, and `pair_eq` for one pair, where a pair that
is not admitted is parallel and contributes `0` (`sum_pairs_Z`, by `dd_eq_zero_of_parallel`); the
projection is `Zp/|n|^2` (`Zp_elev`). So the defect is `-i rcurve c l` there (`defect_pos`) and,
by reality and zero mean, the field `dfield` everywhere (`defect_eq`, `strongDefect_eq`).
`energy` sums over all modes, each positive output twice (`energy_dfield`), and `DefectSpec`
bounds `2 |T| sum_(l in Out) |rcurve|^2` by `eps_c^2`, `|T| = 30`: `sqrt E <= eps_c/sqrt 30`
(`energy_defect_le`). Outputs lie in `2 N_v` (`kappa_out_le`, `defect_highPart_zero`).
`envelope_of_checkAll` composes these with `moving_envelope`. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Finset Lattice Energy TubeEnergy Bilinear EnergyIdentity BRecord

/-! ### Positive representatives -/

theorem positive_neg3 {l : Z3} (h : positive l = true) : positive (neg3 l) = false := by
  obtain ⟨a, b, c⟩ := l
  simp only [positive, neg3] at h ⊢
  split_ifs at h ⊢ <;> simp_all <;> omega

theorem positive_ne {l : Z3} (h : positive l = true) : l ≠ (0, 0, 0) := by
  rintro rfl
  simp [positive] at h

theorem positive_or {l : Z3} (h : l ≠ (0, 0, 0)) : positive l = true ∨ positive (neg3 l) = true := by
  obtain ⟨a, b, c⟩ := l
  simp only [positive, neg3, ne_eq, Prod.mk.injEq, not_and] at h ⊢
  split_ifs <;> simp_all <;> omega

theorem ofMode_neg (μ : Mode) : ofMode (-μ) = neg3 (ofMode μ) := rfl

theorem ofMode_zero : ofMode 0 = (0, 0, 0) := rfl

theorem nn_pos {l : Z3} (h : l ≠ (0, 0, 0)) : 0 < nn l := by
  obtain ⟨a, b, c⟩ := l
  simp only [nn, dot3, wave, factors, ne_eq, Prod.mk.injEq, not_and] at h ⊢
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := h ha hb
      subst ha hb
      have := mul_self_pos.2 hc
      nlinarith
    · have := mul_self_pos.2 hb
      nlinarith [mul_self_nonneg a, mul_self_nonneg c]
  · have := mul_self_pos.2 ha
    nlinarith [mul_self_nonneg b, mul_self_nonneg c]

/-! ### Bernstein products -/

theorem bp_mul {n m i k : ℕ} (hi : i ≤ n) (hk : k ≤ m) (s : ℝ) :
    bp n i s * bp m k s =
      (n.choose i * m.choose k / (n + m).choose (i + k) : ℝ) * bp (n + m) (i + k) s := by
  have hc : ((n + m).choose (i + k) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  simp only [bp, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_natCast]
  rw [show n + m - (i + k) = (n - i) + (m - k) by omega, pow_add, pow_add]
  field_simp

/-- The `B^12` coefficient sum of a Cauchy product, `n + m = 12`. -/
theorem bern_cauchy {n m : ℕ} (hnm : n + m = 12) (F : ℕ → ℕ → ℝ) (s : ℝ) :
    ∑ j ∈ range 13, bern j s / (b12 j : ℝ) *
        ∑ i ∈ range (n + 1), ∑ k ∈ range (m + 1), (if i + k = j then F i k else 0) =
      ∑ i ∈ range (n + 1), ∑ k ∈ range (m + 1), bern (i + k) s / (b12 (i + k) : ℝ) * F i k := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq]
  rw [if_pos (mem_range.2 (by simp at hi hk; omega))]

theorem bern_choose {n m i k : ℕ} (hnm : n + m = 12) (hi : i ≤ n) (hk : k ≤ m) (s : ℝ) :
    bern (i + k) s / (b12 (i + k) : ℝ) * (n.choose i * m.choose k) = bp n i s * bp m k s := by
  rw [bp_mul hi hk, hnm, b12_eq _ (by omega)]
  have hc : ((12 : ℕ).choose (i + k) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  simp only [bern, bp, Int.cast_natCast]
  field_simp

theorem bp_sum (n : ℕ) (s : ℝ) : ∑ k ∈ range (n + 1), bp n k s = 1 := by
  simp only [bp, ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]

theorem bern_sum' (s : ℝ) : ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (b12 j : ℝ) = 1 := by
  rw [← bern_sum s]
  refine sum_congr rfl fun j hj => ?_
  have := b12_pos j (mem_range.1 hj)
  have : (b12 j : ℝ) ≠ 0 := by exact_mod_cast this.ne'
  field_simp

/-- The elevated derivative: `sum_j B_j^12 derivT f j/C(12, j) = sum_k B_k^5 (f (k + 1) - f k)`. -/
theorem derivT_elev (f : ℕ → ℤ) (s : ℝ) :
    ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (derivT f j : ℝ) =
      ∑ k ∈ range 6, bp 5 k s * ((f (k + 1) : ℝ) - f k) := by
  have := bern_cauchy (n := 5) (m := 7) rfl
    (fun k t => (b5 k : ℝ) * b7 t * ((f (k + 1) : ℝ) - f k)) s
  simp only [derivT]
  push_cast
  rw [this]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  calc ∑ t ∈ range 8, bern (k + t) s / (b12 (k + t) : ℝ) * ((b5 k : ℝ) * b7 t * ((f (k + 1) : ℝ) - f k))
      = ∑ t ∈ range 8, bp 5 k s * bp 7 t s * ((f (k + 1) : ℝ) - f k) := by
        refine sum_congr rfl fun t ht => ?_
        have ht' := mem_range.1 ht
        rw [b5_eq k hk', b7_eq t ht', ← bern_choose rfl (by omega) (by omega)]
        push_cast
        ring
    _ = bp 5 k s * ((f (k + 1) : ℝ) - f k) := by
        rw [← sum_mul, ← mul_sum, bp_sum 7 s, mul_one]

/-- The elevated cell polynomial: `sum_j B_j^12 elev f j/C(12, j) = sum_i B_i^6 f i`. -/
theorem elev_elev (f : ℕ → ℤ) (s : ℝ) :
    ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (elev f j : ℝ) = ∑ i ∈ range 7, bp 6 i s * f i := by
  have := bern_cauchy (n := 6) (m := 6) rfl (fun i k => (b6 i : ℝ) * b6 k * (f i : ℝ)) s
  simp only [elev]
  push_cast
  rw [this]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  calc ∑ k ∈ range 7, bern (i + k) s / (b12 (i + k) : ℝ) * ((b6 i : ℝ) * b6 k * (f i : ℝ))
      = ∑ k ∈ range 7, bp 6 i s * bp 6 k s * (f i : ℝ) := by
        refine sum_congr rfl fun k hk => ?_
        have hk' := mem_range.1 hk
        rw [b6_eq i hi', b6_eq k hk', ← bern_choose rfl (by omega) (by omega)]
        push_cast
        ring
    _ = bp 6 i s * f i := by
        rw [← sum_mul, ← mul_sum, bp_sum 6 s, mul_one]

/-! ### The record at a positive output -/

namespace BRecord

variable (B : BRecord)

theorem mem_rows {l : Z3} (h : l ∈ B.rows.toList) : ∃ r < B.R, B.row r = l := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h
  have hr' : r < B.rows.size := by simpa using hr
  refine ⟨r, hr', ?_⟩
  rw [row, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr', Option.getD_some]
  simp

/-- Every output is positive when the rows are. -/
theorem out_pos (hpos : ∀ r < B.R, positive (B.row r) = true) {l : Z3} (hl : l ∈ B.Out) :
    positive l = true := by
  rcases List.mem_append.1 (List.mem_toFinset.1 hl) with h | h
  · obtain ⟨r, hr, rfl⟩ := B.mem_rows h
    exact hpos r hr
  · obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := (List.mem_filter.1 hq).2
    simp only [pairOk, Bool.and_eq_true] at this
    exact this.2

theorem sig_ne_of_pos (hpos : ∀ r < B.R, positive (B.row r) = true) {l : Z3}
    (hl : positive l = true) {i : ℕ} (hi : B.R ≤ i) (hi2 : i < 2 * B.R) : B.sig i ≠ l := by
  intro e
  have h := hpos (i - B.R) (by omega)
  simp only [sig, if_neg (show ¬i < B.R by omega)] at e
  rw [← e] at hl
  rw [positive_neg3 h] at hl
  exact Bool.false_ne_true hl

/-- At a positive mode only the rows equal to it contribute. -/
theorem sre_pos (hpos : ∀ r < B.R, positive (B.row r) = true) (A : ℕ → ℕ → ℝ) {l : Z3}
    (hl : positive l = true) (a : ℕ) :
    B.sre A (toMode l) a = ∑ r ∈ range B.R, if B.row r = l then A r a else 0 := by
  unfold sre
  rw [two_mul, sum_range_add]
  have h2 : ∑ x ∈ range B.R, (if toMode (B.sig (B.R + x)) = toMode l then
      (B.sgn (B.R + x) : ℝ) * A (B.base (B.R + x)) a else 0) = 0 :=
    sum_eq_zero fun x hx => if_neg fun e =>
      B.sig_ne_of_pos hpos hl (by omega) (by simp at hx; omega) (toMode_injective e)
  rw [h2, add_zero]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.1 hr
  simp only [sig, sgn, base, if_pos hr, (toMode_injective).eq_iff, Int.cast_one, one_mul]

/-- `sum_i w_i sre A nu i` row by row. -/
theorem dot_sre (w : Fin 3 → ℝ) (A : ℕ → ℕ → ℝ) (ν : Mode) :
    ∑ i : Fin 3, w i * B.sre A ν i = ∑ p ∈ range (2 * B.R),
      if toMode (B.sig p) = ν then (B.sgn p : ℝ) * ∑ i : Fin 3, w i * A (B.base p) i else 0 := by
  unfold sre
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  split_ifs
  · exact sum_congr rfl fun i _ => by ring
  · simp


/-- The real convolution of two sine fields, over ordered signed pairs. -/
noncomputable def cv (A A' : ℕ → ℕ → ℝ) (μ : Mode) (a : ℕ) : ℝ :=
  ∑ p ∈ range (2 * B.R), ∑ q ∈ range (2 * B.R),
    if toMode (add3 (B.sig p) (B.sig q)) = μ then
      ((B.sgn p : ℝ) * ∑ b ∈ range 3, Real.pi / (problem.D : ℝ) * cmp (wave (B.sig q)) b *
        A (B.base p) b) * ((B.sgn q : ℝ) * A' (B.base q) a)
    else 0

theorem cv_eq (A A' : ℕ → ℕ → ℝ) (μ : Mode) (a : ℕ) :
    ∑ m ∈ B.s0, (∑ i : Fin 3, kappa fixtureLengths m i * B.sre A (μ - m) i) * B.sre A' m a =
      B.cv A A' μ a := by
  have step1 : ∀ m ∈ B.s0, (∑ i : Fin 3, kappa fixtureLengths m i * B.sre A (μ - m) i) *
      B.sre A' m a = ∑ q ∈ range (2 * B.R), if toMode (B.sig q) = m then
        (∑ i : Fin 3, kappa fixtureLengths m i * B.sre A (μ - m) i) *
          ((B.sgn q : ℝ) * A' (B.base q) a) else 0 := fun m _ => by
    unfold sre
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by rw [mul_ite, mul_zero]
  rw [sum_congr rfl step1, sum_comm]
  have step2 : ∀ q ∈ range (2 * B.R), (∑ m ∈ B.s0, if toMode (B.sig q) = m then
      (∑ i : Fin 3, kappa fixtureLengths m i * B.sre A (μ - m) i) *
        ((B.sgn q : ℝ) * A' (B.base q) a) else 0) =
      (∑ i : Fin 3, kappa fixtureLengths (toMode (B.sig q)) i *
        B.sre A (μ - toMode (B.sig q)) i) * ((B.sgn q : ℝ) * A' (B.base q) a) := fun q hq => by
    rw [sum_ite_eq, if_pos (show toMode (B.sig q) ∈ B.s0 from mem_image.2 ⟨q, hq, rfl⟩)]
  rw [sum_congr rfl step2, cv, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [B.dot_sre, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  have e : (toMode (B.sig p) = μ - toMode (B.sig q)) ↔ toMode (add3 (B.sig p) (B.sig q)) = μ := by
    rw [toMode_add3, eq_sub_iff_add_eq]
  by_cases h : toMode (add3 (B.sig p) (B.sig q)) = μ
  · rw [if_pos (e.2 h), if_pos h]
    simp only [kappa_wave, Fin.sum_univ_three, sum_range_succ, sum_range_zero, zero_add,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  · rw [if_neg (fun h' => h (e.1 h')), if_neg h, zero_mul]

theorem term_finite (A A' : ℕ → ℕ → ℝ) (μ : Mode) :
    ∀ m ∉ B.s0, Bilinear.term fixtureLengths (B.sfield A) (B.sfield A') μ m = 0 := fun m hm => by
  simp [Bilinear.term, B.sfield_finite A' m hm]

/-- The convolution of two sine fields is `-i cv`. -/
theorem convolve_sfield (A A' : ℕ → ℕ → ℝ) (μ : Mode) :
    convolve fixtureLengths (B.sfield A) (B.sfield A') μ =
      WithLp.toLp 2 fun a : Fin 3 => -Complex.I * (B.cv A A' μ a : ℂ) := by
  rw [convolve, tsum_eq_sum (B.term_finite A A' μ)]
  ext a
  show _ = -Complex.I * (B.cv A A' μ a : ℂ)
  rw [← B.cv_eq]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, Bilinear.term, PiLp.smul_apply, smul_eq_mul, dot,
    sfield_apply]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [Fin.sum_univ_three]
  ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

/-! ### The kernel's coefficients -/

/-- The convolution of one ordered pair in the cell is the kernel's `conv`, elevated. -/
theorem pair_eq (c : ℕ) (s : ℝ) (p q a : ℕ) :
    ((B.sgn p : ℝ) * ∑ b ∈ range 3, Real.pi / (problem.D : ℝ) * cmp (wave (B.sig q)) b *
        B.pamp c s (B.base p) b) * ((B.sgn q : ℝ) * B.pamp c s (B.base q) a) =
      Real.pi / (problem.D : ℝ) * B.sigma ^ 2 *
        ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (B.conv c p q j a : ℝ) := by
  have hc := bern_cauchy (n := 6) (m := 6) rfl
    (fun i k => (B.dd c p q i : ℝ) * B.y c q k a) s
  simp only [conv]
  push_cast
  rw [hc]
  have hik : ∀ i ∈ range (6 + 1), ∀ k ∈ range (6 + 1),
      bern (i + k) s / (b12 (i + k) : ℝ) * ((B.dd c p q i : ℝ) * B.y c q k a) =
        bp 6 i s * bp 6 k s * (((B.sgn p : ℝ) * ∑ b ∈ range 3, (cmp (wave (B.sig q)) b : ℝ) *
          B.mant c i (B.base p) b) * ((B.sgn q : ℝ) * B.mant c k (B.base q) a)) := by
    intro i hi k hk
    have hi' := mem_range.1 hi
    have hk' := mem_range.1 hk
    rw [← bern_choose (n := 6) (m := 6) rfl (by omega) (by omega)]
    simp only [dd, y, dot3, sum_range_succ, sum_range_zero, cmp, b6_eq i hi', b6_eq k hk']
    push_cast
    ring
  rw [sum_congr rfl fun i hi => sum_congr rfl fun k hk => hik i hi k hk]
  simp only [pamp, amp, sum_range_succ, sum_range_zero]
  ring

theorem conv_parallel {c : ℕ} (hsol : B.solOk c = true) (hrow : ∀ r < B.R, B.row r ≠ (0, 0, 0))
    {p q : ℕ} (hp : p < 2 * B.R) (hpq : parallel (B.sig p) (B.sig q) = true) (j a : ℕ) :
    B.conv c p q j a = 0 :=
  sum_eq_zero fun i hi => sum_eq_zero fun k _ => by
    rw [B.dd_eq_zero_of_parallel hsol hrow hp (mem_range.1 hi) hpq]
    simp

/-- At a positive output every pair with that sum is admitted or contributes nothing. -/
theorem sum_pairs_Z {c : ℕ} (hsol : B.solOk c = true) (hrow : ∀ r < B.R, B.row r ≠ (0, 0, 0))
    {l : Z3} (hl : positive l = true) (j a : ℕ) :
    ∑ p ∈ range (2 * B.R), ∑ q ∈ range (2 * B.R),
      (if toMode (add3 (B.sig p) (B.sig q)) = toMode l then (B.conv c p q j a : ℝ) else 0) =
        (B.Z c l j a : ℝ) := by
  simp only [Z]
  push_cast
  refine sum_congr rfl fun p hp => sum_congr rfl fun q _ => ?_
  simp only [toMode_injective.eq_iff]
  by_cases hs : add3 (B.sig p) (B.sig q) = l
  · by_cases ho : B.pairOk p q = true
    · rw [if_pos hs, if_pos ⟨ho, hs⟩]
    · rw [if_pos hs, if_neg fun h => ho h.1]
      have hpar : parallel (B.sig p) (B.sig q) = true := by
        simp only [pairOk, hs, hl, Bool.and_true, Bool.not_eq_true'] at ho
        simpa using ho
      rw [B.conv_parallel hsol hrow (mem_range.1 hp) hpar]
      simp
  · rw [if_neg hs, if_neg fun h => hs h.2]

/-- The real convolution of the cell curve at a positive output: `(pi/D) sigma^2` times the
elevated `Z`. -/
theorem cv_pamp {c : ℕ} (hsol : B.solOk c = true) (hrow : ∀ r < B.R, B.row r ≠ (0, 0, 0))
    (s : ℝ) {l : Z3} (hl : positive l = true) (a : ℕ) :
    B.cv (B.pamp c s) (B.pamp c s) (toMode l) a = Real.pi / (problem.D : ℝ) * B.sigma ^ 2 *
      ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (B.Z c l j a : ℝ) := by
  set K := Real.pi / (problem.D : ℝ) * B.sigma ^ 2
  calc B.cv (B.pamp c s) (B.pamp c s) (toMode l) a
      = ∑ p ∈ range (2 * B.R), ∑ q ∈ range (2 * B.R), ∑ j ∈ range 13,
          if toMode (add3 (B.sig p) (B.sig q)) = toMode l then
            K * (bern j s / (b12 j : ℝ) * (B.conv c p q j a : ℝ)) else 0 := by
        refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
        split_ifs
        · rw [B.pair_eq, mul_sum]
        · simp
    _ = ∑ j ∈ range 13, ∑ p ∈ range (2 * B.R), ∑ q ∈ range (2 * B.R),
          if toMode (add3 (B.sig p) (B.sig q)) = toMode l then
            K * (bern j s / (b12 j : ℝ) * (B.conv c p q j a : ℝ)) else 0 := by
        conv_lhs => arg 2; ext p; rw [sum_comm]
        rw [sum_comm]
    _ = K * ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (B.Z c l j a : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [← B.sum_pairs_Z hsol hrow hl, mul_sum, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun q _ => ?_
        split_ifs <;> simp

/-! ### Elevated closed forms -/

theorem T_elev (c : ℕ) (l : Z3) (a : ℕ) (s : ℝ) :
    ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (B.T c l j a : ℝ) =
      ∑ r ∈ range B.R, if B.row r = l then
        ∑ k ∈ range 6, bp 5 k s * ((B.mant c (k + 1) r a : ℝ) - B.mant c k r a) else 0 := by
  simp only [T]
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  split_ifs
  · exact derivT_elev _ s
  · simp

theorem E_elev (c : ℕ) (l : Z3) (a : ℕ) (s : ℝ) :
    ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (B.E c l j a : ℝ) =
      ∑ r ∈ range B.R, if B.row r = l then
        ∑ i ∈ range 7, bp 6 i s * (B.mant c i r a : ℝ) - B.mant 0 0 r a else 0 := by
  simp only [E]
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [← elev_elev _ s]
    have h1 := bern_sum' s
    calc _ = ∑ j ∈ range 13, (bern j s / (b12 j : ℝ) * (elev (fun k => B.mant c k r a) j : ℝ) -
          bern j s / (b12 j : ℝ) * (b12 j : ℝ) * (B.mant 0 0 r a : ℝ)) :=
          sum_congr rfl fun j _ => by ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, h1, one_mul]
  · simp

theorem Zp_elev (c : ℕ) (l : Z3) (a : ℕ) (s : ℝ) :
    ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (B.Zp c l j a : ℝ) =
      (nn l : ℝ) * ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (B.Z c l j a : ℝ) -
        (cmp (wave l) a : ℝ) * ∑ b ∈ range 3, (cmp (wave l) b : ℝ) *
          ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (B.Z c l j b : ℝ) := by
  simp only [Zp, sum_range_succ (n := 2), sum_range_succ (n := 1), sum_range_one]
  push_cast
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem rcurve_eq (c : ℕ) (l : Z3) (a : ℕ) (s : ℝ) :
    B.rcurve c l a s = B.sigma * (6 / B.h) * ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (B.T c l j a : ℝ) +
      B.sigma * ((problem.ν : ℝ) * Real.pi ^ 2 * nn l / (problem.D : ℝ) ^ 2) *
        ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (B.E c l j a : ℝ) +
      Real.pi * B.sigma ^ 2 / ((problem.D : ℝ) * nn l) *
        ∑ j ∈ range 13, bern j s / (b12 j : ℝ) * (B.Zp c l j a : ℝ) := by
  simp only [rcurve, rcoef, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem kappa_sq (l : Z3) :
    ‖kappa fixtureLengths (toMode l)‖ ^ 2 = (Real.pi / (problem.D : ℝ)) ^ 2 * nn l := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, kappa_wave, Fin.sum_univ_three, nn, dot3, cmp,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  ring

/-! ### The strong defect at a positive output -/

theorem toMode_zero : toMode (0, 0, 0) = 0 := by
  funext i
  fin_cases i <;> rfl

/-- The real form of the defect at a positive output `l`, component `a`. -/
theorem defect_real {c : ℕ} (hh : 0 < (B.h : ℝ)) (hsol : B.solOk c = true)
    (hrow : ∀ r < B.R, B.row r ≠ (0, 0, 0)) (hpos : ∀ r < B.R, positive (B.row r) = true)
    (s : ℝ) {l : Z3} (hl : positive l = true) (a : Fin 3) :
    B.sre (B.ramp c s) (toMode l) a + (1 / 20 : ℝ) * ‖kappa fixtureLengths (toMode l)‖ ^ 2 *
        (B.sre (B.pamp c s) (toMode l) a - B.sre (B.amp 0 0) (toMode l) a) +
      (B.cv (B.pamp c s) (B.pamp c s) (toMode l) a -
        (∑ i : Fin 3, kappa fixtureLengths (toMode l) i * B.cv (B.pamp c s) (B.pamp c s) (toMode l) i) /
          ‖kappa fixtureLengths (toMode l)‖ ^ 2 * kappa fixtureLengths (toMode l) a) =
      B.rcurve c l a s := by
  have hn : (0 : ℝ) < nn l := by exact_mod_cast nn_pos (positive_ne hl)
  have hD : (problem.D : ℝ) = 15 := by norm_num [problem]
  have hν : (problem.ν : ℝ) = 1 / 20 := by norm_num [problem]
  have hpi := Real.pi_pos
  simp only [B.sre_pos hpos _ hl, B.cv_pamp hsol hrow s hl, kappa_sq, kappa_wave, B.rcurve_eq,
    B.T_elev, B.E_elev, B.Zp_elev, Fin.sum_univ_three, sum_range_succ (n := 2),
    sum_range_succ (n := 1), sum_range_one, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hD, hν]
  have hR : ∀ a : ℕ, (∑ r ∈ range B.R, if B.row r = l then B.ramp c s r a else 0) =
      B.sigma * (6 / B.h) * ∑ r ∈ range B.R, if B.row r = l then
        ∑ k ∈ range 6, bp 5 k s * ((B.mant c (k + 1) r a : ℝ) - B.mant c k r a) else 0 := fun a => by
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [ramp, mul_sum]
      exact sum_congr rfl fun k _ => by simp only [amp]; ring
    · simp
  have hP : ∀ a : ℕ, (∑ r ∈ range B.R, if B.row r = l then B.pamp c s r a else 0) -
      (∑ r ∈ range B.R, if B.row r = l then B.amp 0 0 r a else 0) =
      B.sigma * ∑ r ∈ range B.R, if B.row r = l then
        ∑ i ∈ range 7, bp 6 i s * (B.mant c i r a : ℝ) - B.mant 0 0 r a else 0 := fun a => by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [pamp, amp, mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun k _ => by simp only [amp]; ring
    · simp
  rw [hR, hP]
  have hn' := hn.ne'
  have hpi' := hpi.ne'
  have hh' := hh.ne'
  fin_cases a <;> field_simp

/-- The strong defect of the cell polynomial at a positive output is `-i rcurve`. -/
theorem defect_pos {c : ℕ} (hh : 0 < (B.h : ℝ)) (hsol : B.solOk c = true)
    (hrow : ∀ r < B.R, B.row r ≠ (0, 0, 0)) (hpos : ∀ r < B.R, positive (B.row r) = true)
    (s : ℝ) {l : Z3} (hl : positive l = true) :
    strongDefect (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths (B.control 0 0))
        (B.sfield (B.ramp c s)) (B.sfield (B.pamp c s)) (toMode l) =
      WithLp.toLp 2 fun a : Fin 3 => -Complex.I * (B.rcurve c l a s : ℂ) := by
  have hl0 : toMode l ≠ 0 := fun h =>
    positive_ne hl (toMode_injective (h.trans toMode_zero.symm))
  ext a
  show _ = -Complex.I * (B.rcurve c l a s : ℂ)
  rw [← B.defect_real hh hsol hrow hpos s hl a]
  simp only [strongDefect, EnergyIdentity.residual, Pi.add_apply, Pi.sub_apply, PiLp.add_apply,
    PiLp.sub_apply, viscous, PiLp.smul_apply, smul_eq_mul, Bilinear.B, leray_apply _ hl0, B.convolve_sfield,
    control, sfield_apply, dot, Fin.sum_univ_three]
  push_cast
  ring

/-! ### The defect field -/

/-- The field of the kernel's defect at cell coordinate `s`: `-i rcurve l` at a positive `l`, its
conjugate `i rcurve l` at `-l`. -/
noncomputable def dfield (c : ℕ) (s : ℝ) : Coeff := fun μ =>
  if positive (ofMode μ) = true then
    WithLp.toLp 2 fun a : Fin 3 => -Complex.I * (B.rcurve c (ofMode μ) a s : ℂ)
  else if positive (neg3 (ofMode μ)) = true then
    WithLp.toLp 2 fun a : Fin 3 => Complex.I * (B.rcurve c (neg3 (ofMode μ)) a s : ℂ)
  else 0

theorem rcurve_out {c : ℕ} {l : Z3} (h : l ∉ B.Out) (a : ℕ) (s : ℝ) : B.rcurve c l a s = 0 :=
  sum_eq_zero fun j _ => by rw [(B.outputs_cover h j a).2.2.2, mul_zero]

/-- Off the outputs and their negatives the defect field vanishes. -/
theorem dfield_zero {c : ℕ} {s : ℝ} {μ : Mode}
    (h : ∀ l ∈ B.Out, toMode l ≠ μ ∧ -toMode l ≠ μ) : B.dfield c s μ = 0 := by
  unfold dfield
  split_ifs with h1 h2
  · have : ofMode μ ∉ B.Out := fun hm => (h _ hm).1 (toMode_ofMode μ)
    ext a
    simp [B.rcurve_out this]
  · have : neg3 (ofMode μ) ∉ B.Out := fun hm =>
      (h _ hm).2 (by rw [toMode_neg3, neg_neg, toMode_ofMode])
    ext a
    simp [B.rcurve_out this]
  · rfl

theorem isReal_viscous {nu : ℝ} {L : Lengths} {z : Coeff} (hz : IsReal z) :
    IsReal (viscous nu L z) := fun l i => by
  simp only [viscous, PiLp.smul_apply, smul_eq_mul, kappa_neg, norm_neg, hz l i, map_mul,
    Complex.conj_ofReal]

theorem summable_term (A A' : ℕ → ℕ → ℝ) (μ : Mode) :
    Summable fun m => ‖Bilinear.term fixtureLengths (B.sfield A) (B.sfield A') μ m‖ :=
  summable_of_ne_finset_zero (s := B.s0) fun m hm => by rw [B.term_finite A A' μ m hm, norm_zero]

/-- The strong defect of the cell polynomial is the defect field. -/
theorem defect_eq {c : ℕ} (hh : 0 < (B.h : ℝ)) (hsol : B.solOk c = true)
    (hrow : ∀ r < B.R, B.row r ≠ (0, 0, 0)) (hpos : ∀ r < B.R, positive (B.row r) = true)
    (s : ℝ) :
    strongDefect (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths (B.control 0 0))
        (B.sfield (B.ramp c s)) (B.sfield (B.pamp c s)) = B.dfield c s := by
  set D := strongDefect (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths (B.control 0 0))
    (B.sfield (B.ramp c s)) (B.sfield (B.pamp c s))
  have real : IsReal D := by
    refine Local.IsReal.add (B.sfield_real _) (Local.IsReal.sub (Local.IsReal.add
      (isReal_viscous (B.sfield_real _)) ?_) (isReal_viscous (B.sfield_real _)))
    exact B_isReal (B.sfield_real _) (B.sfield_real _) (B.summable_term _ _)
  have mean : D 0 = 0 := by
    have h1 := B.sfield_mean (B.ramp c s)
    have h2 := B.sfield_mean (B.pamp c s)
    have h3 := B.sfield_mean (B.amp 0 0)
    have h4 := B_meanZero fixtureLengths (B.sfield (B.pamp c s)) (B.sfield (B.pamp c s))
    simp only [MeanZero] at h1 h2 h3 h4
    simp [D, strongDefect, EnergyIdentity.residual, viscous, control, h1, h2, h3, h4]
  funext μ
  rcases eq_or_ne (ofMode μ) (0, 0, 0) with h0 | h0
  · have : μ = 0 := by rw [← toMode_ofMode μ, h0, toMode_zero]
    subst this
    rw [mean]
    simp [dfield, ofMode_zero, positive, neg3]
  rcases positive_or h0 with hp | hn
  · have e : D (toMode (ofMode μ)) = _ := B.defect_pos hh hsol hrow hpos s hp
    rw [toMode_ofMode] at e
    rw [e, dfield, if_pos hp]
  · have hp : positive (ofMode μ) = false := by
      have := positive_neg3 hn
      rwa [neg3_neg3] at this
    have e : D (toMode (neg3 (ofMode μ))) = _ := B.defect_pos hh hsol hrow hpos s hn
    have hμ : -toMode (neg3 (ofMode μ)) = μ := by rw [toMode_neg3, neg_neg, toMode_ofMode]
    ext a
    have hD : D μ a = starRingEnd ℂ (D (toMode (neg3 (ofMode μ))) a) := by rw [← real, hμ]
    rw [hD, e, dfield, if_neg (by simp [hp]), if_pos hn]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]

/-! ### Energy and support of the defect field -/

theorem norm_sq_toLp (u : ℂ) (h : ‖u‖ = 1) (x : ℕ → ℝ) :
    ‖(WithLp.toLp 2 fun a : Fin 3 => u * (x a : ℂ) : EuclideanSpace ℂ (Fin 3))‖ ^ 2 =
      ∑ a ∈ range 3, x a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [norm_mul, h, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Fin.sum_univ_three, sum_range_succ, sum_range_zero, zero_add, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two]

/-- Over all modes, `energy` counts every positive output twice. -/
theorem energy_dfield (hpos : ∀ r < B.R, positive (B.row r) = true) (c : ℕ) (s : ℝ) :
    energy (B.dfield c s) = 2 * ∑ l ∈ B.Out, ∑ a ∈ range 3, B.rcurve c l a s ^ 2 := by
  set S := B.Out.image toMode ∪ B.Out.image fun l => -toMode l
  have hz : ∀ μ ∉ S, ‖B.dfield c s μ‖ ^ 2 = 0 := fun μ hμ => by
    rw [B.dfield_zero fun l hl => ⟨fun e => hμ (mem_union_left _ (mem_image.2 ⟨l, hl, e⟩)),
      fun e => hμ (mem_union_right _ (mem_image.2 ⟨l, hl, e⟩))⟩, norm_zero]
    ring
  have hdisj : Disjoint (B.Out.image toMode) (B.Out.image fun l => -toMode l) := by
    rw [disjoint_left]
    intro μ h1 h2
    obtain ⟨l1, hl1, rfl⟩ := mem_image.1 h1
    obtain ⟨l2, hl2, e⟩ := mem_image.1 h2
    rw [← toMode_neg3] at e
    have := positive_neg3 (B.out_pos hpos hl2)
    rw [toMode_injective e, B.out_pos hpos hl1] at this
    exact Bool.false_ne_true this.symm
  rw [energy, tsum_eq_sum hz, sum_union hdisj,
    sum_image fun a _ b _ e => toMode_injective e,
    sum_image fun a _ b _ e => toMode_injective (neg_inj.1 e), two_mul]
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    rw [dfield, ofMode_toMode, if_pos (B.out_pos hpos hl)]
    exact norm_sq_toLp (-Complex.I) (by simp) (fun a => B.rcurve c l a s)
  · refine sum_congr rfl fun l hl => ?_
    have hp := B.out_pos hpos hl
    rw [dfield, ofMode_neg, ofMode_toMode, if_neg (by simp [positive_neg3 hp]), neg3_neg3,
      if_pos hp]
    exact norm_sq_toLp Complex.I (by simp) (fun a => B.rcurve c l a s)

/-- `DefectSpec` bounds the energy of the defect field by `eps_c^2/|T|`. -/
theorem energy_dfield_le (hpos : ∀ r < B.R, positive (B.row r) = true) {c : ℕ}
    (hspec : B.DefectSpec c) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (energy (B.dfield c s)) ≤ (B.epsC c : ℝ) / Real.sqrt 30 := by
  have h := defect_sup_of_spec B hspec hs
  have hv : (problem.vol : ℝ) = 30 := by norm_num [problem]
  rw [hv] at h
  have he : (0 : ℝ) ≤ B.epsC c := by exact_mod_cast hspec.1
  rw [B.energy_dfield hpos, show (B.epsC c : ℝ) / Real.sqrt 30 =
    Real.sqrt ((B.epsC c : ℝ) ^ 2 / 30) by rw [Real.sqrt_div' _ (by norm_num), Real.sqrt_sq he]]
  exact Real.sqrt_le_sqrt (by linarith)

theorem kappa_sig_le {Nv : ℝ} (hNv : ∀ r < B.R, ‖kappa fixtureLengths (toMode (B.row r))‖ ≤ Nv)
    {p : ℕ} (hp : p < 2 * B.R) : ‖kappa fixtureLengths (toMode (B.sig p))‖ ≤ Nv := by
  rcases B.sig_eq (i := p) with h | h <;> rw [h]
  · exact hNv _ (B.base_lt hp)
  · rw [toMode_neg3, kappa_neg, norm_neg]
    exact hNv _ (B.base_lt hp)

/-- Every output lies in the ball `2 N_v`. -/
theorem kappa_out_le {Nv : ℝ} (hNv : ∀ r < B.R, ‖kappa fixtureLengths (toMode (B.row r))‖ ≤ Nv)
    {l : Z3} (hl : l ∈ B.Out) : ‖kappa fixtureLengths (toMode l)‖ ≤ 2 * Nv := by
  rcases List.mem_append.1 (List.mem_toFinset.1 hl) with h | h
  · obtain ⟨r, hr, rfl⟩ := B.mem_rows h
    have := hNv r hr
    linarith [norm_nonneg (kappa fixtureLengths (toMode (B.row r)))]
  · obtain ⟨p, hp, hm⟩ := List.mem_flatMap.1 h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
    have hp := List.mem_range.1 hp
    have hq := List.mem_range.1 (List.mem_filter.1 hq).1
    rw [toMode_add3, two_mul]
    exact (norm_kappa_add_le _ _ _).trans (add_le_add (B.kappa_sig_le hNv hp) (B.kappa_sig_le hNv hq))

/-- The defect field has no modes above `2 N_v`. -/
theorem highPart_dfield {Nv Lc : ℝ}
    (hNv : ∀ r < B.R, ‖kappa fixtureLengths (toMode (B.row r))‖ ≤ Nv) (hL : 2 * Nv ≤ Lc)
    (c : ℕ) (s : ℝ) : highPart fixtureLengths Lc (B.dfield c s) = 0 := by
  funext μ
  simp only [highPart, Pi.zero_apply]
  split_ifs with h
  · rfl
  · refine B.dfield_zero fun l hl => ⟨fun e => h ?_, fun e => h ?_⟩
    · rw [← e]
      exact (B.kappa_out_le hNv hl).trans hL
    · rw [← e, kappa_neg, norm_neg]
      exact (B.kappa_out_le hNv hl).trans hL

/-! ### On the cells of the recorded curve -/

theorem coord_mem (hh : 0 < (B.h : ℝ)) {c : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (B.τ c) (B.τ (c + 1))) :
    B.coord c t ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := ht
  simp only [τ] at h1 h2
  push_cast at h2
  refine ⟨div_nonneg (by simp only [τ]; linarith) hh.le, (div_le_one hh).2 ?_⟩
  simp only [τ]
  linarith

/-- `strongDefect_eq`: on cell `c` the strong defect of the recorded curve is the kernel's
degree-12 Bernstein polynomial, `-i sum_j B_j^12(s) rcoef c l j` at a positive output `l`. -/
theorem strongDefect_eq {c : ℕ} (hh : 0 < (B.h : ℝ)) (hsol : B.solOk c = true)
    (hrow : ∀ r < B.R, B.row r ≠ (0, 0, 0)) (hpos : ∀ r < B.R, positive (B.row r) = true)
    (hc : c < B.cells) {g0 : Coeff} (h_datum : g0 = viscous (1 / 20) fixtureLengths (B.control 0 0))
    {t : ℝ} (ht : t ∈ Set.Icc (B.τ c) (B.τ (c + 1))) :
    strongDefect (1 / 20) fixtureLengths g0 (B.rate c t) (B.curve t) = B.dfield c (B.coord c t) := by
  subst h_datum
  rw [B.curve_eq hh hc ht]
  exact B.defect_eq hh hsol hrow hpos _

/-- `energy_defect_le`: `DefectSpec` gives `sqrt E(r_v) <= eps_c/sqrt 30` on the cell. -/
theorem energy_defect_le {c : ℕ} (hh : 0 < (B.h : ℝ)) (hsol : B.solOk c = true)
    (hrow : ∀ r < B.R, B.row r ≠ (0, 0, 0)) (hpos : ∀ r < B.R, positive (B.row r) = true)
    (hc : c < B.cells) {g0 : Coeff} (h_datum : g0 = viscous (1 / 20) fixtureLengths (B.control 0 0))
    (hspec : B.DefectSpec c) {t : ℝ} (ht : t ∈ Set.Icc (B.τ c) (B.τ (c + 1))) :
    Real.sqrt (energy (strongDefect (1 / 20) fixtureLengths g0 (B.rate c t) (B.curve t))) ≤
      (B.epsC c : ℝ) / Real.sqrt 30 := by
  rw [B.strongDefect_eq hh hsol hrow hpos hc h_datum ht]
  exact B.energy_dfield_le hpos hspec (B.coord_mem hh ht)

/-- `defect_highPart_zero`: no defect above `2 N_v`, so `η = 0` for any cutoff `L_c >= 2 N_v`. -/
theorem defect_highPart_zero {c : ℕ} {Nv Lc : ℝ} (hh : 0 < (B.h : ℝ)) (hsol : B.solOk c = true)
    (hrow : ∀ r < B.R, B.row r ≠ (0, 0, 0)) (hpos : ∀ r < B.R, positive (B.row r) = true)
    (hc : c < B.cells) {g0 : Coeff} (h_datum : g0 = viscous (1 / 20) fixtureLengths (B.control 0 0))
    (hNv : ∀ r < B.R, ‖kappa fixtureLengths (toMode (B.row r))‖ ≤ Nv) (hL : 2 * Nv ≤ Lc)
    {t : ℝ} (ht : t ∈ Set.Icc (B.τ c) (B.τ (c + 1))) :
    highPart fixtureLengths Lc (strongDefect (1 / 20) fixtureLengths g0 (B.rate c t) (B.curve t)) =
      0 := by
  rw [B.strongDefect_eq hh hsol hrow hpos hc h_datum ht]
  exact B.highPart_dfield hNv hL c _

/-- The checks of the frame: `0 < h`, nonzero and positive rows from `pre`, `solOk` from the
verdicts. -/
theorem frame_record {R : BRecord} {F : Frame} (hF : buildFrame R = some F)
    (h_defect : checkAll F = true) :
    0 < (R.h : ℝ) ∧ (∀ r < R.R, R.row r ≠ (0, 0, 0)) ∧ (∀ c < R.cells, R.solOk c = true) ∧
      ∀ r < R.R, positive (R.row r) = true := by
  obtain ⟨lk, H⟩ := frame_facts hF
  have hpos := R.pre_pos H.pre
  have hpre := H.pre
  simp only [pre, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true] at hpre
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hrows⟩, -⟩, hh⟩, -⟩, -⟩ := hpre
  refine ⟨by exact_mod_cast hh, fun r hr => ?_, fun c hc => ?_, hpos⟩
  · rw [row, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some]
    exact (hrows r hr).1
  · have h := (checkAll_iff F).1 h_defect c (H.record ▸ hc)
    rw [H.record] at h
    simp only [cellVerdict, Bool.and_eq_true] at h
    exact h.1.2

end BRecord

open BRecord Gluing

variable {Λ : AddSubgroup Mode}

/-- `envelope_of_checkAll`: the recorded run `checkAll F = true` on the frame of `R`, the datum
`g0 = ν |kappa|^2 U` with `U = control 0 0` give the moving-centre envelope
around the recorded curve with `ε c = eps_c/sqrt 30`; per-cell coercivity and the remaining
hypotheses of `moving_envelope` are stated as there. -/
theorem envelope_of_checkAll {ρ M : ℝ} {u0 g0 : Coeff} {u : ℝ → Coeff} {α D : ℕ → ℝ}
    {R : BRecord} {F : Frame} (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_datum : g0 = viscous (1 / 20) fixtureLengths (R.control 0 0)) (radius : 0 < ρ)
    (sol : Solves (1 / 20) ρ fixtureLengths M u0 (fun _ => g0) R.span u)
    (support : Supported Λ u0) (gsupport : Supported Λ g0)
    (vsupport : ∀ r ∈ Set.Icc 0 R.span, Supported Λ (R.curve r))
    (coercive : ∀ c < R.cells, ∀ r ∈ Set.Icc (R.τ c) (R.τ (c + 1)),
      Coercive (1 / 20) fixtureLengths Λ (R.curve r) (α c))
    (rate : ∀ c < R.cells, 0 < α c)
    (start : Real.sqrt (energy (u (R.τ 0) - R.curve (R.τ 0))) ≤ D 0)
    (step : ∀ c < R.cells, (R.epsC c : ℝ) / Real.sqrt 30 / α c +
      (D c - (R.epsC c : ℝ) / Real.sqrt 30 / α c) * Real.exp (-(α c * (R.τ (c + 1) - R.τ c))) ≤
        D (c + 1)) :
    (∀ c ≤ R.cells, Real.sqrt (energy (u (R.τ c) - R.curve (R.τ c))) ≤ D c) ∧
      ∀ c < R.cells, ∀ t ∈ Set.Icc (R.τ c) (R.τ (c + 1)),
        Real.sqrt (energy (u t - R.curve t)) ≤ (R.epsC c : ℝ) / Real.sqrt 30 / α c +
          (D c - (R.epsC c : ℝ) / Real.sqrt 30 / α c) * Real.exp (-(α c * (t - R.τ c))) := by
  obtain ⟨hh, hrow, hsol, hpos⟩ := frame_record hF h_defect
  have hspec := checkAll_spec hF h_defect
  have gfinite : InX ρ fixtureLengths g0 := by
    rw [h_datum]
    refine FiniteSupport.inX (s := R.s0) fun m hm => ?_
    rw [viscous, show R.control 0 0 m = 0 from R.sfield_finite _ m hm, smul_zero]
  exact moving_envelope (by norm_num) radius gfinite sol support gsupport
    (R.curve_reference hh hsol) (fun c hc => R.curve_cell hh hc) vsupport coercive rate
    (fun c hc r hr => R.energy_defect_le hh (hsol c hc) hrow hpos hc h_datum (hspec c hc) hr)
    start step

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.convolve_sfield' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.convolve_sfield

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.pair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.pair_eq

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.sum_pairs_Z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.sum_pairs_Z

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.defect_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.defect_pos

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.defect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.defect_eq

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.strongDefect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.strongDefect_eq

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.energy_dfield' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.energy_dfield

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.energy_defect_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.energy_defect_le

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.defect_highPart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.defect_highPart_zero

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.envelope_of_checkAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.envelope_of_checkAll
