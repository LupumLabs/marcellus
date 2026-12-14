import Max.Arithmetic.CheckedRefinement
import Max.Whitney.EllipsoidCurlVerifiedChecks

/-! Exact success conditions of the extracted checked rational kernel.

`Rational` is the Aeneas extraction of `src/ellipsoid_curl/kernel.rs`: two `i128` words with
`InRange` the signed 128-bit range. Every statement below is about the extracted functions.

Hypothesis ledger. Every hypothesis named; "valid" means a positive denominator word.
* Totality proved on valid words. `reduce`, `align`, `add`, `sub` and `mul` return `ok`
  (`reduce_spec`, `align_spec`, `add_spec`, `sub_total`, `mul_spec`); `same` always does
  (`same_total`). `reduce` returns a lowest-terms word of the same value (`reduce_spec`).
* Exact refusal conditions proved on valid words. `add` returns a word exactly when
  `AddFits` holds and `mul` exactly when `MulFits` holds (`add_some_iff`, `mul_some_iff`).
  The aligned denominator is the lcm of the denominators (`aligned_eq_lcm`).
* R5 proved, contrary to the expectation. For lowest-terms `x`, `y` and any valid `x'`, `y'` of
  the same values, if `x' + y'` (or `x' * y'`) returns a word then `x + y` (or `x * y`) does
  (`add_lowest_terms_maximal`, `mul_lowest_terms_maximal`).
* R5' refuted (acceptance follows the exact result). Each of `carry_refusal`, `scaled_refusal`,
  `cancel_refusal` refuses although the exact result is a word or, for `cancel_refusal`, is `1`.
* Height thresholds for `add` on valid words. Height product at most `2^127 - 1` aligns
  (`align_safe`), attained by an alignment refusal at `2^127` (`scaled_refusal`). Height product
  at most `2^126 - 1` never refuses (`add_safe_product`), attained by a final-sum refusal at
  `2^126` with a word outside lowest terms (`final_sum_threshold`). For lowest-terms operands
  the bound is `2^126` (`add_safe_product_normal`), attained at `2^126 + 1`
  (`final_sum_threshold_normal`). `sum_refusal_below` is a final-sum refusal at `2^127 - 2`.
* R5 safe heights proved on valid words, with no lowest-terms hypothesis. `add_safe` needs the
  cross sum `|n1| d2 + |n2| d1` and the product `d1 d2` at most `2^127 - 1`; `mul_safe` needs
  `|n1| |n2|` and `d1 d2` at most `2^127 - 1`; `safe_height` needs both heights below `2^63`.
  The numerator bounds are attained with integer operands (`add_safe_sharp`,
  `mul_safe_sharp`); `add_safe` is conservative (`add_safe_conservative`).
* Lowest terms. `from_word` on a nonzero denominator returns the lowest-terms word of the pair,
  no larger than the pair (`from_word_spec`). `mul` on valid operands, `add` on lowest-terms
  operands and `sub` on a lowest-terms minuend return lowest-terms words (`mul_normal`,
  `add_normal`, `sub_normal`).
* Reachability. Every concrete instance in this module is kernel-level. Wire width
  (`i64` numerators, `u64` or `u32` denominators) excludes only the direct encoding of
  operands such as `(2^127 - 1)/2`, `2^126` or `2^64`; the Rust checker feeds computed `i128`
  words into later arithmetic (`dot_order_refusal` builds a `2^126` subtotal from wire words), so
  public reachability of these instances is open. Three labels rest on proved invariants of
  the model under `Registered` and `Decoded`: `sum_refusal_below` and `final_sum_threshold`
  need a word outside lowest terms, which no model word is, and `sub_zero_refusal` needs a
  subtrahend `-2^127`, which `from_word_spec` excludes for decoded reactions.
* R9 proved (shortcut asymmetry). When `x` is zero, `x + y` returns `y` (`add_spec`), while
  `0 - (-2^127)` refuses (`sub_zero_refusal`). By inspection of the extracted `sub`, it
  shortcuts only on a zero subtrahend, so the Rust leaf force `ZERO.sub(incoming)` aligns. -/

namespace Max.CheckedRefinementWords

open Aeneas Aeneas.Std Result WP
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open EllipsoidCurlWordReplay EllipsoidCurlArithmetic

set_option autoImplicit false

/-- The signed 128-bit range. -/
def InRange (z : ℤ) : Prop := I128.min ≤ z ∧ z ≤ I128.max

theorem inRange_iff (z : ℤ) : InRange z ↔ -2 ^ 127 ≤ z ∧ z ≤ 2 ^ 127 - 1 := by
  simp only [InRange, I128.min_eq, I128.max_eq]
  norm_num

theorem word_inRange (a : I128) : InRange a.val := by
  rw [inRange_iff]
  have h := a.hBounds
  simp only [IScalarTy.numBits] at h
  omega

theorem checked_mul_some {a b c : I128} (h : I128.checked_mul a b = some c) :
    c.val = a.val * b.val ∧ InRange (a.val * b.val) := by
  have spec := I128.checked_mul_bv_spec a b
  change core.num.checked_mul_IScalar a b = some c at h
  rw [h] at spec
  exact ⟨spec.2.2.1, spec.1, spec.2.1⟩

theorem checked_mul_none {a b : I128} (h : I128.checked_mul a b = none) :
    ¬ InRange (a.val * b.val) := by
  have spec := I128.checked_mul_bv_spec a b
  change core.num.checked_mul_IScalar a b = none at h
  rw [h] at spec
  exact spec

theorem checked_add_some {a b c : I128} (h : I128.checked_add a b = some c) :
    c.val = a.val + b.val ∧ InRange (a.val + b.val) := by
  have spec := I128.checked_add_bv_spec a b
  change core.num.checked_add_IScalar a b = some c at h
  rw [h] at spec
  exact ⟨spec.2.2.1, spec.1, spec.2.1⟩

theorem checked_add_none {a b : I128} (h : I128.checked_add a b = none) :
    ¬ InRange (a.val + b.val) := by
  have spec := I128.checked_add_bv_spec a b
  change core.num.checked_add_IScalar a b = none at h
  rw [h] at spec
  exact spec

/-- The extracted Euclidean loop computes the gcd of nonnegative words. -/
theorem gcd_spec (fuel : ℕ) : ∀ (a b : I128), b.val.natAbs < fuel → 0 ≤ a.val → 0 ≤ b.val →
    ∃ g : I128, MaxEllipsoidCurlSource.ellipsoid_curl.kernel.gcd a b = ok g ∧
      g.val = (Nat.gcd a.val.natAbs b.val.natAbs : ℤ) := by
  induction fuel with
  | zero => intro a b h; omega
  | succ n ih =>
    intro a b bound ha hb
    change ∃ g, loop _ (a, b) = ok g ∧ _
    rw [loop.eq_1]
    by_cases zero : b = 0#i128
    · refine ⟨a, by simp [gcd_loop.body, zero], ?_⟩
      have b0 : b.val = 0 := by simp [zero]
      rw [b0]
      simp only [Int.natAbs_zero, Nat.gcd_zero_right]
      omega
    · have nonzero : b.val ≠ 0 := fun h => zero (IScalar.eq_of_val_eq h)
      obtain ⟨r, run, val⟩ := spec_imp_exists (I128.rem_spec a nonzero)
      have step : gcd_loop.body a b = ok (.cont (b, r)) := by simp [gcd_loop.body, zero, run]
      have rnn : 0 ≤ r.val := val ▸ Int.tmod_nonneg _ ha
      have decr : r.val.natAbs < b.val.natAbs := by
        rw [val, Int.natAbs_tmod]
        exact Nat.mod_lt _ (by omega)
      obtain ⟨g, hg, gv⟩ := ih b r (by omega) hb rnn
      refine ⟨g, ?_, ?_⟩
      · simp only [step]
        exact hg
      · rw [gv, val, Int.natAbs_tmod, Nat.gcd_comm b.val.natAbs, ← Nat.gcd_rec, Nat.gcd_comm]

/-- A word in lowest terms with a positive denominator. -/
def Normal (w : Rational) : Prop :=
  0 < w.denominator.val ∧ Nat.gcd w.numerator.val.natAbs w.denominator.val.natAbs = 1

theorem Normal.valid {w : Rational} (h : Normal w) : Valid w := h.1

theorem zero_normal : Normal Rational.ZERO := by
  unfold Normal Rational.ZERO
  decide +kernel

/-- `reduce` never fails on a valid word and returns its lowest-terms word. -/
theorem reduce_spec {x : Rational} (hx : Valid x) :
    ∃ out, x.reduce = ok out ∧ Normal out ∧ value out = value x := by
  by_cases hz : x.numerator = 0#i128
  · refine ⟨Rational.ZERO, by simp [Rational.reduce, Rational.is_zero, hz], zero_normal, ?_⟩
    have h0 : x.numerator.val = 0 := by simp [hz]
    have z0 : value Rational.ZERO = 0 := by norm_num [value, Rational.ZERO]
    rw [z0]
    simp [value, h0]
  have hd : x.denominator.val ≠ 0 := by unfold Valid at hx; omega
  have dpos : 0 < x.denominator.val := hx
  obtain ⟨r, hr, rv⟩ := spec_imp_exists (I128.rem_spec x.numerator hd)
  have rlt : r.val.natAbs < x.denominator.val.natAbs := by
    rw [rv, Int.natAbs_tmod]
    exact Nat.mod_lt _ (by omega)
  obtain ⟨r1, h1, r1v⟩ : ∃ r1 : I128,
      (if r < 0#i128 then -. r else ok r) = ok r1 ∧ r1.val = (r.val.natAbs : ℤ) := by
    by_cases neg : r.val < 0
    · have notMin : (r : ℤ) ≠ IScalar.min .I128 := by
        have dB := x.denominator.hBounds
        simp only [IScalar.min, IScalarTy.numBits] at dB ⊢
        omega
      obtain ⟨s, hs, sv⟩ := spec_imp_exists (IScalar.neg_step r notMin)
      refine ⟨s, ?_, by rw [sv]; omega⟩
      have lt : r < 0#i128 := by simpa [IScalar.lt_equiv] using neg
      simp only [lt, if_true]
      exact hs
    · have nlt : ¬ r < 0#i128 := by simpa [IScalar.lt_equiv] using neg
      exact ⟨r, by simp only [nlt, if_false], by omega⟩
  obtain ⟨g, hg, gv⟩ := gcd_spec _ x.denominator r1 (Nat.lt_succ_self _) dpos.le (by omega)
  have G : g.val = (Nat.gcd x.numerator.val.natAbs x.denominator.val.natAbs : ℤ) := by
    rw [gv, r1v, rv, Int.natAbs_tmod, Int.natAbs_natCast, Nat.gcd_comm _ (x.numerator.val.natAbs % _),
      ← Nat.gcd_rec, Nat.gcd_comm]
  have gpos : 0 < g.val := by
    rw [G]
    exact_mod_cast Nat.gcd_pos_of_pos_right _ (by omega)
  have gne : g.val ≠ 0 := gpos.ne'
  have dvdN : g.val ∣ x.numerator.val := by
    rw [G]
    exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have dvdD : g.val ∣ x.denominator.val := by
    rw [G]
    exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨rn, hrn, rnv⟩ := spec_imp_exists (I128.rem_spec x.numerator gne)
  obtain ⟨rd, hrd, rdv⟩ := spec_imp_exists (I128.rem_spec x.denominator gne)
  have rn0 : rn = 0#i128 := IScalar.eq_of_val_eq (by rw [rnv]; simpa using Int.tmod_eq_zero_of_dvd dvdN)
  have rd0 : rd = 0#i128 := IScalar.eq_of_val_eq (by rw [rdv]; simpa using Int.tmod_eq_zero_of_dvd dvdD)
  obtain ⟨qn, hqn, qnv⟩ := spec_imp_exists (I128.div_spec (x := x.numerator) gne (by omega))
  obtain ⟨qd, hqd, qdv⟩ := spec_imp_exists (I128.div_spec (x := x.denominator) gne (by omega))
  have dbad : ¬ x.denominator ≤ 0#i128 := by simp [IScalar.le_equiv]; omega
  have gbad : ¬ g ≤ 0#i128 := by simp [IScalar.le_equiv]; omega
  refine ⟨⟨qn, qd⟩, ?_, ?_, ?_⟩
  · simp only [Rational.reduce, Rational.is_zero, hz, decide_false, bind_tc_ok, Bool.false_eq_true,
      if_false, hr, h1, hg, reduce_words, dbad, gbad, hrn, hrd, rn0, rd0, hqn, hqd]
    simp
  · have qdpos : 0 < qd.val := by
      rw [qdv, Int.tdiv_eq_ediv_of_dvd dvdD]
      exact Int.ediv_pos_of_pos_of_dvd dpos gpos.le dvdD
    refine ⟨qdpos, ?_⟩
    change Nat.gcd qn.val.natAbs qd.val.natAbs = 1
    rw [qnv, qdv, Int.natAbs_tdiv, Int.natAbs_tdiv, G, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by omega))
  · obtain ⟨_, same⟩ := reduce_sound hx (show x.reduce = ok ⟨qn, qd⟩ by
      simp only [Rational.reduce, Rational.is_zero, hz, decide_false, bind_tc_ok, Bool.false_eq_true,
        if_false, hr, h1, hg, reduce_words, dbad, gbad, hrn, hrd, rn0, rd0, hqn, hqd]
      simp)
    exact same

/-- A successful finish reduces a valid word. -/
theorem finish_spec {w : Rational} (hw : Valid w) :
    ∃ out, finish (some w) = ok (some out) ∧ Normal out ∧ value out = value w := by
  obtain ⟨out, run, normal, same⟩ := reduce_spec hw
  exact ⟨out, by simp [finish, run], normal, same⟩

/-! ### Multiplication -/

/-- The exact success condition of `mul`: a zero operand, or both word products fit. -/
def MulFits (x y : Rational) : Prop :=
  x.numerator.val = 0 ∨ y.numerator.val = 0 ∨
    (InRange (x.numerator.val * y.numerator.val) ∧
      InRange (x.denominator.val * y.denominator.val))

/-- `mul` never fails on valid words. It refuses exactly when `MulFits` fails, and every
returned word is in lowest terms. -/
theorem mul_spec {x y : Rational} (hx : Valid x) (hy : Valid y) :
    (x.mul y = ok none ∧ ¬ MulFits x y) ∨
    (∃ out, x.mul y = ok (some out) ∧ MulFits x y ∧ Normal out ∧
      value out = value x * value y) := by
  by_cases zx : x.numerator = 0#i128
  · have run : x.mul y = ok (some Rational.ZERO) := by simp [Rational.mul, Rational.is_zero, zx]
    exact Or.inr ⟨_, run, Or.inl (by simp [zx]), zero_normal, (mul_sound run).2⟩
  by_cases zy : y.numerator = 0#i128
  · have run : x.mul y = ok (some Rational.ZERO) := by
      simp [Rational.mul, Rational.is_zero, zx, zy]
    exact Or.inr ⟨_, run, Or.inr (Or.inl (by simp [zy])), zero_normal, (mul_sound run).2⟩
  have nx : x.numerator.val ≠ 0 := fun h => zx (IScalar.eq_of_val_eq h)
  have ny : y.numerator.val ≠ 0 := fun h => zy (IScalar.eq_of_val_eq h)
  have xbad : ¬ x.denominator ≤ 0#i128 := by simp [IScalar.le_equiv]; exact hx
  have ybad : ¬ y.denominator ≤ 0#i128 := by simp [IScalar.le_equiv]; exact hy
  have shape : x.mul y = (do
      let o ← multiply_words x y
      finish o) := by
    simp [Rational.mul, Rational.is_zero, zx, zy]
  cases hn : I128.checked_mul x.numerator y.numerator with
  | none =>
    left
    refine ⟨by simp [shape, multiply_words, xbad, ybad, lift, hn, finish], ?_⟩
    rintro (h | h | ⟨h, -⟩)
    · exact nx h
    · exact ny h
    · exact checked_mul_none hn h
  | some n =>
    cases hd : I128.checked_mul x.denominator y.denominator with
    | none =>
      left
      refine ⟨by simp [shape, multiply_words, xbad, ybad, lift, hn, hd, finish], ?_⟩
      rintro (h | h | ⟨-, h⟩)
      · exact nx h
      · exact ny h
      · exact checked_mul_none hd h
    | some d =>
      have vw : Valid ⟨n, d⟩ := by
        change 0 < d.val
        rw [(checked_mul_some hd).1]
        exact mul_pos hx hy
      obtain ⟨out, fin, normal, same⟩ := finish_spec vw
      have run : x.mul y = ok (some out) := by
        simpa [shape, multiply_words, xbad, ybad, lift, hn, hd] using fin
      exact Or.inr ⟨out, run, Or.inr (Or.inr ⟨(checked_mul_some hn).2, (checked_mul_some hd).2⟩),
        normal, (mul_sound run).2⟩

theorem mul_some_iff {x y : Rational} (hx : Valid x) (hy : Valid y) :
    (∃ out, x.mul y = ok (some out)) ↔ MulFits x y := by
  rcases mul_spec hx hy with ⟨run, no⟩ | ⟨out, run, fits, -⟩
  · simp only [run, Result.ok.injEq, reduceCtorEq, exists_false, false_iff]
    exact no
  · exact ⟨fun _ => fits, fun _ => ⟨out, run⟩⟩

/-! ### Alignment and addition -/

/-- The gcd of the two denominators, as computed by `align`. -/
def gcdD (x y : Rational) : ℤ := (Nat.gcd x.denominator.val.natAbs y.denominator.val.natAbs : ℤ)

/-- The factor applied to the left word. -/
def scaleL (x y : Rational) : ℤ := y.denominator.val / gcdD x y

/-- The factor applied to the right word. -/
def scaleR (x y : Rational) : ℤ := x.denominator.val / gcdD x y

/-- The success condition of `align`, shared by `add`, `sub` and `compare`. -/
def AlignFits (x y : Rational) : Prop :=
  InRange (x.numerator.val * scaleL x y) ∧ InRange (x.denominator.val * scaleL x y) ∧
    InRange (y.numerator.val * scaleR x y)

/-- The exact success condition of `add`. -/
def AddFits (x y : Rational) : Prop :=
  x.numerator.val = 0 ∨ y.numerator.val = 0 ∨
    (AlignFits x y ∧ InRange (x.numerator.val * scaleL x y + y.numerator.val * scaleR x y))

theorem gcdD_pos {x y : Rational} (hx : Valid x) : 0 < gcdD x y := by
  unfold gcdD
  have : 0 < x.denominator.val.natAbs := by unfold Valid at hx; omega
  exact_mod_cast Nat.gcd_pos_of_pos_left _ this

theorem gcdD_dvd_left (x y : Rational) : gcdD x y ∣ x.denominator.val := by
  unfold gcdD
  exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)

theorem gcdD_dvd_right (x y : Rational) : gcdD x y ∣ y.denominator.val := by
  unfold gcdD
  exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)

theorem scaleL_pos {x y : Rational} (hx : Valid x) (hy : Valid y) : 0 < scaleL x y :=
  Int.ediv_pos_of_pos_of_dvd hy (gcdD_pos hx).le (gcdD_dvd_right x y)

theorem scaleR_pos {x y : Rational} (hx : Valid x) : 0 < scaleR x y :=
  Int.ediv_pos_of_pos_of_dvd hx (gcdD_pos hx).le (gcdD_dvd_left x y)

/-- Both scaled denominators are the same common multiple. -/
theorem scaled_denominators (x y : Rational) :
    y.denominator.val * scaleR x y = x.denominator.val * scaleL x y := by
  unfold scaleL scaleR
  rw [← Int.mul_ediv_assoc _ (gcdD_dvd_left x y), ← Int.mul_ediv_assoc _ (gcdD_dvd_right x y),
    Int.mul_comm]

theorem scales_of_same {x y : Rational} (hx : Valid x) (same : x.denominator = y.denominator) :
    scaleL x y = 1 ∧ scaleR x y = 1 := by
  have g : gcdD x y = x.denominator.val := by
    unfold gcdD
    rw [same, Nat.gcd_self, Int.natAbs_of_nonneg (by rw [← same]; exact hx.le)]
  unfold scaleL scaleR
  rw [g, ← same]
  have : x.denominator.val ≠ 0 := by unfold Valid at hx; omega
  exact ⟨Int.ediv_self this, Int.ediv_self this⟩



/-- One scaled word, as `scale_words` returns it. -/
theorem scale_words_spec {w : Rational} {k : I128} (hw : Valid w) (hk : 0 < k.val) :
    (scale_words w k = ok none ∧ ¬ (InRange (w.numerator.val * k.val) ∧
      InRange (w.denominator.val * k.val))) ∨
    (∃ out, scale_words w k = ok (some out) ∧ out.numerator.val = w.numerator.val * k.val ∧
      out.denominator.val = w.denominator.val * k.val ∧
      InRange (w.numerator.val * k.val) ∧ InRange (w.denominator.val * k.val)) := by
  have wbad : ¬ w.denominator ≤ 0#i128 := by simp [IScalar.le_equiv]; exact hw
  have kbad : ¬ k ≤ 0#i128 := by simp [IScalar.le_equiv]; exact hk
  cases hn : I128.checked_mul w.numerator k with
  | none =>
    exact Or.inl ⟨by simp [scale_words, wbad, kbad, lift, hn], fun h => checked_mul_none hn h.1⟩
  | some n =>
    cases hd : I128.checked_mul w.denominator k with
    | none =>
      exact Or.inl ⟨by simp [scale_words, wbad, kbad, lift, hn, hd],
        fun h => checked_mul_none hd h.2⟩
    | some d =>
      exact Or.inr ⟨⟨n, d⟩, by simp [scale_words, wbad, kbad, lift, hn, hd],
        (checked_mul_some hn).1, (checked_mul_some hd).1, (checked_mul_some hn).2,
        (checked_mul_some hd).2⟩

/-- `align` never fails on valid words and refuses exactly when `AlignFits` fails. -/
theorem align_spec {x y : Rational} (hx : Valid x) (hy : Valid y) :
    (x.align y = ok none ∧ ¬ AlignFits x y) ∨
    (∃ l r, x.align y = ok (some (l, r)) ∧ AlignFits x y ∧
      l.numerator.val = x.numerator.val * scaleL x y ∧
      l.denominator.val = x.denominator.val * scaleL x y ∧
      r.numerator.val = y.numerator.val * scaleR x y ∧ r.denominator = l.denominator) := by
  by_cases same : x.denominator = y.denominator
  · obtain ⟨sl, sr⟩ := scales_of_same hx same
    refine Or.inr ⟨x, y, by simp [Rational.align, same], ?_, by rw [sl, Int.mul_one],
      by rw [sl, Int.mul_one], by rw [sr, Int.mul_one], same.symm⟩
    rw [AlignFits, sl, sr, Int.mul_one, Int.mul_one, Int.mul_one]
    exact ⟨word_inRange _, word_inRange _, word_inRange _⟩
  have dx : x.denominator.val ≠ 0 := by unfold Valid at hx; omega
  obtain ⟨g, hg, gv⟩ := gcd_spec _ x.denominator y.denominator (Nat.lt_succ_self _) hx.le hy.le
  have gv' : g.val = gcdD x y := gv
  have gpos : 0 < g.val := gv' ▸ gcdD_pos hx
  have dB := y.denominator.hBounds
  have dA := x.denominator.hBounds
  simp only [IScalarTy.numBits] at dA dB
  obtain ⟨ql, hql, qlv⟩ := spec_imp_exists (I128.div_spec (x := y.denominator) gpos.ne' (by omega))
  obtain ⟨qr, hqr, qrv⟩ := spec_imp_exists (I128.div_spec (x := x.denominator) gpos.ne' (by omega))
  have qlv' : ql.val = scaleL x y := by
    rw [qlv, Int.tdiv_eq_ediv_of_nonneg hy.le, gv']
    rfl
  have qrv' : qr.val = scaleR x y := by
    rw [qrv, Int.tdiv_eq_ediv_of_nonneg hx.le, gv']
    rfl
  have shape : x.align y = (do
      let o ← scale_words x ql
      match o with
      | none => ok none
      | some left => do
        let o1 ← scale_words y qr
        match o1 with
        | none => ok none
        | some right => ok (some (left, right))) := by
    simp only [Rational.align, same, if_false, hg, hql, hqr, bind_tc_ok]
    rfl
  rcases scale_words_spec hx (qlv' ▸ scaleL_pos hx hy) with ⟨hl, nol⟩ | ⟨l, hl, ln, ld, lnr, ldr⟩
  · refine Or.inl ⟨by simp [shape, hl], fun ⟨a, b, _⟩ => nol ⟨qlv' ▸ a, qlv' ▸ b⟩⟩
  rcases scale_words_spec hy (qrv' ▸ scaleR_pos hx) with ⟨hr, nor⟩ | ⟨r, hr, rn, rd, rnr, rdr⟩
  · refine Or.inl ⟨by simp [shape, hl, hr], fun ⟨_, b, c⟩ => nor ⟨qrv' ▸ c, ?_⟩⟩
    rw [qrv', scaled_denominators x y]
    exact b
  refine Or.inr ⟨l, r, by simp [shape, hl, hr], ⟨qlv' ▸ lnr, qlv' ▸ ldr, qrv' ▸ rnr⟩,
    qlv' ▸ ln, qlv' ▸ ld, qrv' ▸ rn, IScalar.eq_of_val_eq ?_⟩
  rw [rd, ld, qrv', qlv', scaled_denominators x y]

/-- `add` never fails on valid words. It refuses exactly when `AddFits` fails. A returned
word is an input word (zero shortcut) or is in lowest terms. -/
theorem add_spec {x y : Rational} (hx : Valid x) (hy : Valid y) :
    (x.add y = ok none ∧ ¬ AddFits x y) ∨
    (∃ out, x.add y = ok (some out) ∧ AddFits x y ∧ value out = value x + value y ∧
      ((x.numerator.val = 0 ∧ out = y) ∨ (y.numerator.val = 0 ∧ out = x) ∨ Normal out)) := by
  by_cases zx : x.numerator = 0#i128
  · have run : x.add y = ok (some y) := by simp [Rational.add, Rational.is_zero, zx]
    have z : x.numerator.val = 0 := by simp [zx]
    exact Or.inr ⟨y, run, Or.inl z, (add_sound hx hy run).2, Or.inl ⟨z, rfl⟩⟩
  by_cases zy : y.numerator = 0#i128
  · have run : x.add y = ok (some x) := by simp [Rational.add, Rational.is_zero, zx, zy]
    have z : y.numerator.val = 0 := by simp [zy]
    exact Or.inr ⟨x, run, Or.inr (Or.inl z), (add_sound hx hy run).2, Or.inr (Or.inl ⟨z, rfl⟩)⟩
  have nx : x.numerator.val ≠ 0 := fun h => zx (IScalar.eq_of_val_eq h)
  have ny : y.numerator.val ≠ 0 := fun h => zy (IScalar.eq_of_val_eq h)
  have shape : x.add y = (do
      let o ← x.align y
      match o with
      | none => ok none
      | some p =>
        let (left, right) := p
        do
          let o1 ← combine_words left right false
          finish o1) := by
    simp only [Rational.add, Rational.is_zero, zx, zy, decide_false, bind_tc_ok, Bool.false_eq_true,
      if_false]
    rfl
  rcases align_spec hx hy with ⟨ha, no⟩ | ⟨l, r, ha, fits, ln, ld, rn, rd⟩
  · refine Or.inl ⟨by simp [shape, ha], ?_⟩
    rintro (h | h | ⟨h, -⟩)
    · exact nx h
    · exact ny h
    · exact no h
  have lpos : 0 < l.denominator.val := by rw [ld]; exact mul_pos hx (scaleL_pos hx hy)
  have lbad : ¬ l.denominator.val ≤ 0 := not_le.mpr lpos
  cases hs : I128.checked_add l.numerator r.numerator with
  | none =>
    refine Or.inl ⟨by simp [shape, ha, combine_words, lbad, rd, hs, finish], ?_⟩
    rintro (h | h | ⟨-, h⟩)
    · exact nx h
    · exact ny h
    · exact checked_add_none hs (by rw [ln, rn]; exact h)
  | some c =>
    have vw : Valid { l with numerator := c } := lpos
    obtain ⟨out, fin, normal, same⟩ := finish_spec vw
    have run : x.add y = ok (some out) := by
      simpa [shape, ha, combine_words, lbad, rd, hs] using fin
    have sum := checked_add_some hs
    exact Or.inr ⟨out, run, Or.inr (Or.inr ⟨fits, by rw [← ln, ← rn]; exact sum.2⟩),
      (add_sound hx hy run).2, Or.inr (Or.inr normal)⟩

theorem add_some_iff {x y : Rational} (hx : Valid x) (hy : Valid y) :
    (∃ out, x.add y = ok (some out)) ↔ AddFits x y := by
  rcases add_spec hx hy with ⟨run, no⟩ | ⟨out, run, fits, -⟩
  · simp only [run, Result.ok.injEq, reduceCtorEq, exists_false, false_iff]
    exact no
  · exact ⟨fun _ => fits, fun _ => ⟨out, run⟩⟩

/-- On lowest-terms operands every returned sum is in lowest terms. -/
theorem add_normal {x y out : Rational} (hx : Normal x) (hy : Normal y)
    (run : x.add y = ok (some out)) : Normal out := by
  rcases add_spec hx.valid hy.valid with ⟨h, -⟩ | ⟨o, h, -, -, form⟩
  · rw [run] at h; cases h
  · rw [run] at h
    cases h
    rcases form with ⟨-, rfl⟩ | ⟨-, rfl⟩ | n
    · exact hy
    · exact hx
    · exact n

theorem mul_normal {x y out : Rational} (hx : Valid x) (hy : Valid y)
    (run : x.mul y = ok (some out)) : Normal out := by
  rcases mul_spec hx hy with ⟨h, -⟩ | ⟨o, h, -, n, -⟩
  · rw [run] at h; cases h
  · rw [run] at h
    cases h
    exact n

/-- `sub` never fails on valid words. -/
theorem sub_total {x y : Rational} (hx : Valid x) (hy : Valid y) : ∃ o, x.sub y = ok o := by
  by_cases zy : y.numerator = 0#i128
  · exact ⟨some x, by simp [Rational.sub, Rational.is_zero, zy]⟩
  have shape : x.sub y = (do
      let o ← x.align y
      match o with
      | none => ok none
      | some p =>
        let (left, right) := p
        do
          let o1 ← combine_words left right true
          finish o1) := by
    simp only [Rational.sub, Rational.is_zero, zy, decide_false, bind_tc_ok, Bool.false_eq_true,
      if_false]
    rfl
  rcases align_spec hx hy with ⟨ha, -⟩ | ⟨l, r, ha, -, -, ld, -, rd⟩
  · exact ⟨none, by simp [shape, ha]⟩
  have lpos : 0 < l.denominator.val := by rw [ld]; exact mul_pos hx (scaleL_pos hx hy)
  have lbad : ¬ l.denominator.val ≤ 0 := not_le.mpr lpos
  cases hs : I128.checked_sub l.numerator r.numerator with
  | none => exact ⟨none, by simp [shape, ha, combine_words, lbad, rd, hs, finish]⟩
  | some c =>
    obtain ⟨out, fin, -, -⟩ := finish_spec (w := { l with numerator := c }) lpos
    exact ⟨some out, by simpa [shape, ha, combine_words, lbad, rd, hs] using fin⟩

theorem same_total (x y : Rational) : ∃ b, x.same y = ok b := by
  unfold Rational.same
  split <;> exact ⟨_, rfl⟩

/-! ### R5: lowest terms maximize acceptance -/

theorem inRange_of_mul {m z : ℤ} (hm : 1 ≤ m) (h : InRange (m * z)) : InRange z := by
  rw [inRange_iff] at h ⊢
  constructor <;> rcases le_or_gt 0 z with hz | hz <;> nlinarith

/-- Any valid word for the rational of a lowest-terms word is a positive multiple of it. -/
theorem representation {x x' : Rational} (hx : Normal x) (hx' : Valid x')
    (same : value x' = value x) : ∃ k : ℤ, 0 < k ∧
      x'.numerator.val = k * x.numerator.val ∧ x'.denominator.val = k * x.denominator.val := by
  have d : (0 : ℚ) < x.denominator.val := by exact_mod_cast hx.1
  have d' : (0 : ℚ) < x'.denominator.val := by exact_mod_cast (show 0 < x'.denominator.val from hx')
  have cross : x'.numerator.val * x.denominator.val = x.numerator.val * x'.denominator.val := by
    unfold value at same
    rw [div_eq_div_iff d'.ne' d.ne'] at same
    exact_mod_cast same
  have coprime : IsCoprime x.denominator.val x.numerator.val := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact hx.2
  have dvd : x.denominator.val ∣ x'.denominator.val :=
    coprime.dvd_of_dvd_mul_left ⟨x'.numerator.val, by rw [← cross]; ring⟩
  obtain ⟨k, hk⟩ := dvd
  have kpos : 0 < k := by
    have : 0 < x.denominator.val * k := hk ▸ hx'
    exact pos_of_mul_pos_right this hx.1.le
  refine ⟨k, kpos, ?_, by rw [hk]; ring⟩
  have : x'.numerator.val * x.denominator.val = (k * x.numerator.val) * x.denominator.val := by
    rw [cross, hk]; ring
  exact mul_right_cancel₀ hx.1.ne' this

/-- R5 proved for `mul`. If any valid representation of the operands lets `mul` return a
word, the lowest-terms representation does. -/
theorem mul_lowest_terms_maximal {x y x' y' : Rational} (hx : Normal x) (hy : Normal y)
    (hx' : Valid x') (hy' : Valid y') (ex : value x' = value x) (ey : value y' = value y)
    (run : ∃ out, x'.mul y' = ok (some out)) : ∃ out, x.mul y = ok (some out) := by
  obtain ⟨k, kp, kn, kd⟩ := representation hx hx' ex
  obtain ⟨l, lp, ln, ld⟩ := representation hy hy' ey
  rw [mul_some_iff hx' hy'] at run
  rw [mul_some_iff hx.valid hy.valid]
  rcases run with h | h | ⟨hn, hd⟩
  · rw [kn] at h
    exact Or.inl ((mul_eq_zero.mp h).resolve_left kp.ne')
  · rw [ln] at h
    exact Or.inr (Or.inl ((mul_eq_zero.mp h).resolve_left lp.ne'))
  · refine Or.inr (Or.inr ⟨inRange_of_mul (m := k * l) (by nlinarith) ?_,
      inRange_of_mul (m := k * l) (by nlinarith) ?_⟩)
    · rw [kn, ln] at hn; convert hn using 1; ring
    · rw [kd, ld] at hd; convert hd using 1; ring

/-- For valid words the aligned denominator is the least common multiple. -/
theorem aligned_eq_lcm {x y : Rational} (hx : Valid x) (hy : Valid y) :
    x.denominator.val * scaleL x y =
      (Nat.lcm x.denominator.val.natAbs y.denominator.val.natAbs : ℤ) := by
  have g := gcdD_pos (y := y) hx
  apply mul_right_cancel₀ g.ne'
  have l : (gcdD x y) * (Nat.lcm x.denominator.val.natAbs y.denominator.val.natAbs : ℤ) =
      x.denominator.val * y.denominator.val := by
    unfold gcdD
    rw [← Nat.cast_mul, Nat.gcd_mul_lcm, Nat.cast_mul, Int.natAbs_of_nonneg hx.le,
      Int.natAbs_of_nonneg hy.le]
  rw [mul_comm ((Nat.lcm _ _ : ℕ) : ℤ) (gcdD x y), l, scaleL, mul_assoc,
    Int.ediv_mul_cancel_of_dvd (gcdD_dvd_right x y)]

theorem aligned_dvd {x y : Rational} (hx : Valid x) (hy : Valid y) {M : ℤ}
    (h1 : x.denominator.val ∣ M) (h2 : y.denominator.val ∣ M) :
    x.denominator.val * scaleL x y ∣ M := by
  rw [aligned_eq_lcm hx hy]
  apply Int.natCast_dvd.mpr
  exact Nat.lcm_dvd (Int.natAbs_dvd_natAbs.mpr h1) (Int.natAbs_dvd_natAbs.mpr h2)

/-- R5 proved for `add`. If any valid representation of the operands lets `add` return a word,
the lowest-terms representation does. Proof idea: `align` scales by the lcm, so each
intermediate of the other representation is a positive multiple of the lowest-terms one. -/
theorem add_lowest_terms_maximal {x y x' y' : Rational} (hx : Normal x) (hy : Normal y)
    (hx' : Valid x') (hy' : Valid y') (ex : value x' = value x) (ey : value y' = value y)
    (run : ∃ out, x'.add y' = ok (some out)) : ∃ out, x.add y = ok (some out) := by
  obtain ⟨k, kp, kn, kd⟩ := representation hx hx' ex
  obtain ⟨l, lp, ln, ld⟩ := representation hy hy' ey
  rw [add_some_iff hx' hy'] at run
  rw [add_some_iff hx.valid hy.valid]
  rcases run with h | h | ⟨⟨fn, fd, fr⟩, fs⟩
  · rw [kn] at h
    exact Or.inl ((mul_eq_zero.mp h).resolve_left kp.ne')
  · rw [ln] at h
    exact Or.inr (Or.inl ((mul_eq_zero.mp h).resolve_left lp.ne'))
  right; right
  have vx := hx.valid
  have vy := hy.valid
  set L := x.denominator.val * scaleL x y with hL
  set L' := x'.denominator.val * scaleL x' y' with hL'
  have common : L ∣ L' := by
    apply aligned_dvd vx vy
    · exact ⟨k * scaleL x' y', by rw [hL', kd]; ring⟩
    · refine ⟨l * scaleR x' y', ?_⟩
      rw [hL', ← scaled_denominators x' y', ld]; ring
  obtain ⟨m, hm⟩ := common
  have Lpos : 0 < L := mul_pos vx (scaleL_pos vx vy)
  have L'pos : 0 < L' := mul_pos hx' (scaleL_pos hx' hy')
  have mpos : 1 ≤ m := by
    have : 0 < L * m := hm ▸ L'pos
    have := pos_of_mul_pos_right this Lpos.le
    omega
  have left : k * scaleL x' y' = m * scaleL x y := by
    apply mul_left_cancel₀ (show x.denominator.val ≠ 0 from vx.ne')
    have : x'.denominator.val * scaleL x' y' = L * m := hm
    rw [kd] at this
    rw [hL] at this
    linarith
  have right : l * scaleR x' y' = m * scaleR x y := by
    apply mul_left_cancel₀ (show y.denominator.val ≠ 0 from vy.ne')
    have h1 : y'.denominator.val * scaleR x' y' = L * m := by rw [scaled_denominators x' y']; exact hm
    have h2 : y.denominator.val * scaleR x y = L := by rw [scaled_denominators x y]
    rw [ld] at h1
    rw [← h2] at h1
    linarith
  have qn : x'.numerator.val * scaleL x' y' = m * (x.numerator.val * scaleL x y) := by
    rw [kn]; linear_combination x.numerator.val * left
  have qd : x'.denominator.val * scaleL x' y' = m * (x.denominator.val * scaleL x y) := by
    rw [kd]; linear_combination x.denominator.val * left
  have qr : y'.numerator.val * scaleR x' y' = m * (y.numerator.val * scaleR x y) := by
    rw [ln]; linear_combination y.numerator.val * right
  refine ⟨⟨inRange_of_mul mpos (qn ▸ fn), inRange_of_mul mpos (qd ▸ fd),
    inRange_of_mul mpos (qr ▸ fr)⟩, inRange_of_mul mpos ?_⟩
  rw [mul_add, ← qn, ← qr]
  exact fs

/-! ### Safe heights -/

/-- R5 safe height for `mul`: on valid words with `|n1| |n2|` and `d1 d2` at most
`2^127 - 1`, `mul` returns a word. -/
theorem mul_safe {x y : Rational} (hx : Valid x) (hy : Valid y)
    (hn : |x.numerator.val| * |y.numerator.val| ≤ 2 ^ 127 - 1)
    (hd : x.denominator.val * y.denominator.val ≤ 2 ^ 127 - 1) :
    ∃ out, x.mul y = ok (some out) := by
  rw [mul_some_iff hx hy]
  refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> rw [inRange_iff]
  · rw [← abs_mul] at hn
    constructor <;> [skip; skip] <;> cases abs_le.mp (le_trans hn le_rfl) <;> omega
  · have : 0 < x.denominator.val * y.denominator.val := mul_pos hx hy
    omega

/-- R5 safe height for `add`: on valid words with cross sum `|n1| d2 + |n2| d1` and product
`d1 d2` at most `2^127 - 1`, `add` returns a word. -/
theorem add_safe {x y : Rational} (hx : Valid x) (hy : Valid y)
    (hn : |x.numerator.val| * y.denominator.val + |y.numerator.val| * x.denominator.val ≤
      2 ^ 127 - 1)
    (hd : x.denominator.val * y.denominator.val ≤ 2 ^ 127 - 1) :
    ∃ out, x.add y = ok (some out) := by
  rw [add_some_iff hx hy]
  right; right
  have sl : scaleL x y ≤ y.denominator.val := Int.ediv_le_self _ hy.le
  have sr : scaleR x y ≤ x.denominator.val := Int.ediv_le_self _ hx.le
  have slp := scaleL_pos hx hy
  have srp := scaleR_pos (y := y) hx
  have a1 : |x.numerator.val * scaleL x y| ≤ |x.numerator.val| * y.denominator.val := by
    rw [abs_mul, abs_of_pos slp]
    exact mul_le_mul_of_nonneg_left sl (abs_nonneg _)
  have a2 : |y.numerator.val * scaleR x y| ≤ |y.numerator.val| * x.denominator.val := by
    rw [abs_mul, abs_of_pos srp]
    exact mul_le_mul_of_nonneg_left sr (abs_nonneg _)
  have a3 : x.denominator.val * scaleL x y ≤ x.denominator.val * y.denominator.val :=
    mul_le_mul_of_nonneg_left sl hx.le
  have a4 := abs_add_le (x.numerator.val * scaleL x y) (y.numerator.val * scaleR x y)
  have p1 : 0 ≤ |y.numerator.val| * x.denominator.val := mul_nonneg (abs_nonneg _) hx.le
  have p2 : 0 ≤ |x.numerator.val| * y.denominator.val := mul_nonneg (abs_nonneg _) hy.le
  have p3 : 0 < x.denominator.val * scaleL x y := mul_pos hx slp
  simp only [AlignFits, inRange_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    first
    | (constructor <;> linarith)
    | (have := abs_le.mp (show |x.numerator.val * scaleL x y| ≤ 2 ^ 127 - 1 by linarith)
       constructor <;> linarith)
    | (have := abs_le.mp (show |y.numerator.val * scaleR x y| ≤ 2 ^ 127 - 1 by linarith)
       constructor <;> linarith)
    | (have := abs_le.mp (show |x.numerator.val * scaleL x y + y.numerator.val * scaleR x y| ≤
          2 ^ 127 - 1 by linarith)
       constructor <;> linarith)

/-- The height of a word: the larger of its numerator magnitude and denominator. -/
def height (w : Rational) : ℤ := max |w.numerator.val| w.denominator.val

/-- R5 safe height. Operands of height below `2^63` never make `add` or `mul` refuse. -/
theorem safe_height {x y : Rational} (hx : Valid x) (hy : Valid y)
    (sx : height x < 2 ^ 63) (sy : height y < 2 ^ 63) :
    (∃ out, x.add y = ok (some out)) ∧ (∃ out, x.mul y = ok (some out)) := by
  unfold height at sx sy
  have n1 := (max_lt_iff.mp sx).1
  have d1 := (max_lt_iff.mp sx).2
  have n2 := (max_lt_iff.mp sy).1
  have d2 := (max_lt_iff.mp sy).2
  have a1 := abs_nonneg x.numerator.val
  have a2 := abs_nonneg y.numerator.val
  have e1 : |x.numerator.val| * y.denominator.val ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) :=
    mul_le_mul (by omega) (by omega) hy.le (by norm_num)
  have e2 : |y.numerator.val| * x.denominator.val ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) :=
    mul_le_mul (by omega) (by omega) hx.le (by norm_num)
  have e3 : x.denominator.val * y.denominator.val ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) :=
    mul_le_mul (by omega) (by omega) hy.le (by norm_num)
  have e4 : |x.numerator.val| * |y.numerator.val| ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) :=
    mul_le_mul (by omega) (by omega) a2 (by norm_num)
  exact ⟨add_safe hx hy (by linarith) (by linarith), mul_safe hx hy (by linarith) (by linarith)⟩

/-- Valid operands whose heights multiply to at most `2^127 - 1` always align. -/
theorem align_safe {x y : Rational} (hx : Valid x) (hy : Valid y)
    (h : height x * height y ≤ 2 ^ 127 - 1) : AlignFits x y := by
  unfold height at h
  have sl : scaleL x y ≤ y.denominator.val := Int.ediv_le_self _ hy.le
  have sr : scaleR x y ≤ x.denominator.val := Int.ediv_le_self _ hx.le
  have slp := scaleL_pos hx hy
  have srp := scaleR_pos (y := y) hx
  have hxn := le_max_left |x.numerator.val| x.denominator.val
  have hxd := le_max_right |x.numerator.val| x.denominator.val
  have hyn := le_max_left |y.numerator.val| y.denominator.val
  have hyd := le_max_right |y.numerator.val| y.denominator.val
  have Hx : 0 ≤ max |x.numerator.val| x.denominator.val := (abs_nonneg _).trans hxn
  have Hy : 0 ≤ max |y.numerator.val| y.denominator.val := (abs_nonneg _).trans hyn
  have a1 : |x.numerator.val * scaleL x y| ≤ 2 ^ 127 - 1 := by
    rw [abs_mul, abs_of_pos slp]
    exact (mul_le_mul hxn (sl.trans hyd) slp.le Hx).trans h
  have a2 : |y.numerator.val * scaleR x y| ≤ 2 ^ 127 - 1 := by
    rw [abs_mul, abs_of_pos srp]
    have := mul_le_mul hyn (sr.trans hxd) srp.le Hy
    rw [mul_comm (max |y.numerator.val| _)] at this
    linarith
  have a3 : x.denominator.val * scaleL x y ≤ 2 ^ 127 - 1 :=
    (mul_le_mul hxd (sl.trans hyd) slp.le Hx).trans h
  have p3 : 0 < x.denominator.val * scaleL x y := mul_pos hx slp
  simp only [AlignFits, inRange_iff]
  refine ⟨?_, ⟨by linarith, a3⟩, ?_⟩
  · have := abs_le.mp a1; constructor <;> linarith
  · have := abs_le.mp a2; constructor <;> linarith

/-- Valid operands whose heights multiply to less than `2^126` never make `add` refuse: each
aligned numerator is at most the height product, so their sum is at most `2^127 - 2`. -/
theorem add_safe_product {x y : Rational} (hx : Valid x) (hy : Valid y)
    (h : height x * height y ≤ 2 ^ 126 - 1) : ∃ out, x.add y = ok (some out) := by
  unfold height at h
  have hxn := le_max_left |x.numerator.val| x.denominator.val
  have hxd := le_max_right |x.numerator.val| x.denominator.val
  have hyn := le_max_left |y.numerator.val| y.denominator.val
  have hyd := le_max_right |y.numerator.val| y.denominator.val
  have Hx : 0 ≤ max |x.numerator.val| x.denominator.val := (abs_nonneg _).trans hxn
  have Hy : 0 ≤ max |y.numerator.val| y.denominator.val := (abs_nonneg _).trans hyn
  have c1 := mul_le_mul hxn hyd hy.le Hx
  have c2 := mul_le_mul hyn hxd hx.le Hy
  have c3 := mul_le_mul hxd hyd hy.le Hx
  rw [mul_comm (max |y.numerator.val| _)] at c2
  exact add_safe hx hy (by linarith) (by linarith)

/-- Lowest-terms operands with height product at most `2^126` never make `add` refuse. Equal
products `2^126` force numerator magnitude equal to denominator in both operands, which lowest
terms excludes except for `1/1`. -/
theorem add_safe_product_normal {x y : Rational} (hx : Normal x) (hy : Normal y)
    (h : height x * height y ≤ 2 ^ 126) : ∃ out, x.add y = ok (some out) := by
  have vx := hx.valid
  have vy := hy.valid
  rw [add_some_iff vx vy]
  right; right
  unfold height at h
  set a := |x.numerator.val|
  set b := x.denominator.val
  set c := |y.numerator.val|
  set e := y.denominator.val
  set H1 := max a b
  set H2 := max c e
  have ha : a ≤ H1 := le_max_left _ _
  have hb : b ≤ H1 := le_max_right _ _
  have hc : c ≤ H2 := le_max_left _ _
  have he : e ≤ H2 := le_max_right _ _
  have bpos : 0 < b := vx
  have epos : 0 < e := vy
  have a0 : 0 ≤ a := abs_nonneg _
  have c0 : 0 ≤ c := abs_nonneg _
  have H1p : 0 < H1 := lt_of_lt_of_le bpos hb
  have H2p : 0 < H2 := lt_of_lt_of_le epos he
  have align : AlignFits x y := align_safe vx vy (by unfold height; linarith)
  refine ⟨align, ?_⟩
  have sl : scaleL x y ≤ e := Int.ediv_le_self _ vy.le
  have sr : scaleR x y ≤ b := Int.ediv_le_self _ vx.le
  have slp := scaleL_pos vx vy
  have srp := scaleR_pos (y := y) vx
  have s1 : |x.numerator.val * scaleL x y| ≤ a * e := by
    rw [abs_mul, abs_of_pos slp]
    exact mul_le_mul_of_nonneg_left sl a0
  have s2 : |y.numerator.val * scaleR x y| ≤ c * b := by
    rw [abs_mul, abs_of_pos srp]
    exact mul_le_mul_of_nonneg_left sr c0
  have ae : a * e ≤ H1 * H2 := mul_le_mul ha he epos.le H1p.le
  have cb : c * b ≤ H1 * H2 := by
    have := mul_le_mul hc hb bpos.le H2p.le
    linarith [mul_comm H2 H1]
  have lo := abs_le.mp s1
  have lo2 := abs_le.mp s2
  rw [inRange_iff]
  refine ⟨by linarith, ?_⟩
  by_contra over
  rw [not_le] at over
  have eq1 : a * e = H1 * H2 := by linarith
  have eq2 : c * b = H1 * H2 := by linarith
  have aH : a = H1 := by
    by_contra ne
    have : a < H1 := lt_of_le_of_ne ha ne
    nlinarith
  have eH : e = H2 := by
    rw [aH] at eq1
    exact mul_left_cancel₀ H1p.ne' eq1
  have cH : c = H2 := by
    by_contra ne
    have : c < H2 := lt_of_le_of_ne hc ne
    nlinarith
  have bH : b = H1 := by
    rw [cH, mul_comm H1 H2] at eq2
    exact mul_left_cancel₀ H2p.ne' eq2
  have g1 := hx.2
  have g2 := hy.2
  have nx : x.numerator.val.natAbs = x.denominator.val.natAbs := by
    have : |x.numerator.val| = x.denominator.val := by rw [show |x.numerator.val| = a from rfl, aH, ← bH]
    have := congrArg Int.natAbs this
    rwa [Int.natAbs_abs] at this
  have ny : y.numerator.val.natAbs = y.denominator.val.natAbs := by
    have : |y.numerator.val| = y.denominator.val := by rw [show |y.numerator.val| = c from rfl, cH, ← eH]
    have := congrArg Int.natAbs this
    rwa [Int.natAbs_abs] at this
  rw [nx, Nat.gcd_self] at g1
  rw [ny, Nat.gcd_self] at g2
  have b1 : b = 1 := by omega
  have e1 : e = 1 := by omega
  nlinarith

/-- A lowest-terms word for `p / q` is no larger than `p` and `q`. -/
theorem normal_bound {w : Rational} (hw : Normal w) {p q : ℤ} (hq : 0 < q)
    (h : value w = (p : ℚ) / q) : |w.numerator.val| ≤ |p| ∧ w.denominator.val ≤ q := by
  have d : (0 : ℚ) < w.denominator.val := by exact_mod_cast hw.1
  have q' : (0 : ℚ) < q := by exact_mod_cast hq
  have cross : w.numerator.val * q = p * w.denominator.val := by
    unfold value at h
    rw [div_eq_div_iff d.ne' q'.ne'] at h
    exact_mod_cast h
  have coprime : IsCoprime w.denominator.val w.numerator.val := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact hw.2
  obtain ⟨k, hk⟩ : w.denominator.val ∣ q :=
    coprime.dvd_of_dvd_mul_left ⟨p, by rw [cross, mul_comm]⟩
  have kpos : 0 < k := pos_of_mul_pos_right (hk ▸ hq) hw.1.le
  have pk : p = k * w.numerator.val := by
    have : p * w.denominator.val = (k * w.numerator.val) * w.denominator.val := by
      rw [← cross, hk]; ring
    exact mul_right_cancel₀ hw.1.ne' this
  refine ⟨?_, ?_⟩
  · rw [pk, abs_mul, abs_of_pos kpos]
    exact le_mul_of_one_le_left (abs_nonneg _) (by omega)
  · rw [hk]
    exact le_mul_of_one_le_right hw.1.le (by omega)

/-- `from_word` never fails on a nonzero denominator and returns the lowest-terms word of the
pair, with numerator and denominator no larger than the pair's. -/
theorem from_word_spec {n : I64} {d : U64} (hd : 0 < d.val) :
    ∃ out, Rational.from_word n d = ok out ∧ Normal out ∧ value out = (n.val : ℚ) / d.val ∧
      |out.numerator.val| ≤ |n.val| ∧ out.denominator.val ≤ d.val := by
  have pos : d ≠ 0#u64 := fun h => by simp [h] at hd
  have den : (UScalar.hcast .I128 d).val = (d.val : Int) := by
    apply (UScalar.hcast_inBounds_spec .I128 d ?_ : _)
    have small : d.val < 2^64 := d.bv.isLt
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  have num : (IScalar.cast .I128 n).val = n.val :=
    IScalar.val_mod_pow_greater_numBits .I128 n (by decide)
  have vw : Valid ⟨IScalar.cast .I128 n, UScalar.hcast .I128 d⟩ := by
    change 0 < (UScalar.hcast .I128 d).val
    rw [den]
    exact_mod_cast hd
  obtain ⟨out, run, normal, val⟩ := reduce_spec vw
  have hrun : Rational.from_word n d = ok out := by
    simpa [Rational.from_word, massert, pos, lift] using run
  have vwv : value ⟨IScalar.cast .I128 n, UScalar.hcast .I128 d⟩ = (n.val : ℚ) / d.val := by
    simp only [value, num, den]
    norm_cast
  have b := normal_bound normal (q := d.val) (p := n.val) (by exact_mod_cast hd) (val.trans vwv)
  exact ⟨out, hrun, normal, val.trans vwv, b.1, by exact_mod_cast b.2⟩

private theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ok a => exact ⟨a, rfl, run⟩
  | fail e => simp at run
  | div => simp at run

/-- On a lowest-terms minuend every returned difference is in lowest terms. -/
theorem sub_normal {x y out : Rational} (hx : Normal x)
    (run : x.sub y = ok (some out)) : Normal out := by
  by_cases zy : y.numerator = 0#i128
  · simp only [Rational.sub, Rational.is_zero, zy, decide_true] at run
    cases run
    exact hx
  simp only [Rational.sub, Rational.is_zero, zy, decide_false, bind_tc_ok, Bool.false_eq_true,
    if_false] at run
  obtain ⟨o, -, rest⟩ := bind_ok run
  cases o with
  | none => cases rest
  | some lr =>
    obtain ⟨l, r⟩ := lr
    obtain ⟨w, hc, hf⟩ := bind_ok rest
    cases w with
    | none => simp [finish] at hf
    | some w =>
      obtain ⟨out', fin, normal, -⟩ := finish_spec (combine_words_sound hc).1
      rw [fin] at hf
      cases hf
      exact normal

/-! ### Exact instances at the implemented width -/

open EllipsoidCurlVerifiedChecks (Exact)

/-- The outcome is a checked refusal. -/
def refused (r : Result (Option Rational)) : Bool :=
  match r with
  | ok none => true
  | _ => false

/-- The outcome is the word `n / d`. -/
def returns (r : Result (Option Rational)) (n d : ℤ) : Bool :=
  match r with
  | ok (some w) => w.numerator.val == n && w.denominator.val == d
  | _ => false

theorem refused_eq {r : Result (Option Rational)} (h : refused r = true) : r = ok none := by
  cases r with
  | ok o => cases o with
    | none => rfl
    | some _ => simp [refused] at h
  | fail _ => simp [refused] at h
  | div => simp [refused] at h

theorem add_refused {x y : Rational} (h : refused (Exact.addRun x y).val = true) :
    x.add y = ok none := by
  rw [← (Exact.addRun x y).property]
  exact refused_eq h

theorem mul_refused {x y : Rational} (h : refused (Exact.mulRun x y).val = true) :
    x.mul y = ok none := by
  rw [← (Exact.mulRun x y).property]
  exact refused_eq h

/-- `2^127 - 1`, the largest numerator word. -/
abbrev wMax : I128 := 170141183460469231731687303715884105727#i128
/-- `2^126`. -/
abbrev w126 : I128 := 85070591730234615865843651857942052864#i128
/-- `2^64`. -/
abbrev w64 : I128 := 18446744073709551616#i128
/-- `2^64 - 1`. -/
abbrev w64m : I128 := 18446744073709551615#i128
/-- `2^63`. -/
abbrev w63 : I128 := 9223372036854775808#i128

/-- R5' refuted (acceptance follows the exact result). `(2^127 - 1)/2 + 1/2` refuses at the
numerator sum, although the exact sum `2^126` is a word. Kernel-level; public reachability
is open. -/
theorem carry_refusal :
    Rational.add ⟨wMax, 2#i128⟩ ⟨1#i128, 2#i128⟩ = ok none ∧
      value ⟨w126, 1#i128⟩ = value ⟨wMax, 2#i128⟩ + value ⟨1#i128, 2#i128⟩ :=
  ⟨add_refused (by decide +kernel), by decide +kernel⟩

private def alignRun (x y : Rational) : {v // v = x.align y} := by
  refine' ⟨_, Eq.symm ?_⟩
  swap
  simp only [Rational.align, EllipsoidCurlVerifiedChecks.gcd_replay,
    EllipsoidCurlVerifiedChecks.div_replay]
  rfl

private def aligned (r : Result (Option (Rational × Rational))) : Option Bool :=
  match r with
  | ok none => some false
  | ok (some _) => some true
  | _ => none

private theorem alignFits_eval {x y : Rational} (hx : Valid x) (hy : Valid y) {b : Bool}
    (h : aligned (alignRun x y).val = some b) : AlignFits x y ↔ b = true := by
  rw [(alignRun x y).property] at h
  rcases align_spec hx hy with ⟨run, no⟩ | ⟨l, r, run, fits, -⟩
  · rw [run] at h
    simp only [aligned, Option.some.injEq] at h
    subst h
    simpa using no
  · rw [run] at h
    simp only [aligned, Option.some.injEq] at h
    subst h
    simpa using fits

/-- R5' refuted during alignment, at the least height product for an alignment refusal.
`2^126 + (-1)/2` refuses when the left numerator is scaled to `2^127`, although the exact sum
`(2^127 - 1)/2` is a word. The product `2^127` is least by `align_safe`. Kernel-level; public
reachability is open. -/
theorem scaled_refusal :
    ¬ AlignFits ⟨w126, 1#i128⟩ ⟨(-1)#i128, 2#i128⟩ ∧
      Rational.add ⟨w126, 1#i128⟩ ⟨(-1)#i128, 2#i128⟩ = ok none ∧
      value ⟨wMax, 2#i128⟩ = value ⟨w126, 1#i128⟩ + value ⟨(-1)#i128, 2#i128⟩ ∧
      height ⟨w126, 1#i128⟩ * height ⟨(-1)#i128, 2#i128⟩ = 2 ^ 127 :=
  ⟨fun h => by simpa using (alignFits_eval (by unfold Valid; decide +kernel) (by unfold Valid; decide +kernel)
      (b := false) (by decide +kernel)).mp h,
    add_refused (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- An example of final-sum refusal below the alignment-refusal threshold `2^127`. With the
valid but unreduced word `(2^127 - 2)/2`, `(2^127 - 2)/2 + 1` aligns, then the numerator sum
`2^127` refuses, although the sum `2^126` is a word, at height product `2^127 - 2`. The least
product for any refusal of valid words is `2^126` (`add_safe_product`, `final_sum_threshold`).
Kernel-level, and not reachable in the model: the left word is not in lowest terms, while
under `Registered` and `Decoded` every word the model reads or computes is (the lemmas behind
`CheckedRefinementVerdict.adjointVerdict_decides`). -/
theorem sum_refusal_below :
    AlignFits ⟨170141183460469231731687303715884105726#i128, 2#i128⟩ ⟨1#i128, 1#i128⟩ ∧
      Rational.add ⟨170141183460469231731687303715884105726#i128, 2#i128⟩ ⟨1#i128, 1#i128⟩ =
        ok none ∧
      value ⟨w126, 1#i128⟩ =
        value ⟨170141183460469231731687303715884105726#i128, 2#i128⟩ + value ⟨1#i128, 1#i128⟩ ∧
      height ⟨170141183460469231731687303715884105726#i128, 2#i128⟩ * height ⟨1#i128, 1#i128⟩ =
        2 ^ 127 - 2 :=
  ⟨(alignFits_eval (by unfold Valid; decide +kernel) (by unfold Valid; decide +kernel) (b := true) (by decide +kernel)).mpr rfl,
    add_refused (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- The `add_safe_product` threshold is attained by valid words: `2^126/2^126 + 1` aligns, then
the numerator sum `2^127` refuses at height product `2^126`, although the sum `2` is a word.
The left word is not in lowest terms. Kernel-level, and not reachable in the model. -/
theorem final_sum_threshold :
    AlignFits ⟨w126, w126⟩ ⟨1#i128, 1#i128⟩ ∧ Rational.add ⟨w126, w126⟩ ⟨1#i128, 1#i128⟩ = ok none ∧
      value ⟨2#i128, 1#i128⟩ = value ⟨w126, w126⟩ + value ⟨1#i128, 1#i128⟩ ∧
      height ⟨w126, w126⟩ * height ⟨1#i128, 1#i128⟩ = 2 ^ 126 :=
  ⟨(alignFits_eval (by unfold Valid; decide +kernel) (by unfold Valid; decide +kernel)
      (b := true) (by decide +kernel)).mpr rfl,
    add_refused (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- For lowest-terms operands the threshold is `2^126 + 1` (`add_safe_product_normal`),
attained by `(2^126 + 1)/2^126 + 1`, which aligns and then refuses at the final sum.
Kernel-level; public reachability is open. -/
theorem final_sum_threshold_normal :
    Normal ⟨85070591730234615865843651857942052865#i128, w126⟩ ∧
      AlignFits ⟨85070591730234615865843651857942052865#i128, w126⟩ ⟨1#i128, 1#i128⟩ ∧
      Rational.add ⟨85070591730234615865843651857942052865#i128, w126⟩ ⟨1#i128, 1#i128⟩ = ok none ∧
      height ⟨85070591730234615865843651857942052865#i128, w126⟩ * height ⟨1#i128, 1#i128⟩ =
        2 ^ 126 + 1 :=
  ⟨by unfold Normal; decide +kernel,
    (alignFits_eval (by unfold Valid; decide +kernel) (by unfold Valid; decide +kernel)
      (b := true) (by decide +kernel)).mpr rfl,
    add_refused (by decide +kernel), by decide +kernel⟩

/-- R5' refuted for `mul`, which multiplies before reducing. The exact product is `1`.
Kernel-level: `2^64` is not an `i64` numerator, so it is not directly encodable; whether it
arises as a computed intermediate is open. -/
theorem cancel_refusal :
    Rational.mul ⟨w64, w64m⟩ ⟨w64m, w64⟩ = ok none ∧
      value ⟨w64, w64m⟩ * value ⟨w64m, w64⟩ = 1 :=
  ⟨mul_refused (by decide +kernel), by decide +kernel⟩

/-- The `add_safe` numerator bound is attained: the integer operands `2^126 + 2^126` have cross
sum `2^127` and refuse. Kernel-level; public reachability is open. -/
theorem add_safe_sharp :
    |w126.val| * (1#i128 : I128).val + |w126.val| * (1#i128 : I128).val = 2 ^ 127 ∧
      Rational.add ⟨w126, 1#i128⟩ ⟨w126, 1#i128⟩ = ok none :=
  ⟨by decide +kernel, add_refused (by decide +kernel)⟩

/-- The `mul_safe` numerator bound is attained: the integer operands `2^64 * 2^63` have
numerator product `2^127` and refuse. Kernel-level; public reachability is open. -/
theorem mul_safe_sharp :
    |w64.val| * |w63.val| = 2 ^ 127 ∧ Rational.mul ⟨w64, 1#i128⟩ ⟨w63, 1#i128⟩ = ok none :=
  ⟨by decide +kernel, mul_refused (by decide +kernel)⟩

/-- `add_safe` is conservative: `1/(2^64 - 1)` twice returns `2/(2^64 - 1)` although the
denominator product exceeds the range (equal denominators are aligned without scaling). Both
operands are wire words (`i64` numerator, `u64` denominator); the standalone sum is
kernel-level. -/
theorem add_safe_conservative :
    (w64m.val * w64m.val > 2 ^ 127 - 1) ∧
      returns (Exact.addRun ⟨1#i128, w64m⟩ ⟨1#i128, w64m⟩).val 2 (2 ^ 64 - 1) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sub_refused {x y : Rational} (h : refused (Exact.subRun x y).val = true) :
    x.sub y = ok none := by
  rw [← (Exact.subRun x y).property]
  exact refused_eq h

/-- R9. `0 + (-2^127)` returns its operand; `0 - (-2^127)` refuses at the numerator.
Kernel-level. At the Rust leaf force `ZERO.sub(incoming)` the subtrahend is `ZERO` or a decoded
reaction, whose numerator `from_word_spec` bounds by `2^63`, so this operand cannot reach that
call site. -/
theorem sub_zero_refusal :
    returns (Exact.addRun ⟨0#i128, 1#i128⟩ ⟨(-170141183460469231731687303715884105728)#i128, 1#i128⟩).val
        (-2 ^ 127) 1 = true ∧
      Rational.sub ⟨0#i128, 1#i128⟩ ⟨(-170141183460469231731687303715884105728)#i128, 1#i128⟩ =
        ok none :=
  ⟨by decide +kernel, sub_refused (by decide +kernel)⟩

end Max.CheckedRefinementWords

/-- info: 'Max.CheckedRefinementWords.gcd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.gcd_spec

/-- info: 'Max.CheckedRefinementWords.reduce_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.reduce_spec

/-- info: 'Max.CheckedRefinementWords.mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.mul_spec

/-- info: 'Max.CheckedRefinementWords.align_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.align_spec

/-- info: 'Max.CheckedRefinementWords.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.add_spec

/-- info: 'Max.CheckedRefinementWords.add_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.add_some_iff

/-- info: 'Max.CheckedRefinementWords.mul_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.mul_some_iff

/-- info: 'Max.CheckedRefinementWords.add_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.add_normal

/-- info: 'Max.CheckedRefinementWords.mul_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.mul_normal

/-- info: 'Max.CheckedRefinementWords.representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.representation

/-- info: 'Max.CheckedRefinementWords.aligned_eq_lcm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.aligned_eq_lcm

/-- info: 'Max.CheckedRefinementWords.mul_lowest_terms_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.mul_lowest_terms_maximal

/-- info: 'Max.CheckedRefinementWords.add_lowest_terms_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.add_lowest_terms_maximal

/-- info: 'Max.CheckedRefinementWords.mul_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.mul_safe

/-- info: 'Max.CheckedRefinementWords.add_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.add_safe

/-- info: 'Max.CheckedRefinementWords.safe_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.safe_height

/-- info: 'Max.CheckedRefinementWords.carry_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.carry_refusal

/-- info: 'Max.CheckedRefinementWords.scaled_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.scaled_refusal

/-- info: 'Max.CheckedRefinementWords.cancel_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.cancel_refusal

/-- info: 'Max.CheckedRefinementWords.add_safe_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.add_safe_sharp

/-- info: 'Max.CheckedRefinementWords.mul_safe_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.mul_safe_sharp

/-- info: 'Max.CheckedRefinementWords.add_safe_conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.add_safe_conservative

/-- info: 'Max.CheckedRefinementWords.sub_zero_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.sub_zero_refusal

/-- info: 'Max.CheckedRefinementWords.align_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.align_safe

/-- info: 'Max.CheckedRefinementWords.sum_refusal_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.sum_refusal_below

/-- info: 'Max.CheckedRefinementWords.from_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.from_word_spec

/-- info: 'Max.CheckedRefinementWords.sub_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.sub_normal

/-- info: 'Max.CheckedRefinementWords.sub_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.sub_total

/-- info: 'Max.CheckedRefinementWords.same_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.same_total

/-- info: 'Max.CheckedRefinementWords.add_safe_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.add_safe_product

/-- info: 'Max.CheckedRefinementWords.add_safe_product_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.add_safe_product_normal

/-- info: 'Max.CheckedRefinementWords.final_sum_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.final_sum_threshold

/-- info: 'Max.CheckedRefinementWords.final_sum_threshold_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.final_sum_threshold_normal
