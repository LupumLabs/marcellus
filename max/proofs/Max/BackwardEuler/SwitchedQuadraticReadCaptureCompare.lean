import Max.Generated.SwitchedQuadraticReadSource
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Basic

/-! Exact unsigned denominator arithmetic and signed rational comparison in the
captured switched quadratic read verifier. -/

namespace Max.SwitchedQuadraticReadCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxSwitchedQuadraticReadSource MaxSwitchedQuadraticReadSource.switched_quadratic_read

set_option autoImplicit false

private theorem signed_bounds (x : I128) : I128.min ≤ x.val ∧ x.val ≤ I128.max := by
  have h := x.hBounds
  simp only [I128.min_eq, I128.max_eq, IScalarTy.numBits] at *
  omega

private theorem cast_nonnegative (x : I128) (hx : 0 ≤ x.val) :
    (IScalar.hcast .U128 x).val = x.val.natAbs := by
  have h := x.hBounds.2
  have hfit : x.val < (2 : ℤ) ^ 128 := by
    simp only [IScalarTy.numBits] at h
    omega
  rw [IScalar.hcast_val_eq, show (UScalarTy.U128).numBits = 128 from rfl, Int.emod_eq_of_lt hx hfit]
  omega

abbrev NonZeroWord := core.num.nonzero.NonZero U64 core.num.niche_types.NonZeroU64Inner

/-- The captured NonZeroU64 adapter guarantees a positive denominator. -/
theorem nonzero_val (w : NonZeroWord) : 0 < w.val.val := by
  apply Nat.pos_of_ne_zero
  intro h
  exact w.property (UScalar.eq_of_val_eq (by simpa using h))

/-- The product of two input denominators fits as an exact positive u128. -/
theorem denominator_product_exact (left right : NonZeroWord) :
    ∃ out : U128, denominator_product left right = ok out ∧
      out.val = left.val.val * right.val.val ∧ 0 < out.val := by
  have fits : (UScalar.cast .U128 left.val).val * (UScalar.cast .U128 right.val).val ≤ U128.max := by
    rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq]
    exact (Nat.mul_le_mul (U64.le_max _) (U64.le_max _)).trans (by rw [U128.max_eq]; decide)
  obtain ⟨out, run, value⟩ := spec_imp_exists (U128.mul_spec fits)
  simp only [U64.cast_U128_val_eq] at value
  refine ⟨out, ?_, value, value ▸ Nat.mul_pos (nonzero_val left) (nonzero_val right)⟩
  have get_run (w : NonZeroWord) : core.num.nonzero.NonZero.get w = ok w.val := rfl
  simpa only [denominator_product, get_run, lift, bind_tc_ok] using run

/-- Magnitude is exact on every signed input, including i128::MIN. -/
theorem magnitude_exact (n : I128) :
    ∃ out : U128, magnitude n = ok out ∧ out.val = n.val.natAbs := by
  by_cases hn : 0 ≤ n.val
  · refine ⟨IScalar.hcast .U128 n, ?_, cast_nonnegative n hn⟩
    simp [magnitude, IScalar.le_equiv, hn]
  · have bounds := signed_bounds n
    obtain ⟨shifted, shiftedRun, shiftedVal⟩ :=
      spec_imp_exists (I128.add_spec (x := n) (y := 1#i128)
        (by change I128.min ≤ n.val + 1; omega)
        (by change n.val + 1 ≤ I128.max; rw [I128.max_eq]; omega))
    change shifted.val = n.val + 1 at shiftedVal
    have hne : shifted.val ≠ IScalar.min .I128 := by
      rw [IScalar.min_IScalarTy_I128_eq]
      omega
    obtain ⟨negated, negatedRun, negatedVal⟩ :=
      spec_imp_exists (HNeg.hNeg.step shifted hne)
    have castVal := cast_nonnegative negated (by omega)
    have fits : (IScalar.hcast .U128 negated).val + (1#u128 : U128).val ≤ U128.max := by
      rw [castVal, show (1#u128 : U128).val = 1 from rfl, U128.max_eq]
      rw [I128.min_eq] at bounds
      omega
    obtain ⟨out, outRun, outVal⟩ := spec_imp_exists (U128.add_spec fits)
    refine ⟨out, ?_, ?_⟩
    · simp [magnitude, IScalar.le_equiv, hn, shiftedRun, negatedRun, lift, outRun]
    · rw [outVal, castVal, show (1#u128 : U128).val = 1 from rfl]
      omega

private theorem reduced_loop_exact (a b : U128) :
    ∃ g : U128, reduced_loop a b = ok g ∧
      g.val = a.val.gcd b.val := by
  change ∃ g, loop _ (a, b) = ok g ∧ _
  rw [loop.eq_1]
  by_cases zero : b = 0#u128
  · refine ⟨a, by simp [reduced_loop.body, zero], by simp [zero]⟩
  · have bnz : b.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨rem, remRun, remVal⟩ := spec_imp_exists (U128.rem_spec a bnz)
    have step : reduced_loop.body a b = ok (.cont (b, rem)) := by
      simp [reduced_loop.body, zero, remRun]
    obtain ⟨g, gRun, gVal⟩ := reduced_loop_exact b rem
    refine ⟨g, by simpa only [step, reduced_loop] using gRun, ?_⟩
    calc
      g.val = b.val.gcd rem.val := gVal
      _ = (a.val % b.val).gcd b.val := by rw [remVal, Nat.gcd_comm]
      _ = b.val.gcd a.val := (Nat.gcd_rec b.val a.val).symm
      _ = a.val.gcd b.val := Nat.gcd_comm _ _
termination_by b.val
decreasing_by
  rw [remVal]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero bnz)

/-- The Euclidean loop reduces the unsigned pair by its greatest common divisor. -/
theorem reduced_exact (n d : U128) (hd : 0 < d.val) :
    ∃ qn qd : U128, reduced n d = ok (qn, qd) ∧
      qn.val = n.val / n.val.gcd d.val ∧ qd.val = d.val / n.val.gcd d.val := by
  obtain ⟨g, gRun, gVal⟩ := reduced_loop_exact n d
  have gnz : g.val ≠ 0 := gVal ▸ (Nat.gcd_pos_of_pos_right n.val hd).ne'
  obtain ⟨qn, qnRun, qnVal⟩ := spec_imp_exists (U128.div_spec n gnz)
  obtain ⟨qd, qdRun, qdVal⟩ := spec_imp_exists (U128.div_spec d gnz)
  refine ⟨qn, qd, ?_, qnVal.trans (by rw [gVal]), qdVal.trans (by rw [gVal])⟩
  simp [reduced, gRun, qnRun, qdRun]

private theorem canonical_fields (n d : ℕ) (hd : 0 < d) :
    ((n : ℚ) / d).num = ((n / n.gcd d : ℕ) : ℤ) ∧
    ((n : ℚ) / d).den = d / n.gcd d := by
  have h : Rat.normalize (n : ℤ) d hd.ne' = (n : ℚ) / d := by
    rw [Rat.normalize_eq_mkRat, Rat.mkRat_eq_div, Int.cast_natCast]
  rw [← h, Rat.num_normalize, Rat.den_normalize, Int.natAbs_natCast, Int.natCast_div]
  exact ⟨rfl, rfl⟩

private theorem magnitudes_agree_iff (n m dl dr : ℕ) (hdl : 0 < dl) (hdr : 0 < dr) :
    (n / n.gcd dl, dl / n.gcd dl) = (m / m.gcd dr, dr / m.gcd dr) ↔
      (n : ℚ) / dl = (m : ℚ) / dr := by
  obtain ⟨ln, ld⟩ := canonical_fields n dl hdl
  obtain ⟨rn, rd⟩ := canonical_fields m dr hdr
  rw [Prod.mk.injEq, ← Int.ofNat_inj, ← ln, ← ld, ← rn, ← rd]
  exact ⟨fun h => Rat.ext h.1 h.2, fun h => ⟨congrArg Rat.num h, congrArg Rat.den h⟩⟩

private theorem negative_quotient_iff (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (n : ℚ) / d < 0 ↔ n < 0 := by
  rw [div_lt_iff₀ (by exact_mod_cast hd : (0 : ℚ) < d), zero_mul, Int.cast_lt_zero]

private theorem quotient_magnitude (n : ℤ) (d : ℕ) :
    |(n : ℚ) / d| = (n.natAbs : ℚ) / d := by
  have hd : (0 : ℚ) ≤ d := Nat.cast_nonneg _
  have hn : |(n : ℚ)| = (n.natAbs : ℚ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [abs_div, hn, abs_of_nonneg hd]

private theorem signed_quotients_agree_iff (l r : ℤ) (dl dr : ℕ) (hdl : 0 < dl) (hdr : 0 < dr) :
    ((l < 0 ↔ r < 0) ∧ (l.natAbs : ℚ) / dl = (r.natAbs : ℚ) / dr) ↔
      (l : ℚ) / dl = (r : ℚ) / dr := by
  rw [← negative_quotient_iff l dl hdl, ← negative_quotient_iff r dr hdr,
    ← quotient_magnitude, ← quotient_magnitude]
  constructor
  · rintro ⟨hsign, hmag⟩
    by_cases hnegative : (l : ℚ) / dl < 0
    · rw [abs_of_neg hnegative, abs_of_neg (hsign.mp hnegative), neg_inj] at hmag
      exact hmag
    · rw [abs_of_nonneg (le_of_not_gt hnegative),
        abs_of_nonneg (le_of_not_gt (fun h => hnegative (hsign.mpr h)))] at hmag
      exact hmag
  · intro h
    exact ⟨by rw [h], congrArg abs h⟩

private theorem signs_agree_iff (l r : I128) :
    decide (l < 0#i128) = decide (r < 0#i128) ↔ (l.val < 0 ↔ r.val < 0) := by
  rw [← beq_iff_eq, Bool.decide_beq_decide, decide_eq_true_eq,
    IScalar.lt_equiv, IScalar.lt_equiv]
  rfl

/-- With both numerators available, the captured comparison decides exact rational equality. -/
theorem compare_some (l r : I128) (dl dr : U128) (eq : Equation)
    (hdl : 0 < dl.val) (hdr : 0 < dr.val) :
    switched_quadratic_read.compare (some l) dl (some r) dr eq =
      ok (if (l.val : ℚ) / dl.val = (r.val : ℚ) / dr.val then .Ok () else .Err (.Equation eq)) := by
  by_cases hd : dl = dr
  · subst dr
    have hnz : (dl.val : ℚ) ≠ 0 := by exact_mod_cast hdl.ne'
    have same : l = r ↔ (l.val : ℚ) / dl.val = (r.val : ℚ) / dl.val := by
      rw [div_left_inj' hnz, IScalar.eq_equiv, Int.cast_inj]
    by_cases agrees : (l.val : ℚ) / dl.val = (r.val : ℚ) / dl.val <;>
      simp [switched_quadratic_read.compare, same, agrees]
  · have sign := signs_agree_iff l r
    have fractions := signed_quotients_agree_iff l.val r.val dl.val dr.val hdl hdr
    by_cases hs : decide (l < 0#i128) = decide (r < 0#i128)
    · obtain ⟨lm, lmRun, lmVal⟩ := magnitude_exact l
      obtain ⟨rm, rmRun, rmVal⟩ := magnitude_exact r
      obtain ⟨ln, ld, lRun, lnVal, ldVal⟩ := reduced_exact lm dl hdl
      obtain ⟨rn, rd, rRun, rnVal, rdVal⟩ := reduced_exact rm dr hdr
      have mag : (ln = rn ∧ ld = rd) ↔ (l.val.natAbs : ℚ) / dl.val = (r.val.natAbs : ℚ) / dr.val := by
        simpa only [UScalar.eq_equiv, lnVal, ldVal, rnVal, rdVal, lmVal, rmVal, Prod.mk.injEq]
          using magnitudes_agree_iff l.val.natAbs r.val.natAbs dl.val dr.val hdl hdr
      have hsign := sign.mp hs
      have same : (ln = rn ∧ ld = rd) ↔ (l.val : ℚ) / dl.val = (r.val : ℚ) / dr.val :=
        mag.trans ((and_iff_right hsign).symm.trans fractions)
      have pair_check : (if ln = rn then ok (decide (ld = rd)) else ok false) =
          ok (decide (ln = rn ∧ ld = rd)) := by
        by_cases hn : ln = rn <;> simp [hn]
      by_cases agrees : (l.val : ℚ) / dl.val = (r.val : ℚ) / dr.val <;>
        simp [switched_quadratic_read.compare, hd, hsign, lmRun, rmRun, lRun, rRun, pair_check,
          same, agrees]
    · have hsign : ¬(l.val < 0 ↔ r.val < 0) := fun h => hs (sign.mpr h)
      have unequal : (l.val : ℚ) / dl.val ≠ (r.val : ℚ) / dr.val :=
        fun h => hsign (fractions.mpr h).1
      simp [switched_quadratic_read.compare, hd, hsign, unequal]

/-- A missing left numerator immediately reports overflow at the checked equation. -/
theorem compare_none_left (right : Option I128) (dl dr : U128) (eq : Equation) :
    switched_quadratic_read.compare none dl right dr eq = ok (.Err (.Overflow eq)) := by
  cases right <;> rfl

/-- A missing right numerator immediately reports overflow at the checked equation. -/
theorem compare_none_right (left : Option I128) (dl dr : U128) (eq : Equation) :
    switched_quadratic_read.compare left dl none dr eq = ok (.Err (.Overflow eq)) := by
  cases left <;> rfl

/-- Acceptance characterizes equality between two available rational values. -/
theorem compare_ok_iff {left right : Option I128} {dl dr : U128} (eq : Equation)
    (hdl : 0 < dl.val) (hdr : 0 < dr.val) :
    switched_quadratic_read.compare left dl right dr eq = ok (.Ok ()) ↔
      ∃ l r : I128, left = some l ∧ right = some r ∧ (l.val : ℚ) / dl.val = (r.val : ℚ) / dr.val := by
  cases left with
  | none => simp [compare_none_left]
  | some l =>
    cases right with
    | none => simp [compare_none_right]
    | some r =>
      rw [compare_some l r dl dr eq hdl hdr]
      by_cases same : (l.val : ℚ) / dl.val = (r.val : ℚ) / dr.val <;> simp [same]

/-- For positive denominators, overflow identifies a missing numerator. -/
theorem compare_overflow_iff {left right : Option I128} {dl dr : U128} (eq : Equation)
    (hdl : 0 < dl.val) (hdr : 0 < dr.val) :
    switched_quadratic_read.compare left dl right dr eq = ok (.Err (.Overflow eq)) ↔ left = none ∨ right = none := by
  cases left with
  | none => simp [compare_none_left]
  | some l =>
    cases right with
    | none => simp [compare_none_right]
    | some r =>
      rw [compare_some l r dl dr eq hdl hdr]
      by_cases same : (l.val : ℚ) / dl.val = (r.val : ℚ) / dr.val <;> simp [same]

end Max.SwitchedQuadraticReadCapture
