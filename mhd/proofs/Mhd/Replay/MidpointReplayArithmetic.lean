import Mhd.Generated.MidpointReplay
import Mhd.LocalHeat.LocalHeatProjection

/-!
# Bounded arithmetic in the midpoint replay
-/

namespace Mhd.MidpointReplayArithmetic

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.Midpoint.midpoint_replay.kernel

/-- Either the unsigned square or its subsequent resistance product exceeds one word. -/
def SquareLimit (resistance : ℕ) (x : ℤ) : Prop :=
  U128.max < x.natAbs ^ 2 ∨ U128.max < resistance * x.natAbs ^ 2

/-- Exact values in a successful face certificate. -/
structure FaceValues (j f g : I64) (r : U64) (tail head : I128) (t : Terms) : Prop where
  gradient : head.val - tail.val = (r.val : ℤ) * g.val
  delta : t.delta.val = f.val - j.val
  owner : t.owner.val = r.val * (2 * j.val - f.val - g.val).natAbs ^ 2
  gap : t.gap.val = r.val * (f.val - g.val).natAbs ^ 2

/-- The voltage subtraction precedes the gradient comparison and the two squares. -/
def FaceLimit (j f g : I64) (r : U64) (tail head : I128) : Prop :=
  ¬ (I128.min ≤ head.val - tail.val ∧ head.val - tail.val ≤ I128.max) ∨
    (head.val - tail.val = (r.val : ℤ) * g.val ∧
      (SquareLimit r.val (2 * j.val - f.val - g.val) ∨ SquareLimit r.val (f.val - g.val)))

private def SquareResult (r : ℕ) (x : ℤ) : Option U128 → Prop
  | none => SquareLimit r x
  | some w => w.val = r * x.natAbs ^ 2 ∧ ¬ SquareLimit r x

private def multiplySquare (magnitude : U128) (r : U64) : Result (Option U128) := do
  match U128.checked_mul magnitude magnitude with
  | none => ok none
  | some square => ok (U128.checked_mul square (UScalar.cast .U128 r))

private theorem multiplySquare_spec (n : U128) (r : U64) (x : ℤ) (mag : n.val = x.natAbs) :
    ∃ out, multiplySquare n r = ok out ∧ SquareResult r.val x out := by
  have wide : (UScalar.cast .U128 r).val = r.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U128 r (by decide)
  have square := U128.checked_mul_bv_spec n n
  cases hs : U128.checked_mul n n with
  | none =>
    rw [hs] at square
    refine ⟨none, by simp [multiplySquare, hs], Or.inl ?_⟩
    simpa only [mag, pow_two] using square
  | some sq =>
    rw [hs] at square
    have val : sq.val = x.natAbs ^ 2 := by simpa only [mag, pow_two] using square.2.1
    have fit : x.natAbs ^ 2 ≤ U128.max := by simpa only [mag, pow_two] using square.1
    have product := U128.checked_mul_bv_spec sq (UScalar.cast .U128 r)
    cases hp : U128.checked_mul sq (UScalar.cast .U128 r) with
    | none =>
      rw [hp] at product
      refine ⟨none, by simp [multiplySquare, hs, hp], Or.inr ?_⟩
      simpa only [val, wide, Nat.mul_comm r.val] using product
    | some w =>
      rw [hp] at product
      have value : w.val = r.val * x.natAbs ^ 2 := by
        simpa only [val, wide, Nat.mul_comm r.val] using product.2.1
      have fits : r.val * x.natAbs ^ 2 ≤ U128.max := by
        simpa only [val, wide, Nat.mul_comm r.val] using product.1
      exact ⟨some w, by simp [multiplySquare, hs, hp], value,
        not_or.mpr ⟨not_lt_of_ge fit, not_lt_of_ge fits⟩⟩

private theorem magnitude_cast (x : I128) (nonneg : 0 ≤ x.val) :
    (IScalar.hcast .U128 x).val = x.val.natAbs := by
  have high : x.val < (2 : ℤ) ^ 127 := x.hmax
  have fit : x.val ≤ (UScalar.max .U128 : ℕ) := by
    rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega
  have cast : ((IScalar.hcast .U128 x).val : ℤ) = x.val := by
    simpa only [lift, spec_ok] using IScalar.hcast_inBounds_spec .U128 x ⟨nonneg, fit⟩
  have target : ((IScalar.hcast .U128 x).val : ℤ) = (x.val.natAbs : ℤ) := by
    rw [cast, Int.natCast_natAbs, abs_of_nonneg nonneg]
  exact_mod_cast target

private theorem weighted_square_spec (x : I128) (r : U64) :
    ∃ out, weighted_square x r = ok out ∧ SquareResult r.val x.val out := by
  by_cases neg : x < 0#i128
  · have negative : x.val < 0 := neg
    have opposite := I128.checked_sub_bv_spec 0#i128 x
    change (match I128.checked_sub 0#i128 x with | some _ => _ | none => _) at opposite
    cases hs : I128.checked_sub 0#i128 x with
    | none =>
      rw [hs] at opposite
      change ¬ (I128.min ≤ 0 - x.val ∧ 0 - x.val ≤ I128.max) at opposite
      have low : -(2 : ℤ) ^ 127 ≤ x.val := x.hmin
      have least : x.val = I128.min := by
        rw [I128.min_eq, I128.max_eq] at opposite
        rw [I128.min_eq]
        omega
      refine ⟨none, by simp only [weighted_square, neg, if_true, lift, bind_tc_ok, hs], Or.inl ?_⟩
      rw [least, I128.min_eq, U128.max_eq]
      decide
    | some pos =>
      rw [hs] at opposite
      have pv : pos.val = - x.val := by
        simpa only [show (0#i128 : I128).val = 0 from rfl, zero_sub] using opposite.2.2.1
      have mag : (IScalar.hcast .U128 pos).val = x.val.natAbs := by
        rw [magnitude_cast pos (by omega), pv, Int.natAbs_neg]
      obtain ⟨out, run, value⟩ := multiplySquare_spec (IScalar.hcast .U128 pos) r x.val mag
      refine ⟨out, ?_, value⟩
      cases sq : U128.checked_mul (IScalar.hcast .U128 pos) (IScalar.hcast .U128 pos) <;>
        simpa only [weighted_square, neg, if_true, lift, bind_tc_ok, hs, multiplySquare, sq] using run
  · obtain ⟨out, run, value⟩ := multiplySquare_spec (IScalar.hcast .U128 x) r x.val
      (magnitude_cast x (by change ¬ x.val < 0 at neg; omega))
    refine ⟨out, ?_, value⟩
    cases sq : U128.checked_mul (IScalar.hcast .U128 x) (IScalar.hcast .U128 x) <;>
      simpa only [weighted_square, neg, if_false, lift, bind_tc_ok, multiplySquare, sq] using run

private theorem widen_value (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem gradient_product (r : U64) (g : I64) :
    ∃ w : I128, UScalar.hcast .I128 r * IScalar.cast .I128 g = ok w ∧
      w.val = (r.val : ℤ) * g.val := by
  have rUpper : r.val < 2 ^ 64 := r.bv.isLt
  have rBound : (r.val : ℤ) ≤ IScalar.max .I128 := by
    rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]
    omega
  have rwiden : (UScalar.hcast .I128 r).val = r.val := by
    simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I128 r rBound
  have glow : -(2 : ℤ) ^ 63 ≤ g.val := g.hmin
  have ghigh : g.val < (2 : ℤ) ^ 63 := g.hmax
  have lo := mul_le_mul_of_nonneg_left glow (Int.natCast_nonneg r.val)
  have hi := mul_le_mul_of_nonneg_left ghigh.le (Int.natCast_nonneg r.val)
  obtain ⟨w, run, value⟩ := spec_imp_exists
    (I128.mul_spec (x := UScalar.hcast .I128 r) (y := IScalar.cast .I128 g)
      (by rw [rwiden, widen_value, I128.min_eq]; omega)
      (by rw [rwiden, widen_value, I128.max_eq]; omega))
  exact ⟨w, run, by simpa only [rwiden, widen_value] using value⟩

private def faceResult (j f g : I64) (r : U64) (tail head : I128) : FaceOutcome → Prop
  | .ArithmeticLimit => FaceLimit j f g r tail head
  | .GradientMismatch => (I128.min ≤ head.val - tail.val ∧ head.val - tail.val ≤ I128.max) ∧
      head.val - tail.val ≠ (r.val : ℤ) * g.val
  | .Terms t => FaceValues j f g r tail head t ∧ ¬ FaceLimit j f g r tail head

private theorem face_result (j f g : I64) (r : U64) (tail head : I128) :
    ∃ out, face_terms j f g r tail head = ok out ∧ faceResult j f g r tail head out := by
  have sub := I128.checked_sub_bv_spec head tail
  change (match I128.checked_sub head tail with | some _ => _ | none => _) at sub
  cases hd : I128.checked_sub head tail with
  | none =>
    rw [hd] at sub
    exact ⟨.ArithmeticLimit, by simp only [face_terms, lift, bind_tc_ok, hd], Or.inl sub⟩
  | some drop =>
    rw [hd] at sub
    have dval := sub.2.2.1
    have dfits := And.intro sub.1 sub.2.1
    obtain ⟨gradient, gradientRun, gradientVal⟩ := gradient_product r g
    by_cases same : drop = gradient
    · have comparison : (drop != gradient) = false := by simp [same]
      have identity : head.val - tail.val = (r.val : ℤ) * g.val := by
        rw [← dval, same, gradientVal]
      have jl : -(2 : ℤ) ^ 63 ≤ j.val := j.hmin
      have jh : j.val < (2 : ℤ) ^ 63 := j.hmax
      have fl : -(2 : ℤ) ^ 63 ≤ f.val := f.hmin
      have fh : f.val < (2 : ℤ) ^ 63 := f.hmax
      have gl : -(2 : ℤ) ^ 63 ≤ g.val := g.hmin
      have gh : g.val < (2 : ℤ) ^ 63 := g.hmax
      have two : (2#i128 : I128).val = 2 := rfl
      obtain ⟨twice, twiceRun, twiceVal⟩ := spec_imp_exists
        (I128.mul_spec (x := 2#i128) (y := IScalar.cast .I128 j)
          (by rw [two, widen_value, I128.min_eq]; omega)
          (by rw [two, widen_value, I128.max_eq]; omega))
      rw [two, widen_value] at twiceVal
      obtain ⟨part, partRun, partVal⟩ := spec_imp_exists
        (I128.sub_spec (x := twice) (y := IScalar.cast .I128 f)
          (by rw [twiceVal, widen_value, I128.min_eq]; omega)
          (by rw [twiceVal, widen_value, I128.max_eq]; omega))
      rw [twiceVal, widen_value] at partVal
      obtain ⟨ownerInput, ownerRun, ownerVal⟩ := spec_imp_exists
        (I128.sub_spec (x := part) (y := IScalar.cast .I128 g)
          (by rw [partVal, widen_value, I128.min_eq]; omega)
          (by rw [partVal, widen_value, I128.max_eq]; omega))
      rw [partVal, widen_value] at ownerVal
      obtain ⟨owner, ownerSquare, ownerSpec⟩ := weighted_square_spec ownerInput r
      rw [ownerVal] at ownerSpec
      cases owner with
      | none =>
        refine ⟨.ArithmeticLimit, ?_, Or.inr ⟨identity, Or.inl ownerSpec⟩⟩
        simp only [face_terms, lift, bind_tc_ok, hd, gradientRun, comparison, Bool.false_eq_true, if_false,
          twiceRun, partRun, ownerRun, ownerSquare]
      | some owner =>
        obtain ⟨gapInput, gapRun, gapVal⟩ := spec_imp_exists
          (I128.sub_spec (x := IScalar.cast .I128 f) (y := IScalar.cast .I128 g)
            (by rw [widen_value, widen_value, I128.min_eq]; omega)
            (by rw [widen_value, widen_value, I128.max_eq]; omega))
        rw [widen_value, widen_value] at gapVal
        obtain ⟨gap, gapSquare, gapSpec⟩ := weighted_square_spec gapInput r
        rw [gapVal] at gapSpec
        cases gap with
        | none =>
          refine ⟨.ArithmeticLimit, ?_, Or.inr ⟨identity, Or.inr gapSpec⟩⟩
          simp only [face_terms, lift, bind_tc_ok, hd, gradientRun, comparison, Bool.false_eq_true, if_false,
            twiceRun, partRun, ownerRun, ownerSquare, gapRun, gapSquare]
        | some gap =>
          obtain ⟨delta, deltaRun, deltaVal⟩ := spec_imp_exists
            (I128.sub_spec (x := IScalar.cast .I128 f) (y := IScalar.cast .I128 j)
              (by rw [widen_value, widen_value, I128.min_eq]; omega)
              (by rw [widen_value, widen_value, I128.max_eq]; omega))
          rw [widen_value, widen_value] at deltaVal
          refine ⟨.Terms ⟨delta, owner, gap⟩, ?_,
            ⟨identity, deltaVal, ownerSpec.1, gapSpec.1⟩, ?_⟩
          · simp only [face_terms, lift, bind_tc_ok, hd, gradientRun, comparison, Bool.false_eq_true, if_false,
              twiceRun, partRun, ownerRun, ownerSquare, gapRun, gapSquare, deltaRun]
          · rintro (overflow | ⟨_, bad | bad⟩)
            · exact overflow dfits
            · exact ownerSpec.2 bad
            · exact gapSpec.2 bad
    · have mismatch : head.val - tail.val ≠ (r.val : ℤ) * g.val := by
        intro h
        exact same (IScalar.eq_of_val_eq (dval.trans (h.trans gradientVal.symm)))
      have comparison : (drop != gradient) = true := bne_iff_ne.mpr same
      refine ⟨.GradientMismatch, ?_, dfits, mismatch⟩
      simp only [face_terms, lift, bind_tc_ok, hd, gradientRun, comparison, if_true]

/-- Every face call terminates with exact terms, a gradient mismatch, or a checked limit. -/
theorem face_terms_spec (j f g : I64) (r : U64) (tail head : I128) :
    ∃ out, face_terms j f g r tail head = ok out ∧
      match out with
      | .Terms t => FaceValues j f g r tail head t
      | .GradientMismatch => (I128.min ≤ head.val - tail.val ∧ head.val - tail.val ≤ I128.max) ∧
          head.val - tail.val ≠ (r.val : ℤ) * g.val
      | .ArithmeticLimit => FaceLimit j f g r tail head := by
  obtain ⟨out, run, value⟩ := face_result j f g r tail head
  refine ⟨out, run, ?_⟩
  cases out with
  | Terms t => exact value.1
  | GradientMismatch | ArithmeticLimit => exact value

theorem face_terms_ok {j f g : I64} {r : U64} {tail head : I128} {t : Terms}
    (run : face_terms j f g r tail head = ok (.Terms t)) : FaceValues j f g r tail head t := by
  obtain ⟨out, hr, value⟩ := face_terms_spec j f g r tail head
  rw [run] at hr
  cases hr
  exact value

/-- Every reported arithmetic limit identifies a failed word bound, and each such failure is reported. -/
theorem face_limit_iff (j f g : I64) (r : U64) (tail head : I128) :
    face_terms j f g r tail head = ok .ArithmeticLimit ↔ FaceLimit j f g r tail head := by
  obtain ⟨out, run, value⟩ := face_result j f g r tail head
  rw [run]
  cases out with
  | Terms t => simp [value.2]
  | GradientMismatch =>
    obtain ⟨fit, different⟩ := value
    simp [FaceLimit, fit, different]
  | ArithmeticLimit => exact ⟨fun _ => value, fun _ => rfl⟩

/-- An unequal gradient is reported exactly when the voltage subtraction fits a signed word. -/
theorem face_mismatch_iff (j f g : I64) (r : U64) (tail head : I128) :
    face_terms j f g r tail head = ok .GradientMismatch ↔
      (I128.min ≤ head.val - tail.val ∧ head.val - tail.val ≤ I128.max) ∧
        head.val - tail.val ≠ (r.val : ℤ) * g.val := by
  obtain ⟨out, run, value⟩ := face_result j f g r tail head
  rw [run]
  cases out with
  | Terms t =>
    exact ⟨by simp, fun h => (h.2 value.1.gradient).elim⟩
  | GradientMismatch => exact ⟨fun _ => value, fun _ => rfl⟩
  | ArithmeticLimit =>
    refine ⟨by simp, fun ⟨fit, different⟩ => ?_⟩
    rcases value with failure | ⟨equal, _⟩
    · exact (failure fit).elim
    · exact (different equal).elim

private abbrev limbBase : ℕ := 2 ^ 64
private abbrev wordBase : ℕ := 2 ^ 128

local macro "limb_bounds" : tactic =>
  `(tactic| (dsimp only [limbBase, wordBase] at *; omega))

private theorem radix_value : RADIX.val = limbBase := by rw [RADIX]; rfl

private theorem split_word (x : U128) :
    ∃ l h : U128, x % RADIX = ok l ∧ x / RADIX = ok h ∧
      l.val = x.val % limbBase ∧ h.val = x.val / limbBase ∧
      l.val < limbBase ∧ h.val < limbBase ∧ l.val + limbBase * h.val = x.val := by
  obtain ⟨l, lr, lv⟩ := spec_imp_exists (U128.rem_spec x (y := RADIX) (by rw [radix_value]; decide))
  obtain ⟨h, hr, hv⟩ := spec_imp_exists (U128.div_spec x (y := RADIX) (by rw [radix_value]; decide))
  rw [radix_value] at lv hv
  have xb : x.val < wordBase := x.bv.isLt
  refine ⟨l, h, lr, hr, lv, hv, ?_, ?_, ?_⟩ <;> limb_bounds

private theorem mul_word (a b : U128) (bound : a.val * b.val < wordBase) :
    ∃ w : U128, a * b = ok w ∧ w.val = a.val * b.val :=
  spec_imp_exists (U128.mul_spec (by rw [U128.max_eq]; limb_bounds))

private theorem add_word (a b : U128) (bound : a.val + b.val < wordBase) :
    ∃ w : U128, a + b = ok w ∧ w.val = a.val + b.val :=
  spec_imp_exists (U128.add_spec (by rw [U128.max_eq]; limb_bounds))

private theorem limb_product {a b : U128} (ha : a.val < limbBase) (hb : b.val < limbBase) :
    ∃ w : U128, a * b = ok w ∧ w.val = a.val * b.val ∧
      w.val ≤ (limbBase - 1) * (limbBase - 1) := by
  have h : a.val * b.val ≤ (limbBase - 1) * (limbBase - 1) :=
    Nat.mul_le_mul (by limb_bounds) (by limb_bounds)
  obtain ⟨w, run, value⟩ := mul_word a b (by limb_bounds)
  exact ⟨w, run, value, value ▸ h⟩

private theorem recombine (a b p₀ p₁ p₂ p₃ middle low high : ℕ)
    (products : p₀ + limbBase * p₁ + limbBase * p₂ + wordBase * p₃ = a * b)
    (carry : middle = p₀ / limbBase + p₁ % limbBase + p₂ % limbBase)
    (lowWord : low = p₀ % limbBase + middle % limbBase * limbBase)
    (highWord : high = p₃ + p₁ / limbBase + p₂ / limbBase + middle / limbBase) :
    high * 2 ^ 128 + low = a * b := by
  rw [← products]
  dsimp [limbBase, wordBase] at *
  omega

/-- The two words give the exact 256-bit product in base `2 ^ 128`. -/
theorem wide_mul_spec (a b : U128) :
    ∃ high low : U128, wide_mul a b = ok (high, low) ∧
      high.val * 2 ^ 128 + low.val = a.val * b.val := by
  obtain ⟨a₀, a₁, al, ah, _, _, ba₀, ba₁, decompA⟩ := split_word a
  obtain ⟨b₀, b₁, bl, bh, _, _, bb₀, bb₁, decompB⟩ := split_word b
  obtain ⟨p₀, pr₀, pv₀, _⟩ := limb_product ba₀ bb₀
  obtain ⟨p₁, pr₁, pv₁, pb₁⟩ := limb_product ba₀ bb₁
  obtain ⟨p₂, pr₂, pv₂, pb₂⟩ := limb_product ba₁ bb₀
  obtain ⟨p₃, pr₃, pv₃, pb₃⟩ := limb_product ba₁ bb₁
  obtain ⟨l₀, h₀, lr₀, hr₀, lv₀, hv₀, lb₀, hb₀, _⟩ := split_word p₀
  obtain ⟨l₁, h₁, lr₁, hr₁, lv₁, hv₁, lb₁, _, split₁⟩ := split_word p₁
  obtain ⟨l₂, h₂, lr₂, hr₂, lv₂, hv₂, lb₂, _, split₂⟩ := split_word p₂
  obtain ⟨s, sr, sv⟩ := add_word h₀ l₁ (by limb_bounds)
  obtain ⟨m, mr, mv⟩ := add_word s l₂ (by limb_bounds)
  obtain ⟨l, h, lr, hr, lv, hv, lb, _, splitM⟩ := split_word m
  obtain ⟨shift, shiftRun, shiftVal⟩ := mul_word l RADIX (by rw [radix_value]; limb_bounds)
  obtain ⟨low, lowRun, lowVal⟩ := add_word l₀ shift (by rw [shiftVal, radix_value]; limb_bounds)
  obtain ⟨s₁, sr₁, sv₁⟩ := add_word p₃ h₁ (by limb_bounds)
  obtain ⟨s₂, sr₂, sv₂⟩ := add_word s₁ h₂ (by limb_bounds)
  obtain ⟨high, highRun, highVal⟩ := add_word s₂ h (by limb_bounds)
  refine ⟨high, low, ?_, ?_⟩
  · simp only [wide_mul, al, ah, bl, bh,
      pr₀, pr₁, pr₂, pr₃, lr₀, hr₀, lr₁, hr₁, lr₂, hr₂, sr, mr, lr, hr,
      shiftRun, lowRun, sr₁, sr₂, highRun, bind_tc_ok]
  · apply recombine a.val b.val p₀.val p₁.val p₂.val p₃.val m.val low.val high.val
    · rw [pv₀, pv₁, pv₂, pv₃, ← decompA, ← decompB]
      dsimp [limbBase, wordBase]
      ring
    · rw [mv, sv, hv₀, lv₁, lv₂]
    · rw [lowVal, shiftVal, lv₀, lv, radix_value]
    · rw [highVal, sv₂, sv₁, hv₁, hv₂, hv]

/-- The first comparison supplies the sign of the margin before it is squared. -/
def upperCondition (a b limit : ℕ) : Prop :=
  a + b ≤ limit ∧ 4 * a * b ≤ (limit - a - b) ^ 2

private theorem half_product (value margin : ℕ) :
    value ≤ margin / 2 * (margin - margin / 2) ↔ 4 * value ≤ margin ^ 2 := by
  generalize hk : margin / 2 = k
  have parity : margin = k + k ∨ margin = k + k + 1 := by omega
  rcases parity with h | h <;> subst margin
  · rw [show k + k - k = k by omega, show (k + k) ^ 2 = 4 * (k * k) by ring]
    omega
  · rw [show k + k + 1 - k = k + 1 by omega,
      show (k + k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]
    omega

theorem upperCondition_real (a b limit : ℕ) :
    upperCondition a b limit ↔
      (a : ℝ) + b ≤ limit ∧ 4 * (a : ℝ) * b ≤ ((limit : ℝ) - a - b) ^ 2 := by
  by_cases h : a + b ≤ limit
  · have left : a ≤ limit := by omega
    have right : b ≤ limit - a := by omega
    have sum : (a : ℝ) + b ≤ limit := by exact_mod_cast h
    have margin : ((limit - a - b : ℕ) : ℝ) = (limit : ℝ) - a - b := by
      rw [Nat.cast_sub right, Nat.cast_sub left]
    simp only [upperCondition, h, sum, true_and, ← margin]
    exact_mod_cast Iff.rfl
  · have sum : ¬ (a : ℝ) + b ≤ limit := by exact_mod_cast h
    simp only [upperCondition, h, sum, false_and]

private def compareWords (hi₁ lo₁ hi₂ lo₂ : U128) : Bool :=
  if hi₁ < hi₂ then true else if hi₁ = hi₂ then decide (lo₁ ≤ lo₂) else false

private theorem compareWords_spec (hi₁ lo₁ hi₂ lo₂ : U128) :
    compareWords hi₁ lo₁ hi₂ lo₂ = true ↔
      hi₁.val * 2 ^ 128 + lo₁.val ≤ hi₂.val * 2 ^ 128 + lo₂.val := by
  have b₁ : lo₁.val < wordBase := lo₁.bv.isLt
  have b₂ : lo₂.val < wordBase := lo₂.bv.isLt
  by_cases less : hi₁ < hi₂
  · simp only [compareWords, less, if_true, true_iff]
    change hi₁.val < hi₂.val at less
    limb_bounds
  · by_cases same : hi₁ = hi₂
    · subst hi₂
      simp [compareWords, UScalar.le_equiv]
    · have neq : hi₁.val ≠ hi₂.val := fun h => same (UScalar.eq_of_val_eq h)
      simp only [compareWords, less, same, if_false, Bool.false_eq_true, false_iff]
      change ¬ hi₁.val < hi₂.val at less
      limb_bounds

/-- The checked sign and full-width comparison decide the upper endpoint for every input. -/
theorem upper_test_spec (a b limit : U128) :
    ∃ accepted, upper_test a b limit = ok accepted ∧
      (accepted = true ↔ upperCondition a.val b.val limit.val) := by
  have first := U128.checked_sub_bv_spec limit a
  cases h₁ : U128.checked_sub limit a with
  | none =>
    rw [h₁] at first
    refine ⟨false, by simp only [upper_test, lift, bind_tc_ok, h₁], ?_⟩
    simp only [Bool.false_eq_true, upperCondition, false_iff]
    omega
  | some remainder =>
    rw [h₁] at first
    have second := U128.checked_sub_bv_spec remainder b
    cases h₂ : U128.checked_sub remainder b with
    | none =>
      rw [h₂] at second
      refine ⟨false, by simp only [upper_test, lift, bind_tc_ok, h₁, h₂], ?_⟩
      simp only [Bool.false_eq_true, upperCondition, false_iff]
      omega
    | some margin =>
      rw [h₂] at second
      have signed : a.val + b.val ≤ limit.val := by omega
      have marginVal : margin.val = limit.val - a.val - b.val := by omega
      obtain ⟨half, halfRun, halfVal⟩ := spec_imp_exists
        (U128.div_spec margin (y := 2#u128) (by decide))
      change half.val = margin.val / 2 at halfVal
      obtain ⟨other, otherRun, otherVal, _⟩ := spec_imp_exists
        (U128.sub_spec (x := margin) (y := half) (by omega))
      obtain ⟨hi₁, lo₁, leftRun, leftVal⟩ := wide_mul_spec a b
      obtain ⟨hi₂, lo₂, rightRun, rightVal⟩ := wide_mul_spec half other
      refine ⟨compareWords hi₁ lo₁ hi₂ lo₂, ?_, ?_⟩
      · simp only [upper_test, lift, bind_tc_ok, h₁, h₂, halfRun, leftRun, otherRun,
          rightRun, uncurry_apply_pair]
        unfold compareWords
        split <;> simp_all only
        split <;> rfl
      · rw [compareWords_spec, leftVal, rightVal, otherVal, halfVal, half_product, marginVal]
        simp only [upperCondition, signed, true_and, Nat.mul_assoc]

/-- Both midpoint endpoint comparisons terminate for arbitrary encoded bounds. -/
theorem contains_spec (q w lower upper : U128) :
    ∃ accepted, contains q w lower upper = ok accepted ∧
      (accepted = true ↔ upperCondition q.val w.val upper.val ∧
        (lower.val = 0 ∨ upperCondition w.val lower.val q.val)) := by
  obtain ⟨up, upperRun, upperVal⟩ := upper_test_spec q w upper
  obtain ⟨lo, lowerRun, lowerVal⟩ := upper_test_spec w lower q
  let accepted := if up then if lower = 0#u128 then true else lo else false
  refine ⟨accepted, ?_, ?_⟩
  · cases up <;> by_cases zero : lower = 0#u128 <;>
      simp [contains, upperRun, lowerRun, accepted, zero]
  · have zero : lower = 0#u128 ↔ lower.val = 0 := UScalar.eq_equiv ..
    rw [← upperVal, ← lowerVal, ← zero]
    cases up <;> cases lo <;> by_cases z : lower = 0#u128 <;> simp [accepted, z]

/-- Acceptance is exactly containment of the real midpoint interval in the encoded bounds. -/
theorem contains_endpoints_iff (q w lower upper : U128) :
    contains q w lower upper = ok true ↔
      (lower.val : ℝ) ≤ (max 0 (Real.sqrt q.val - Real.sqrt w.val)) ^ 2 ∧
        (Real.sqrt q.val + Real.sqrt w.val) ^ 2 ≤ upper.val := by
  have hq : 0 ≤ (q.val : ℝ) := Nat.cast_nonneg _
  have hw : 0 ≤ (w.val : ℝ) := Nat.cast_nonneg _
  have upperTest := (upperCondition_real q.val w.val upper.val).trans
    (LocalHeatAdjoint.midpoint_upper_test_iff hq hw).symm
  have lowerTest : lower.val = 0 ∨ upperCondition w.val lower.val q.val ↔
      (lower.val : ℝ) ≤ (max 0 (Real.sqrt q.val - Real.sqrt w.val)) ^ 2 := by
    by_cases zero : lower.val = 0
    · simp [zero]
    · have positive : 0 < (lower.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
      simp only [zero, false_or]
      exact (upperCondition_real w.val lower.val q.val).trans
        (LocalHeatAdjoint.midpoint_positive_lower_test_iff hq hw positive).symm
  obtain ⟨accepted, run, value⟩ := contains_spec q w lower upper
  rw [run, Result.ok.injEq, value, upperTest, lowerTest]
  exact and_comm

/-- info: 'Mhd.MidpointReplayArithmetic.face_terms_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_terms_spec

/-- info: 'Mhd.MidpointReplayArithmetic.face_terms_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_terms_ok

/-- info: 'Mhd.MidpointReplayArithmetic.face_limit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_limit_iff

/-- info: 'Mhd.MidpointReplayArithmetic.face_mismatch_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_mismatch_iff

/-- info: 'Mhd.MidpointReplayArithmetic.wide_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wide_mul_spec

/-- info: 'Mhd.MidpointReplayArithmetic.upper_test_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_test_spec

/-- info: 'Mhd.MidpointReplayArithmetic.contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contains_spec

/-- info: 'Mhd.MidpointReplayArithmetic.contains_endpoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contains_endpoints_iff

end Mhd.MidpointReplayArithmetic
