import Navier.HangingFaceFluxSource.MidpointPairing.Generated
import Mathlib.Tactic.IntervalCases

/-! The arithmetic implemented by the captured midpoint pairing checker. -/

open Aeneas Aeneas.Std Result

namespace Navier.HangingFaceFluxSource.MidpointPairing

open NavierMidpointPairingSource

private def validLevel (level : ℕ) : Prop := 1 ≤ level ∧ level ≤ 6

private def widthSquare (level : ℕ) : ℤ := ((2 : ℤ) ^ level) ^ 2

/-- The numerator of the upper midpoint pairing on the common exact scale. -/
def numerator (a c d : ℤ) (level : ℕ) : ℤ :=
  (23040 * 4294967296 + 1080 * d - 7320 * c - 84600 * a) * ((2 : ℤ) ^ level) ^ 2
    + 7293 * a

/-- Reversing the face normal negates the midpoint pairing. -/
def orientedNumerator (a c d : ℤ) (level : ℕ) (reverse : Bool) : ℤ :=
  if reverse then -numerator a c d level else numerator a c d level

/-- The claimed endpoint scale after cancellation of the fixed dyadic divisors. -/
def endpointScale (level : ℕ) : ℤ := 45 * 2 ^ (4 * (level - 1))

/-- The exact inclusion test for the two claimed endpoint words. -/
def Accepts (a c d : ℤ) (level : ℕ) (reverse : Bool) (lo hi : ℤ) : Prop :=
  (1 ≤ level ∧ level ≤ 6) ∧
    lo * endpointScale level ≤ orientedNumerator a c d level reverse ∧
    orientedNumerator a c d level reverse ≤ hi * endpointScale level

private theorem width_scales_spec (level : U8) :
    leaf.width_scales level ⦃ factors =>
      match factors with
      | none => ¬ validLevel level.val
      | some (squared, endpoint) =>
          validLevel level.val ∧ squared.val = widthSquare level.val ∧
            endpoint.val = endpointScale level.val ⦄ := by
  rcases level with ⟨⟨⟨n, bound⟩⟩⟩
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  all_goals first
    | change ¬ validLevel _
      norm_num [validLevel, UScalar.val]
    | change validLevel _ ∧ _ ∧ _
      refine ⟨by norm_num [validLevel, UScalar.val], ?_, ?_⟩
      all_goals norm_num [widthSquare, endpointScale, UScalar.val]

private theorem widening (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem wordBounds (x : I64) : |x.val| ≤ (2 : ℤ) ^ 63 := by
  rw [abs_le]
  constructor <;> scalar_tac

private theorem affineBound (a c d : I64) :
    |23040 * 4294967296 + 1080 * d.val - 7320 * c.val - 84600 * a.val| ≤ (2 : ℤ) ^ 80 := by
  have ha := abs_le.mp (wordBounds a)
  have hc := abs_le.mp (wordBounds c)
  have hd := abs_le.mp (wordBounds d)
  rw [abs_le]
  constructor <;> omega

private theorem scaleBounds {level : ℕ} (h : validLevel level) :
    |widthSquare level| ≤ 4096 ∧ |endpointScale level| ≤ 47185920 := by
  obtain ⟨lower, upper⟩ := h
  interval_cases level <;> norm_num [widthSquare, endpointScale]

private theorem mulScaleBound {x s : ℤ} (hx : |x| ≤ (2 : ℤ) ^ 80) (hs : |s| ≤ 4096) :
    |x * s| ≤ (2 : ℤ) ^ 92 := by
  rw [abs_mul]
  calc
    |x| * |s| ≤ (2 : ℤ) ^ 80 * 4096 := mul_le_mul hx hs (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

private theorem endpointBound (x : I64) {s : ℤ} (hs : |s| ≤ 47185920) :
    |x.val * s| ≤ (2 : ℤ) ^ 89 := by
  rw [abs_mul]
  calc
    |x.val| * |s| ≤ (2 : ℤ) ^ 63 * 47185920 :=
      mul_le_mul (wordBounds x) hs (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

private theorem orient_spec (reverse : Bool) (n : I128) (fit : -(2 : ℤ) ^ 93 ≤ n.val) :
    (if reverse then -. n else ok n) ⦃ q => q.val = if reverse then -n.val else n.val ⦄ := by
  by_cases rev : reverse = true
  · simp only [if_pos rev]
    step
    assumption
  · simp only [if_neg rev, WP.spec_ok]

/-- The captured checker runs without failure for all input words. Its Boolean
is exactly the conjunction of the width and oriented endpoint checks. -/
theorem check_spec (a c d : I64) (level : U8) (reverse : Bool) (lo hi : I64) :
    leaf.check a c d level reverse lo hi ⦃ pass =>
      pass = true ↔ Accepts a.val c.val d.val level.val reverse lo.val hi.val ⦄ := by
  obtain ⟨factors, executed, factors_spec⟩ := WP.spec_imp_exists (width_scales_spec level)
  cases factors with
  | none =>
    have unsupported : ¬ (1 ≤ level.val ∧ level.val ≤ 6) := factors_spec
    simp only [leaf.check, executed, bind_tc_ok, WP.spec_ok, Bool.false_eq_true,
      Accepts, unsupported, false_and]
  | some p =>
    obtain ⟨s, t⟩ := p
    obtain ⟨valid, sq, scale⟩ := factors_spec
    obtain ⟨maxS, maxT⟩ := scaleBounds valid
    rw [← sq] at maxS
    rw [← scale] at maxT
    have ha := widening a
    have hc := widening c
    have hd := widening d
    have hlo := widening lo
    have hhi := widening hi
    obtain ⟨partLower, partUpper⟩ := abs_le.mp (mulScaleBound (affineBound a c d) maxS)
    obtain ⟨loLower, loUpper⟩ := abs_le.mp (endpointBound lo maxT)
    obtain ⟨hiLower, hiUpper⟩ := abs_le.mp (endpointBound hi maxT)
    obtain ⟨aLower, aUpper⟩ := abs_le.mp (wordBounds a)
    simp only [leaf.check, executed, bind_tc_ok]
    step* 12
    have scaledValue : (↑i7 : ℤ) =
        (23040 * 4294967296 + 1080 * d.val - 7320 * c.val - 84600 * a.val) * s.val := by
      simp only [i7_post, i6_post, i4_post, i5_post, i2_post, i3_post, i_post, i1_post,
        a1_post, c1_post, d1_post, ha, hc, hd]
    have correctionValue : (↑i8 : ℤ) = 7293 * a.val := by
      rw [i8_post, a1_post, ha]
    have scaledLower := scaledValue ▸ partLower
    have scaledUpper := scaledValue ▸ partUpper
    step as ⟨n, hn⟩
    have nValue : n.val = numerator a.val c.val d.val level.val := by
      simp only [hn, scaledValue, correctionValue, sq, widthSquare, numerator]
    have nFits : -(2 : ℤ) ^ 93 ≤ n.val := by
      rw [hn, scaledValue, correctionValue]
      omega
    step with orient_spec reverse n nFits as ⟨oriented, hOriented⟩
    have orientedValue : oriented.val = orientedNumerator a.val c.val d.val level.val reverse := by
      simpa only [nValue, orientedNumerator] using hOriented
    have supported : 1 ≤ level.val ∧ level.val ≤ 6 := valid
    step*
    · have lowIncluded : i10 ≤ oriented := by assumption
      simp only [IScalar.le_equiv, i10_post, i9_post, hlo, scale, orientedValue] at lowIncluded
      simp only [decide_eq_true_eq, IScalar.le_equiv, i12_post, i11_post, hhi, scale,
        orientedValue, Accepts, supported, lowIncluded, true_and]
    · have lowExcluded : ¬ i10 ≤ oriented := by assumption
      simp only [IScalar.le_equiv, i10_post, i9_post, hlo, scale, orientedValue] at lowExcluded
      simp only [Bool.false_eq_true, Accepts, supported, lowExcluded, true_and, false_and]

/-- A successful raw call establishes both inclusive endpoint inequalities. -/
theorem check_accepts_iff (a c d : I64) (level : U8) (reverse : Bool) (lo hi : I64) :
    leaf.check a c d level reverse lo hi = .ok true ↔
      Accepts a.val c.val d.val level.val reverse lo.val hi.val := by
  obtain ⟨pass, executed, spec⟩ := WP.spec_imp_exists (check_spec a c d level reverse lo hi)
  simpa only [executed, Result.ok.injEq] using spec

end Navier.HangingFaceFluxSource.MidpointPairing
