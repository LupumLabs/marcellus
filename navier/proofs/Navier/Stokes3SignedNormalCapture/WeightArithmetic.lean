import Navier.Stokes3SignedNormalCapture.Phase
import Navier.Stokes3PiPilot.SincEnclosure

/-! The native phase lift and the actual pinned Q48 phase and sinc providers. -/

namespace Navier.Stokes3SignedNormalCapture

open Aeneas Aeneas.Std Result
open Navier.FreeSurface.PhaseSource (arrayWord)
open Navier.Stokes3PiPilot (Q48Contains SincContains wordAngle phase_of_qualified
  normalized_encloses normalized_words)
open NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row (phase_of normalized)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.dyadic (Enclosure)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.observation.row.reference_normal (phase_enclosure)
open NavierStokes3DyadicShiftCapture (value)
open Navier.XPatchPressureScanCapture (RepresentsReal ContainsReal)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

noncomputable section

/-- Reduction modulo a turn may remove an integer from the original phase.
Eight Q64 floors suffice for the five midpoint terms and three original phase terms. -/
def RoundedTurn (word : U64) (turn : ℝ) : Prop :=
  ∃ wraps : ℤ, |turn - (wraps : ℝ) - (word.val : ℝ) / 2 ^ 64| ≤ 8 / 2 ^ 64

private theorem cosine_near {word : U64} {turn : ℝ} (rounded : RoundedTurn word turn) :
    |Real.cos (2 * Real.pi * turn) - Real.cos (wordAngle word)| ≤ 1 / 281474976710656 := by
  obtain ⟨wraps, close⟩ := rounded
  have periodic : Real.cos (2 * Real.pi * (turn - (wraps : ℝ))) = Real.cos (2 * Real.pi * turn) := by
    rw [show 2 * Real.pi * (turn - (wraps : ℝ)) = 2 * Real.pi * turn - (wraps : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_sub_int_mul_two_pi _ _
  have angleClose :
      |2 * Real.pi * (turn - (wraps : ℝ)) - wordAngle word| ≤ (2 * Real.pi) * (8 / 2 ^ 64) := by
    rw [wordAngle, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left close (by positivity)
  have small : (2 * Real.pi) * (8 / 2 ^ 64) ≤ (1 : ℝ) / 281474976710656 := by
    have pi := Real.pi_lt_d2
    norm_num at pi ⊢
    linarith
  rw [← periodic]
  exact (Real.abs_cos_sub_cos_le _ _).trans (angleClose.trans small)

private theorem normalized_small {input : NavierStokes3PiPilot.free_surface.phase.Q48Interval}
    {words : PhaseWords} {x : ℝ} (actual : normalized input = ok words) (bounds : Q48Contains words x) :
    ∀ slot : Fin 2, (arrayWord words slot).val.natAbs < 2 ^ 120 := by
  obtain ⟨other, floor, ceil, called, _, _, _, _, low, high⟩ := normalized_words input
  have same := Result.ok.inj (called.symm.trans actual)
  subst other
  have lo : -(281474976710656 : ℤ) ≤ (arrayWord words 0).val := by
    rw [low]
    exact le_max_right _ _
  have hi : (arrayWord words 1).val ≤ (281474976710656 : ℤ) := by
    rw [high]
    exact min_le_right _ _
  have order : (arrayWord words 0).val ≤ (arrayWord words 1).val := by
    have lower := bounds.1
    have upper := bounds.2
    change ((arrayWord words 0).val : ℝ) / 281474976710656 ≤ x at lower
    change x ≤ ((arrayWord words 1).val : ℝ) / 281474976710656 at upper
    exact_mod_cast ((div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 281474976710656)).mp
      (lower.trans upper))
  intro slot
  fin_cases slot <;> norm_num at lo hi ⊢ <;> omega

/-- The cosine row of the actual phase evaluation encloses the original turn,
including wrapped turns within the checked Q48 padding. -/
theorem cosine_phase_words (word : U64) (turn : ℝ) (rounded : RoundedTurn word turn)
    {result : Array PhaseWords 2#usize} (actual : phase_of word = ok result) :
    Q48Contains (arrayWord result 0) (Real.cos (2 * Real.pi * turn)) ∧
      ∀ slot : Fin 2, (arrayWord (arrayWord result 0) slot).val.natAbs < 2 ^ 120 := by
  obtain ⟨pair, called, cosAtWord, sinAtWord⟩ := phase_of_qualified word
  obtain ⟨cosine, cosineCall, bounds⟩ := normalized_encloses pair.cosine
    (Real.cos (wordAngle word)) (Real.cos (2 * Real.pi * turn)) cosAtWord (cosine_near rounded)
    (Real.abs_cos_le_one _)
  obtain ⟨sine, sineCall, _⟩ := normalized_encloses pair.sine
    (Real.sin (wordAngle word)) (Real.sin (wordAngle word)) sinAtWord (by rw [sub_self, abs_zero]; norm_num)
    (Real.abs_sin_le_one _)
  have make : phase_of word = ok (Array.make 2#usize [cosine, sine]) := by
    simp only [called, cosineCall, sineCall, bind_tc_ok]
  have same := Result.ok.inj (actual.symm.trans make)
  subst result
  exact ⟨bounds, normalized_small cosineCall bounds⟩

/-- The actual native I128 hull and shift preserve any real number bracketed by the Q48 words. -/
theorem phase_words_represent {words : PhaseWords} {x : ℝ} {out : Enclosure}
    (bounds : Q48Contains words x) (small : ∀ slot : Fin 2, (arrayWord words slot).val.natAbs < 2 ^ 120)
    (actual : phase_enclosure words = ok (.Ok out)) : RepresentsReal out x := by
  obtain ⟨norm, lower, upper⟩ := phase_enclosure_exact words out (small 0) (small 1) actual
  have lo : value out.lo ≤ ((arrayWord words 0).val : ℚ) / 2 ^ 48 := by
    rw [lower]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hi : ((arrayWord words 1).val : ℚ) / 2 ^ 48 ≤ value out.hi := by
    rw [upper]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have loReal : (value out.lo : ℝ) ≤ ((arrayWord words 0).val : ℝ) / 2 ^ 48 := by exact_mod_cast lo
  have hiReal : ((arrayWord words 1).val : ℝ) / 2 ^ 48 ≤ (value out.hi : ℝ) := by exact_mod_cast hi
  rw [show (2 : ℝ)^48 = 281474976710656 by norm_num] at loReal hiReal
  exact ⟨norm, loReal.trans bounds.1, bounds.2.trans hiReal⟩

/-- The fixed two-word cast of the original signed I64 sinc endpoints. -/
def wideSinc (words : Array I64 2#usize) : PhaseWords := Array.make 2#usize [
  core.convert.num.FromI128I64.from (arrayWord words 0),
  core.convert.num.FromI128I64.from (arrayWord words 1)]

private theorem wideSinc_value (words : Array I64 2#usize) (slot : Fin 2) :
    (arrayWord (wideSinc words) slot).val = (arrayWord words slot).val := by
  fin_cases slot <;> exact core.convert.num.FromI128I64.from_val_eq _

private theorem i64_small (word : I64) : word.val.natAbs < 2 ^ 120 := by
  have low := word.hmin
  have high := word.hmax
  change -(2 ^ 63 : ℤ) ≤ word.val at low
  change word.val < (2 ^ 63 : ℤ) at high
  norm_num at low high ⊢
  omega

/-- A successful native phase lift of the original signed sinc words preserves their bracket. -/
theorem sinc_words_represent {words : Array I64 2#usize} {x : ℝ} {out : Enclosure}
    (bounds : SincContains words x) (actual : phase_enclosure (wideSinc words) = ok (.Ok out)) :
    RepresentsReal out x := by
  apply phase_words_represent _ (fun slot => by rw [wideSinc_value]; exact i64_small _) actual
  change ((arrayWord (wideSinc words) 0).val : ℝ) / 281474976710656 ≤ x ∧
    x ≤ ((arrayWord (wideSinc words) 1).val : ℝ) / 281474976710656
  rwa [wideSinc_value, wideSinc_value]

end
end Navier.Stokes3SignedNormalCapture

/-- info: 'Navier.Stokes3SignedNormalCapture.cosine_phase_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.cosine_phase_words

/-- info: 'Navier.Stokes3SignedNormalCapture.phase_words_represent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.phase_words_represent

/-- info: 'Navier.Stokes3SignedNormalCapture.sinc_words_represent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.sinc_words_represent
