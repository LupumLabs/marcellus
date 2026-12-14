import Navier.Stokes3MixedCoreCapture.Projection
import Navier.Stokes3MixedCoreCapture.PriceWords
import Mathlib.Data.Nat.Sqrt

/-! The actual Q16 source word equals the exact integer ceiling-root formula. -/

open Aeneas Aeneas.Std Result

namespace NavierStokes3MixedCoreCapture

open cartesian.stokes3.certificate.observation.row
open Navier.MixedCorePriceWords

set_option autoImplicit false

/-- The exact three signed integers of the retained wave words. -/
def waveVector (a : WaveWords) : Vec :=
  (waveCoordinate a 0, waveCoordinate a 1, waveCoordinate a 2)

theorem dot_waveVector (a b : WaveWords) : dot (waveVector a) (waveVector b) = waveDot a b := rfl

private theorem ceilDiv_le_iff {n d k : ℤ} (pos : 0 < d) :
    ceilDiv n d ≤ k ↔ n ≤ k * d := by
  unfold ceilDiv
  rw [Int.ediv_le_iff_le_mul pos]
  omega

private theorem gram_nonnegative (x y : WaveWords) :
    0 ≤ waveDot y y * waveDot x x - waveDot y x ^ 2 := by
  have identity : waveDot y y * waveDot x x - waveDot y x ^ 2 =
      (waveCoordinate x 0 * waveCoordinate y 1 - waveCoordinate x 1 * waveCoordinate y 0) ^ 2 +
      (waveCoordinate x 0 * waveCoordinate y 2 - waveCoordinate x 2 * waveCoordinate y 0) ^ 2 +
      (waveCoordinate x 1 * waveCoordinate y 2 - waveCoordinate x 2 * waveCoordinate y 1) ^ 2 := by
    unfold waveDot
    ring
  rw [identity]
  positivity

private theorem ceil_root_bracket (n : ℤ) (nonneg : 0 ≤ n) :
    let r := ceilRoot n
    0 ≤ r ∧ n ≤ r ^ 2 ∧ (0 < r → (r - 1) ^ 2 < n) := by
  let f : ℤ := Int.ofNat n.toNat.sqrt
  have floorNonneg : 0 ≤ f := Int.natCast_nonneg _
  have actual : (n.toNat : ℤ) = n := Int.toNat_of_nonneg nonneg
  have floorLo : f ^ 2 ≤ n := by
    have cast : (↑n.toNat.sqrt : ℤ) ^ 2 ≤ (n.toNat : ℤ) := by
      exact_mod_cast Nat.sqrt_le' n.toNat
    exact actual ▸ cast
  have floorHi : n < (f + 1) ^ 2 := by
    have cast : (n.toNat : ℤ) < (↑n.toNat.sqrt + 1 : ℤ) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' n.toNat
    exact actual ▸ cast
  change 0 ≤ (if f ^ 2 < n then f + 1 else f) ∧
    n ≤ (if f ^ 2 < n then f + 1 else f) ^ 2 ∧
    (0 < (if f ^ 2 < n then f + 1 else f) →
      ((if f ^ 2 < n then f + 1 else f) - 1) ^ 2 < n)
  by_cases up : f ^ 2 < n
  · rw [if_pos up]
    exact ⟨by omega, floorHi.le, fun _ => by rwa [add_sub_cancel_right]⟩
  · rw [if_neg up]
    refine ⟨floorNonneg, by omega, ?_⟩
    intro pos
    exact (pow_lt_pow_left₀ (by omega : f - 1 < f) (by omega : 0 ≤ f - 1)
      (by decide : 2 ≠ 0)).trans_le floorLo

private theorem ceil_root_unique {n r : ℤ} (nonneg : 0 ≤ n) (rootNonneg : 0 ≤ r)
    (outward : n ≤ r ^ 2) (previous : 0 < r → (r - 1) ^ 2 < n) :
    r = ceilRoot n := by
  obtain ⟨otherNonneg, otherOutward, otherPrevious⟩ := ceil_root_bracket n nonneg
  by_contra unequal
  rcases lt_or_gt_of_ne unequal with low | high
  · have above := pow_le_pow_left₀ rootNonneg (by omega : r ≤ ceilRoot n - 1) 2
    exact (not_lt_of_ge (outward.trans above)) (otherPrevious (by omega))
  · have above := pow_le_pow_left₀ otherNonneg (by omega : ceilRoot n ≤ r - 1) 2
    exact (not_lt_of_ge (otherOutward.trans above)) (previous (by omega))

/-- A successful admitted emitted projection has the exact Q16 integer value.
With positive input square the two source square brackets determine a unique word. -/
theorem projected_q16_word (input : mixed_core.Input) (source : WaveWords)
    (inputSmall : ∀ i, |waveCoordinate input.wave i| ≤ 90)
    (sourceSmall : ∀ i, |waveCoordinate source i| ≤ 90)
    (square : input.square.val = waveDot input.wave input.wave)
    (positive : 0 < input.square.val)
    (p : I128) (call : mixed_core.projected_q16 input source = ok (.Ok p)) :
    p.val = projectedWord (waveVector input.wave) (waveVector source) := by
  obtain ⟨r, actual, nonneg, outward, previous⟩ :=
    projected_q16_returns input source inputSmall sourceSmall square positive
  rw [call, ok.injEq, core.result.Result.Ok.injEq] at actual
  subst r
  unfold projectedWord
  simp only [dot_waveVector, ← square]
  let scaled := (waveDot source source * input.square.val - waveDot source input.wave ^ 2) * 2 ^ 32
  have scaledNonneg : 0 ≤ scaled := by
    dsimp only [scaled]
    rw [square]
    exact mul_nonneg (gram_nonnegative input.wave source) (by decide)
  have liftNonneg : 0 ≤ ceilDiv scaled input.square.val := by
    unfold ceilDiv
    exact Int.ediv_nonneg (by omega) positive.le
  apply ceil_root_unique liftNonneg nonneg
  · exact (ceilDiv_le_iff positive).mpr outward
  · intro pos
    exact lt_of_not_ge (fun h => (not_le_of_gt (previous pos)) ((ceilDiv_le_iff positive).mp h))

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.projected_q16_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.projected_q16_word
