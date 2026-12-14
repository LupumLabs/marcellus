import Mhd.Bridges.Arithmetic.Word
import Mhd.Generated.RankOneKypRotation
import Mhd.Frontiers.RankOneKypRotation

/-! Bounds and exact real values for the extracted signed arithmetic. -/

namespace Mhd.RankOneKypRotationBridge

open Mhd.Certificates.Arithmetic (Word)
open Aeneas Aeneas.Std Result WP
open Mhd.Generated.RankOneKypRotation.rotation kernel

set_option autoImplicit false

variable {z l dp c m : I128} {Z L D C M : ℝ}

theorem resultant_eq (hz : Word z Z 32768) (hl : Word l L (3 * 32768^2))
    (hd : Word dp D (2 * 32768^3)) (hc : Word c C (5 * 32768^3)) (hm : Word m M (32768^2)) :
    ∃ r, kernel.resultant z l dp c m = ok r ∧ (r.val : ℝ) = Z*C*C - L*C*M - D*M*M := by
  obtain ⟨_, h1, w1⟩ := hz.mul hc (by decide)
  obtain ⟨_, h2, w2⟩ := w1.mul hc (by decide)
  obtain ⟨_, h3, w3⟩ := hl.mul hc (by decide)
  obtain ⟨_, h4, w4⟩ := w3.mul hm (by decide)
  obtain ⟨_, h5, w5⟩ := w2.sub w4 (by decide)
  obtain ⟨_, h6, w6⟩ := hd.mul hm (by decide)
  obtain ⟨_, h7, w7⟩ := w6.mul hm (by decide)
  obtain ⟨r, h8, w8⟩ := w5.sub w7 (by decide)
  exact ⟨r, by simp only [kernel.resultant, h1, h2, h3, h4, h5, h6, h7, h8, bind_tc_ok], w8.value⟩

end Mhd.RankOneKypRotationBridge
