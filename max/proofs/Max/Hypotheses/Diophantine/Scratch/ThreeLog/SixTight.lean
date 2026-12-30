import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSharp
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixEquation

/-! # Four-base valuation and six-prime exponent bounds at 1,599 bits

The sharpened projection tests limit the height of the last two bases.
At most five exponent bit budgets are spent on gcd normalization.
This bound is small enough for direct finite congruence certificates.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixTight

open SixMatrix SixPrimitive SixSchedule SixSharp

set_option autoImplicit false
noncomputable section

variable {n p s : ℕ}

theorem estimate (hn : 1600 ≤ n) : SixRatio.Estimate n := by
  intro p s hp hs even small γ c h
  have hn' : 16 ≤ n := by omega
  obtain ⟨size, width, total⟩ := threshold hn
  have pa := (by decide : 0 < 64).trans_le (first hn')
  have ph := pa.trans_le (next n)
  have inc := (first hn').trans (next n)
  have short := SixPair.bound (p := p) hs even hn' ph size (narrow_cap n)
  have triple := SixDescent.descend hs even (next n)
    (SixStep.three hs hn' pa ((next n).trans size)
      (show A n ≤ 2 * A n * (A n * L n ^ 2) from
        (next n).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos pa (Nat.pow_pos (Lpos hn')))))
      le_rfl) short
  have dn : 16 ≤ 2 * n := by omega
  have pair := SixPair.bound (p := p) hs even dn ph
    (size.trans (Nat.pow_le_pow_right (by decide) (by omega))) (planar_cap hn')
  obtain ⟨β, b, h', _, pivot, loss⟩ := normalize hs even h
  have nz : b (Fin.last 3) ≠ 0 := fun z => pivot (z.symm ▸ dvd_zero _)
  have growth := Nat.mul_le_mul_left s (larger n (H n))
  have end' := (pay hn' small).trans total
  have narrow (reduce : SixPeel.Lower p s n (A n) β b) :
      padicValRat p (form γ c - 1) < ((2 ^ (n - 1) : ℕ) : ℤ) := by
    obtain ⟨δ, a, good, le⟩ := reduce
    have v := triple δ a good
    omega
  by_cases eq : β 0 = 1
  · exact narrow (SixPeel.drop h' (first hn') eq)
  rcases SixRefine.alternative hn' (by decide : 0 < 64) nz h'.pos eq with m | rel | plane
  · have v := SixStep.selected hs le_rfl hn' (by decide) (inc.trans size) h' pivot m
    unfold SixStep.Low at v
    have up := Nat.mul_le_mul_left s (SixDescent.grow (n := n) inc)
    omega
  · exact narrow (SixPeel.lower hs h' le_rfl rel)
  obtain ⟨δ, a, good, le⟩ := SixRefine.planar hs h' width le_rfl plane
  have v := pair δ a good
  omega

open SixEquation in
theorem cutoff {a b c d e f : ℕ} (h : Solution a b c d e f) :
    height a b c d e f < 2 ^ 1599 :=
  cutoff_of (by decide) h (fun _ => estimate)

/-- Unconditional bound for all six exponents, in all three additive branches. -/
theorem all_signs (a b c d e f : ℕ)
    (h : 2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d = 11 ^ e * 13 ^ f ∨
      2 ^ a * 3 ^ b + 11 ^ e * 13 ^ f = 5 ^ c * 7 ^ d ∨
      5 ^ c * 7 ^ d + 11 ^ e * 13 ^ f = 2 ^ a * 3 ^ b) :
    max (max (max a b) (max c d)) (max e f) < 2 ^ 1599 :=
  cutoff h

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixTight
