import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveReal
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusPhysical

/-! # Arithmetic rate for the measured second derivative

Use the same bit allowance and the same physical tests as before. The
leading exponent is now (n + ⌈log₂ h⌉ + 3K + ⌈log₂(K+88)⌉)/2.
The data include h ≥ n ≥ 1. No assertion about the size of the least
witness or about the population failing both tests is needed for this
estimate. Both remain obstacles to a general subexponential bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRate

open Electrostatics Conditioned LiftInteger SplitScale BranchSpectrum HeightMinimum
open BranchBinarySlice BranchHarmonicCover Set

set_option autoImplicit false
noncomputable section

variable {n K h : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ}
  {S : Set Space}

def price (n h K : ℕ) :=
  (n + Nat.clog 2 h + 3*K + Nat.clog 2 (K+88) + 262)/2 + 4*Nat.clog 2 n + 96

theorem price_eq (n h K : ℕ) :
    price n h K = HeightAnnulusPrice.price n h (K+87) := by
  unfold price HeightAnnulusPrice.price HeightAnnulusPrice.base HeightAnnulusPrice.fee
  rw [show K+87+1 = K+88 by omega]
  omega

theorem improvement (n h K : ℕ) :
    price n h K + (3*K+27)/2 ≤ HeightAnnulusPhysical.price n h K := by
  have hlog := Nat.clog_mono_right 2 (show K+88 ≤ 2*K+97 by omega)
  unfold price HeightAnnulusPhysical.price
  omega

omit [NeZero n] in
theorem below (room : Nat.clog 2 h + 3*K + Nat.clog 2 (K+88) + 8*Nat.clog 2 n + 455 ≤ n) :
    price n h K < n := by
  unfold price
  omega

theorem count (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (good : ∀ x ∈ S, Good (sites a) (charges u) K x) :
    S.encard ≤ 2^price n h K := by
  rw [price_eq]
  exact HeightAnnulusPrice.count data live reg (fun _ _ sub low =>
    (HeightAdaptiveReal.sample (fun x hx => (reg x (sub x hx)).1)
      (fun x hx => good x (sub x hx)) low).trans (HeightAdaptiveReal.pay ..))

theorem physical (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (test : ∀ x ∈ S, 2 * slope (sites a) (charges u) x <
      (2:ℝ)^(2*K+96) * ‖fderiv ℝ (field (sites a) (charges u)) x‖ ∨
      slope (sites a) (charges u) x ≤ 2^K * gap (sites a) x *
        ‖fderiv ℝ (fderiv ℝ (field (sites a) (charges u))) x‖) :
    S.encard ≤ 2^((n + Nat.clog 2 h + 3*K + Nat.clog 2 (K+88) + 262)/2 +
      4*Nat.clog 2 n + 96) := by
  refine count (K := K) data live reg ?_
  intro x hx
  rw [Good,Flat,not_le,show BranchFlatNormal.level (K+30) = 2*K+96 by
    unfold BranchFlatNormal.level; omega]
  exact test x hx

theorem split (data : Candidate u a h) (K : ℕ) :
    Challenge.maxCount n ≤ 2^price n h K +
      (BranchHarmonicRate.remainder (sites a) (charges u) K).encard := by
  let S := {x | Equilibrium (sites a) (charges u) x ∧ Good (sites a) (charges u) K x}
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (data.regular.good.active 0)⟩
  have b := count (S := S) data.toData live
    (fun x hx => data.regular.good.regular x hx.1) (fun _ hx => hx.2)
  rw [← data.initial]
  apply le_trans _ (add_le_add_left b _)
  apply le_trans _ (encard_union_le S (BranchHarmonicRate.remainder (sites a) (charges u) K))
  apply encard_mono
  intro x hx
  by_cases h : Good (sites a) (charges u) K x
  · exact .inl ⟨hx,h⟩
  rw [Good,not_or,not_not,Large,not_le,show BranchFlatNormal.level (K+30) = 2*K+96 by
    unfold BranchFlatNormal.level; omega] at h
  exact .inr ⟨hx,h⟩

theorem maximum (n : ℕ) [NeZero n] :
    ∃ u a, Candidate (n := n) u a (bits n) ∧ ∀ K, Challenge.maxCount n ≤
      2^price n (bits n) K + (BranchHarmonicRate.remainder (sites a) (charges u) K).encard := by
  obtain ⟨u,a,data⟩ := minimum n
  exact ⟨u,a,data,split data⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRate
