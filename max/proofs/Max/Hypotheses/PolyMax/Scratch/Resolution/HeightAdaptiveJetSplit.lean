import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetShort

/-! # A common integer maximizer for all 192r response thresholds

Use both the physical dyadic bound and the measured short-band bound
on the same population, with the same integer data. The unresolved
part fails the chart-width threshold or the scalar lower test. The
same maximizer is chosen before either threshold.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetSplit

open Electrostatics LiftInteger HeightMinimum HeightAdaptiveJetShort

set_option autoImplicit false
noncomputable section

variable {n h K D : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ}

def joint (n h K D : ℕ) := min (HeightAdaptiveJetRate.price n h D) (price n h K D)

def remainder (p : Fin n → Space) (q : Fin n → ℝ) (K D : ℕ) :=
  {x | Equilibrium p q x ∧ ¬ Measured p q K D x}

omit [NeZero n] in
theorem below (margin :
    8*Nat.clog 2 n + Nat.clog 2 h + 3*HeightAdaptiveJetCover.depth D +
      Nat.clog 2 (K+1) + 139 ≤ n) : joint n h K D < n := by
  apply lt_of_le_of_lt (min_le_right ..)
  apply HeightAdaptiveJetPrice.below
  · unfold bitsPerCover
    omega
  unfold HeightAdaptiveJetPrice.height bitsPerCover
  omega

theorem split (data : Candidate u a h) (K D : ℕ) :
    Challenge.maxCount n ≤ 2^joint n h K D +
      (remainder (sites a) (charges u) K D).encard := by
  let p := sites a
  let q := charges u
  let U := {x | Equilibrium p q x ∧ Measured p q K D x}
  have g := data.regular.good
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (g.active 0)⟩
  have direct := HeightAdaptiveJetRate.count (S := U) data.toData g.injective g.active g.mass
    (fun x hx => g.regular x hx.1) (fun _ hx => hx.2.1)
  have signal := HeightAdaptiveJetShort.count (S := U) data.toData live
    (fun x hx => g.regular x hx.1) (fun _ hx => hx.2)
  have le : U.encard ≤ 2^joint n h K D := by
    unfold joint
    rcases le_total (HeightAdaptiveJetRate.price n h D) (price n h K D) with l|r
    · rwa [min_eq_left l]
    rwa [min_eq_right r]
  rw [← data.initial]
  apply le_trans _ (add_le_add_left le _)
  apply le_trans _ (Set.encard_union_le U (remainder p q K D))
  apply Set.encard_mono
  intro x hx
  exact (em (Measured p q K D x)).elim (fun yes => .inl ⟨hx,yes⟩) (fun no => .inr ⟨hx,no⟩)

theorem maximum (n : ℕ) [NeZero n] :
    ∃ u a, Candidate (n := n) u a (bits n) ∧ ∀ K D, Challenge.maxCount n ≤
      2^joint n (bits n) K D + (remainder (sites a) (charges u) K D).encard := by
  obtain ⟨u,a,data⟩ := minimum n
  exact ⟨u,a,data,split data⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetSplit
