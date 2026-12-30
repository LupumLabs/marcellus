import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveSelect
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelPrice
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimum

/-! # A common first-, second- and third-derivative count

The derivative thresholds in slope units are respectively 2^(−3K−120),
2^(−2K−74) and 2^−K, using the pole gap to compensate the extra inverse
powers of distance. The sample may mix all three alternatives. Local
rank and separation are proved directly for this union. The real bound
has no height or aspect ratio dependence.

For integer data at height h the exponent is
⌈(n+⌈log₂ h⌉+3K+⌈log₂(3K+122)⌉+426)/2⌉ + 3⌈log₂ n⌉ + 96.
The same maximizing witness works for every K. Its height and the
population with all three derivatives small remain uncontrolled.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveMixed

open Electrostatics Conditioned SplitScale LiftInteger LiftProject HeightMinimum
open HeightAdaptiveThird BranchCuspImplicit BranchSpectrum
open scoped BranchCuspTensor

set_option autoImplicit false
noncomputable section

variable {n K J h : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ} {S : Set Space} {V : Finset Space}

def slots (n K J : ℕ) := 9*n^2*((6*K+339)*(2^(3*K+501)*(4*(J+53))))

def price (n h K : ℕ) :=
  (n + Nat.clog 2 h + 3*K + Nat.clog 2 (3*K+122) + 427)/2 + 3*Nat.clog 2 n + 96

omit [NeZero n] in
theorem slots_eq (n K J : ℕ) :
    slots n K J = HeightAdaptiveKernelCover.slots n (3*K+121) (HeightAdaptiveScale.grid K) 0 J := by
  unfold slots HeightAdaptiveKernelCover.slots HeightAnnulusCases.depth HeightAdaptiveScale.grid
  rw [pow_zero,one_mul,show 2*(3*K+121+48)+1 = 6*K+339 by omega,
    show 3*(K+142+25) = 3*K+501 by omega]

omit [NeZero n] in
theorem price_eq (n h K : ℕ) :
    price n h K = HeightAdaptiveKernelPrice.price n h (3*K+121) (HeightAdaptiveScale.grid K) 0 := by
  unfold price HeightAdaptiveKernelPrice.price HeightAdaptiveKernelPrice.base
    HeightAdaptiveKernelPrice.fee HeightAdaptiveScale.grid
  rw [show 3*K+121+1 = 3*K+122 by omega]
  omega

omit [NeZero n] in
theorem below (room : Nat.clog 2 h + 3*K + Nat.clog 2 (3*K+122) + 6*Nat.clog 2 n + 620 ≤ n) :
    price n h K < n := by
  unfold price
  omega

omit [NeZero n] in
theorem gain (n h K : ℕ) : price n h K + (3*K+54)/2 ≤
    HeightAdaptiveKernelPrice.price n h (3*K+121) (2*K+160) 0 := by
  rw [price_eq]
  unfold HeightAdaptiveKernelPrice.price HeightAdaptiveKernelPrice.base
    HeightAdaptiveKernelPrice.fee HeightAdaptiveScale.grid
  omega

theorem sample (roots : ∀ x ∈ V, Equilibrium p q x) (good : ∀ x ∈ V, Good p q K x)
    (low : ∀ x ∈ V, 1 ≤ (2:ℝ)^J * |relative p q x|) : V.card ≤ slots n K J := by
  rw [slots_eq,show 3*K+121 = HeightAdaptiveVisible.level 3 (3*K+93) by
    unfold HeightAdaptiveVisible.level; omega]
  have live (x) (hx : x ∈ V) := HeightAnnulusReal.live (low x hx)
  exact HeightAdaptiveKernelCover.sample roots
    (fun x hx => HeightAdaptiveSelect.chart (live x hx) (roots x hx) (good x hx))
    (fun x hx => HeightAdaptiveVisible.test (live x hx) (roots x hx)
      (visible (live x hx) (roots x hx).1 (good x hx))) low

theorem real_count (roots : ∀ x ∈ S, Equilibrium p q x) (good : ∀ x ∈ S, Good p q K x)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^J * |relative p q x|) : S.encard ≤ slots n K J :=
  HeightAnnulusReal.finite_test S _ fun _ sub => sample (fun x hx => roots x (sub x hx))
    (fun x hx => good x (sub x hx)) (fun x hx => low x (sub x hx))

theorem count (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (good : ∀ x ∈ S, Good (sites a) (charges u) K x) :
    S.encard ≤ 2^price n h K := by
  rw [price_eq]
  apply HeightAdaptiveKernelPrice.count data live reg
  intro j V sub low
  rw [← slots_eq]
  exact sample (fun x hx => (reg x (sub x hx)).1) (fun x hx => good x (sub x hx)) low

theorem physical (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (high : ∀ x ∈ S, let p := sites a; let q := charges u
      2*slope p q x < (2:ℝ)^(3*K+121) * ‖BranchCuspImplicit.J p q x‖ ∨
      slope p q x ≤ 2^(2*K+74) * gap p x * ‖H p q x‖ ∨
      slope p q x ≤ 2^K * gap p x^2 * ‖T p q x‖) :
    S.encard ≤ 2^price n h K := by
  apply count data live reg
  intro x hx
  rw [Good,Flat,not_le]
  exact high x hx

def remainder (p : Fin n → Space) (q : Fin n → ℝ) (K : ℕ) :=
  {x | Equilibrium p q x ∧ Flat p q x (3*K+121) ∧
    2^(2*K+74) * gap p x * ‖H p q x‖ < slope p q x ∧
    2^K * gap p x^2 * ‖T p q x‖ < slope p q x}

theorem split (data : Candidate u a h) (K : ℕ) :
    Challenge.maxCount n ≤ 2^price n h K + (remainder (sites a) (charges u) K).encard := by
  let V := {x | Equilibrium (sites a) (charges u) x ∧ Good (sites a) (charges u) K x}
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (data.regular.good.active 0)⟩
  have b := count (S := V) data.toData live
    (fun x hx => data.regular.good.regular x hx.1) (fun _ hx => hx.2)
  rw [← data.initial]
  apply le_trans _ (add_le_add_left b _)
  apply le_trans _ (Set.encard_union_le V (remainder (sites a) (charges u) K))
  apply Set.encard_mono
  intro x hx
  by_cases good : Good (sites a) (charges u) K x
  · exact .inl ⟨hx,good⟩
  simp only [Good,not_or,not_not,BranchBinarySlice.Large,BranchQuarticNormal.Large,not_le] at good
  exact .inr ⟨hx,good⟩

theorem maximum (n : ℕ) [NeZero n] :
    ∃ u a, Candidate (n := n) u a (bits n) ∧ ∀ K, Challenge.maxCount n ≤
      2^price n (bits n) K + (remainder (sites a) (charges u) K).encard := by
  obtain ⟨u,a,data⟩ := minimum n
  exact ⟨u,a,data,split data⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveMixed
