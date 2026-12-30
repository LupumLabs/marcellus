import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPrice

/-! # Half exponent outside the joint flat locus

For distinct active nonneutral integer arrays bounded by 2^h with h ≥ n,
any selection of regular roots satisfying at least one of the inequalities

* 2^(2K+96) ‖DF‖ > 2 slope,
* 2^K gap ‖D²F‖ ≥ slope

has cardinality at most 2^(⌈n/2⌉ + 3K + 4⌈log₂ n⌉ + ⌈log₂ h⌉ + 382).
This includes arbitrary nonzero harmonic cubic shapes at the indicated
amplitude. The two tests can hold on different parts of the sample.

The joint flat remainder is recorded separately at every threshold on
one least-height maximizing array. Its cardinality is open. Even if it
were empty, the half exponent and the current bound on the least height
would still leave the general subexponential question open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicRate

open Electrostatics Conditioned LiftInteger SplitScale BranchCuspImplicit
open BranchSpectrum BranchBinarySlice BranchHarmonicCover BranchHarmonicPrice
open HeightMinimum Set

set_option autoImplicit false
noncomputable section

variable {n K h : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ}
variable {S : Set Space} {p : Fin n → Space} {q : Fin n → ℝ}

theorem encard (data : HeightData.Data a u h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges u i ≠ 0) (nz : (∑ i, charges u i) ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (good : ∀ x ∈ S, Good (sites a) (charges u) K x) :
    S.encard ≤ 2^price n h K := by
  by_cases cost : 6*K ≤ n
  · have fin := HeightTail.finite reg
    rw [fin.encard_eq_coe_toFinset_card,← Nat.cast_ofNat (n := 2),← Nat.cast_pow,ENat.coe_le_coe]
    exact BranchHarmonicPrice.count data inj all nz
      (fun x hx => reg x (fin.mem_toFinset.mp hx))
      (fun x hx => good x (fin.mem_toFinset.mp hx)) cost
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (all 0)⟩
  let d := (n + Nat.clog 2 h + 3) / 4
  have old := HeightQuantile.count (r := d) data live reg (by unfold d; omega)
  exact old.trans (pow_le_pow_right₀ (by norm_num) (by unfold d price; omega))

/-- A direct statement in physical derivatives and integer bit height. -/
theorem physical (data : HeightData.Data a u h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges u i ≠ 0) (nz : (∑ i, charges u i) ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (test : ∀ x ∈ S, 2 * slope (sites a) (charges u) x <
      (2:ℝ)^(2*K+96) * ‖fderiv ℝ (field (sites a) (charges u)) x‖ ∨
      slope (sites a) (charges u) x ≤ 2^K * gap (sites a) x *
        ‖fderiv ℝ (fderiv ℝ (field (sites a) (charges u))) x‖) :
    S.encard ≤ 2^((n+1)/2 + 3*K + 4*Nat.clog 2 n + Nat.clog 2 h + 382) := by
  refine encard (K := K) data inj all nz reg ?_
  intro x hx
  rw [Good,Flat,not_le,show BranchFlatNormal.level (K+30) = 2*K+96 by
    unfold BranchFlatNormal.level; omega]
  exact test x hx

/-- Equilibria with both operator norms below the relevant thresholds. -/
def remainder (p : Fin n → Space) (q : Fin n → ℝ) (K : ℕ) :=
  {x | Equilibrium p q x ∧ Flat p q x (2*K+96) ∧
    2^K * gap p x * ‖H p q x‖ < slope p q x}

theorem split (data : Candidate u a h) (K : ℕ) :
    Challenge.maxCount n ≤ 2^price n h K + (remainder (sites a) (charges u) K).encard := by
  let S := {x | Equilibrium (sites a) (charges u) x ∧ Good (sites a) (charges u) K x}
  have g := data.regular.good
  have bd := encard (S := S) data.toData g.injective g.active g.mass
    (fun x hx => g.regular _ hx.1) (fun _ hx => hx.2)
  rw [← data.initial]
  apply le_trans _ (add_le_add_left bd _)
  apply le_trans _ (encard_union_le S (remainder (sites a) (charges u) K))
  apply encard_mono
  intro x hx
  by_cases h : Good (sites a) (charges u) K x
  · exact .inl ⟨hx,h⟩
  rw [Good,not_or,not_not,Large,not_le,show BranchFlatNormal.level (K+30) = 2*K+96 by
    unfold BranchFlatNormal.level; omega] at h
  exact .inr ⟨hx,h⟩

theorem maximum (n : ℕ) [NeZero n] :
    ∃ u a, Candidate (n := n) u a (bits n) ∧ ∀ K,
      Challenge.maxCount n ≤ 2^price n (bits n) K +
        (remainder (sites a) (charges u) K).encard := by
  obtain ⟨u,a,data⟩ := minimum n
  exact ⟨u,a,data,split data⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicRate
