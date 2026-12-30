import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualHard
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimum

/-! # Full sharing and the surviving axial precision cost

Write c = ⌈log₂ n⌉, ℓ = ⌈log₂ h⌉. At the exponent
max(3c+β+84, ⌈(n+ℓ+6c+β+116)/2⌉) + 7, any excess forces the
shared obstruction for 2^β functions at one explicit axial cutoff.
The integer maximizer of least bit size h is fixed before β. The
height contribution and n/2 come from the aggregate determinant
bound balanced against axial precision. Geometry costs 2c+84 bits
before balancing, including the change to reciprocal coordinates.
There is no further charge for individual source labels.

A proof that no obstruction occurs would give the displayed bound.
Even β = 0 would retain n/2 in this particular estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualPrice

open Electrostatics LiftInteger LiftProject HeightMinimum HeightAdaptiveJetCost
open HeightAdaptiveDualSample HeightAdaptiveDualHard Finset

set_option autoImplicit false
noncomputable section

variable {n h β : ℕ} {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ} {S : Set Space}

def price (n h β : ℕ) := HeightAdaptiveJetPrice.price n h (overhead n β) 0

def cutoff (n h β : ℕ) := HeightAdaptiveJetPrice.cut n h (overhead n β) 0

theorem formula (n h β : ℕ) :
    price n h β = max (3*Nat.clog 2 n+β+84)
      ((n + Nat.clog 2 h + 6*Nat.clog 2 n + β + 117)/2) + 7 := by
  unfold price HeightAdaptiveJetPrice.price HeightAdaptiveJetPrice.budget
    HeightAdaptiveJetPrice.height overhead
  omega

theorem lower (n h β : ℕ) : (n+1)/2 + 7 ≤ price n h β :=
  HeightAdaptiveJetPrice.lower ..

theorem below (margin : Nat.clog 2 h + 6*Nat.clog 2 n + β + 132 ≤ n) :
    price n h β < n := by
  rw [formula]
  omega

variable [NeZero n]

theorem limit (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x) (size : β ≤ n)
    (clear : ¬ Hard (sites a) (charges u) S β (cutoff n h β)) :
    S.encard ≤ 2^price n h β := by
  classical
  rw [← Nat.cast_ofNat (n := 2),← Nat.cast_pow]
  apply HeightAnnulusReal.finite_test
  intro U sub
  let t := cutoff n h β
  let good (x) := 1 ≤ (2:ℝ)^precision n t * |relative (sites a) (charges u) x|
  have base : Nat.clog 2 n ≤ t := by
    unfold t cutoff HeightAdaptiveJetPrice.cut HeightAdaptiveJetPrice.budget
    omega
  have high : (U.filter good).card ≤ cap n β t := by
    by_contra! many
    exact clear (sample base size (fun x hx => sub x (mem_filter.mp hx).1)
      (fun x hx => (reg x (sub x (mem_filter.mp hx).1)).1)
      (fun _ hx => (mem_filter.mp hx).2) many)
  have low := BranchHarmonicPrice.tail data live (r := t) (T := U.filter fun x => ¬good x)
    (fun x hx => reg x (sub x (mem_filter.mp hx).1))
    (fun _ hx => le_of_not_ge (mem_filter.mp hx).2)
  rw [← card_filter_add_card_filter_not (s := U) good]
  exact (Nat.add_le_add high low).trans
    (HeightAdaptiveJetPrice.balance n h (overhead n β) 0)

theorem excess (data : Candidate u a h) (size : β ≤ n)
    (many : 2^price n h β < Challenge.maxCount n) :
    Hard (sites a) (charges u) {x | Equilibrium (sites a) (charges u) x} β (cutoff n h β) := by
  by_contra clear
  have g := data.regular.good
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (g.active 0)⟩
  have le := limit (S := {x | Equilibrium (sites a) (charges u) x}) data.toData live
    (fun x hx => g.regular x hx) size clear
  rw [data.initial] at le
  exact many.not_ge (by exact_mod_cast le)

theorem maximum (n : ℕ) [NeZero n] :
    ∃ u a, Candidate (n := n) u a (bits n) ∧
      ∀ β ≤ n, 2^price n (bits n) β < Challenge.maxCount n →
        Hard (sites a) (charges u) {x | Equilibrium (sites a) (charges u) x}
          β (cutoff n (bits n) β) := by
  obtain ⟨u,a,data⟩ := minimum n
  exact ⟨u,a,data,fun _ => excess data⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualPrice
