import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualSample

/-! # What remains after all source labels are shared

A large regular population gives one chart, chosen before any
transverse functions. Every proposed list of 2^β functions admits
a simultaneous signed annihilator of both axial lists. One mixed
monomial displays the failure of every linear combination, with
the same signed weights and the same exponents. The signed weights
may depend on the proposed list. The chart and its rows may not.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualHard

open Electrostatics LiftProject HeightAdaptiveShared HeightAdaptiveSelection
open HeightAdaptiveDualRows HeightAdaptiveDualBound HeightAdaptiveDualRank
open HeightAdaptiveDualSample HeightAdaptiveJetCost HeightLaurentCost Finset

set_option autoImplicit false
noncomputable section

variable {n t β : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space}

def Fails {ι : Type} [Fintype ι] (v : ι → Space) (z : ι → ℝ) (n β t : ℕ) :=
  ∀ f : Fin (2^β) → ι → ℝ,
    ∃ u, Kills v z u (order t) f ∧ Test v z u 1 ∧
      (∀ i, |u i| ≤ 2^72 * 2^precision n t) ∧
      ∃ k l a d : ℕ, k+l < order t ∧ ∀ w : Fin (2^β) → ℝ,
        1/2 < |∑ i, u i * z i^k * v i 0^l * error v f a d w i|

def Hard (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (β t : ℕ) :=
  ∃ A : Finset Space, (∀ x ∈ A, x ∈ S ∧ Equilibrium p q x) ∧
    2^β * width (order t) < A.card ∧ A.card ≤ cap n β t + 1 ∧
    ∃ (v : A → Space) (z : A → ℝ), Chart p q Subtype.val v z ∧
      Paid p q Subtype.val v z (fun _ => 2^precision n t) (order t) ∧
      ¬ Fits v z (2^β) ∧ Fails v z n β t

variable [NeZero n]

theorem sample {T : Finset Space} (base : Nat.clog 2 n ≤ t) (size : β ≤ n)
    (sub : ∀ x ∈ T, x ∈ S) (roots : ∀ x ∈ T, Equilibrium p q x)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^precision n t * |relative p q x|)
    (many : cap n β t < T.card) : Hard p q S β t := by
  obtain ⟨U,inc,eq⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  have ne := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨x,hx⟩ := ne
  have live := HeightAnnulusReal.live (low x (inc hx))
  obtain ⟨A,part,_,le,v,z,h⟩ := select live (fun x hx => roots x (inc hx)) ⟨x,hx⟩
  have full : 2^β * width (order t) < A.card := by
    by_contra! small
    have short := le.trans ((Nat.mul_le_mul_left _ small).trans
      (HeightAdaptiveDualSample.cost n β t))
    omega
  have big : 2^β * width (order t) < Fintype.card A := by simpa using full
  have bound : A.card ≤ cap n β t+1 := (card_le_card part).trans_eq eq
  have paid := pay h base size (by simpa using bound)
    (fun i => low _ (inc (part i.property)))
  refine ⟨A,fun y hy => ⟨sub y (inc (part hy)),roots y (inc (part hy))⟩,full,bound,v,z,h,
    paid,fun fit => big.not_ge (rank h paid fit),fun f => obstruction h paid f big⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualHard
