import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusProfiles
import Max.Hypotheses.PolyMax.SignSpread.ArcCount

/-! # Moving-label occupants and mixed rows

For one reversed label every occupied ordinary fold can choose its
own strength and kernel. Each chart pays the library cubic price.
Taking a union over labels costs their cardinality, with no genericity
or uniqueness hypotheses. Arbitrary subsets of the same observations
inherit these prices. Isolated starts may be included at their own fee.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusOccupied

open SignSpread ArcCount ArcWitness HeightApolloniusForm HeightApolloniusTransfer Finset

set_option autoImplicit false
noncomputable section

variable {n K H : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {L : Finset (Fin n)} {S U : Set Space} {A B : Form}

theorem union (left : Limited S K) (right : Limited U H) : Limited (S ∪ U) (K+H) := by
  classical
  intro a b da db T sub ins
  have l := left a b da db (T.filter (· ∈ S)) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hx => ins (mem_filter.mp hx).1)
  have r := right a b da db (T.filter (· ∉ S)) (fun _ hx =>
    (sub (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2)
    (fun _ hx => ins (mem_filter.mp hx).1)
  simpa only [card_filter_add_card_filter_not] using Nat.add_le_add l r

theorem column (folds : ∀ x ∈ S, Ordinary p q i x) : Limited S (price n 2) :=
  fun _ _ da db T sub ins => rational_count da db T ins fun x hx => folds x (sub hx)

theorem row (folds : ∀ x ∈ S, ∃ i ∈ L, Ordinary p q i x) :
    Limited S (L.card * price n 2) := by
  classical
  intro a b da db T sub ins
  let piece (i) := T.filter (Ordinary p q i)
  have cover : T ⊆ L.biUnion piece := by
    intro x hx
    obtain ⟨i,hi,h⟩ := folds x (sub hx)
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,h⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le_card_mul L piece (price n 2) ?_)
  exact fun i _ => rational_count (p := p) (q := q) (i := i) da db (piece i)
    (fun _ h => ins (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)

theorem mixed (hit : ∀ x ∈ S, x ∈ isolatedLocus p q ∨ ∃ i ∈ L, Ordinary p q i x) :
    Limited S (Curve.curveBound 2 n + L.card * price n 2) := by
  have h := union (isolated (Set.Subset.refl (isolatedLocus p q)))
    (row (S := {x | ∃ i ∈ L, Ordinary p q i x}) (fun _ hx => hx))
  rw [Fintype.card_fin] at h
  exact restrict h fun x hx => hit x hx

theorem bound (folds : ∀ x ∈ S, Ordinary p q i x) (sep : Distinct A B)
    (left : Holds S A) (right : Holds S B) : S.encard ≤ price n 2 :=
  transfer (column folds) sep left right

theorem many (folds : ∀ x ∈ S, Ordinary p q i x) (large : price n 2 < S.encard)
    (na : A ≠ 0) (nb : B ≠ 0) (left : Holds S A) (right : Holds S B) :
    Same A B := unique (column folds) large na nb left right

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusOccupied
