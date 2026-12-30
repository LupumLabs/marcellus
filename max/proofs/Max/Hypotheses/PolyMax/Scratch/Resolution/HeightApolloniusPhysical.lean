import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDifference

/-! # A cubic cap from two independent rational-square tests

One table may include isolated roots and ordinary fold positions from
any prescribed set of reversed labels. Counts are of occupied positions,
without multiplicity. Each supporting plane or sphere must contain the
entire table. The two product supports are distinct and nonempty.
For a fixed column the price is 2n + 18(n³ + 2n²), and regular roots of
one field alone cost n + 4(n³ + 2n²).
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPhysical

open Challenge SignSpread Electrostatics HeightApolloniusDifference
open HeightApolloniusTransfer HeightApolloniusOccupied

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space}
  {s t L : Finset (Fin n)} {i : Fin n}

/-- The supports can overlap, and need not be disjoint from the moving labels. -/
def Two (S : Set Space) (p : Fin n → Space) :=
  ∃ s t : Finset (Fin n), s.Nonempty ∧ t.Nonempty ∧ s ≠ t ∧
    Relation S p s ∧ Relation S p t

theorem isolated (hn : 4 ≤ n) (gp : GeneralPosition p) (inj : Function.Injective p)
    (root : S ⊆ isolatedLocus p q) (tests : Two S p) :
    S.encard ≤ Curve.curveBound 2 n := by
  obtain ⟨_,_,a,b,ne,left,right⟩ := tests
  have cap := HeightApolloniusTransfer.isolated root
  rw [Fintype.card_fin] at cap
  exact count cap (le_max_left ..) hn gp inj (fun _ h => (root h).1.1) a b ne left right

theorem regular (hn : 4 ≤ n) (gp : GeneralPosition p) (inj : Function.Injective p)
    (root : ∀ y ∈ S, Nondegenerate p q y) (tests : Two S p) :
    S.encard ≤ Curve.curveBound 2 n := by
  apply isolated (q := q) hn gp inj _ tests
  intro y hy
  exact ⟨(root y hy).1,(root y hy).isolated.mono fun _ h a => h a.2⟩

theorem off {x : Space} (h : ArcWitness.Ordinary p q i x) : ∀ j, x ≠ p j := by
  obtain ⟨_,_,c,_⟩ := h
  have a := c.root.1
  rwa [Prepared.line,SignSpread.Generic.sites] at a

theorem column (hn : 4 ≤ n) (gp : GeneralPosition p) (inj : Function.Injective p)
    (folds : ∀ y ∈ S, ArcWitness.Ordinary p q i y) (tests : Two S p) :
    S.encard ≤ ArcCount.price n 2 := by
  obtain ⟨_,_,a,b,ne,left,right⟩ := tests
  exact count (HeightApolloniusOccupied.column folds) (le_max_left ..) hn gp inj
    (fun _ h => off (folds _ h)) a b ne left right

theorem mixed (hn : 4 ≤ n) (gp : GeneralPosition p) (inj : Function.Injective p)
    (hit : ∀ x ∈ S, x ∈ isolatedLocus p q ∨ ∃ i ∈ L, ArcWitness.Ordinary p q i x)
    (tests : Two S p) : S.encard ≤ Curve.curveBound 2 n + L.card * ArcCount.price n 2 := by
  obtain ⟨_,_,a,b,ne,left,right⟩ := tests
  have kp : 1 ≤ Curve.curveBound 2 n := le_max_left ..
  refine count (HeightApolloniusOccupied.mixed hit) (kp.trans (Nat.le_add_right ..))
    hn gp inj ?_ a b ne left right
  intro x hx
  rcases hit x hx with h|⟨_,_,h⟩
  · exact h.1.1
  exact off h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPhysical
