import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCrossing

/-! # Exact transfer accounting on the K231 witness

A trapped start belongs to an actual component missing the entire
last slice, including the removed pole. On the full sample the
difference from twice the retained pair count charges precisely the
mixed components touching the discarded set. Each costs two even if
both labels were discarded. No change of bearing is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTransit

open Electrostatics Level Challenge SignSpread RaySurface
open JointWeakDeleteGeneric JointWeakDeleteTips JointMixedStar JointTailCensus
open JointMixedKept JointMixedTrapped JointMixedCrossing JointMixedMatch
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {z : Fin (maxCount n) → Space}

theorem labels (r : Ready p q) (f : DeleteStart.Full p q) (s : Sample p q 0 z) (x : Space) :
    x ∈ rows s ↔ Equilibrium p q x := by
  rw [JointMixedReached.inventory r f s]
  exact JointWeakDeletePartition.member r.prepared.initial

theorem change_le (hn : 2 ≤ n) (r : Ready p q) (f : DeleteStart.Full p q)
    (s : Sample p q 0 z) (d : Directed q i j) :
    change n ≤ (trapped p q i j (rows s)).card + 1 := by
  obtain ⟨b⟩ := JointMixedMatch.old r f s d
  rw [JointMixedCrossing.total r d (labels r f s)]
  exact (JointMixedPair.price hn r f d).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (JointMixedPacking.below b)) _)

variable [NeZero n]

theorem cut (r : Ready p q) (f : DeleteStart.Full p q) (s : Sample p q 0 z)
    (d : Directed q i j) (τ : ℝ) (a : Plane) :
    let T := kept s τ 8 a
    let D := dropped s τ 8 a
    let c := (crossing p q i j T).card
    let b := JointMixedPacking.count p q i j D
    (trapped p q i j T).card = 2 * amount s τ i j 8 a + c ∧
    (trapped p q i j D).card = 2*b + c ∧
    (trapped p q i j (rows s)).card = 2 * amount s τ i j 8 a + 2*(b+c) := by
  let T := kept s τ 8 a
  let D := dropped s τ 8 a
  have h : T ⊆ rows s := fun _ hx => (JointMixedKept.member s hx).1
  have each (V : Finset Space) : (trapped p q i j V).card =
      2 * JointMixedPacking.count p q i j V + (crossing p q i j V).card := by
    rw [crossing,← paired r d,add_comm,
      Finset.card_sdiff_add_card_eq_card (JointMixedTrapped.subset r d V)]
  refine ⟨each T,?_,?_⟩
  · rw [each D,JointMixedCrossing.symmetry r d h (labels r f s)]
    rfl
  rw [JointMixedCrossing.total r d (labels r f s),balance r d h (labels r f s)]
  dsimp only [T,D,dropped,amount]
  ring

theorem retained (r : Ready p q) (f : DeleteStart.Full p q) (s : Sample p q 0 z)
    (d : Directed q i j) (τ : ℝ) (a : Plane) :
    2 * amount s τ i j 8 a ≤ (trapped p q i j (kept s τ 8 a)).card ∧
    (trapped p q i j (kept s τ 8 a)).card ≤
      2 * amount s τ i j 8 a + (dropped s τ 8 a).card := by
  obtain ⟨inside,outside,_⟩ := cut r f s d τ a
  have le : (trapped p q i j (dropped s τ 8 a)).card ≤ (dropped s τ 8 a).card :=
    Finset.card_filter_le ..
  omega

/-- Two credits against the old worst-case price, one for a discarded
start with an end, and one for each wholly discarded pair. -/
theorem credit (hn : 2 ≤ n) (r : Ready p q) (f : DeleteStart.Full p q)
    (s : Sample p q 0 z) (d : Directed q i j) (τ : ℝ) (a : Plane) :
    let D := dropped s τ 8 a
    change n + 2*((D \ trapped p q i j D).card + JointMixedPacking.count p q i j D) ≤
      2 * amount s τ i j 8 a + 2 * D.card + 1 := by
  have le := change_le hn r f s d
  obtain ⟨_,outside,all⟩ := cut r f s d τ a
  have part := Finset.card_sdiff_add_card_eq_card (show
    trapped p q i j (dropped s τ 8 a) ⊆ dropped s τ 8 a from Finset.filter_subset ..)
  dsimp only
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTransit
