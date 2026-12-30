import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAtlas
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFolds

/-! # Occupancy at one low polynomial-rank degree

For a mixed population the sample consists of positions only. Each
position may be an isolated equilibrium or an ordinary fold at an
individually chosen strength on one of the listed charge lines. A
single deficient evaluation rank bounds the entire population. The
converse lower rank test is simultaneous in the degree.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusThin

open HeightApolloniusAtlas HeightApolloniusOmit HeightApolloniusDimension
open HeightApolloniusHilbert HeightApolloniusCount HeightApolloniusComponents
open SignSpread.ArcWitness Set Module

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {S : Set Space} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {L : Finset (Fin n)} {N D : ℕ}

def roots (D n : ℕ) := cost D * (graphs D n * price (D+2) n)

def folds (D n : ℕ) := cost D * (graphs D n * price (2*D+6) n)

def budget (D n m : ℕ) := roots D n + m * folds D n

def Population (p : Fin n → Space) (q : Fin n → ℝ) (L : Finset (Fin n)) (S : Set Space) :=
  ∀ y ∈ S, y ∈ isolatedLocus p q ∨ ∃ i ∈ L, Ordinary p q i y

theorem isolated (h : Thin (sample S) N) (iso : S ⊆ isolatedLocus p q) :
    S.encard ≤ roots (N+1) n := by
  refine HeightApolloniusAtlas.transfer h ?_
  exact fun _ sub _ _ a b hit => HeightApolloniusComponents.isolated a b hit (sub.trans iso)

theorem column (h : Thin (sample S) N) (ev : ∀ y ∈ S, Ordinary p q i y) :
    S.encard ≤ folds (N+1) n := by
  refine HeightApolloniusAtlas.transfer h ?_
  exact fun _ sub _ _ a b hit => HeightApolloniusFolds.column a b hit
    (fun y hy => ev y (sub hy))

theorem mixed (h : Thin (sample S) N) (ev : Population p q L S) :
    S.encard ≤ budget (N+1) n L.card := by
  let r := graphs (N+1) n * price (N+1+2) n
  let e := graphs (N+1) n * price (2*(N+1)+6) n
  have localCap : LocalBound S (N+1) (r+L.card*e) := by
    intro U sub P Q a b hit
    let T := {x ∈ U | ∃ i ∈ L, Ordinary p q i x}
    have cover : U ⊆ (U ∩ isolatedLocus p q) ∪ T := by
      intro y hy
      exact (ev y (sub hy)).elim (fun h => Or.inl ⟨hy,h⟩) (fun h => Or.inr ⟨hy,h⟩)
    have lt : (U ∩ isolatedLocus p q).encard ≤ r :=
      HeightApolloniusComponents.isolated a b (fun x hx => hit x hx.1) inter_subset_right
    have rt : T.encard ≤ (↑(L.card*e) : ℕ∞) := by
      apply combine L (fun i => {x | Ordinary p q i x}) (fun _ h => h.2)
      intro i _
      exact HeightApolloniusFolds.column a b (fun _ h => hit _ h.1.1) (fun _ h => h.2)
    rw [Nat.cast_add]
    exact (encard_mono cover).trans ((encard_union_le _ _).trans (add_le_add lt rt))
  have cap := HeightApolloniusAtlas.transfer h localCap
  rwa [show budget (N+1) n L.card = cost (N+1)*(r+L.card*e) by
    unfold budget roots folds r e; ring]

theorem test (ev : Population p q L S) (N : ℕ)
    (many : (budget (N+1) n L.card : ℕ∞) < S.encard) :
    (N+2)*(N+3) ≤ 2 * HeightApolloniusHilbert.rank (sample S) (N+1) := by
  have high : ¬Thin (sample S) N := fun h => many.not_ge (mixed h ev)
  unfold Thin at high
  linarith only [dimension N,dimension (N+1),le_of_not_gt high]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusThin
