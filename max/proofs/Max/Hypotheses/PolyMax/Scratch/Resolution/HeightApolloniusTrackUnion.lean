import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackPattern
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDemandBits

/-! # One square-class price for a mixed physical population

The positions can vary independently through nondegenerate roots
and ordinary folds of any single-strength line. One common frame
may be chosen after observing the sample. Each missing denominator
is charged once over the entire population, including shared sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackUnion

open Electrostatics SignSpread.ArcWitness HeightApolloniusOrientation
open HeightApolloniusTrackPattern HeightApolloniusMissing HeightApolloniusThin
open HeightApolloniusDemandBits Set

set_option autoImplicit false
noncomputable section

variable {n b d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {F : Frame n b d}
  {S : Set Space} {T : Finset Space}

def Rows (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) :=
  ∀ y ∈ S, Nondegenerate p q y ∨ ∃ i, Ordinary p q i y

def bound (n b d : ℕ) := (n+1)*livePrice n b d +
  (b+n*HeightApolloniusCoprime.price d n n)

theorem standard (n b d : ℕ) : HeightApolloniusPattern.budget n b d ≤ livePrice n b d := by
  unfold HeightApolloniusPattern.budget livePrice HeightApolloniusSheetCount.price size
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold HeightApolloniusTrackDet.cost
  omega

theorem live (den : ∀ y ∈ S, Live F y) (law : ∀ y ∈ S, Law F p y) (rows : Rows p q S) :
    S.encard ≤ ↑((n+1)*livePrice n b d) := by
  let A : Option (Fin n) → Set Space
    | none => {y | Nondegenerate p q y}
    | some i => {y | Ordinary p q i y}
  have size : (Finset.univ : Finset (Option (Fin n))).card = n+1 := by simp
  rw [← size]
  refine HeightApolloniusAtlas.combine Finset.univ A ?_ ?_
  · intro y hy
    rcases rows y hy with reg|⟨i,hit⟩
    · exact ⟨none,Finset.mem_univ _,reg⟩
    exact ⟨some i,Finset.mem_univ _,hit⟩
  intro j _
  have h := fun y (hy : y ∈ S ∩ A j) => den y hy.1
  have g := fun y (hy : y ∈ S ∩ A j) => law y hy.1
  cases j with
  | some i => exact HeightApolloniusTrackPattern.live (q := q) (i := i) h g fun _ hy => hy.2
  | none =>
    exact (HeightApolloniusCompression.live (q := q) h g fun _ hy => hy.2).trans
      (Nat.cast_le.mpr (standard ..))

theorem mixed (red : Primitive F) (law : ∀ y ∈ S, Law F p y) (rows : Rows p q S) :
    S.encard ≤ bound n b d := by
  have pop : Population p q Finset.univ S := by
    intro y hy
    rcases rows y hy with reg|⟨i,hit⟩
    · exact Or.inl ⟨reg.1,reg.isolated.mono fun _ r e => r e.2⟩
    exact Or.inr ⟨i,Finset.mem_univ _,hit⟩
  have cover : S ⊆ (S ∩ {y | Live F y}) ∪ (S \ {y | Live F y}) := by
    intro y hy
    by_cases ok : Live F y
    · exact Or.inl ⟨hy,ok⟩
    exact Or.inr ⟨hy,ok⟩
  have good := live (S := S ∩ {y | Live F y}) (F := F) (fun _ hy => hy.2)
    (fun y hy => law y hy.1) (q := q) (fun y hy => rows y hy.1)
  have bad := missing pop red law
  rw [Finset.card_univ,Fintype.card_fin] at bad
  rw [bound,Nat.cast_add]
  exact (encard_mono cover).trans ((encard_union_le ..).trans (add_le_add good bad))

theorem finite (ok : Valid F p T) (rows : Rows p q T) : T.card ≤ bound n b d := by
  have cap : (T : Set Space).encard ≤ bound n b d := by
    rcases ok.2 with red|den
    · exact mixed red ok.1 rows
    exact (live den ok.1 rows).trans (Nat.cast_le.mpr (Nat.le_add_right ..))
  rw [encard_coe_eq_coe_finsetCard] at cap
  exact Nat.cast_le.mp cap

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackUnion
