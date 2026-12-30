import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldBackground
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldObstruction

/-! # Uniformly countable families of reached event positions

A family may inspect the whole array and each actual terminal position.
Its count need only hold on finite sets of reached positions. We remove
all rows reaching this family, with the two-start factor charged once.
This works before choosing the common cluster or any companion subsets.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointTest

open Finset Cube EndMap FoldCap Electrostatics

set_option autoImplicit false
noncomputable section

open scoped Classical

structure Test where
  accepts : {n : ℕ} → [NeZero n] → (Fin n → Space) → (Fin n → ℝ) →
    Fin n → ℕ → Space → Prop
  factor : ℕ
  bound : ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
    {K : ℕ}, 2 ≤ n → Prepared.Data p q → ∀ T : Finset Space,
      (∀ z ∈ T, (∃ x t, Ends p q i x t z) ∧ accepts p q i K z) →
        T.card ≤ factor*n*(K+1)^3

theorem background :
    ∃ P : Test, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ)
      (i : Fin n) (K : ℕ) (z : Space), P.accepts p q i K z ↔ FoldBackground.Pass p q i K z := by
  obtain ⟨A,bd⟩ := FoldBackground.count
  refine ⟨⟨@FoldBackground.Pass,A,?_⟩,fun _ _ _ _ _ => Iff.rfl⟩
  intro n hn p q i K big data T all
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr big
  obtain ⟨j,ne⟩ := exists_ne i
  exact bd (p := p) ⟨j,ne,data.active j⟩ T fun z hz => (all z hz).2

variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i : Fin n} {T : Finset Space} (P : Test)

def Meets (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (K : ℕ) (x : Space) :=
  ∃ t z, Ends p q i x t z ∧ P.accepts p q i K z

theorem charge (hn : 2 ≤ n) (data : Prepared.Data p q)
    (all : ∀ x ∈ T, Meets P p q i K x) : T.card ≤ 2 * (P.factor*n*(K+1)^3) := by
  choose! t f e paid using all
  obtain ⟨V,cost,_,spec⟩ := Spatial.count (T := T) (L := {i}) data
    (fun x hx => (e x hx).2.choose.1) (by
      intro x hx j hj
      obtain rfl := mem_singleton.mp hj
      exact ⟨t x,hit (e x hx)⟩)
  rw [card_singleton,mul_one,Nat.mul_comm] at cost
  refine cost.trans (Nat.mul_le_mul_left 2 (P.bound (i := i) hn data V ?_))
  intro z hz
  obtain ⟨x,hx,j,hj,u,arr⟩ := (spec z).mp hz
  obtain rfl := mem_singleton.mp hj
  exact ⟨⟨x,u,arr⟩,(from_start data (e x hx) arr).2 ▸ paid x hx⟩

theorem discard (hn : 2 ≤ n) (data : Prepared.Data p q) (L : Vertex n)
    (T : Finset Space) (K : ℕ) :
    ∃ U ⊆ T, T.card ≤ U.card + 2*P.factor*n*(K+1)^3*n ∧
      ∀ x ∈ U, ∀ i ∈ L, ¬Meets P p q i K x := by
  let E := L.biUnion fun i => T.filter (Meets P p q i K)
  have lim : E.card ≤ 2*P.factor*n*(K+1)^3*n := by
    calc
      _ ≤ ∑ i ∈ L, (T.filter (Meets P p q i K)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ L, 2 * (P.factor*n*(K+1)^3) := sum_le_sum fun _ _ =>
        charge P hn data (fun _ hx => (mem_filter.mp hx).2)
      _ = 2*P.factor*n*(K+1)^3*L.card := by rw [sum_const,smul_eq_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((card_le_univ L).trans_eq (Fintype.card_fin _))
  refine ⟨T \ E,sdiff_subset,?_,?_⟩
  · have lo := card_le_card_sdiff_add_card (s := T) (t := E)
    omega
  intro x hx i hi h
  obtain ⟨mem,avoid⟩ := mem_sdiff.mp hx
  exact avoid (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem,h⟩⟩)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointTest
