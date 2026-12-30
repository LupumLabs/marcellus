import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldModes

/-! # Six alternatives on a common rectangle

Every column carries a fixed set of one or more failing physical tests.
At least one sixth of all labels share one test and one strict half of
the reversal, with no further loss of original roots or companions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldColumns

open Finset FoldModes EndpointPalette EndpointTest Cube EndMap

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {n : ℕ} {L : Vertex n}

theorem pigeonhole (a : Fin n → Fin 3 × Bool) (L : Vertex n) :
    ∃ U ⊆ L, L.card ≤ 6*U.card ∧ ∃ j, ∀ i ∈ U, a i = j := by
  by_cases hz : L.card = 0
  · exact ⟨∅,empty_subset _,by omega,(0,false),by simp⟩
  have price : (univ : Finset (Fin 3 × Bool)).card * ((L.card-1)/6) < L.card := by
    rw [show (univ : Finset (Fin 3 × Bool)).card = 6 by simp]
    omega
  obtain ⟨j,_,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (_ : i ∈ L) => mem_univ (a i)) price
  exact ⟨L.filter (fun i => a i = j),filter_subset ..,by omega,j,
    fun _ hi => (mem_filter.mp hi).2⟩

variable [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {T : Finset Space}
  {K : ℕ} {g : Space → Fin n → unitInterval} {f : Space → Fin n → Space}

def Same (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space)
    (g : Space → Fin n → unitInterval) (f : Space → Fin n → Space) (K : ℕ) :=
  ∀ i ∈ L, ∃ w : Profile, (∃ k, w.1 k = true) ∧ ∀ x ∈ T,
    (∀ k, Failed p q i K (f x i) k ↔ w.1 k = true) ∧
    (if w.2 then (g x i : ℝ) < 1/2 else 1/2 < (g x i : ℝ))

def Block (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space)
    (g : Space → Fin n → unitInterval) (f : Space → Fin n → Space) (K : ℕ)
    (k : Fin 3) (b : Bool) :=
  ∃ U ⊆ L, L.card ≤ 6*U.card ∧ ∀ i ∈ U, ∀ x ∈ T,
    Failed p q i K (f x i) k ∧ (if b then (g x i : ℝ) < 1/2 else 1/2 < (g x i : ℝ))

theorem fixed {c : Fin n → Fin 16} (data : Prepared.Data p q) (pop : T.Nonempty)
    (all : ∀ x ∈ T, ∀ i ∈ L, Ends p q i x (g x i) (f x i) ∧
      ¬FoldBackground.Pass p q i K (f x i) ∧ tag K p q i (f x i) = c i) :
    Same p q L T g f K := by
  intro i hi
  refine ⟨encode.symm (c i),?_,?_⟩
  · obtain ⟨x,hx⟩ := pop
    obtain ⟨a,miss,eq⟩ := all x hx i hi
    obtain ⟨k,hk⟩ := failure (EventZeros.event.mp a.1).1 miss
    exact ⟨k,((decode data a eq).1 k).mp hk⟩
  intro x hx
  obtain ⟨a,_,eq⟩ := all x hx i hi
  obtain ⟨tests,half⟩ := decode data a eq
  refine ⟨tests,?_⟩
  split
  · exact half.mpr ‹_›
  exact lt_of_le_of_ne (not_lt.mp (mt half.mp ‹_›)) (Incidence.event data (hit a)).2.1.symm

theorem common (same : Same p q L T g f K) :
    ∃ k b, Block p q L T g f K k b := by
  choose! w existsBit atRow using same
  choose! u useBit using existsBit
  let a : Fin n → Fin 3 × Bool := fun i => (u i,(w i).2)
  obtain ⟨U,sub,large,⟨k,b⟩,eq⟩ := pigeonhole a L
  refine ⟨k,b,U,sub,large,?_⟩
  intro i hi x hx
  obtain ⟨tests,phase⟩ := atRow i (sub hi) x hx
  have key := congrArg Prod.fst (eq i hi)
  have bit := congrArg Prod.snd (eq i hi)
  change u i = k at key
  change (w i).2 = b at bit
  rw [← key,← bit]
  exact ⟨(tests _).mpr (useBit i (sub hi)),phase⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldColumns
