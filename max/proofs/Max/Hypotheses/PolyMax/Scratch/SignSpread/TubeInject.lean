import Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeBudget

/-! # Preserve rows with distinct arrival times in every column

A pair of different starts can end at the same fold. Before asking
for joint occupancy we may thin by only 1+2|L| and exclude all such
pairs, simultaneously for all chosen reversal labels.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeInject

open Finset Cube EndMap FoldCap

set_option autoImplicit false
noncomputable section


open scoped Classical
variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {L : Vertex n} {T : Finset Space}

def Separate (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space) :=
  ∀ i ∈ L, ∀ x ∈ T, ∀ y ∈ T, ∀ t, Hits p q i t x → Hits p q i t y → x = y

theorem thin (data : Prepared.Data p q)
    (all : ∀ x ∈ T, ∀ i ∈ L, ∃ t, Hits p q i t x) :
    ∃ U ⊆ T, T.card ≤ U.card * (1+2*L.card) ∧ Separate p q L U := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,Subset.rfl,by simp,by simp [Separate]⟩
    choose! t arrive using all x hx
    let B := fun i => T.filter (Hits p q i (t i))
    let K := insert x (L.biUnion B)
    have bound : (L.biUnion B).card ≤ 2*L.card := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _i ∈ L, 2 := sum_le_sum fun i _ =>
          capacity (i := i) (t := t i) data (fun y hy => (mem_filter.mp hy).2)
        _ = _ := by simp [Nat.mul_comm]
    have price : K.card ≤ 1+2*L.card := (card_insert_le ..).trans (by omega)
    have kill : x ∈ K := mem_insert_self ..
    have ss : T \ K ⊂ T :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 kill⟩
    obtain ⟨U,sub,cost,good⟩ := ih _ ss (fun y hy => all y (mem_sdiff.mp hy).1)
    have out (y) (hy : y ∈ U) : y ∉ K := (mem_sdiff.mp (sub hy)).2
    have inside : U ⊆ T := sub.trans sdiff_subset
    have clash (y) (hy : y ∈ U) (i) (hi : i ∈ L) (s)
        (a : Hits p q i s x) (b : Hits p q i s y) : False := by
      have eq := Terminal.unique a (arrive _ hi)
      exact out y hy (mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,
        mem_filter.mpr ⟨inside hy,eq ▸ b⟩⟩))
    refine ⟨insert x U,insert_subset hx inside,?_,?_⟩
    · have miss : x ∉ U := fun h => out _ h kill
      rw [card_insert_of_notMem miss,Nat.succ_mul]
      have le : T.card ≤ (T \ K).card+K.card := card_le_card_sdiff_add_card
      omega
    intro i hi y hy z hz s a b
    rcases mem_insert.mp hy with rfl|uy <;> rcases mem_insert.mp hz with rfl|uz
    · rfl
    · exact (clash _ uz i hi s a b).elim
    · exact (clash _ uy i hi s b a).elim
    exact good i hi y uy z uz s a b

theorem disjoint (data : Prepared.Data p q) (sep : Separate p q L T)
    {x y z : Space} {i j : Fin n} {s t : unitInterval}
    (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ L)
    (a : Ends p q i x s z) (b : Ends p q j y t z) : x = y ∧ i = j ∧ s = t := by
  obtain ⟨rfl,rfl⟩ := from_end data a b
  exact ⟨sep _ hi _ hx _ hy _ (hit a) (hit b),rfl,rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeInject
