import Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteWitness

/-! # Only the pre-disappearance cases are needed for subexponential growth

We retain a third of the common labels with one specified geometric
failure across every original row. The other columns are still present,
with the same shared companion guarantee and the same strict timing.
This is a reduction. It does not exclude post-disappearance folds on
general arrays or prove any of the three remaining exclusions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteThree

open Finset Filter Challenge Cube DeleteWitness FoldModes

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {n d : ℕ} {k : Fin 3}

theorem pigeonhole (a : Fin n → Fin 3) (L : Vertex n) :
    ∃ U ⊆ L, L.card ≤ 3*U.card ∧ ∃ j, ∀ i ∈ U, a i = j := by
  by_cases hz : L.card = 0
  · exact ⟨∅,empty_subset _,by omega,0,by simp⟩
  have price : (univ : Finset (Fin 3)).card * ((L.card-1)/3) < L.card := by
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,_,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (_ : i ∈ L) => mem_univ (a i)) price
  exact ⟨L.filter (fun i => a i = j),filter_subset ..,by omega,j,
    fun _ hi => (mem_filter.mp hi).2⟩

def Uniform (A : Table n) [NeZero n] (d : ℕ) (k : Fin 3) : Prop :=
  ∃ U ⊆ A.L, A.L.card ≤ 3*U.card ∧ ∀ i ∈ U, ∀ x ∈ A.T,
    Failed A.p A.q i (2^(2*Rates.depth n d)) (A.f x i) k

theorem common [NeZero n] {A : Table n} (h : Hard A d) : ∃ k, Uniform A d k := by
  obtain ⟨_,_,_,_,_,_,same,_⟩ := h
  choose! w existsBit atRow using same
  choose! u useBit using existsBit
  obtain ⟨U,sub,large,j,eq⟩ := pigeonhole u A.L
  refine ⟨j,U,sub,large,?_⟩
  intro i hi x hx
  rw [← eq i hi]
  exact ((atRow i (sub hi) x hx).1 _).mpr (useBit i (sub hi))

def Witness (n d : ℕ) (k : Fin 3) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    ∃ A : Table n, Hard A d ∧ Uniform A d k

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, DeleteRate.Jump n d → ∃ k, Witness n d k := by
  filter_upwards [DeleteWitness.necessary hd,eventually_ge_atTop 1] with n get hn
  intro jump
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨A,h⟩ := get jump
  obtain ⟨k,u⟩ := common h
  exact ⟨k,hn,A,h,u⟩

/-- Open by mode, with 0 for angle, 1 for full field derivative and 2 for axial cubic. -/
def Exclude (k : Fin 3) := ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬Witness n d k

theorem criterion : (∀ k, Exclude k) ↔ Rate.Subexp := by
  constructor
  · intro h
    apply DeleteRate.criterion.mp
    intro d hd
    have all : ∀ᶠ n : ℕ in atTop, ∀ k, ¬Witness n d k := eventually_all.mpr fun k => h k d hd
    filter_upwards [all,necessary hd] with n no get
    intro jump
    obtain ⟨j,w⟩ := get jump
    exact no j w
  intro h k d hd
  filter_upwards [FoldObstruction.criterion.mpr h d hd] with n no
  rintro ⟨hn,A,hard,_⟩
  letI : NeZero n := ⟨hn.ne'⟩
  exact no (DeleteWitness.forget hard)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteThree
