import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteOrientation

/-! # Completing a disjoint family by one remaining region

Charge every old equilibrium in its region, including those outside
all the regions controlled by local degree. The last region only
uses the global signed balance. It need not be open.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePartition

open Electrostatics Index Challenge Finset
open JointWeakDeleteRegion JointWeakDeleteIndex
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {ι : Type*} {V : ι → Set Space} {x : Space}

def complete (V : ι → Set Space) : Option ι → Set Space
  | none => (⋃ i, V i)ᶜ
  | some i => V i

theorem pairwise (sep : Pairwise fun i j => Disjoint (V i) (V j)) :
    Pairwise fun i j => Disjoint (complete V i) (complete V j) := by
  rintro (_|i) (_|j) ne
  · exact (ne rfl).elim
  · exact Set.disjoint_left.mpr fun y hy h => hy (Set.mem_iUnion.mpr ⟨j,h⟩)
  · exact Set.disjoint_left.mpr fun y h hy => hy (Set.mem_iUnion.mpr ⟨i,h⟩)
  exact sep fun e => ne (congrArg some e)

theorem exhaustive (V : ι → Set Space) (x : Space) : ∃ i, x ∈ complete V i := by
  by_cases h : x ∈ ⋃ i, V i
  · obtain ⟨i,hit⟩ := Set.mem_iUnion.mp h
    exact ⟨some i,hit⟩
  exact ⟨none,h⟩

theorem member (r : Regular p q) : x ∈ JointWeakDeleteIndex.all p q ↔ Equilibrium p q x := by
  rw [mem_all]
  exact ⟨fun h => h.1,fun h =>
    ⟨h,(r x h).isolated.mono fun _ kill eq => kill eq.2⟩⟩

theorem balance (hp : Function.Injective p) (active : ∀ i, q i ≠ 0) (r : Regular p q)
    (net : (∑ i, q i) ≠ 0) :
    signed p q (JointWeakDeleteIndex.all p q) + ∑ i, orientation (q i) =
      orientation (∑ i, q i) :=
  signed_balance_on hp active (Or.inl net) _ (fun _ => member r)
    (fun x hx => r x ((member r).mp hx))

variable [Fintype ι]

def cost (p : Fin n → Space) (q : Fin n → ℝ) (V : ι → Set Space) :=
  ∑ i, minority p q (complete V i)

theorem cover (p : Fin n → Space) (q : Fin n → ℝ) (V : ι → Set Space) :
    (univ.biUnion fun i => part p q (complete V i)) = JointWeakDeleteIndex.all p q := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hit).1
  intro hy
  obtain ⟨i,hi⟩ := exhaustive V y
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hy,hi⟩⟩

theorem split (p : Fin n → Space) (q : Fin n → ℝ)
    (sep : Pairwise fun i j => Disjoint (V i) (V j)) :
    signed p q (JointWeakDeleteIndex.all p q) =
      signed p q (part p q (complete V none)) + ∑ i, signed p q (part p q (V i)) := by
  have disj : Set.PairwiseDisjoint (univ : Finset (Option ι)) (fun i => part p q (complete V i)) :=
    fun _ _ _ _ ne => disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (pairwise sep ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  rw [← cover p q V,signed,sum_biUnion disj,Fintype.sum_option]
  rfl

theorem inventory (r : Regular p q)
    (sep : Pairwise fun i j => Disjoint (V i) (V j)) :
    ((JointWeakDeleteIndex.all p q).card : ℝ) =
      2 * (cost p q V : ℝ) + |signed p q (part p q (complete V none))| +
        ∑ i, |signed p q (part p q (V i))| := by
  rw [← cover p q V,← cardinal p q (pairwise sep),Nat.cast_sum]
  simp_rw [card_eq_minority_add_imbalance _ (regular r _)]
  rw [sum_add_distrib,← mul_sum,Fintype.sum_option (fun i =>
    |∑ x ∈ part p q (complete V i), orientation (fderiv ℝ (field p q) x).det|)]
  simp only [cost,Nat.cast_sum,minority,complete,signed,add_assoc]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePartition
