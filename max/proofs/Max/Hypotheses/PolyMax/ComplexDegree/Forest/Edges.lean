import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Rule

/-! # Counting endpoints in finite forests -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

variable {n : ℕ} {ι : Type*} {a b : ι → Fin n} {s : Finset ι}

def vertices (a b : ι → Fin n) (s : Finset ι) := s.image a ∪ s.image b

/-- Every nonempty subfamily has strictly more incident vertices than edges.
Parallel edges and loops fail the same test as longer cycles. -/
def Acyclic (a b : ι → Fin n) (s : Finset ι) : Prop :=
  ∀ t ⊆ s, t.Nonempty → t.card < (vertices a b t).card

/-- Orient a forest towards its roots using any increasing height away
from the roots. Edge labels need only distinguish their children. -/
theorem of_parent (rank : Fin n → ℕ) (inj : Set.InjOn a (s : Set ι))
    (step : ∀ i ∈ s, rank (b i) < rank (a i)) : Acyclic a b s := by
  intro t sub ne
  obtain ⟨i,hi,lo⟩ := exists_min_image t (fun j => rank (a j)) ne
  have out : b i ∉ t.image a := by
    intro mem
    obtain ⟨j,hj,eq⟩ := mem_image.mp mem
    exact (step i (sub hi)).not_ge (eq ▸ lo j hj)
  have lt : t.image a ⊂ vertices a b t := by
    refine ⟨subset_union_left,fun bad => out (bad ?_)⟩
    exact mem_union_right _ (mem_image_of_mem _ hi)
  rw [← card_image_of_injOn (inj.mono (show (t : Set ι) ⊆ s from sub))]
  exact card_lt_card lt

def multiplicity (a b : ι → Fin n) (s : Finset ι) (i : Fin n) :=
  ∑ j ∈ s, ((if a j = i then 1 else 0) + (if b j = i then 1 else 0) : ℕ)

theorem total_multiplicity (a b : ι → Fin n) (s : Finset ι) :
    ∑ i, multiplicity a b s i = 2 * s.card := by
  unfold multiplicity
  rw [sum_comm]
  simp [sum_add_distrib,Nat.mul_comm]

theorem incident (a b : ι → Fin n) (s : Finset ι) (i : Fin n) :
    i ∈ vertices a b s ↔ 0 < multiplicity a b s i := by
  rw [multiplicity,sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  have one (x : Fin n) : (0 < (if x = i then 1 else 0 : ℕ)) ↔ x = i := by
    by_cases h : x = i <;> simp [h]
  simp [vertices,exists_or,and_or_left,one]

theorem allowance (small : s.card < (vertices a b s).card) :
    ∃ d, Allowance (multiplicity a b s) d := by
  let V := vertices a b s
  let m := multiplicity a b s
  let d (i : Fin n) := m i + if i ∈ V then 0 else 2
  refine ⟨d,fun i => ?_,fun i => ?_,?_⟩
  · by_cases hv : i ∈ V <;> simp [d,m,hv,pow_add]
  · change m i < 2 * d i
    by_cases hv : i ∈ V
    · have pos : 0 < m i := (incident _ _ _ _).mp hv
      simp only [d,if_pos hv]
      omega
    simp only [d,if_neg hv]
    omega
  have ex : (∑ i : Fin n, if i ∈ V then 0 else 2 : ℕ) = (n-V.card)*2 := by
    have same (i : Fin n) : (if i ∈ V then 0 else 2 : ℕ) = if i ∉ V then 2 else 0 := by
      by_cases hv : i ∈ V <;> simp [hv]
    simp_rw [same]
    rw [← sum_filter]
    have eq : univ.filter (fun i => i ∉ V) = Vᶜ := by ext; simp
    rw [eq,sum_const,card_compl,Fintype.card_fin,smul_eq_mul]
  have cap : V.card ≤ n := by simpa using card_le_univ V
  change s.card < V.card at small
  simp only [d,m,sum_add_distrib,total_multiplicity,ex]
  omega

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
