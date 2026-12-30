import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteBackground

/-! # The unperturbed shortened output

An inactive source is removed by reindexing. When the target is
still active, every original site is distinct, the net is nonzero
and both terminal tests are clear, the exact shortened array belongs
to an open chamber. The same count lower bound then holds there.
No approximation is made to any surviving site or strength.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteActual

open Electrostatics Challenge SignSpread Chamber Height Filter Topology
open JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteFamily JointWeakDeleteIndex
open JointWeakDeleteContact JointWeakDeleteObstacle

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {p : Fin (m+1) → Space} {q Q : Fin (m+1) → ℝ} {i j : Fin (m+1)}

theorem shorten (hp : Function.Injective p) (start : Q i = 0) (act : ∀ k, k ≠ i → Q k ≠ 0)
    (mass : (∑ k, Q k) ≠ 0) (clear : Clear p Q) :
    Good (parameters (drop p Q i).1 (drop p Q i).2) := by
  have same : field (drop p Q i).1 (drop p Q i).2 = field p Q := by
    funext y
    rw [field,field,Fin.sum_univ_succAbove (n := m) _ i]
    simp only [Electrostatics.weight,start,zero_div,zero_smul,zero_add,drop,Function.comp_apply]
  refine ⟨hp.comp Fin.succAbove_right_injective,fun k => act _ (i.succAbove_ne k),?_,?_⟩
  · rw [Fin.sum_univ_succAbove _ i,start,zero_add] at mass
    exact mass
  intro x h
  have eq : field p Q x = 0 := (congrFun same x).symm.trans h.2
  have off : ∀ k, x ≠ p k := by
    intro k
    by_cases ki : k = i
    · subst k
      rintro rfl
      exact clear.2 i start eq
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq ki
    exact h.1 l
  refine ⟨h,?_⟩
  rw [positions_parameters,charges_parameters,same]
  exact (clear.1 x ⟨off,eq⟩).2

theorem legal (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (ne : i ≠ j) (target : q j + q i ≠ 0)
    (clear : Clear p (merge q i j)) :
    Good (parameters (drop p (merge q i j) i).1 (drop p (merge q i j) i).2) := by
  refine shorten hp (zero q ne) ?_ ((net q i j).trans_ne mass) clear
  intro k ki
  by_cases kj : k = j
  · subst k; rwa [at_target q ne]
  exact (unchanged q ki kj).trans_ne (active k)

theorem local_count {A : Path.P m} (good : Good (parameters A.1 A.2)) :
    ∀ᶠ B in 𝓝 A, (all B.1 B.2).card = (all A.1 A.2).card := by
  have c : Continuous (fun B : Path.P m => parameters B.1 B.2) := by
    refine continuous_pi fun ⟨i,k⟩ => ?_
    cases k with
    | none => exact (continuous_apply i).comp continuous_snd
    | some j =>
      exact (EuclideanSpace.proj j).continuous.comp ((continuous_apply i).comp continuous_fst)
  filter_upwards [(c.tendsto A).eventually good.near] with B near
  unfold JointWeakDeleteIndex.all
  rw [← Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite B.1 B.2).1,
    ← Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite A.1 A.2).1,
    Physical.isolated_eq near.1,Physical.isolated_eq good,Set.ncard_def,Set.ncard_def]
  exact congrArg ENat.toNat near.2

theorem exact_count (hm : 0 < m) (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (r : Regular p q) (dir : Directed q i j)
    (target : q j + q i ≠ 0) (clear : Clear p (merge q i j)) :
    let A := drop p (merge q i j) i
    (∀ z ∈ all A.1 A.2, Nondegenerate A.1 A.2 z) ∧
      (all p q).card ≤ (all A.1 A.2).card + 2 * capacity p q i j + 1 := by
  let A := drop p (merge q i j) i
  have good := legal hp active mass dir.ne target clear
  obtain ⟨B,⟨_,_,paid⟩,same⟩ :=
    ((JointWeakDeletePrice.witness hm hp active mass r dir).and_eventually
    (local_count (A := A) good)).exists
  exact ⟨fun z hz => good.regular z (mem_all.mp hz).1,by rw [← same]; exact paid⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteActual
