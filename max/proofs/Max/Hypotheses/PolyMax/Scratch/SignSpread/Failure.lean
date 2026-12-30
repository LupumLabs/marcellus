import Max.Hypotheses.PolyMax.Scratch.SignSpread.Transport
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Common

/-! # A rectangle of failed regular continuations

An entire set of distinct equilibria fails to continue regularly
through each of a fixed set of individual charge reversals. Different
reversals are separate experiments with the same initial configuration.
No assertion is made that the terminal array lacks nearby roots.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Failure

open Finset Electrostatics Challenge Chamber Height Physical Transport Cube

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {n k D t : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {s : Vertex n} {i : Fin n}

def sample (p : Fin n → Space) (q : Fin n → ℝ) (s : Vertex n) :=
  (isolated_equilibria_finite p (change q s)).1.toFinset

theorem size : (sample p q s).card = count p q s :=
  (Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite _ _).1).symm

theorem member (good : AllGood (parameters p q)) (s : Vertex n) (x : Space) :
    x ∈ sample p q s ↔ Nondegenerate p (change q s) x := by
  rw [sample,Set.Finite.mem_toFinset,Physical.roots good]
  rfl

theorem kept (good : AllGood (parameters p q)) (hi : i ∉ s) :
    ((sample p q s).filter fun x => Carries p (change q s) i x).card ≤
      count p q (insert i s) := by
  let T := (sample p q s).filter fun x => Carries p (change q s) i x
  obtain ⟨f,inj,h⟩ := injection (S := (T : Set Space)) (p := p) (q := change q s)
    (i := i) fun _ hx => (mem_filter.mp hx).2
  let g : T → sample p q (insert i s) := fun x => ⟨f x,by
    rw [member good,Physical.single q hi]
    exact h x⟩
  have j : Function.Injective g := fun _ _ eq => inj (congrArg Subtype.val eq)
  simpa only [Fintype.card_coe,size] using Fintype.card_le_of_injective g j

def failed (p : Fin n → Space) (q : Fin n → ℝ) (s : Vertex n) (x : Space) : Vertex n :=
  sᶜ.filter fun i => ¬ Carries p (change q s) i x

theorem total (good : AllGood (parameters p q)) (s : Vertex n) :
    loss (count p q) s ≤ ∑ x ∈ sample p q s, (failed p q s x).card := by
  rw [Common.incidence]
  unfold loss
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ sᶜ))
  apply sum_le_sum
  intro i hi
  have split := card_filter_add_card_filter_not
    (s := sample p q s) (fun x => Carries p (change q s) i x)
  rw [size] at split
  have keep := kept good (mem_compl.mp hi)
  have eq : ((sample p q s).filter fun x => i ∈ failed p q s x) =
      ((sample p q s).filter fun x => ¬ Carries p (change q s) i x) := by
    exact filter_congr fun x _ => by simp only [failed,mem_filter,hi,true_and]
  rw [eq]
  omega

theorem common (good : AllGood (parameters p q)) (hn : 0 < n)
    (scale : 4*n ≤ D*k) (small : 4*t ≤ k)
    (large : k * count p q s < loss (count p q) s) :
    ∃ (L : Vertex n) (T : Finset Space), L.card = t ∧ L ⊆ sᶜ ∧
      count p q s < D^(t+1)*T.card ∧
      ∀ x ∈ T, Nondegenerate p (change q s) x ∧ ∀ i ∈ L, ¬ Carries p (change q s) i x := by
  have big := large.trans_le (total good s)
  rw [← size] at big
  obtain ⟨L,T,len,sub,cost,all⟩ := Common.rectangle hn scale small big
  rw [size] at cost
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt cost))
  refine ⟨L,T,len,(all x hx).trans (filter_subset ..),cost,?_⟩
  intro y hy
  exact ⟨(member good s y).mp (sub hy),fun _ h => (mem_filter.mp (all y hy h)).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Failure
