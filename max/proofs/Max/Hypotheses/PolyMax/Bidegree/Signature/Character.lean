import Max.Hypotheses.PolyMax.Bidegree.Signature.Grid

/-! # Multiplicative evaluations in a fixed bidegree box

The equations use only finitely many unknown weights, independent of
how many polynomial identities are imposed. The two coordinate lists
determine each solution uniquely. -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open scoped Pointwise

variable {α β : Type} {h : Degree} {G : Grid α β h}

theorem left_le_add {d e : Degree} : d ≤ d + e :=
  ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

theorem right_le_add {d e : Degree} : e ≤ d + e :=
  ⟨Nat.le_add_left ..,Nat.le_add_left ..⟩

structure Character (G : Grid α β h) (a : G.Weight) : Prop where
  unit : G.test a 1 = 1
  prod : ∀ d e : Degree, d+e ≤ h → ∀ f ∈ level α β d, ∀ g ∈ level α β e,
    G.test a (f*g) = G.test a f * G.test a g

theorem Grid.character (G : Grid α β h) (x : Point α β) : Character G (G.atom x) where
  unit := by rw [G.test_atom x (one h)]; simp
  prod d e le f hf g hg := by
    have lt : d ≤ h := le_trans left_le_add le
    have rt : e ≤ h := le_trans right_le_add le
    rw [G.test_atom x (mono le (mul hf hg)),G.test_atom x (mono lt hf),G.test_atom x (mono rt hg)]
    simp

namespace Character

variable {a b : G.Weight}

theorem conjugate (ha : Character G a) : Character G (fun i => conj (a i)) where
  unit := by rw [G.test_conj,ha.unit,map_one]
  prod d e le f hf g hg := by
    rw [G.test_conj,ha.prod d e le f hf g hg,map_mul,G.test_conj,G.test_conj]

private def agree (a b : G.Weight) := LinearMap.ker (G.test a - G.test b)

private theorem mem_iff {f : Form α β} :
    f ∈ agree (G := G) a b ↔ G.test a f = G.test b f := by
  rw [agree,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]

private theorem linear_le {ι : Type} (u : ι → Form α β)
    (ha : Character G a) (hb : Character G b) (same : ∀ i, G.test a (u i) = G.test b (u i)) :
    linear u ≤ agree (G := G) a b :=
  sup_le (Submodule.one_le.mpr (mem_iff.mpr (ha.unit.trans hb.unit.symm)))
    (Submodule.span_le.mpr (range_subset_iff.mpr fun i => mem_iff.mpr (same i)))

private theorem extend (ha : Character G a) (hb : Character G b)
    {d e : Degree} (le : d+e ≤ h)
    (hd : level α β d ≤ agree (G := G) a b) (he : level α β e ≤ agree (G := G) a b) :
    level α β (d+e) ≤ agree (G := G) a b := by
  rw [add,Submodule.mul_le]
  intro f hf g hg
  apply mem_iff.mpr
  rw [ha.prod d e le f hf g hg,hb.prod d e le f hf g hg,mem_iff.mp (hd hf),mem_iff.mp (he hg)]

theorem ext [Finite α] [Finite β] (ha : Character G a) (hb : Character G b)
    (x : ∀ i, G.test a (left i) = G.test b (left i))
    (y : ∀ j, G.test a (right j) = G.test b (right j)) : a = b := by
  have lo : level α β (1,0) ≤ agree (G := G) a b := by
    rw [l1]; exact linear_le left ha hb x
  have hi : level α β (0,1) ≤ agree (G := G) a b := by
    rw [r1]; exact linear_le right ha hb y
  have all (j k : ℕ) (le : (j,k) ≤ h) : level α β (j,k) ≤ agree (G := G) a b := by
    induction j with
    | succ j ih =>
      rw [show (j+1,k) = (j,k) + ((1,0) : Degree) by rfl] at le ⊢
      exact extend ha hb le (ih (le_trans left_le_add le)) lo
    | zero =>
      induction k with
      | succ k ih =>
        rw [show (0,k+1) = (0,k) + ((0,1) : Degree) by rfl] at le ⊢
        exact extend ha hb le (ih (le_trans left_le_add le)) hi
      | zero =>
        rw [zero,Submodule.one_le,mem_iff,ha.unit,hb.unit]
  exact G.ext fun _ hf => mem_iff.mp (all h.1 h.2 le_rfl hf)

theorem real [Finite α] [Finite β] (ha : Character G a) (large : (1,1) ≤ h)
    (fixed : (fun i => conj (a i)) = a) : ∃ x, G.atom x = a := by
  have val (f) : ((G.test a f).re : ℂ) = G.test a f := by
    have hc : conj (G.test a f) = G.test a f := by rw [← G.test_conj,fixed]
    exact Complex.conj_eq_iff_re.mp hc
  let x : Point α β :=
    (fun i => (G.test a (left i)).re,fun j => (G.test a (right j)).re)
  refine ⟨x,(G.character x).ext ha (fun i => ?_) (fun j => ?_)⟩
  · rw [G.test_atom x (mono (le_trans (by decide : ((1,0) : Degree) ≤ (1,1)) large)
      (left_mem i))]
    exact val _
  · rw [G.test_atom x (mono (le_trans (by decide : ((0,1) : Degree) ≤ (1,1)) large)
      (right_mem j))]
    exact val _

end Character

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
