import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPivot
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # One binary subspace avoiding many spaces of relations

For at most 2^l samples, every space of relations of codimension
at least k+l admits the same disjoint k-dimensional subspace.
At each step the forbidden vectors lie in at most 2^l spaces of
codimension at least l+1. The new basis vectors may be arbitrary
binary words in the original labels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryCode

open HeightApolloniusBinary HeightApolloniusPivot Module Submodule
open scoped Classical

set_option autoImplicit false
noncomputable section

abbrev Code (n : ℕ) := Submodule (ZMod 2) (Bits n)

variable {ι : Type*} {n k l : ℕ} {C W : Code n} {J : Finset ι} {A : ι → Code n}

def dim (C : Code n) := finrank (ZMod 2) C

def Avoid (C W : Code n) := ∀ w ∈ C, w ∈ W → w = 0

theorem mass (C : Code n) : Nat.card C = 2^dim C := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_eq_fintype_card,ZMod.card]
  rfl

theorem step (h : Avoid C W) {x : Bits n} (out : x ∉ C ⊔ W) :
    Avoid (C ⊔ span (ZMod 2) {x}) W := by
  intro w hw hit
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hw
  obtain ⟨s,rfl⟩ := mem_span_singleton.mp hb
  rcases binary s with z|z
  · simp only [z,zero_smul,add_zero] at hit ⊢
    exact h a ha hit
  rw [z,one_smul] at hit
  exact (out (mem_sup.mpr ⟨a,ha,a+x,hit,by rw [← add_assoc,cancel,zero_add]⟩)).elim

theorem vector (nz : J.Nonempty) (few : J.card ≤ 2^l)
    (high : ∀ j ∈ J, dim C+1+l ≤ width (A j)) :
    ∃ x : Bits n, x ∉ C ∧ ∀ j ∈ J, x ∉ C ⊔ A j := by
  obtain ⟨i,hi⟩ := nz
  have low : l < n := by
    have h := high i hi
    have e := balance (A i)
    omega
  let F := fun j => ((C ⊔ A j : Code n) : Set (Bits n)).toFinite.toFinset
  have lim (j) (hj : j ∈ J) : (F j).card ≤ 2^(n-l-1) := by
    have a := high j hj
    have b := balance (A j)
    have c := finrank_sup_add_finrank_inf_eq C (A j)
    have le : dim (C ⊔ A j) ≤ n-l-1 := by unfold dim at *; omega
    have card : (F j).card = Nat.card (C ⊔ A j : Code n) := by
      rw [Nat.card_eq_fintype_card]
      simp [F]
    rw [card,mass]
    exact Nat.pow_le_pow_right (by decide) le
  have small : (J.biUnion F).card < Fintype.card (Bits n) := by
    calc
      _ ≤ ∑ j ∈ J, (F j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ J, 2^(n-l-1) := Finset.sum_le_sum lim
      _ ≤ 2^l * 2^(n-l-1) := by simpa using Nat.mul_le_mul_right (2^(n-l-1)) few
      _ < 2^n := by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)
      _ = _ := by rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := ZMod 2)]
                  simp [Bits,Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨x,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (small.trans_eq Finset.card_univ.symm)
  have safe (j) (hj : j ∈ J) : x ∉ C ⊔ A j := fun h =>
    out.2 (Finset.mem_biUnion.mpr ⟨j,hj,by simpa [F] using h⟩)
  exact ⟨x,fun h => safe i hi (mem_sup_left h),safe⟩

theorem simultaneous (nz : J.Nonempty) (few : J.card ≤ 2^l)
    (high : ∀ j ∈ J, k+l ≤ width (A j)) :
    ∃ C : Code n, dim C = k ∧ ∀ j ∈ J, Avoid C (A j) := by
  induction k with
  | zero => exact ⟨⊥,by simp [dim],fun _ _ w h _ => by simpa using h⟩
  | succ k ih =>
    obtain ⟨C,eq,ok⟩ := ih (fun j hj => by have := high j hj; omega)
    obtain ⟨x,out,safe⟩ := vector (A := A) (C := C) nz few
      (fun j hj => by rw [eq]; exact high j hj)
    refine ⟨C ⊔ span (ZMod 2) {x},?_,fun j hj => step (ok j hj) (safe j hj)⟩
    exact (finrank_sup_span_singleton out).trans (congrArg Nat.succ eq)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryCode
