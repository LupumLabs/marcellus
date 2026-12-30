import Max.Hypotheses.PolyMax.Bidegree.Level
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Vandermonde

/-! # Affine forms in general position

In r variables, any r forms and the constant function span the affine
functions. With one more form the constant is unnecessary.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set Filter
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {α β ι : Type}

variable {Z : Type} [Fintype α] {s : Finset ι} {t : ι → ℝ}

private theorem recover {n : ℕ} {c : Fin n → ℝ} (inj : Function.Injective t)
    (size : n ≤ s.card) (hits : ∀ i ∈ s, (∑ j, t i ^ j.val * c j) = 0) : c = 0 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card s by simpa)
  exact Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
    (inj.comp (Subtype.val_injective.comp e.injective)) (fun j => hits _ (e j).property)

def affine (x : α → Z → ℝ) (t : ℝ) : Z → ℝ :=
  (∑ j : Fin (Fintype.card α), (t ^ j.val) • x ((Fintype.equivFin α).symm j)) +
    (t ^ Fintype.card α) • (1 : Z → ℝ)

theorem affine_mem (x : α → Z → ℝ) (t : ℝ) : affine x t ∈ linear x :=
  (linear x).add_mem ((linear x).sum_mem fun _ _ => (linear x).smul_mem _ (linear_base _ _))
    ((linear x).smul_mem _ (linear_one _))

theorem affine_span (x : α → Z → ℝ) (inj : Function.Injective t)
    (size : Fintype.card α ≤ s.card) (V : Submodule ℝ (Z → ℝ))
    (fixed : Fintype.card α = s.card → (1 : Z → ℝ) ∈ V)
    (mem : ∀ i ∈ s, affine x (t i) ∈ V) : linear x ≤ V := by
  intro y hy
  by_contra bad
  obtain ⟨L,ne,hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem bad (by infer_instance)
  have zero {f} (hf : f ∈ V) : L f = 0 :=
    (Submodule.mem_bot ℝ).mp (hL ▸ (Submodule.mem_map_of_mem hf : L f ∈ V.map L))
  let r := Fintype.card α
  let c (j : Fin r) := L (x ((Fintype.equivFin α).symm j))
  have sum (i) (hi : i ∈ s) : (∑ j, t i ^ j.val * c j) + t i ^ r * L 1 = 0 := by
    simpa only [affine,map_add,map_sum,map_smul,smul_eq_mul,c,r] using zero (mem i hi)
  have const : L 1 = 0 := by
    rcases size.eq_or_lt with eq|lt
    · exact zero (fixed eq)
    let b : Fin (r+1) → ℝ := Fin.snoc c (L 1)
    have h : b = 0 := by
      apply recover inj lt
      intro i hi
      rw [Fin.sum_univ_castSucc]
      simpa only [b,r,Fin.snoc_last,Fin.snoc_castSucc,Fin.val_castSucc,Fin.val_last] using sum i hi
    simpa [b] using congrFun h (Fin.last r)
  have hc : c = 0 := recover inj size fun i hi => by simpa only [const,mul_zero,add_zero] using sum i hi
  have sub : linear x ≤ LinearMap.ker L := by
    refine sup_le (Submodule.one_le.mpr (LinearMap.mem_ker.mpr const)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (by simpa [c] using congrFun hc (Fintype.equivFin α i))
  exact ne (LinearMap.mem_ker.mp (sub hy))

end
end Max.Hypotheses.PolyMax.Bidegree
