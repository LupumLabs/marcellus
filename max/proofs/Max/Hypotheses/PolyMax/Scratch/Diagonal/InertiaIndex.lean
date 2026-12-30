import Max.Hypotheses.PolyMax.Scratch.Diagonal.Separation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # One-sided indices under a separated perturbation

A rank-d perturbation can destroy at most d dimensions of a
strict-sign subspace. A strict-sign subspace of dimension n in
turn forces at least n linear features to eliminate that sign.
No definiteness assumption on the perturbation is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaIndex

open Finset Module
set_option autoImplicit false
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
  {d n : ℕ} {K L R : J → J → ℝ} {s : ℝ}

def form (K : J → J → ℝ) (v : J → ℝ) := ∑ i, ∑ j, v i * v j * K i j

/-- Use s=1 for the positive index and s=−1 for the negative index. -/
def AtLeast (n : ℕ) (K : J → J → ℝ) (s : ℝ) : Prop :=
  ∃ V : Submodule ℝ (J → ℝ), n ≤ finrank ℝ V ∧
    ∀ v ∈ V, v ≠ 0 → 0 < s * form K v

theorem add (eq : ∀ i j, K i j = L i j + R i j) (v : J → ℝ) :
    form K v = form L v + form R v := by
  simp only [form,eq,mul_add,sum_add_distrib]

theorem zero {v : J → ℝ} (h : (Matrix.of L).mulVec v = 0) :
    form L v = 0 := by
  have eq : form L v = ∑ i, v i * (Matrix.of L).mulVec v i := by
    simp only [form,Matrix.mulVec,dotProduct,Matrix.of_apply,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp [eq,h]

theorem transfer (eq : ∀ i j, K i j = L i j + R i j)
    (cost : Separation.Fits d L) (T : (I → ℝ) →ₗ[ℝ] (J → ℝ))
    (inj : Function.Injective T) (sign : ∀ v ≠ 0, 0 < s * form R (T v)) :
    AtLeast (Fintype.card I - d) K s := by
  let A := (Matrix.of L).mulVecLin
  let B := A.comp T
  let E := T.comp B.ker.subtype
  have small : finrank ℝ B.range ≤ d := by
    refine (Submodule.finrank_mono (LinearMap.range_comp_le_range T A)).trans ?_
    exact Separation.matrix cost id id
  have dim := B.finrank_range_add_finrank_ker
  rw [finrank_pi] at dim
  refine ⟨E.range,?_,?_⟩
  · have mono : Function.Injective E := inj.comp (Submodule.subtype_injective _)
    rw [LinearMap.finrank_range_of_inj mono]
    omega
  rintro _ ⟨v,rfl⟩ nz
  have live : (v : I → ℝ) ≠ 0 := fun h =>
    nz (show T v = 0 from h ▸ map_zero T)
  have clear : (Matrix.of L).mulVec (E v) = 0 := v.property
  rw [add eq,zero clear,zero_add]
  exact sign v live

theorem features (h : AtLeast n K s) (g : (J → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (one : ∀ v, g v = 0 → s * form K v ≤ 0) :
    n ≤ d := by
  obtain ⟨V,card,sign⟩ := h
  have mono : Function.Injective (g.comp V.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply Subtype.ext
    by_contra ne
    exact (sign v v.property ne).not_ge (one v hv)
  exact card.trans (by simpa using LinearMap.finrank_le_finrank_of_injective mono)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaIndex
