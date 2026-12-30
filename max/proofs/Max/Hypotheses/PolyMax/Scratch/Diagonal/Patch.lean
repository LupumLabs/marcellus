import Max.Hypotheses.PolyMax.Scratch.Diagonal.PatchGram
import Max.Hypotheses.PolyMax.Scratch.Diagonal.Gram

/-! # Exponential indices on every nonempty open set

Taking both positive and negative subspaces through one Gram
factorization produces a single physical sample inside any specified
nonempty open set. The patch need not contain a site or an equilibrium.
Consequently, restricting observations independently to a small open
region does not by itself remove the whole-domain obstruction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Patch

open InertiaIndex GramIndex
set_option autoImplicit false
noncomputable section

theorem inherit_index {I J : Type*} [Fintype I] [Fintype J]
    {A : J → I → ℝ} {K : I → I → ℝ} {M : J → J → ℝ} {s : ℝ} {n : ℕ}
    (eq : ∀ i j, M i j = ∑ a, ∑ b, A i a * A j b * K a b)
    (h : AtLeast n M s) : AtLeast n K s := by
  obtain ⟨V,card,strict⟩ := h
  let T := (combine A).comp V.subtype
  have test (v : V) (nz : v ≠ 0) : 0 < s * form K (T v) := by
    have ne : v.val ≠ 0 := fun e => nz (Subtype.ext e)
    exact (strict _ v.property ne).trans_eq (congrArg (s * ·) (form_eq eq v))
  have mono : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra nz
    have pos := test v nz
    rw [LinearMap.mem_ker] at hv
    simp [hv,form] at pos
  refine ⟨T.range,?_,?_⟩
  · rwa [LinearMap.finrank_range_of_inj mono]
  rintro _ ⟨v,rfl⟩ nz
  exact test v fun e => nz (by rw [e,map_zero])

variable {I : Type*} [Fintype I] {p : I → Space}
  {q : I → ℝ} {j : I} {U : Set Space}

theorem witness (inj : Function.Injective p) (active : q j ≠ 0)
    (many : 1 < Fintype.card I) (op : IsOpen U) (live : U.Nonempty) :
    ∃ d ≤ Partial.budget (Fintype.card I) (Fintype.card I) 3,
      ∃ x : Fin d → Roots.Domain p, Function.Injective x ∧ (∀ i, (x i).val ∈ U) ∧
        AtLeast (2^(Fintype.card I - 1)) (Gram.table p q x) 1 ∧
        AtLeast (2^(Fintype.card I - 1)) (Gram.table p q x) (-1) := by
  classical
  obtain ⟨m,_,z,_,pos,neg⟩ := Gram.witness inj active many
  obtain ⟨d,le,x,mono,mem,A,pull⟩ := PatchGram.gram op live q z
  exact ⟨d,le,x,mono,mem,inherit_index pull pos,inherit_index pull neg⟩

theorem obstruction (inj : Function.Injective p) (active : q j ≠ 0)
    (many : 1 < Fintype.card I) (op : IsOpen U) (live : U.Nonempty) :
    ∃ d : ℕ, ∃ x : Fin d → Roots.Domain p, Function.Injective x ∧ (∀ i, (x i).val ∈ U) ∧
      ∀ k : ℕ, ∀ g : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ),
        ((∀ v, g v = 0 → 0 ≤ form (Gram.table p q x) v) ∨
          (∀ v, g v = 0 → form (Gram.table p q x) v ≤ 0)) →
        2^(Fintype.card I - 1) ≤ k := by
  obtain ⟨d,_,x,mono,mem,pos,neg⟩ := witness inj active many op live
  refine ⟨d,x,mono,mem,fun _ g h => ?_⟩
  rcases h with h|h
  · exact features neg g fun v hz => by simpa using h v hz
  exact features pos g fun v hz => by simpa using h v hz

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Patch
