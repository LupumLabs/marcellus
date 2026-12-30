import Max.Hypotheses.PolyMax.Scratch.Diagonal.Fractions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Continuing finite-dimensional row-span conditions

Every linear functional of a finite list of fractions is itself a
fraction on the common guard. Consequently, a fixed linear subspace
containing all guarded physical values also contains every guarded
signed value. This preserves simultaneous interpolation constraints
on rows, including constraints needed for symmetric forms.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.GramSpan

open Finset Signs Submodule
set_option autoImplicit false
noncomputable section

variable {I J : Type*} [DecidableEq I] [Fintype J] {p : I → Space}
  {P : Point I → Prop} {F : Point I → J → ℝ}

theorem functional (h : ∀ i, Fractions.On p P (fun x => F x i))
    (f : Module.Dual ℝ (J → ℝ)) :
    Fractions.On p P (fun x => f (F x)) := by
  let b := Pi.basisFun ℝ J
  have eq : (fun x => f (F x)) = fun x => ∑ i, F x i * f (b i) := by
    funext x
    conv_lhs => rw [← b.sum_repr (F x)]
    simp only [map_sum,map_smul,smul_eq_mul,b,Pi.basisFun_repr]
  rw [eq]
  exact Fractions.sum univ fun i _ => Fractions.mul (h i) (Fractions.const _)

theorem extend [Finite I] (guard : Fractions.Guard p P)
    (h : ∀ i, Fractions.On p P (fun x => F x i)) (W : Submodule ℝ (J → ℝ))
    (rows : ∀ y : Roots.Domain p, P (physical y) → F (physical y) ∈ W)
    {x : Point I} (on : P x) : F x ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  by_contra ne
  obtain ⟨y,hy,live⟩ := Fractions.descend guard (functional h f) on ne
  exact live ((mem_dualAnnihilator f).mp hf _ (rows y hy))

/-- Span the rows with distinct physical anchors and retain the feature budget. -/
theorem anchors {X Y : Type*} {K : X → Y → ℝ} {k : ℕ} (fit : Separation.Fits k K) :
    ∃ d : ℕ, d ≤ k ∧ ∃ b : Fin d → X, Function.Injective b ∧
      ∀ x, ∃ c : Fin d → ℝ, ∀ y, K x y = ∑ i, c i * K (b i) y := by
  obtain ⟨m,le,u,v,h⟩ := fit
  obtain ⟨w,member,spans,indep⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range u)
  choose b hb using member
  have cost := (span ℝ (Set.range u)).finrank_le
  rw [Module.finrank_pi,Fintype.card_fin] at cost
  refine ⟨_,cost.trans le,b,?_,fun x => ?_⟩
  · intro i j e
    apply indep.injective
    rw [← hb i,← hb j,e]
  have mem : u x ∈ span ℝ (Set.range w) := by
    rw [spans]
    exact subset_span (Set.mem_range_self _)
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp mem
  refine ⟨c,fun y => ?_⟩
  simp only [h,hb,← hc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc ..

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.GramSpan
