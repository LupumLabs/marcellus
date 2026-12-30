import Max.Hypotheses.PolyMax.Annulus.Family
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # Independent sign changes identify the simple complex fibers -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open ComplexRoots

namespace Lift

variable {n : ℕ} {p : Fin n → Space} {a : Fin n → ℂ} {z : Point n}

/-- The spatial coordinates stay fixed while the inverse distances
acquire the same signs as the strengths. -/
def sign (s : Fin n → Bool) : Point n →L[ℂ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => Sum.elim (x ∘ Sum.inl) (Path.flip s (x ∘ Sum.inr))
    map_add' := by
      intro x y; funext j; cases j <;> simp [Path.flip,mul_add]
    map_smul' := by
      intro c x; funext j; cases j with
      | inl j => rfl
      | inr i => simp [Path.flip]
  }

theorem involutive (s : Fin n → Bool) : Function.Involutive (sign s) := by
  intro x; funext j
  cases j with
  | inl j => rfl
  | inr i =>
    let b : ℂ := if s i then 1 else -1
    change b * (b * x (.inr i)) = _
    cases h : s i <;> simp [b,h]

theorem radii_sign (s : Fin n → Bool) (x : Point n) :
    radii (sign s x) = Path.flip s (radii x) := by
  funext i
  change (((if s i then 1 else -1 : ℂ) * x (.inr i))⁻¹) = _
  cases h : s i <;> simp [radii,Path.flip,h]

theorem system_sign (s : Fin n → Bool) (p : Fin n → Space) (a : Fin n → ℂ) :
    system p (Path.flip s a) = system p a ∘ sign s := by
  have eq (x : Point n) (i : Fin n) : sign s x (.inr i) =
      (if s i then 1 else -1 : ℂ) * x (.inr i) := rfl
  have left (x : Point n) (j : Fin 3) : sign s x (.inl j) = x (.inl j) := rfl
  funext x j
  cases j with
  | inl j =>
    simp only [Function.comp_apply,system,Sum.elim_inl,Path.flip,eq,left]
    exact Finset.sum_congr rfl fun i _ => by cases s i <;> simp; ring
  | inr i =>
    simp only [Function.comp_apply,system,Sum.elim_inr,eq]
    have e : sign s x ∘ Sum.inl = x ∘ Sum.inl := rfl
    cases s i <;> simp [e]

theorem simple_sign (s : Fin n → Bool) (h : Simple (system p a) z) :
    Simple (system p (Path.flip s a)) (sign s z) := by
  rw [system_sign]
  constructor
  · rw [Function.comp_apply,involutive s]
    exact h.root
  have chain := ((analytic_system p a (sign s (sign s z))).differentiableAt.hasFDerivAt.comp
    (sign s z) (sign s).hasFDerivAt).fderiv
  rw [chain,involutive s]
  exact h.regular.comp (involutive s).injective

end Lift

end
end Max.Hypotheses.PolyMax.Annulus
