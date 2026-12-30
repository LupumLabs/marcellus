import Max.Hypotheses.PolyMax.ComplexRoots.Basic
import Max.Hypotheses.PolyMax.Bidegree.Level
import Mathlib.Algebra.Polynomial.Roots

/-! # Unique complex extension of real bidegree functions

The filtration is defined on real functions. Polynomiality of an extension
is inherited by submodule operations and products. Uniqueness follows by
restricting to the complex line from the real part in the direction of the
imaginary part.
-/

namespace Max.Hypotheses.PolyMax

set_option autoImplicit false

noncomputable section

namespace ComplexRoots.CPoly

open Polynomial

variable {ι : Type} {f g : Vec ι → ℂ}

private def line (z : Vec ι) (t : ℂ) : Vec ι :=
  fun i => (z i).re + (z i).im * t

private theorem restrict_line (h : CPoly f) (z : Vec ι) :
    ∃ p : Polynomial ℂ, ∀ t, p.eval t = f (line z t) := by
  induction h with
  | const c => exact ⟨C c, fun _ => eval_C⟩
  | coord i =>
    refine ⟨C ((z i).re : ℂ) + C ((z i).im : ℂ) * X, fun t => ?_⟩
    simp [line]
  | add _ _ hf hg =>
    obtain ⟨p, P⟩ := hf
    obtain ⟨q, Q⟩ := hg
    exact ⟨p+q, fun t => by rw [eval_add, P, Q]⟩
  | mul _ _ hf hg =>
    obtain ⟨p, P⟩ := hf
    obtain ⟨q, Q⟩ := hg
    exact ⟨p*q, fun t => by rw [eval_mul, P, Q]⟩

/-- Two complex polynomial functions agreeing at every real point agree everywhere. -/
theorem eq_of_real (hf : CPoly f) (hg : CPoly g)
    (agree : ∀ x : ι → ℝ, f (fun i => x i) = g (fun i => x i)) : f = g := by
  funext z
  obtain ⟨p, P⟩ := hf.restrict_line z
  obtain ⟨q, Q⟩ := hg.restrict_line z
  have eq : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t, rfl⟩
    change p.eval _ = q.eval _
    rw [P, Q]
    unfold line
    simpa only [Complex.ofReal_add, Complex.ofReal_mul] using
      agree (fun i => (z i).re + (z i).im * t)
  have here : line z Complex.I = z := funext fun i => Complex.re_add_im (z i)
  exact show f z = g z by simpa only [here, eq, Q] using (P Complex.I).symm

end ComplexRoots.CPoly

namespace Bidegree.Complexification

open ComplexRoots Set
open scoped Pointwise

variable {α β : Type} {d : Degree}

/-- The real slice in the complex space with the two coordinate blocks joined. -/
def embed (x : Point α β) : Vec (α ⊕ β) := fun j => ((Sum.elim x.1 x.2 j : ℝ) : ℂ)

theorem ext {f g : Vec (α ⊕ β) → ℂ} (hf : CPoly f) (hg : CPoly g)
    (agree : ∀ x, f (embed x) = g (embed x)) : f = g := by
  apply hf.eq_of_real hg
  intro x
  have eq : (fun i => (x i : ℂ)) = embed (x ∘ Sum.inl, x ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  rw [eq]
  exact agree _

private def extendsTo (α β : Type) : Submodule ℝ (Form α β) where
  carrier := {f | ∃ p : Vec (α ⊕ β) → ℂ, CPoly p ∧ ∀ x, p (embed x) = f x}
  zero_mem' := ⟨_, CPoly.const 0, by simp⟩
  add_mem' := by
    rintro f g ⟨p,hp,ep⟩ ⟨q,hq,eq⟩
    exact ⟨_, hp.add hq, fun x => by simp [ep, eq]⟩
  smul_mem' := by
    rintro a f ⟨p,hp,ep⟩
    exact ⟨_, (CPoly.const a).mul hp, fun x => by simp [ep]⟩

private theorem contains_one : (1 : Submodule ℝ (Form α β)) ≤ extendsTo α β :=
  Submodule.one_le.mpr ⟨_, CPoly.const 1, by simp⟩

private theorem contains_mul {U V : Submodule ℝ (Form α β)}
    (u : U ≤ extendsTo α β) (v : V ≤ extendsTo α β) : U * V ≤ extendsTo α β := by
  apply Submodule.mul_le.mpr
  intro f hf g hg
  obtain ⟨p,hp,ep⟩ := u hf
  obtain ⟨q,hq,eq⟩ := v hg
  exact ⟨_, hp.mul hq, fun x => by simp [ep, eq]⟩

private theorem contains_pow {U : Submodule ℝ (Form α β)}
    (u : U ≤ extendsTo α β) (m : ℕ) : U^m ≤ extendsTo α β := by
  induction m with
  | zero => rw [pow_zero]; exact contains_one
  | succ m ih => rw [pow_succ]; exact contains_mul ih u

/-- Existence of a complex polynomial extending any function in the real box. -/
theorem exists_extension {f : Form α β} (hf : f ∈ level α β d) :
    ∃ p : Vec (α ⊕ β) → ℂ, CPoly p ∧ ∀ x, p (embed x) = f x := by
  have lo : linear (@left α β) ≤ extendsTo α β :=
    sup_le contains_one (Submodule.span_le.mpr (range_subset_iff.mpr fun i =>
      ⟨_, CPoly.coord (.inl i), fun _ => rfl⟩))
  have hi : linear (@right α β) ≤ extendsTo α β :=
    sup_le contains_one (Submodule.span_le.mpr (range_subset_iff.mpr fun i =>
      ⟨_, CPoly.coord (.inr i), fun _ => rfl⟩))
  exact contains_mul (contains_pow lo d.1) (contains_pow hi d.2) hf

end Bidegree.Complexification

end

end Max.Hypotheses.PolyMax
