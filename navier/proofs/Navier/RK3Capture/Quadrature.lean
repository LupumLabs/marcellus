import Navier.RK3Capture.Kernel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! Exact stage quadrature and the separate quadratic time defect. All
rates may vary between stages, including the pressure correction in a
projected velocity rate. -/

namespace Navier.RK3Capture

open Finset NavierRK3Capture rk3

set_option autoImplicit false
noncomputable section

def integrate (dt : ℝ) (r : Stage → ℝ) : ℝ :=
  dt * (r .First + r .Second + 4 * r .Third) / 6

open Aeneas Aeneas.Std Result in
theorem ledger_rule (dt : ℝ) (r : Stage → ℝ) :
    ∃ w₁ w₂ w₃ d, Stage.weight .First = ok w₁ ∧ Stage.weight .Second = ok w₂ ∧
      Stage.weight .Third = ok w₃ ∧ Stage.DIVISOR = ok d ∧
      integrate dt r =
        dt * (w₁.val * r .First + w₂.val * r .Second + w₃.val * r .Third) / d.val := by
  obtain ⟨_, h₁, h₂, h₃, hd⟩ := schedule
  refine ⟨_, _, _, _, h₁, h₂, h₃, hd, ?_⟩
  change _ = dt * (((1 : ℕ) : ℝ) * r .First + ((1 : ℕ) : ℝ) * r .Second +
    ((4 : ℕ) : ℝ) * r .Third) / ((6 : ℕ) : ℝ)
  simp only [integrate, Nat.cast_one, Nat.cast_ofNat, one_mul]

theorem integrate_nonneg {dt : ℝ} (h : 0 ≤ dt) (r : Stage → ℝ) (hr : ∀ s, 0 ≤ r s) :
    0 ≤ integrate dt r := by
  have := hr .First
  have := hr .Second
  have := hr .Third
  unfold integrate
  positivity

theorem integrate_sum {I : Type} [Fintype I] (dt : ℝ) (f : Stage → I → ℝ) :
    ∑ i, integrate dt (fun s => f s i) = integrate dt (fun s => ∑ i, f s i) := by
  simp only [integrate, div_eq_mul_inv, ← sum_add_distrib, mul_sum, sum_mul]

theorem integrate_split (dt : ℝ) (x y z : Stage → ℝ) :
    integrate dt (fun s => x s - y s + z s) =
      integrate dt x - integrate dt y + integrate dt z := by
  unfold integrate
  ring

/-- Residual after charging every stage's power at the state it samples.
Factored to expose the first and second differences of the rates. -/
def defect (dt a b c : ℝ) : ℝ :=
  dt ^ 2 / 72 * (3 * (a - b) ^ 2 + 2 * (2*c - a - b) * (4*c + a + b))

/-- For stage rates with bounded first and second differences the defect
is fourth order. There is no sign assumption on this time error. -/
theorem defect_fourth (dt a b c slope curvature : ℝ)
    (first : a - b = dt * slope) (second : 2*c - a - b = dt ^ 2 * curvature) :
    defect dt a b c =
      dt ^ 4 / 72 * (3 * slope ^ 2 + 2 * curvature * (4*c + a + b)) := by
  rw [defect, first, second]
  ring

/-- Stages sample the committed state, the Euler endpoint and then the
intermediate state, in that order. -/
structure Step (I : Type) where
  sample : Stage → I → ℝ
  rate : Stage → I → ℝ
  after : I → ℝ

namespace Step

variable {I : Type} (p : Step I) (dt : ℝ)

def Follows : Prop := ∀ i,
  p.sample .Second i = advance .First (p.sample .First i) 0 dt (p.rate .First i) ∧
  p.sample .Third i = advance .Second (p.sample .First i) (p.sample .Second i) dt (p.rate .Second i) ∧
  p.after i = advance .Third (p.sample .First i) (p.sample .Third i) dt (p.rate .Third i)

theorem linear (h : p.Follows dt) (i : I) :
    p.after i - p.sample .First i = integrate dt (fun s => p.rate s i) := by
  obtain ⟨one, two, three⟩ := h i
  rw [three, two, one]
  simp only [advance, integrate]
  ring

theorem quadratic (h : p.Follows dt) (i : I) :
    p.after i ^ 2 / 2 - p.sample .First i ^ 2 / 2 =
      integrate dt (fun s => p.sample s i * p.rate s i) +
        defect dt (p.rate .First i) (p.rate .Second i) (p.rate .Third i) := by
  obtain ⟨one, two, three⟩ := h i
  rw [integrate, three, two, one]
  simp only [advance, defect]
  ring

variable [Fintype I]

def residual : ℝ := ∑ i, defect dt (p.rate .First i) (p.rate .Second i) (p.rate .Third i)

theorem mass (h : p.Follows dt) :
    (∑ i, p.after i) - (∑ i, p.sample .First i) =
      integrate dt (fun s => ∑ i, p.rate s i) := by
  rw [← sum_sub_distrib]
  simp only [linear p dt h]
  exact integrate_sum dt p.rate

theorem balance (h : p.Follows dt) :
    (∑ i, p.after i ^ 2 / 2) - (∑ i, p.sample .First i ^ 2 / 2) =
      integrate dt (fun s => ∑ i, p.sample s i * p.rate s i) + p.residual dt := by
  rw [← sum_sub_distrib]
  simp only [quadratic p dt h, sum_add_distrib]
  exact congrArg (· + p.residual dt) (integrate_sum dt (fun s i => p.sample s i * p.rate s i))

end Step

open Aeneas Aeneas.Std Result WP

/-- Execute the three extracted row loops without an intervening projection,
as for the scalar. The committed slice may extend past the worker's slab.
The first stage is independent of the scratch contents. -/
theorem scalar_row (dt : ℝ) (base scratch : Slice ℝ) (r : Stage → Slice ℝ)
    (init : scratch.val.length ≤ base.val.length)
    (covers : ∀ s, scratch.val.length ≤ (r s).val.length) :
    ∃ one two out,
      Stage.update cp byte add sub mul div .First dt scratch base (r .First) = ok one ∧
      Stage.update cp byte add sub mul div .Second dt one base (r .Second) = ok two ∧
      Stage.update cp byte add sub mul div .Third dt two base (r .Third) = ok out ∧
      out.val.length = scratch.val.length ∧
      let step : Step (Fin scratch.val.length) := {
        sample := fun s i => match s with
          | .First => base.val[i.val]!
          | .Second => one.val[i.val]!
          | .Third => two.val[i.val]!
        rate := fun s i => (r s).val[i.val]!
        after := fun i => out.val[i.val]!
      }
      step.Follows dt := by
  obtain ⟨one, first, l₁, f₁⟩ := spec_imp_exists
    (update_spec .First dt scratch base (r .First) init (covers _))
  obtain ⟨two, second, l₂, f₂⟩ := spec_imp_exists
    (update_spec .Second dt one base (r .Second) (by omega) (by rw [l₁]; exact covers _))
  obtain ⟨out, third, l₃, f₃⟩ := spec_imp_exists
    (update_spec .Third dt two base (r .Third) (by omega) (by rw [l₂, l₁]; exact covers _))
  refine ⟨one, two, out, first, second, third, by omega, fun i => ?_⟩
  exact ⟨f₁ _ (by omega), f₂ _ (by omega), f₃ _ (by omega)⟩

end
end Navier.RK3Capture
