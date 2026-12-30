import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic

/-! # Polynomials of bounded degree in two blocks

Only the functions on the real points are needed. Use products of finite
dimensional spaces of affine functions, including the constants in each
block so both bounds are inclusive.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set Filter
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {α β ι : Type}

abbrev Point (α β : Type) := (α → ℝ) × (β → ℝ)
abbrev Form (α β : Type) := Point α β → ℝ
abbrev Degree := ℕ × ℕ

def linear {Z : Type} (x : ι → Z → ℝ) : Submodule ℝ (Z → ℝ) :=
  1 ⊔ Submodule.span ℝ (range x)

def left (i : α) (z : Point α β) := z.1 i
def right (i : β) (z : Point α β) := z.2 i

def level (α β : Type) (d : Degree) : Submodule ℝ (Form α β) :=
  linear left ^ d.1 * linear right ^ d.2

theorem linear_one {Z : Type} (x : ι → Z → ℝ) : (1 : Z → ℝ) ∈ linear x :=
  Submodule.one_le.mp le_sup_left

theorem linear_base {Z : Type} (x : ι → Z → ℝ) (i : ι) : x i ∈ linear x :=
  (le_sup_right : Submodule.span ℝ (range x) ≤ linear x)
    (Submodule.subset_span (mem_range_self i))

theorem linear_fg {Z : Type} [Finite ι] (x : ι → Z → ℝ) : (linear x).FG :=
  (by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _
    : (1 : Submodule ℝ (Z → ℝ)).FG).sup (Submodule.fg_span (finite_range x))

instance [Finite α] [Finite β] (d : Degree) : Module.Finite ℝ (level α β d) :=
  Module.Finite.of_fg (((linear_fg left).pow _).mul ((linear_fg right).pow _))

variable {a b : Degree} {f g : Form α β}

theorem one (d : Degree) : (1 : Form α β) ∈ level α β d := by
  unfold level
  simpa only [one_pow,one_mul] using Submodule.mul_mem_mul
    ((linear (@left α β)).pow_mem_pow (linear_one _) d.1)
    ((linear (@right α β)).pow_mem_pow (linear_one _) d.2)

theorem constant (c : ℝ) (d : Degree) : (fun _ : Point α β => c) ∈ level α β d := by
  have eq : (fun _ : Point α β => c) = c • (1 : Form α β) := by ext; simp
  rw [eq]
  exact (level α β d).smul_mem _ (one d)

theorem add (a b : Degree) : level α β (a+b) = level α β a * level α β b := by
  simp only [level,Prod.fst_add,Prod.snd_add,pow_add]
  ac_rfl

theorem mul (hf : f ∈ level α β a) (hg : g ∈ level α β b) :
    f * g ∈ level α β (a+b) := by
  rw [add]
  exact Submodule.mul_mem_mul hf hg

theorem mono (h : a ≤ b) : level α β a ≤ level α β b := by
  have eq : a + (b-a) = b := Prod.ext (Nat.add_sub_of_le h.1) (Nat.add_sub_of_le h.2)
  intro f hf
  simpa only [mul_one,eq] using mul hf (one (b-a))

theorem pow (hf : f ∈ level α β a) (n : ℕ) : f^n ∈ level α β (n • a) := by
  induction n with
  | zero => rw [pow_zero]; exact one _
  | succ n ih => rw [pow_succ,succ_nsmul]; exact mul ih hf

@[simp] theorem l1 : level α β (1,0) = linear left := by simp [level]
@[simp] theorem r1 : level α β (0,1) = linear right := by simp [level]
@[simp] theorem zero : level α β (0,0) = 1 := by simp [level]

theorem left_mem (i : α) : (left i : Form α β) ∈ level α β (1,0) := by
  rw [l1]
  exact linear_base _ _

theorem right_mem (i : β) : (right i : Form α β) ∈ level α β (0,1) := by
  rw [r1]
  exact linear_base _ _

end
end Max.Hypotheses.PolyMax.Bidegree
