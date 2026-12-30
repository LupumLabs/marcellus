import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-! # Ordered complex factors for full inverse-power moments -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n b : ℕ} {d w : Fin n → ℝ} {y : Fin b → ℂ} {u v : ℂ}

/-- Coordinates normalized at the first node, so d is a real offset. -/
def form (d : ℝ) (u : ℂ) := 1 + d * u

@[simp] theorem conj_form (d : ℝ) (u : ℂ) : conj (form d u) = form d (conj u) := by
  simp [form]

def NoPole (d : Fin n → ℝ) (y : Fin b → ℂ) : Prop :=
  ∀ i j, form (d j) (y i) ≠ 0

def factor (d r : ℝ) (u : ℂ) := (‖form d u‖^2) ^ (-r/2 : ℝ)

def weights (d c : Fin n → ℝ) (r : Fin b → ℝ) (y : Fin b → ℂ) (j : Fin n) :=
  c j * ∏ i, factor (d j) (r i) (y i)

def row (d w : Fin n → ℝ) (u : ℂ) := ∑ j, (w j : ℂ) / form (d j) u

def system (d c : Fin n → ℝ) (r : Fin b → ℝ) (y : Fin b → ℂ) (i : Fin b) :=
  row d (weights d c r y) (y i)

/-- Divided difference of a row with the weights held fixed. -/
def cross (d w : Fin n → ℝ) (u v : ℂ) :=
  ∑ j, -((w j : ℂ) * d j) / (form (d j) u * form (d j) v)

theorem factor_eq (d r : ℝ) (u : ℂ) : factor d r u = ‖form d u‖ ^ (-r) := by
  unfold factor
  rw [← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num
  ring_nf

theorem cross_sub (hu : ∀ j, form (d j) u ≠ 0) (hv : ∀ j, form (d j) v ≠ 0) :
    (u-v) * cross d w u v = row d w u - row d w v := by
  simp only [cross,row,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  field_simp [hu j,hv j]
  simp only [form]
  ring

theorem cross_zero (hu : ∀ j, form (d j) u ≠ 0) (hv : ∀ j, form (d j) v ≠ 0)
    (ru : row d w u = 0) (rv : row d w v = 0) (ne : u ≠ v) :
    cross d w u v = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ne)
  rw [cross_sub hu hv,ru,rv,sub_zero]

@[simp] theorem conj_row (d w : Fin n → ℝ) (u : ℂ) : conj (row d w u) = row d w (conj u) := by
  simp [row]

@[simp] theorem conj_cross (d w : Fin n → ℝ) (u v : ℂ) :
    conj (cross d w u v) = cross d w (conj u) (conj v) := by
  simp [cross]

theorem NoPole.conj_right (hn : NoPole d y) (i : Fin b) (j : Fin n) :
    form (d j) (conj (y i)) ≠ 0 := by
  rw [← conj_form]
  exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (hn i j)

end
end Max.Hypotheses.PolyMax.Projective
