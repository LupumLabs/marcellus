import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDoubling
import Mathlib.Data.Set.Card

/-! # Two endpoint comparisons pay for the full intermediate annulus

The normalization points can differ between the two circles. Both
values are compared only to values of the same function. Any nonzero
constant multiplier leaves the estimates unchanged.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionProjective

open RayPruneSectionHoles RayPruneSectionDoubling Set

set_option autoImplicit false
noncomputable section

variable {f : ℂ → ℂ} {r R : ℝ} {d : ℕ} {T : Set ℂ}

def Test (f : ℂ → ℂ) (r R : ℝ) (d : ℕ) :=
  ∃ y : ℂ, ‖y‖ = r ∧ f y ≠ 0 ∧ ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ 2^d * ‖f y‖

structure Moderate (f : ℂ → ℂ) (r R : ℝ) (d : ℕ) : Prop where
  pos : 0 < r
  le : r ≤ R
  smooth : DifferentiableOn ℂ f (ringSet r R)
  inner : Test f (r/8) (r/16) d
  outer : Test f (8*R) (16*R) d

theorem rescale {a : ℂ} (ne : a ≠ 0) (h : Test f r R d) :
    Test (fun z => a * f z) r R d := by
  obtain ⟨y,eq,nz,cap⟩ := h
  refine ⟨y,eq,mul_ne_zero ne nz,fun z hz => ?_⟩
  rw [norm_mul,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cap z hz) (norm_nonneg _)

theorem strict (d : ℕ) : (2:ℝ)^d < (25/18)^(3*d+1) := by
  rw [pow_succ,pow_mul]
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right (by positivity) (by norm_num :
    (1:ℝ) < 25/18)) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ (25/18)^3) _) (by norm_num))

theorem incompatible (h : Test f r R d) : ¬ Surge f r R (3*d+1) := by
  obtain ⟨y,eq,live,cap⟩ := h
  rintro ⟨z,hz,gt⟩
  exact (mul_lt_mul_of_pos_right (strict d) (norm_pos_iff.mpr live)).not_ge
    ((gt y eq).trans (cap z hz))

theorem count (h : Moderate f r R d) (inside : ∀ z ∈ T, ‖z‖ ∈ Icc r R)
    (root : ∀ z ∈ T, f z = 0) : T.encard < ↑(2*(3*d+1) : ℕ) := by
  by_contra! big
  obtain ⟨U,sub,eq⟩ := exists_subset_encard_eq big
  have fin := finite_of_encard_eq_coe eq
  rw [fin.encard_eq_coe_toFinset_card,ENat.coe_inj] at eq
  have high := growth eq h.pos h.le h.smooth
    (fun z hz => inside z (sub (fin.mem_toFinset.mp hz)))
    (fun z hz => root z (sub (fin.mem_toFinset.mp hz)))
  exact high.elim (incompatible h.inner) (incompatible h.outer)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionProjective
