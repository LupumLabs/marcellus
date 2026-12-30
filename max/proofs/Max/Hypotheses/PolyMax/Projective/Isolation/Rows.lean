import Max.Hypotheses.PolyMax.Projective.Isolation.Basic

/-! # Frozen tests and moving denominators

The time derivative of the weights introduces one moving denominator.
Only three partial-fraction identities are needed to handle these rows,
including the case of a node at zero.
-/

namespace Max.Hypotheses.PolyMax.Projective.Isolation

open Finset Filter Topology
open scoped Classical ContDiff

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {ι : Type*} {y v : ι → ℂ} {p : ι → ℕ}

def move (y : ι → ℂ) (p : ι → ℕ) (v : ι → ℂ) (t : ℝ) (i : ι) : ℂ :=
  y i - (t : ℂ)^p i * v i

theorem move_zero (pos : ∀ i, 0 < p i) (y v : ι → ℂ) : move y p v 0 = y := by
  funext i
  simp [move,zero_pow (pos i).ne']

def ratio (x : ℝ) (y : ι → ℂ) (p : ι → ℕ) (v : ι → ℂ) (h : ι) (t : ℝ) :=
  form x (y h) / form x (move y p v t h)

def kernel (x : ℝ) (u : ℂ) (m : ℕ) := ((x : ℂ) / form x u)^m / form x u

def common (d : Fin n → ℝ) (y : ι → ℂ) (W : Fin n → ℝ → ℂ)
    (i : ι) (m : ℕ) (t : ℝ) :=
  ∑ j, kernel (d j) (y i) m * W j t

def turned (d : Fin n → ℝ) (y : ι → ℂ) (p : ι → ℕ) (v : ι → ℂ)
    (W : Fin n → ℝ → ℂ) (i : ι) (m : ℕ) (h : ι) (t : ℝ) :=
  ∑ j, kernel (d j) (y i) m * W j t * ratio (d j) y p v h t

section Algebra

variable {x : ℝ} {u b z : ℂ}

private lemma same_factor (m : ℕ) (w : ℂ) (off : form x u ≠ 0)
    (active : form x (u-z) ≠ 0) :
    kernel x u m * w * (form x u / form x (u-z)) - kernel x u m * w =
    z * (kernel x u (m+1) * w * (form x u / form x (u-z))) := by
  unfold kernel
  rw [pow_succ]
  field_simp
  simp only [form]
  ring

private lemma first_factor (w : ℂ) (off : form x u ≠ 0)
    (hb : form x b ≠ 0) (active : form x (b-z) ≠ 0) :
    (b-u) * (kernel x u 0 * w * (form x b / form x (b-z)) - kernel x u 0 * w) =
    z * (kernel x u 0 * w * (form x b / form x (b-z)) -
      kernel x b 0 * w * (form x b / form x (b-z))) := by
  simp only [kernel,pow_zero]
  field_simp
  simp only [form]
  ring

private lemma next_factor (m : ℕ) (w : ℂ) (off : form x u ≠ 0)
    (active : form x (b-z) ≠ 0) :
    (b-u) * (kernel x u (m+1) * w * (form x b / form x (b-z)) - kernel x u (m+1) * w) =
    z * (kernel x u (m+1) * w * (form x b / form x (b-z))) -
      (kernel x u m * w * (form x b / form x (b-z)) - kernel x u m * w) := by
  unfold kernel
  rw [pow_succ]
  field_simp
  simp only [form]
  ring

end Algebra

variable {d : Fin n → ℝ} {W : Fin n → ℝ → ℂ}

theorem turned_same (off : ∀ i j, form (d j) (y i) ≠ 0)
    {t : ℝ} (active : ∀ i j, form (d j) (move y p v t i) ≠ 0)
    {i h : ι} (same : y i = y h) (m : ℕ) :
    turned d y p v W i m h t - common d y W i m t =
      ((t : ℂ)^p h * v h) * turned d y p v W i (m+1) h t := by
  rw [turned,common,turned,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [same]
  exact same_factor m (W j t) (off h j) (active h j)

theorem turned_first (off : ∀ i j, form (d j) (y i) ≠ 0)
    {t : ℝ} (active : ∀ i j, form (d j) (move y p v t i) ≠ 0) (i h : ι) :
    (y h - y i) * (turned d y p v W i 0 h t - common d y W i 0 t) =
      ((t : ℂ)^p h * v h) * (turned d y p v W i 0 h t - turned d y p v W h 0 h t) := by
  simp only [turned,common,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun j _ => first_factor (W j t) (off i j) (off h j) (active h j)

theorem turned_next (off : ∀ i j, form (d j) (y i) ≠ 0)
    {t : ℝ} (active : ∀ i j, form (d j) (move y p v t i) ≠ 0) (i h : ι) (m : ℕ) :
    (y h - y i) * (turned d y p v W i (m+1) h t - common d y W i (m+1) t) =
      ((t : ℂ)^p h * v h) * turned d y p v W i (m+1) h t -
        (turned d y p v W i m h t - common d y W i m t) := by
  simp only [turned,common,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun j _ => next_factor m (W j t) (off i j) (active h j)

theorem turned_row (off : ∀ i j, form (d j) (y i) ≠ 0)
    {i h : ι} (same : y i = y h) (t : ℝ) :
    turned d y p v W i 0 h t = ∑ j, W j t / form (d j) (move y p v t h) := by
  refine sum_congr rfl fun j _ => ?_
  simp only [kernel,pow_zero,same,ratio,div_eq_mul_inv]
  rw [show ∀ A B C : ℂ, 1 * A⁻¹ * B * (A * C) = (A⁻¹ * A) * (B * C)
    from fun _ _ _ => by ring,inv_mul_cancel₀ (off h j),one_mul]

end
end Max.Hypotheses.PolyMax.Projective.Isolation
