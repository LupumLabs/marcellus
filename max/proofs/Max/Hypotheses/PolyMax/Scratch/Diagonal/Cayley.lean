import Max.Hypotheses.PolyMax.Scratch.Diagonal.Cauchy

/-! # Adaptive approximation of the mixed denominator

Each positive shift removes one separated term from the Cauchy kernel.
The remainder is exactly the same kernel times one multiplier on each
side. Shifts may be repeated or chosen at different scales, and hitting
a sampled radius once already makes its whole row and column exact.

The residual formula for the physical secant slope includes all powers
of the radii. No division by the difference of two radii occurs.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Cayley

open Separation
set_option autoImplicit false
noncomputable section

def ratio (a r : ℝ) := (r-a)/(r+a)

def remainder : List ℝ → ℝ → ℝ
  | [],_ => 1
  | a :: L,r => ratio a r * remainder L r

def approx : List ℝ → ℝ → ℝ → ℝ
  | [],_,_ => 0
  | a :: L,r,s => 2*a/(r+a) * (1/(s+a)) + (ratio a r * ratio a s) * approx L r s

def positive (L : List ℝ) := ∀ a ∈ L, 0 < a

variable {a r s : ℝ} {L : List ℝ}

theorem one (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) :
    1/(r+s) = 2*a/(r+a) * (1/(s+a)) + ratio a r * ratio a s * (1/(r+s)) := by
  unfold ratio
  field_simp
  ring

theorem error (h : positive L) (hr : 0 < r) (hs : 0 < s) :
    1/(r+s) - approx L r s = remainder L r * remainder L s * (1/(r+s)) := by
  induction L with
  | nil => simp [approx,remainder]
  | cons a L ih =>
    have ha := h a (List.mem_cons_self ..)
    have e := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [approx,remainder,remainder]
    linear_combination one ha hr hs + (ratio a r * ratio a s) * e

theorem size (L : List ℝ) : Fits L.length (approx L) := by
  induction L with
  | nil => exact Separation.zero
  | cons a L ih =>
    have t := simple (fun r => 2*a/(r+a)) (fun s => 1/(s+a))
    have b := mul (simple (ratio a) (ratio a)) ih
    rw [one_mul] at b
    rw [List.length_cons,Nat.add_comm]
    exact add t b

theorem ratio_lt (ha : 0 < a) (hr : 0 < r) : |ratio a r| < 1 := by
  rw [ratio,abs_div,abs_of_pos (add_pos hr ha),div_lt_iff₀ (add_pos hr ha),one_mul]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem bounded (h : positive L) (hr : 0 < r) : |remainder L r| ≤ 1 := by
  induction L with
  | nil => simp [remainder]
  | cons a L ih =>
    rw [remainder,abs_mul]
    exact mul_le_one₀ (ratio_lt (h a (List.mem_cons_self ..)) hr).le
      (abs_nonneg _) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem exact_row (mem : r ∈ L) : remainder L r = 0 := by
  induction L with
  | nil => simp at mem
  | cons a L ih =>
    rw [remainder]
    rcases List.mem_cons.mp mem with eq | h
    · subst a
      simp [ratio]
    rw [ih h,mul_zero]

theorem repeat_shift (a r : ℝ) (d : ℕ) :
    remainder (List.replicate d a) r = ratio a r ^ d := by
  induction d with
  | zero => simp [remainder]
  | succ d ih => rw [List.replicate_succ,remainder,ih,pow_succ']

def coefficient (L : List ℝ) (r s : ℝ) :=
  1/(2*r^2) * (1/s^2) * (1/r + 1/s - approx L r s)

theorem coefficient_size (L : List ℝ) : Fits (2+L.length) (coefficient L) := by
  have t := sub (add (left (fun r : ℝ => 1/r)) (right (fun s : ℝ => 1/s))) (size L)
  have le := mul (simple (fun r => 1/(2*r^2)) (fun s => 1/s^2)) t
  rw [one_mul] at le
  exact le

theorem coefficient_error (h : positive L) (hr : 0 < r) (hs : 0 < s) :
    coefficient L r s - Secant.slope r s =
      remainder L r * remainder L s / (2*r^2*s^2*(r+s)) := by
  have e := error h hr hs
  have i := Cauchy.isolate hr hs
  unfold coefficient
  rw [show 1/r + 1/s - approx L r s =
      2*r^2*s^2*Secant.slope r s + remainder L r * remainder L s * (1/(r+s))
        by linarith]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Cayley
