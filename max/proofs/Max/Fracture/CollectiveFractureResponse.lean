import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact centered responses of a fixed fracture mask at one free boundary coordinate. -/

namespace Max.CollectiveFracture

set_option autoImplicit false

/-- A rational constant or positive-stiffness quadratic on the full line. -/
inductive Response where
  | constant (lower : ℚ)
  | quadratic (stiffness center lower : ℚ) (stiffness_pos : 0 < stiffness)
  deriving DecidableEq

namespace Response

variable {F : Type*}

def stiffness : Response → ℚ
  | .constant _ => 0
  | .quadratic k _ _ _ => k

/-- A rational minimizing coordinate. For a constant, zero is a canonical choice. -/
def center : Response → ℚ
  | .constant _ => 0
  | .quadratic _ m _ _ => m

def lower : Response → ℚ
  | .constant c => c
  | .quadratic _ _ c _ => c

theorem stiffness_nonneg (q : Response) : 0 ≤ q.stiffness := by
  cases q with
  | constant => exact le_rfl
  | quadratic _ _ _ hk => exact hk.le

/-- The same centered formula computes on rational coordinates and has real semantics. -/
def eval [Field F] [CharZero F] (q : Response) (x : F) : F :=
  (q.stiffness : F) * (x - (q.center : F)) ^ 2 / 2 + (q.lower : F)

@[simp] theorem eval_constant [Field F] [CharZero F] (c : ℚ) (x : F) :
    (constant c).eval x = (c : F) := by
  simp [eval, stiffness, lower]

@[simp] theorem eval_quadratic [Field F] [CharZero F] (k m c : ℚ) (hk : 0 < k) (x : F) :
    (quadratic k m c hk).eval x = (k : F) * (x - (m : F)) ^ 2 / 2 + (c : F) := rfl

@[simp] theorem coe_eval (q : Response) (x : ℚ) :
    ((q.eval x : ℚ) : ℝ) = q.eval (x : ℝ) := by
  simp [eval]

@[simp] theorem eval_center (q : Response) :
    q.eval (q.center : ℝ) = (q.lower : ℝ) := by
  simp [eval]

theorem lower_le_eval (q : Response) (x : ℝ) : (q.lower : ℝ) ≤ q.eval x := by
  have hk : 0 ≤ (q.stiffness : ℝ) := by exact_mod_cast q.stiffness_nonneg
  unfold eval
  exact le_add_of_nonneg_left (div_nonneg (mul_nonneg hk (sq_nonneg _)) zero_le_two)

/-- When both stiffnesses are positive, the offset includes their weighted disagreement. -/
def add : Response → Response → Response
  | .constant c, .constant d => .constant (c + d)
  | .constant c, .quadratic l n d hl => .quadratic l n (c + d) hl
  | .quadratic k m c hk, .constant d => .quadratic k m (c + d) hk
  | .quadratic k m c hk, .quadratic l n d hl =>
    .quadratic (k + l) ((k * m + l * n) / (k + l))
      (c + d + k * l * (m - n) ^ 2 / (2 * (k + l))) (add_pos hk hl)

theorem eval_add (q r : Response) (x : ℝ) : (q.add r).eval x = q.eval x + r.eval x := by
  cases q with
  | constant c =>
    cases r <;> simp [add, add_left_comm]
  | quadratic k m c hk =>
    cases r with
    | constant d => simp [add, add_assoc]
    | quadratic l n d hl =>
      have hkl : (k : ℝ) + (l : ℝ) ≠ 0 := by exact_mod_cast (add_pos hk hl).ne'
      simp only [add, eval_quadratic, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_sub, Rat.cast_ofNat]
      field_simp [hkl]
      ring

/-- Add a positive parent spring and minimize over the child coordinate. -/
def retain (q : Response) (k : ℚ) (hk : 0 < k) : Response :=
  match q with
  | .constant c => .constant c
  | .quadratic l m c hl =>
    .quadratic (k * l / (k + l)) m c (div_pos (mul_pos hk hl) (add_pos hk hl))

@[simp] theorem retain_lower (q : Response) (k : ℚ) (hk : 0 < k) :
    (q.retain k hk).lower = q.lower := by
  cases q <;> rfl

@[simp] theorem retain_center (q : Response) (k : ℚ) (hk : 0 < k) :
    (q.retain k hk).center = q.center := by
  cases q <;> rfl

/-- The minimizing child coordinate for a given parent coordinate and positive spring. -/
def retainArgmin [Field F] [CharZero F] (q : Response) (k : ℚ) (_positive : 0 < k) (x : F) : F :=
  match q with
  | .constant _ => x
  | .quadratic l m _ _ =>
    ((k : F) * x + (l : F) * (m : F)) / ((k : F) + (l : F))

@[simp] theorem coe_retainArgmin (q : Response) (k : ℚ) (hk : 0 < k) (x : ℚ) :
    ((q.retainArgmin k hk x : ℚ) : ℝ) = q.retainArgmin k hk (x : ℝ) := by
  cases q <;> simp [retainArgmin]

theorem retain_complete_square (q : Response) (k : ℚ) (hk : 0 < k) (x y : ℝ) :
    q.eval y + (k : ℝ) * (x - y) ^ 2 / 2 =
      (q.retain k hk).eval x + ((k : ℝ) + (q.stiffness : ℝ)) *
        (y - q.retainArgmin k hk x) ^ 2 / 2 := by
  cases q with
  | constant c =>
    simp only [retain, eval_constant, stiffness, Rat.cast_zero, add_zero, retainArgmin]
    ring
  | quadratic l m c hl =>
    have hkl : (k : ℝ) + (l : ℝ) ≠ 0 := by exact_mod_cast (add_pos hk hl).ne'
    simp only [retain, eval_quadratic, stiffness, retainArgmin, Rat.cast_div, Rat.cast_mul,
      Rat.cast_add]
    field_simp [hkl]
    ring

theorem retain_le (q : Response) (k : ℚ) (hk : 0 < k) (x y : ℝ) :
    (q.retain k hk).eval x ≤ q.eval y + (k : ℝ) * (x - y) ^ 2 / 2 := by
  rw [q.retain_complete_square k hk x y]
  have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk.le
  have hl : 0 ≤ (q.stiffness : ℝ) := by exact_mod_cast q.stiffness_nonneg
  exact le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (add_nonneg hk' hl) (sq_nonneg _)) zero_le_two)

theorem retain_attained (q : Response) (k : ℚ) (hk : 0 < k) (x : ℝ) :
    (q.retain k hk).eval x =
      q.eval (q.retainArgmin k hk x) + (k : ℝ) * (x - q.retainArgmin k hk x) ^ 2 / 2 := by
  simpa using (q.retain_complete_square k hk x (q.retainArgmin k hk x)).symm

example :
    let q := (quadratic 2 (-1) 0 (by decide)).add (quadratic 2 1 0 (by decide))
    q.stiffness = 4 ∧ q.center = 0 ∧ q.lower = 2 ∧
      q.retainArgmin 4 (by decide) (2 : ℚ) = 1 ∧ (q.retain 4 (by decide)).eval (2 : ℚ) = 6 := by
  decide +kernel

example :
    ((constant 3).retain 7 (by decide)) = constant 3 ∧
      (constant 3).retainArgmin 7 (by decide) (11 : ℚ) = 11 := by
  decide +kernel

end Response

end Max.CollectiveFracture
