import Navier.HangingFaceFluxSource.RangeKernel.Expr

/-!
# The RT₀ repair arithmetic as range expressions

Inputs: target faces 0 to 19 and candidate faces 20 to 39, face `face` of cell `cell` at
`4 * cell + face`, cells in the order coarse, lower left, lower right, upper right, upper left, and
faces in the order west, east, south, north. Input 40 is the witness amplitude and input 41 the
factor. The flat expressions follow `src/cartesian/rt0_repair.rs` term by term. The shared forms
compute each face difference once, as `face_difference` does, and are the forms that
`RT0RepairBinding` binds to the extraction. Every theorem in this module is about the model.
-/

namespace Navier.HangingFaceFluxSource.RangeKernel.RT0

def i32 : Box := .signed 32
def u16 : Box := .unsigned 16
def i64 : Box := .signed 64
def i128 : Box := .signed 128

/-- Input boxes: the factor is a `u16` word and every other input an `i32` word. -/
def env (i : ℕ) : Box := if i = 41 then u16 else i32

/-- `face_difference` on one face, taken in `i128`. -/
def diff (cell face : ℕ) : Expr := .var (4 * cell + face) - .var (20 + 4 * cell + face)

/-- `segment_form`. -/
def segment (first last : Expr) : Expr := first * first + first * last + last * last

/-- `cell_form` over face differences `d`. -/
def cellFormOf (d : ℕ → ℕ → Expr) (cell : ℕ) : Expr :=
  segment (d cell 0) (d cell 1) + segment (d cell 2) (d cell 3)

/-- `mismatch_numerator` over cell forms `form`. -/
def mismatchOf (form : ℕ → Expr) : Expr :=
  .const 4 * form 0 + form 1 + form 2 + form 3 + form 4

def amplitude : Expr := .var 40

def factor : Expr := .var 41

/-- The pairing of `dual_numerator` over face differences `d`. -/
def pairingOf (d : ℕ → ℕ → Expr) : Expr :=
  .const 4 * (d 0 0 + .const 2 * d 0 1)
    + .const 3 * (d 1 0 + d 1 1)
    + (.const 2 * d 2 0 + d 2 1)
    + (.const 2 * d 3 0 + d 3 1)
    + .const 3 * (d 4 0 + d 4 1)

/-- `dual_numerator` over face differences `d`. -/
def dualOf (d : ℕ → ℕ → Expr) : Expr :=
  amplitude * pairingOf d - .const 12 * amplitude * amplitude

/-- `mismatch_numerator`. -/
def mismatch : Expr := mismatchOf (cellFormOf diff)

/-- `dual_numerator`. -/
def dual : Expr := dualOf diff

/-- Left side of the relative test. -/
def testLeft : Expr := mismatch * (.const 256 * .const 256)

/-- Right side of the relative test. -/
def testRight : Expr := factor * factor * .pos dual

/-! ## Shared forms -/

/-- The input that holds a shared face difference. -/
def slot (cell face : ℕ) : ℕ := 100 + 4 * cell + face

def slotted (cell face : ℕ) : Expr := .var (slot cell face)

/-- The four face differences of one cell, computed once in the order west, east, south, north,
then `body`. -/
def shareCell (cell : ℕ) (body : Expr) : Expr :=
  .share (slot cell 0) (diff cell 0) <| .share (slot cell 1) (diff cell 1) <|
    .share (slot cell 2) (diff cell 2) <| .share (slot cell 3) (diff cell 3) body

/-- `mismatch_numerator` with each cell's differences computed once. -/
def mismatchShared : Expr := mismatchOf fun cell => shareCell cell (cellFormOf slotted cell)

/-- `dual_numerator` with the differences of all five cells computed first. -/
def dualShared : Expr :=
  shareCell 0 <| shareCell 1 <| shareCell 2 <| shareCell 3 <| shareCell 4 <| dualOf slotted

theorem eval_mismatchShared (ρ : ℕ → ℤ) : eval ρ mismatchShared = eval ρ mismatch := rfl

theorem eval_dualShared (ρ : ℕ → ℤ) : eval ρ dualShared = eval ρ dual := rfl

/-! ## Decided ranges -/

theorem mismatch_fits : fits i128 env mismatch = true := by decide +kernel

theorem dual_fits : fits i128 env dual = true := by decide +kernel

theorem test_fits : fits i128 env testLeft = true ∧ fits i128 env testRight = true := by
  decide +kernel

/-- The shared mismatch form fits `i128`. -/
theorem mismatchShared_fits : fits i128 env mismatchShared = true := by decide +kernel

/-- The shared dual form fits `i128`, including the south and north differences, which it
computes and the pairing does not read. -/
theorem dualShared_fits : fits i128 env dualShared = true := by decide +kernel

/-- The source comment as an interval fact: the interval of `mismatch` ends below `2 ^ 70`. -/
theorem mismatch_hi : (bound env mismatch).hi < 2 ^ 70 := by decide +kernel

/-- The source comment as an interval fact: the interval of the clamped dual numerator ends
below `2 ^ 69`. -/
theorem lower_hi : (bound env (.pos dual)).hi < 2 ^ 69 := by decide +kernel

/-- The interval of `dual` lies within `2 ^ 69` of zero. -/
theorem dual_within : (bound env dual).within ⟨-2 ^ 69, 2 ^ 69⟩ = true := by decide +kernel

/-- In the model, no `i128` step of either side of the relative test fails on inputs in their
boxes, and the checked value of each side is its value. -/
theorem relative_test_exact {ρ : ℕ → ℤ} (hρ : ∀ i, (env i).Mem (ρ i)) :
    run i128 ρ testLeft = some (eval ρ testLeft) ∧
      run i128 ρ testRight = some (eval ρ testRight) :=
  ⟨run_eq_eval hρ _ test_fits.1, run_eq_eval hρ _ test_fits.2⟩

/-! ## Controls -/

/-- Interval reasoning alone does not give the sign that the `u128` cast needs. -/
theorem mismatch_lo_neg : (bound env mismatch).lo < 0 := by decide +kernel

theorem eval_segment_nonneg (ρ : ℕ → ℤ) (f l : Expr) : 0 ≤ eval ρ (segment f l) := by
  change 0 ≤ eval ρ f * eval ρ f + eval ρ f * eval ρ l + eval ρ l * eval ρ l
  nlinarith [sq_nonneg (eval ρ f + eval ρ l), sq_nonneg (eval ρ f), sq_nonneg (eval ρ l)]

theorem eval_cellForm_nonneg (ρ : ℕ → ℤ) (d : ℕ → ℕ → Expr) (cell : ℕ) :
    0 ≤ eval ρ (cellFormOf d cell) :=
  add_nonneg (eval_segment_nonneg ρ _ _) (eval_segment_nonneg ρ _ _)

/-- The mismatch is nonnegative for every assignment of inputs. The proof is algebraic, by the
sum of squares form of each segment, not by intervals. -/
theorem eval_mismatch_nonneg (ρ : ℕ → ℤ) : 0 ≤ eval ρ mismatch := by
  change 0 ≤ 4 * eval ρ (cellFormOf diff 0) + eval ρ (cellFormOf diff 1) +
    eval ρ (cellFormOf diff 2) + eval ρ (cellFormOf diff 3) + eval ρ (cellFormOf diff 4)
  have h0 := eval_cellForm_nonneg ρ diff 0
  have h1 := eval_cellForm_nonneg ρ diff 1
  have h2 := eval_cellForm_nonneg ρ diff 2
  have h3 := eval_cellForm_nonneg ρ diff 3
  have h4 := eval_cellForm_nonneg ρ diff 4
  linarith

/-- Target faces at the top of `i32`, candidate faces at the bottom, and zero elsewhere. -/
def extreme (i : ℕ) : ℤ := if i < 20 then 2 ^ 31 - 1 else if i < 40 then -2 ^ 31 else 0

theorem extreme_mem (i : ℕ) : (env i).Mem (extreme i) := by
  unfold env extreme
  split_ifs <;> first | decide | (exfalso; omega)

/-- Checked evaluation of `mismatch` in the `i64` word fails on the extreme inputs, which lie in
their boxes by `extreme_mem`. -/
theorem mismatch_overflows_i64 : run i64 extreme mismatch = none := by decide +kernel

/-- Checked evaluation of the shared form in the `i64` word fails on the same inputs. -/
theorem mismatchShared_overflows_i64 : run i64 extreme mismatchShared = none := by
  decide +kernel

end Navier.HangingFaceFluxSource.RangeKernel.RT0
