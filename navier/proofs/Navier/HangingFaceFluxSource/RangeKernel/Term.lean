import Navier.HangingFaceFluxSource.RangeKernel.Expr

/-!
# Range terms with shifts and quadratic forms

`Term` is `Expr` with two more nodes. `shl a j` is the Rust left shift `a << s`, with the shift
amount read from input `j`. `form minus a b` is `a * a + a * b + b * b`, or `a * a - a * b + b * b`
when `minus`, evaluated in five checked steps: `a * a`, `a * b`, their sum or difference, `b * b`
and the final sum. For the sum form these are the steps of `leaf.segment_form` in
`RT0Repair.Generated` (`Term.segment_form_eq_exec` in `RangeKernel.FormBinding`).

`run` and `fits` check against the signed word of `bits` bits, `Box.signed bits`, the word of the
Aeneas signed types. `run` refuses a shift whose amount is not a natural number below `bits`
(`AmountOk`), and a shift whose value leaves the word. It compares the amount with `bits` before
it computes a power, and `fits` checks that the amount box is ordered and its upper end is below
`bits` before it computes a power (`Term.Controls.shl_huge_amount_control`). In the Aeneas
model a shift by a natural amount below the width returns `ok` (`shiftLeft_ok` in
`RangeKernel.TermChecked`), with the high bits dropped when the value leaves the word
(`Term.Controls.shl_overflow_control` in `RangeKernel.TermControls`), so the value check is an
obligation the checker adds.

`bound` of a form uses the square of a box (`Box.sq`, which keeps the information that both
factors are one value) and the lower end zero, valid because
`4 (a * a + a * b + b * b) = (2 a + b) ^ 2 + 3 b ^ 2` (`formValue_nonneg`). The box product
of the same expression has a negative lower end (`Term.Controls.form_box_control` in
`RangeKernel.TermControls`).

The soundness theorems are those of `Expr`: `Term.eval_mem_bound`, `Term.run_mem`,
`Term.fits_within` and `Term.run_eq_eval`. `Term.ofExpr` embeds `Expr` with the same value and
interval, and with the checked value and fit of `Expr` in `Box.signed bits` (`Term.eval_ofExpr`,
`Term.bound_ofExpr`, `Term.run_ofExpr`, `Term.fits_ofExpr`). The recursive definitions are
`noncomputable`, as in `RangeKernel.Expr`.
-/

namespace Navier.HangingFaceFluxSource.RangeKernel

namespace Box

/-- The interval of `x * x` for `x` in `a`. Its lower end is zero when `a` contains zero. -/
def sq (a : Box) : Box :=
  ⟨if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min (a.lo * a.lo) (a.hi * a.hi),
    max (a.lo * a.lo) (a.hi * a.hi)⟩

theorem sq_mem {a : Box} {x : ℤ} (hx : a.Mem x) : a.sq.Mem (x * x) := by
  obtain ⟨lower, upper⟩ := hx
  constructor
  · simp only [sq]
    split_ifs with straddles
    · exact mul_self_nonneg x
    · rcases le_or_gt a.lo 0 with nonpositive | positive
      · have negative : a.hi < 0 := by
          by_contra h
          exact straddles ⟨nonpositive, le_of_not_gt h⟩
        exact min_le_of_right_le (by nlinarith)
      · exact min_le_of_left_le (by nlinarith)
  · simp only [sq]
    rcases le_total 0 x with nonnegative | nonpositive
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)

/-- The interval of `2 ^ k.toNat` for `k` in `a`. -/
def pow2 (a : Box) : Box := ⟨2 ^ a.lo.toNat, 2 ^ a.hi.toNat⟩

theorem pow2_mem {a : Box} {k : ℤ} (hk : a.Mem k) : a.pow2.Mem (2 ^ k.toNat) :=
  ⟨pow_le_pow_right₀ (by norm_num) (Int.toNat_le_toNat hk.1),
    pow_le_pow_right₀ (by norm_num) (Int.toNat_le_toNat hk.2)⟩

end Box

/-- `x * x + x * y + y * y`, or `x * x - x * y + y * y` when `minus`, grouped from the left. -/
def formValue (minus : Bool) (x y : ℤ) : ℤ :=
  (if minus then x * x - x * y else x * x + x * y) + y * y

/-- Both forms are nonnegative: four times either is `(2 x ± y) ^ 2 + 3 y ^ 2`. -/
theorem formValue_nonneg (minus : Bool) (x y : ℤ) : 0 ≤ formValue minus x y := by
  cases minus
  · change 0 ≤ (x * x + x * y) + y * y
    nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
  · change 0 ≤ (x * x - x * y) + y * y
    nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]

/-- The interval of the first sum or difference of a form. -/
def partialBox (minus : Bool) (a b : Box) : Box :=
  if minus then a.sq.sub (a.mul b) else a.sq.add (a.mul b)

/-- The interval of a form: the box of its steps, with the lower end raised to zero. -/
def formBox (minus : Bool) (a b : Box) : Box :=
  ⟨max 0 ((partialBox minus a b).add b.sq).lo, ((partialBox minus a b).add b.sq).hi⟩

theorem partial_mem {minus : Bool} {a b : Box} {x y : ℤ} (hx : a.Mem x) (hy : b.Mem y) :
    (partialBox minus a b).Mem (if minus then x * x - x * y else x * x + x * y) := by
  cases minus
  · exact Box.add_mem (Box.sq_mem hx) (Box.mul_mem hx hy)
  · exact Box.sub_mem (Box.sq_mem hx) (Box.mul_mem hx hy)

theorem formValue_mem {minus : Bool} {a b : Box} {x y : ℤ} (hx : a.Mem x) (hy : b.Mem y) :
    (formBox minus a b).Mem (formValue minus x y) := by
  have steps := Box.add_mem (partial_mem (minus := minus) hx hy) (Box.sq_mem hy)
  exact ⟨max_le (formValue_nonneg minus x y) steps.1, steps.2⟩

/-- A shift amount `k` is a natural number below the width `bits`. -/
def AmountOk (bits : ℕ) (k : ℤ) : Prop := 0 ≤ k ∧ k < bits

instance (bits : ℕ) (k : ℤ) : Decidable (AmountOk bits k) := by
  unfold AmountOk
  infer_instance

/-- `Expr` with a left shift and the two quadratic forms. `shl a j` shifts `a` left by the
amount in input `j`. -/
inductive Term
  | const (n : ℤ)
  | var (i : ℕ)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  | pos (a : Term)
  | share (n : ℕ) (a body : Term)
  | shl (a : Term) (amount : ℕ)
  | form (minus : Bool) (a b : Term)

namespace Term

instance : Add Term := ⟨Term.add⟩
instance : Sub Term := ⟨Term.sub⟩
instance : Mul Term := ⟨Term.mul⟩

theorem add_def (a b : Term) : a + b = .add a b := rfl
theorem sub_def (a b : Term) : a - b = .sub a b := rfl
theorem mul_def (a b : Term) : a * b = .mul a b := rfl

/-- The mathematical value. A shift multiplies by `2 ^ (ρ j).toNat`. -/
noncomputable def eval (ρ : ℕ → ℤ) : Term → ℤ
  | .const n => n
  | .var i => ρ i
  | .add a b => eval ρ a + eval ρ b
  | .sub a b => eval ρ a - eval ρ b
  | .mul a b => eval ρ a * eval ρ b
  | .pos a => max 0 (eval ρ a)
  | .share n a b => eval (Function.update ρ n (eval ρ a)) b
  | .shl a j => eval ρ a * 2 ^ (ρ j).toNat
  | .form minus a b => formValue minus (eval ρ a) (eval ρ b)

/-- The interval of a term over input boxes. -/
noncomputable def bound (env : ℕ → Box) : Term → Box
  | .const n => ⟨n, n⟩
  | .var i => env i
  | .add a b => (bound env a).add (bound env b)
  | .sub a b => (bound env a).sub (bound env b)
  | .mul a b => (bound env a).mul (bound env b)
  | .pos a => (bound env a).pos
  | .share n a b => bound (Function.update env n (bound env a)) b
  | .shl a j => (bound env a).mul (env j).pow2
  | .form minus a b => formBox minus (bound env a) (bound env b)

/-- Evaluation that fails when a literal, an input, an arithmetic result, a clamp, a shift
value or a form step leaves the signed word of `bits` bits, or a shift amount fails
`AmountOk bits`. -/
noncomputable def run (bits : ℕ) (ρ : ℕ → ℤ) : Term → Option ℤ
  | .const n => word (Box.signed bits) n
  | .var i => word (Box.signed bits) (ρ i)
  | .add a b => (run bits ρ a).bind fun x => (run bits ρ b).bind fun y =>
      word (Box.signed bits) (x + y)
  | .sub a b => (run bits ρ a).bind fun x => (run bits ρ b).bind fun y =>
      word (Box.signed bits) (x - y)
  | .mul a b => (run bits ρ a).bind fun x => (run bits ρ b).bind fun y =>
      word (Box.signed bits) (x * y)
  | .pos a => (run bits ρ a).bind fun x => word (Box.signed bits) (max 0 x)
  | .share n a b => (run bits ρ a).bind fun x => run bits (Function.update ρ n x) b
  | .shl a j => (run bits ρ a).bind fun x =>
      if AmountOk bits (ρ j) then word (Box.signed bits) (x * 2 ^ (ρ j).toNat) else none
  | .form minus a b => (run bits ρ a).bind fun x => (run bits ρ b).bind fun y =>
      (word (Box.signed bits) (x * x)).bind fun p =>
        (word (Box.signed bits) (x * y)).bind fun q =>
          (word (Box.signed bits) (if minus then p - q else p + q)).bind fun r =>
            (word (Box.signed bits) (y * y)).bind fun t => word (Box.signed bits) (r + t)

/-- The interval of every literal, input, arithmetic result, clamp, shift and form step lies in
the signed word of `bits` bits, and every shift amount box is ordered and lies in `[0, bits)`.
The interval of a shift computes `2 ^ hi` of its amount box; `fits` computes it only after that
check. -/
noncomputable def fits (bits : ℕ) (env : ℕ → Box) : Term → Bool
  | .const n => (Box.mk n n).within (Box.signed bits)
  | .var i => (env i).within (Box.signed bits)
  | .add a b => fits bits env a && fits bits env b &&
      (bound env (.add a b)).within (Box.signed bits)
  | .sub a b => fits bits env a && fits bits env b &&
      (bound env (.sub a b)).within (Box.signed bits)
  | .mul a b => fits bits env a && fits bits env b &&
      (bound env (.mul a b)).within (Box.signed bits)
  | .pos a => fits bits env a && (bound env (.pos a)).within (Box.signed bits)
  | .share n a b => fits bits env a && fits bits (Function.update env n (bound env a)) b
  | .shl a j => fits bits env a &&
      decide (0 ≤ (env j).lo ∧ (env j).lo ≤ (env j).hi ∧ (env j).hi < bits) &&
      (bound env (.shl a j)).within (Box.signed bits)
  | .form minus a b => fits bits env a && fits bits env b &&
      (bound env a).sq.within (Box.signed bits) &&
      ((bound env a).mul (bound env b)).within (Box.signed bits) &&
      (partialBox minus (bound env a) (bound env b)).within (Box.signed bits) &&
      (bound env b).sq.within (Box.signed bits) &&
      (bound env (.form minus a b)).within (Box.signed bits)

section soundness

variable {bits : ℕ}

/-- The value lies in the interval whenever each input lies in its box. -/
theorem eval_mem_bound {env : ℕ → Box} {ρ : ℕ → ℤ} (hρ : ∀ i, (env i).Mem (ρ i)) (e : Term) :
    (bound env e).Mem (eval ρ e) := by
  induction e generalizing env ρ with
  | const n => exact ⟨le_rfl, le_rfl⟩
  | var i => exact hρ i
  | add a b iha ihb => exact Box.add_mem (iha hρ) (ihb hρ)
  | sub a b iha ihb => exact Box.sub_mem (iha hρ) (ihb hρ)
  | mul a b iha ihb => exact Box.mul_mem (iha hρ) (ihb hρ)
  | pos a iha => exact Box.pos_mem (iha hρ)
  | share n a b iha ihb => exact ihb (mem_update hρ (iha hρ))
  | shl a j iha => exact Box.mul_mem (iha hρ) (Box.pow2_mem (hρ j))
  | form minus a b iha ihb => exact formValue_mem (iha hρ) (ihb hρ)

/-- Every value that `run` returns lies in the signed word of `bits` bits. -/
theorem run_mem {ρ : ℕ → ℤ} {e : Term} {v : ℤ} (h : run bits ρ e = some v) :
    (Box.signed bits).Mem v := by
  induction e generalizing ρ v with
  | const n => exact mem_of_word h
  | var i => exact mem_of_word h
  | add a b _ _ | sub a b _ _ | mul a b _ _ =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, result⟩ := h
      exact mem_of_word result
  | pos a _ =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, result⟩ := h
      exact mem_of_word result
  | share n a b _ ihb =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, result⟩ := h
      exact ihb result
  | shl a j _ =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, result⟩ := h
      split_ifs at result
      exact mem_of_word result
  | form minus a b _ _ =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, result⟩ := h
      exact mem_of_word result

/-- The interval of every fitting term lies in the signed word of `bits` bits. -/
theorem fits_within {env : ℕ → Box} {e : Term} (h : fits bits env e = true) :
    (bound env e).within (Box.signed bits) = true := by
  induction e generalizing env with
  | const n => exact h
  | var i => exact h
  | add a b _ _ | sub a b _ _ | mul a b _ _ | pos a _ | shl a j _ | form minus a b _ _ =>
      simp only [fits, Bool.and_eq_true] at h
      exact h.2
  | share n a b _ ihb =>
      simp only [fits, Bool.and_eq_true] at h
      exact ihb h.2

private theorem amountOk_of_box {env : ℕ → Box} {ρ : ℕ → ℤ} (hρ : ∀ i, (env i).Mem (ρ i))
    {j : ℕ} (h : decide (0 ≤ (env j).lo ∧ (env j).lo ≤ (env j).hi ∧ (env j).hi < bits) = true) :
    AmountOk bits (ρ j) := by
  obtain ⟨natural, -, small⟩ := of_decide_eq_true h
  exact ⟨natural.trans (hρ j).1, lt_of_le_of_lt (hρ j).2 small⟩

/-- A fitting term never fails, and its checked value is its value, whenever each input lies in
its box. -/
theorem run_eq_eval {env : ℕ → Box} {ρ : ℕ → ℤ} (hρ : ∀ i, (env i).Mem (ρ i)) (e : Term)
    (h : fits bits env e = true) : run bits ρ e = some (eval ρ e) := by
  induction e generalizing env ρ with
  | const n => exact word_of_mem (Box.mem_of_within h ⟨le_rfl, le_rfl⟩)
  | var i => exact word_of_mem (Box.mem_of_within h (hρ i))
  | add a b iha ihb =>
      simp only [fits, Bool.and_eq_true] at h
      simp only [run, iha hρ h.1.1, ihb hρ h.1.2, Option.bind_some, eval]
      exact word_of_mem (Box.mem_of_within h.2 (eval_mem_bound hρ (.add a b)))
  | sub a b iha ihb =>
      simp only [fits, Bool.and_eq_true] at h
      simp only [run, iha hρ h.1.1, ihb hρ h.1.2, Option.bind_some, eval]
      exact word_of_mem (Box.mem_of_within h.2 (eval_mem_bound hρ (.sub a b)))
  | mul a b iha ihb =>
      simp only [fits, Bool.and_eq_true] at h
      simp only [run, iha hρ h.1.1, ihb hρ h.1.2, Option.bind_some, eval]
      exact word_of_mem (Box.mem_of_within h.2 (eval_mem_bound hρ (.mul a b)))
  | pos a iha =>
      simp only [fits, Bool.and_eq_true] at h
      simp only [run, iha hρ h.1, Option.bind_some, eval]
      exact word_of_mem (Box.mem_of_within h.2 (eval_mem_bound hρ (.pos a)))
  | share n a b iha ihb =>
      simp only [fits, Bool.and_eq_true] at h
      simp only [run, iha hρ h.1, Option.bind_some, eval]
      exact ihb (mem_update hρ (eval_mem_bound hρ a)) h.2
  | shl a j iha =>
      simp only [fits, Bool.and_eq_true] at h
      simp only [run, iha hρ h.1.1, Option.bind_some, eval,
        if_pos (amountOk_of_box hρ h.1.2)]
      exact word_of_mem (Box.mem_of_within h.2 (eval_mem_bound hρ (.shl a j)))
  | form minus a b iha ihb =>
      simp only [fits, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨fa, fb⟩, square⟩, product⟩, partialFits⟩, square'⟩, total⟩ := h
      have hx := eval_mem_bound hρ a
      have hy := eval_mem_bound hρ b
      simp only [run, iha hρ fa, ihb hρ fb, Option.bind_some,
        word_of_mem (Box.mem_of_within square (Box.sq_mem hx)),
        word_of_mem (Box.mem_of_within product (Box.mul_mem hx hy)),
        word_of_mem (Box.mem_of_within partialFits (partial_mem (minus := minus) hx hy)),
        word_of_mem (Box.mem_of_within square' (Box.sq_mem hy))]
      exact word_of_mem (Box.mem_of_within total (eval_mem_bound hρ (.form minus a b)))

end soundness

/-! ## The embedding of `Expr` -/

/-- `Expr` as a term without shifts or forms. -/
noncomputable def ofExpr : Expr → Term
  | .const n => .const n
  | .var i => .var i
  | .add a b => .add (ofExpr a) (ofExpr b)
  | .sub a b => .sub (ofExpr a) (ofExpr b)
  | .mul a b => .mul (ofExpr a) (ofExpr b)
  | .pos a => .pos (ofExpr a)
  | .share n a b => .share n (ofExpr a) (ofExpr b)

theorem eval_ofExpr (ρ : ℕ → ℤ) (e : Expr) : eval ρ (ofExpr e) = RangeKernel.eval ρ e := by
  induction e generalizing ρ with
  | const n => rfl
  | var i => rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      simp only [ofExpr, eval, RangeKernel.eval, iha, ihb]
  | pos a iha => simp only [ofExpr, eval, RangeKernel.eval, iha]
  | share n a b iha ihb => simp only [ofExpr, eval, RangeKernel.eval, iha, ihb]

theorem bound_ofExpr (env : ℕ → Box) (e : Expr) :
    bound env (ofExpr e) = RangeKernel.bound env e := by
  induction e generalizing env with
  | const n => rfl
  | var i => rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      simp only [ofExpr, bound, RangeKernel.bound, iha, ihb]
  | pos a iha => simp only [ofExpr, bound, RangeKernel.bound, iha]
  | share n a b iha ihb => simp only [ofExpr, bound, RangeKernel.bound, iha, ihb]

theorem run_ofExpr (bits : ℕ) (ρ : ℕ → ℤ) (e : Expr) :
    run bits ρ (ofExpr e) = RangeKernel.run (Box.signed bits) ρ e := by
  induction e generalizing ρ with
  | const n => rfl
  | var i => rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      simp only [ofExpr, run, RangeKernel.run, iha, ihb]
  | pos a iha => simp only [ofExpr, run, RangeKernel.run, iha]
  | share n a b iha ihb => simp only [ofExpr, run, RangeKernel.run, iha, ihb]

theorem fits_ofExpr (bits : ℕ) (env : ℕ → Box) (e : Expr) :
    fits bits env (ofExpr e) = RangeKernel.fits (Box.signed bits) env e := by
  induction e generalizing env with
  | const n => rfl
  | var i => rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      simp only [ofExpr, fits, RangeKernel.fits, bound, RangeKernel.bound, bound_ofExpr, iha, ihb]
  | pos a iha =>
      simp only [ofExpr, fits, RangeKernel.fits, bound, RangeKernel.bound, bound_ofExpr, iha]
  | share n a b iha ihb =>
      simp only [ofExpr, fits, RangeKernel.fits, bound_ofExpr, iha, ihb]

end Term

end Navier.HangingFaceFluxSource.RangeKernel
