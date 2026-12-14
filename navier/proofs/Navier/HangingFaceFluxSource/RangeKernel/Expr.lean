import Mathlib.Tactic.Linarith
import Mathlib.Logic.Function.Basic

/-!
# Range analysis by reflection for integer kernels

A kernel's arithmetic is transcribed once as an `Expr` over numbered inputs. `bound` gives an
interval for each assignment of input boxes. `run` fails when a literal, an input, an arithmetic
result or a clamp leaves a machine word, so every value it returns lies in the word (`run_mem`).
`fits` checks the interval of each of these values against the word; a `share` has the interval
of its body, which is checked there (`fits_within`). A clamp is checked like any other result
(`Controls.clamp_outside_word`). By `run_eq_eval`, a fitting expression on inputs in their boxes
never fails under `run` and returns its value. Overflow freedom of a transcription is then one
`decide +kernel`.

`RangeKernel.Checked` evaluates the same `Expr` with Aeneas checked signed arithmetic (`exec`)
and proves that it succeeds exactly when `run` does, with the same value. A theorem about an
`Expr` is a statement about the model. A statement about an extracted function needs a binding
equation between that function and `exec` of its transcription.

## Adding a kernel

1. Transcribe. Write the arithmetic as an `Expr` in the order of the extraction: one `add`, `sub`
   or `mul` per checked operation, left operand first, and one `share` per value that the
   extraction computes once and reads again (a Rust `let`, a struct field, a function argument).
   An input word, after its widening cast, is a `var`.
2. Bind. Give the input words `σ : ℕ → IScalar ty` in terms of the function's arguments and prove
   `F args = exec σ e` by `range_exec [F, its callees, the transcription, σ, literals]`, where
   each literal `n` enters as `tryMk_ofInt n (by decide)`.
3. Decide. Prove `fits (wordBox ty) env e = true` by `decide +kernel`, with `env` the box of each
   input word type. `exec_of_fits` then gives `F args = ok z` with `z.val = eval ρ e`.

A flat transcription, with each shared value written out where it is read, reads better and has
the same value when the shared inputs are fresh. For concrete forms the equality of `eval` is
`rfl`, and results can be stated with the flat form. The result of a bound callee may enter its
caller as an input whose box is `bound env` of the callee's transcription (`eval_mem_bound`).
`RangeKernel.RT0RepairBinding` follows these steps for the RT₀ repair verifier.

## Limits

* Dependency problem: an interval forgets that two occurrences of one input are equal, so
  `fits = false` is not a proof of overflow (`Controls.sub_self_coarse`).
* No relational facts: a precondition that links inputs cannot narrow a box.
* Non-linear sign: a sum of squares has a negative interval lower end. A sign needed after the
  word arithmetic, for instance by a cast to an unsigned word, is proved algebraically on `eval`.
* Comparisons and casts of results are outside the language. A binding proves their operands.

The recursive definitions are `noncomputable`: compiled recursion would add helper declarations
that the hanging-face audit refuses. `decide +kernel` reduces them in the kernel.
-/

namespace Navier.HangingFaceFluxSource.RangeKernel

/-- A closed integer interval. -/
structure Box where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

namespace Box

def Mem (b : Box) (x : ℤ) : Prop := b.lo ≤ x ∧ x ≤ b.hi

instance (b : Box) (x : ℤ) : Decidable (b.Mem x) := by
  unfold Mem
  infer_instance

/-- The values of a two's complement word with `bits` bits. -/
def signed (bits : ℕ) : Box := ⟨-2 ^ (bits - 1), 2 ^ (bits - 1) - 1⟩

/-- The values of an unsigned word with `bits` bits. -/
def unsigned (bits : ℕ) : Box := ⟨0, 2 ^ bits - 1⟩

/-- Endpoint containment. -/
def within (a b : Box) : Bool := decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

def add (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩

def sub (a b : Box) : Box := ⟨a.lo - b.hi, a.hi - b.lo⟩

def mul (a b : Box) : Box :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
    max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩

def pos (a : Box) : Box := ⟨max 0 a.lo, max 0 a.hi⟩

theorem mem_of_within {a b : Box} (h : a.within b = true) {x : ℤ} (hx : a.Mem x) :
    b.Mem x := by
  have h := of_decide_eq_true h
  exact ⟨h.1.trans hx.1, hx.2.trans h.2⟩

theorem add_mem {a b : Box} {x y : ℤ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x + y) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem sub_mem {a b : Box} {x y : ℤ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x - y) :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem mul_mem {a b : Box} {x y : ℤ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x * y) := by
  obtain ⟨hax, hxb⟩ := hx
  obtain ⟨hcy, hyd⟩ := hy
  constructor
  · simp only [mul, min_le_iff]
    rcases le_total 0 x with hx0 | hx0
    · have h := mul_nonneg hx0 (sub_nonneg.2 hcy)
      rcases le_total 0 b.lo with hc | hc
      · have h' := mul_nonneg hc (sub_nonneg.2 hax)
        refine Or.inl (Or.inl ?_)
        nlinarith
      · have h' := mul_nonneg (neg_nonneg.2 hc) (sub_nonneg.2 hxb)
        refine Or.inr (Or.inl ?_)
        nlinarith
    · have h := mul_nonneg (neg_nonneg.2 hx0) (sub_nonneg.2 hyd)
      rcases le_total 0 b.hi with hd | hd
      · have h' := mul_nonneg hd (sub_nonneg.2 hax)
        refine Or.inl (Or.inr ?_)
        nlinarith
      · have h' := mul_nonneg (neg_nonneg.2 hd) (sub_nonneg.2 hxb)
        refine Or.inr (Or.inr ?_)
        nlinarith
  · simp only [mul, le_max_iff]
    rcases le_total 0 x with hx0 | hx0
    · have h := mul_nonneg hx0 (sub_nonneg.2 hyd)
      rcases le_total 0 b.hi with hd | hd
      · have h' := mul_nonneg hd (sub_nonneg.2 hxb)
        refine Or.inr (Or.inr ?_)
        nlinarith
      · have h' := mul_nonneg (neg_nonneg.2 hd) (sub_nonneg.2 hax)
        refine Or.inl (Or.inr ?_)
        nlinarith
    · have h := mul_nonneg (neg_nonneg.2 hx0) (sub_nonneg.2 hcy)
      rcases le_total 0 b.lo with hc | hc
      · have h' := mul_nonneg hc (sub_nonneg.2 hxb)
        refine Or.inr (Or.inl ?_)
        nlinarith
      · have h' := mul_nonneg (neg_nonneg.2 hc) (sub_nonneg.2 hax)
        refine Or.inl (Or.inl ?_)
        nlinarith

theorem pos_mem {a : Box} {x : ℤ} (hx : a.Mem x) : a.pos.Mem (max 0 x) :=
  ⟨max_le_max le_rfl hx.1, max_le_max le_rfl hx.2⟩

end Box

/-- Integer expressions over numbered inputs. `pos` is `max 0`. `share n a body` evaluates `a`
once and reads its value as input `n` in `body`. -/
inductive Expr
  | const (n : ℤ)
  | var (i : ℕ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | pos (a : Expr)
  | share (n : ℕ) (a body : Expr)

instance : Add Expr := ⟨Expr.add⟩
instance : Sub Expr := ⟨Expr.sub⟩
instance : Mul Expr := ⟨Expr.mul⟩

theorem Expr.add_def (a b : Expr) : a + b = .add a b := rfl
theorem Expr.sub_def (a b : Expr) : a - b = .sub a b := rfl
theorem Expr.mul_def (a b : Expr) : a * b = .mul a b := rfl

/-- The mathematical value. -/
noncomputable def eval (ρ : ℕ → ℤ) : Expr → ℤ
  | .const n => n
  | .var i => ρ i
  | .add a b => eval ρ a + eval ρ b
  | .sub a b => eval ρ a - eval ρ b
  | .mul a b => eval ρ a * eval ρ b
  | .pos a => max 0 (eval ρ a)
  | .share n a b => eval (Function.update ρ n (eval ρ a)) b

/-- The interval of an expression over input boxes. -/
noncomputable def bound (env : ℕ → Box) : Expr → Box
  | .const n => ⟨n, n⟩
  | .var i => env i
  | .add a b => (bound env a).add (bound env b)
  | .sub a b => (bound env a).sub (bound env b)
  | .mul a b => (bound env a).mul (bound env b)
  | .pos a => (bound env a).pos
  | .share n a b => bound (Function.update env n (bound env a)) b

/-- A value that must lie in the word. -/
def word (w : Box) (x : ℤ) : Option ℤ := if w.Mem x then some x else none

/-- Evaluation that fails when a literal, an input, an arithmetic result or a clamp leaves the
word. A `share` returns the checked result of its body. -/
noncomputable def run (w : Box) (ρ : ℕ → ℤ) : Expr → Option ℤ
  | .const n => word w n
  | .var i => word w (ρ i)
  | .add a b => (run w ρ a).bind fun x => (run w ρ b).bind fun y => word w (x + y)
  | .sub a b => (run w ρ a).bind fun x => (run w ρ b).bind fun y => word w (x - y)
  | .mul a b => (run w ρ a).bind fun x => (run w ρ b).bind fun y => word w (x * y)
  | .pos a => (run w ρ a).bind fun x => word w (max 0 x)
  | .share n a b => (run w ρ a).bind fun x => run w (Function.update ρ n x) b

/-- The interval of every literal, input, arithmetic result and clamp lies in the word. A
`share` has the interval of its body, checked there. -/
noncomputable def fits (w : Box) (env : ℕ → Box) : Expr → Bool
  | .const n => (Box.mk n n).within w
  | .var i => (env i).within w
  | .add a b => fits w env a && fits w env b && (bound env (.add a b)).within w
  | .sub a b => fits w env a && fits w env b && (bound env (.sub a b)).within w
  | .mul a b => fits w env a && fits w env b && (bound env (.mul a b)).within w
  | .pos a => fits w env a && (bound env (.pos a)).within w
  | .share n a b => fits w env a && fits w (Function.update env n (bound env a)) b

section soundness

variable {w : Box}

theorem mem_update {env : ℕ → Box} {ρ : ℕ → ℤ} (hρ : ∀ i, (env i).Mem (ρ i)) {n : ℕ}
    {b : Box} {x : ℤ} (hx : b.Mem x) (i : ℕ) :
    (Function.update env n b i).Mem (Function.update ρ n x i) := by
  by_cases h : i = n
  · subst h
    simpa only [Function.update_self] using hx
  · simpa only [Function.update_of_ne h] using hρ i

/-- The value lies in the interval whenever each input lies in its box. -/
theorem eval_mem_bound {env : ℕ → Box} {ρ : ℕ → ℤ} (hρ : ∀ i, (env i).Mem (ρ i)) (e : Expr) :
    (bound env e).Mem (eval ρ e) := by
  induction e generalizing env ρ with
  | const n => exact ⟨le_rfl, le_rfl⟩
  | var i => exact hρ i
  | add a b iha ihb => exact Box.add_mem (iha hρ) (ihb hρ)
  | sub a b iha ihb => exact Box.sub_mem (iha hρ) (ihb hρ)
  | mul a b iha ihb => exact Box.mul_mem (iha hρ) (ihb hρ)
  | pos a iha => exact Box.pos_mem (iha hρ)
  | share n a b iha ihb => exact ihb (mem_update hρ (iha hρ))

theorem word_of_mem {x : ℤ} (h : w.Mem x) : word w x = some x := if_pos h

theorem eq_of_word {x v : ℤ} (h : word w x = some v) : x = v := by
  unfold word at h
  split_ifs at h
  exact Option.some.inj h

theorem mem_of_word {x v : ℤ} (h : word w x = some v) : w.Mem v := by
  unfold word at h
  split_ifs at h with inside
  cases h
  exact inside

/-- Every value that `run` returns lies in the word. -/
theorem run_mem {ρ : ℕ → ℤ} {e : Expr} {v : ℤ} (h : run w ρ e = some v) : w.Mem v := by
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

/-- The interval of every fitting expression lies in the word. -/
theorem fits_within {env : ℕ → Box} {e : Expr} (h : fits w env e = true) :
    (bound env e).within w = true := by
  induction e generalizing env with
  | const n => exact h
  | var i => exact h
  | add a b _ _ | sub a b _ _ | mul a b _ _ | pos a _ =>
      simp only [fits, Bool.and_eq_true] at h
      exact h.2
  | share n a b _ ihb =>
      simp only [fits, Bool.and_eq_true] at h
      exact ihb h.2

/-- A fitting expression never fails, and its checked value is its value, whenever each input
lies in its box. -/
theorem run_eq_eval {env : ℕ → Box} {ρ : ℕ → ℤ} (hρ : ∀ i, (env i).Mem (ρ i)) (e : Expr)
    (h : fits w env e = true) : run w ρ e = some (eval ρ e) := by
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

end soundness

/-! ## Controls -/

namespace Controls

/-- One input in a 128-bit signed word. -/
def wide (_ : ℕ) : Box := .signed 128

/-- The difference of an input with itself. -/
def selfDifference : Expr := .var 0 - .var 0

/-- The dependency problem. The interval check refuses `x - x` in the 128-bit word, yet its
checked evaluation succeeds with value zero for every input in that word. -/
theorem sub_self_coarse :
    fits (.signed 128) wide selfDifference = false ∧
      ∀ ρ : ℕ → ℤ, (∀ i, (wide i).Mem (ρ i)) → run (.signed 128) ρ selfDifference = some 0 := by
  refine ⟨by decide +kernel, fun ρ hρ => ?_⟩
  have zero : (Box.signed 128).Mem 0 := by decide +kernel
  have input : (Box.signed 128).Mem (ρ 0) := hρ 0
  show run (.signed 128) ρ (.sub (.var 0) (.var 0)) = some 0
  simp only [run, word_of_mem input, Option.bind_some, sub_self, word_of_mem zero]

/-- A word that excludes zero. -/
def negative : Box := ⟨-2, -1⟩

/-- The clamp of a literal in the word. -/
def clampedLiteral : Expr := .pos (.const (-1))

/-- The clamp is checked against the word: in a word without zero, the clamp of `-1` is refused
by `fits` and fails under `run`. -/
theorem clamp_outside_word :
    fits negative (fun _ => negative) clampedLiteral = false ∧
      ∀ ρ : ℕ → ℤ, run negative ρ clampedLiteral = none := by
  refine ⟨by decide +kernel, fun ρ => ?_⟩
  have literal : negative.Mem (-1) := by decide +kernel
  have zero : ¬ negative.Mem 0 := by decide +kernel
  show (word negative (-1)).bind (fun x => word negative (max 0 x)) = none
  rw [word_of_mem literal, Option.bind_some, show max 0 (-1 : ℤ) = 0 by decide]
  exact if_neg zero

end Controls

end Navier.HangingFaceFluxSource.RangeKernel
