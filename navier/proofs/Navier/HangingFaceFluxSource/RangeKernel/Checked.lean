import Aeneas
import Navier.HangingFaceFluxSource.RangeKernel.Expr

/-!
# Range expressions in Aeneas checked arithmetic

`exec` evaluates an `Expr` with the checked signed operations that Aeneas extracts from Rust
integer code. It succeeds exactly when `run` succeeds over the word of the scalar type, with the
same value (`exec_of_run`, `exec_of_run_none`). With `run_eq_eval` this gives `exec_of_fits`, the
step from one decided `fits` to a statement about Aeneas arithmetic. The extracted clamp has no
check of its own; it agrees with `run`'s check because signed words contain zero
(`zero_mem_wordBox`), so the clamp of a word is a word (`clamp_mem_wordBox`).
-/

open Aeneas Aeneas.Std Result

namespace Navier.HangingFaceFluxSource.RangeKernel

/-- The values of an Aeneas signed word type. -/
def wordBox (ty : IScalarTy) : Box := .signed ty.numBits

theorem mem_wordBox_iff {ty : IScalarTy} {x : ℤ} :
    (wordBox ty).Mem x ↔ IScalar.inBounds ty x := by
  simp only [wordBox, Box.signed, Box.Mem, IScalar.inBounds]
  omega

theorem val_mem_wordBox {ty : IScalarTy} (x : IScalar ty) : (wordBox ty).Mem x.val :=
  mem_wordBox_iff.2 x.hBounds

/-- Every signed word type contains zero. -/
theorem zero_mem_wordBox (ty : IScalarTy) : (wordBox ty).Mem 0 := by
  have positive : (0 : ℤ) < 2 ^ (ty.numBits - 1) := by positivity
  simp only [wordBox, Box.signed, Box.Mem]
  omega

/-- The clamp of a value in a signed word lies in the word. -/
theorem clamp_mem_wordBox {ty : IScalarTy} {x : ℤ} (h : (wordBox ty).Mem x) :
    (wordBox ty).Mem (max 0 x) :=
  ⟨h.1.trans (le_max_right _ _), max_le (zero_mem_wordBox ty).2 h.2⟩

/-! ## The bridge to checked operations -/

/-- Checked construction of a signed word succeeds inside the word, with that value. -/
theorem tryMk_of_mem {ty : IScalarTy} {x : ℤ} (h : (wordBox ty).Mem x) :
    ∃ z, IScalar.tryMk ty x = ok z ∧ z.val = x := by
  have spec := IScalar.tryMk_eq ty x
  cases result : IScalar.tryMk ty x with
  | ok z =>
      rw [result] at spec
      exact ⟨z, rfl, spec.1⟩
  | fail _ =>
      rw [result] at spec
      exact absurd (mem_wordBox_iff.1 h) spec
  | div =>
      rw [result] at spec
      exact spec.elim

/-- Checked construction of a signed word fails with `integerOverflow` outside the word. -/
theorem tryMk_of_not_mem {ty : IScalarTy} {x : ℤ} (h : ¬ (wordBox ty).Mem x) :
    IScalar.tryMk ty x = fail .integerOverflow := by
  have bounds : ¬ IScalar.check_bounds ty x = true := fun checked =>
    h (mem_wordBox_iff.2 ((IScalar.check_bounds_eq_inBounds ty x).1 checked))
  simp only [IScalar.tryMk, IScalar.tryMkOpt, dif_neg bounds, Result.ofOption]

/-- Checked construction of a literal inside the word is `IScalar.ofInt`, the constructor behind
literals such as `4#i128`. -/
theorem tryMk_ofInt {ty : IScalarTy} (n : ℤ) (h : IScalar.cMin ty ≤ n ∧ n ≤ IScalar.cMax ty) :
    IScalar.tryMk ty n = ok (IScalar.ofInt n h) := by
  have bounds : IScalar.check_bounds ty n = true :=
    (IScalar.check_bounds_eq_inBounds ty n).2 (IScalar.bound_suffices ty n h)
  simp only [IScalar.tryMk, IScalar.tryMkOpt, dif_pos bounds, Result.ofOption]

/-- Aeneas checked signed addition is checked construction of the integer sum. -/
theorem add_eq_tryMk {ty : IScalarTy} (x y : IScalar ty) :
    x + y = IScalar.tryMk ty (x.val + y.val) := rfl

/-- Aeneas checked signed subtraction is checked construction of the integer difference. -/
theorem sub_eq_tryMk {ty : IScalarTy} (x y : IScalar ty) :
    x - y = IScalar.tryMk ty (x.val - y.val) := rfl

/-- Aeneas checked signed multiplication is checked construction of the integer product. -/
theorem mul_eq_tryMk {ty : IScalarTy} (x y : IScalar ty) :
    x * y = IScalar.tryMk ty (x.val * y.val) := rfl

theorem zero_val {ty : IScalarTy} : (IScalar.zero : IScalar ty).val = 0 := by
  simp only [IScalar.val, IScalar.zero_bv, BitVec.toInt_zero]

/-- The clamp `if x < 0 { 0 } else { x }`, with the Aeneas zero, has value `max 0 x`. -/
theorem clamp_val {ty : IScalarTy} (x : IScalar ty) :
    (if x < IScalar.zero then IScalar.zero else x).val = max 0 x.val := by
  by_cases negative : x < IScalar.zero
  · have h : x.val < 0 := by simpa only [IScalar.lt_equiv, zero_val] using negative
    rw [if_pos negative, zero_val, max_eq_left h.le]
  · have h : 0 ≤ x.val := le_of_not_gt (by simpa only [IScalar.lt_equiv, zero_val] using negative)
    rw [if_neg negative, max_eq_right h]

/-! ## Checked execution -/

/-- Evaluation of an `Expr` with Aeneas checked signed arithmetic on the input words `σ`.
Literals are built by checked construction. `pos` is the clamp of `if x < 0 { 0 } else { x }`. -/
noncomputable def exec {ty : IScalarTy} (σ : ℕ → IScalar ty) : Expr → Result (IScalar ty)
  | .const n => IScalar.tryMk ty n
  | .var i => ok (σ i)
  | .add a b => do
      let x ← exec σ a
      let y ← exec σ b
      x + y
  | .sub a b => do
      let x ← exec σ a
      let y ← exec σ b
      x - y
  | .mul a b => do
      let x ← exec σ a
      let y ← exec σ b
      x * y
  | .pos a => do
      let x ← exec σ a
      if x < IScalar.zero then ok IScalar.zero else ok x
  | .share n a b => do
      let x ← exec σ a
      exec (Function.update σ n x) b

theorem val_update {ty : IScalarTy} (σ : ℕ → IScalar ty) (n : ℕ) (z : IScalar ty) :
    (fun i => (Function.update σ n z i).val) = Function.update (fun i => (σ i).val) n z.val := by
  funext i
  by_cases h : i = n
  · subst h
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

private theorem binary_of_run {ty : IScalarTy} {ra rb : Result (IScalar ty)}
    {oa ob : Option ℤ} {f : ℤ → ℤ → ℤ} {op : IScalar ty → IScalar ty → Result (IScalar ty)}
    (hop : ∀ x y, op x y = IScalar.tryMk ty (f x.val y.val))
    (iha : ∀ {v}, oa = some v → ∃ z, ra = ok z ∧ z.val = v)
    (ihb : ∀ {v}, ob = some v → ∃ z, rb = ok z ∧ z.val = v) {v : ℤ}
    (h : (oa.bind fun x => ob.bind fun y => word (wordBox ty) (f x y)) = some v) :
    ∃ z, (do let x ← ra; let y ← rb; op x y) = ok z ∧ z.val = v := by
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  obtain ⟨za, ea, va⟩ := iha hx
  obtain ⟨zb, eb, vb⟩ := ihb hy
  simp only [word] at hxy
  split_ifs at hxy with inside
  cases hxy
  rw [ea, eb, bind_tc_ok, bind_tc_ok, hop, va, vb]
  exact tryMk_of_mem inside

/-- Checked execution succeeds wherever `run` does, with the same value. -/
theorem exec_of_run {ty : IScalarTy} {σ : ℕ → IScalar ty} {e : Expr} {v : ℤ}
    (h : run (wordBox ty) (fun i => (σ i).val) e = some v) :
    ∃ z, exec σ e = ok z ∧ z.val = v := by
  induction e generalizing σ v with
  | const n =>
      simp only [run, word] at h
      split_ifs at h with inside
      cases h
      exact tryMk_of_mem inside
  | var i =>
      simp only [run, word_of_mem (val_mem_wordBox (σ i)), Option.some.injEq] at h
      exact ⟨σ i, rfl, h⟩
  | add a b iha ihb => exact binary_of_run add_eq_tryMk iha ihb h
  | sub a b iha ihb => exact binary_of_run sub_eq_tryMk iha ihb h
  | mul a b iha ihb => exact binary_of_run mul_eq_tryMk iha ihb h
  | pos a iha =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, clamped⟩ := h
      obtain ⟨za, ea, va⟩ := iha hx
      refine ⟨if za < IScalar.zero then IScalar.zero else za, ?_,
        by rw [clamp_val, va, eq_of_word clamped]⟩
      simp only [exec, ea, bind_tc_ok]
      split_ifs <;> rfl
  | share n a b iha ihb =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, hb⟩ := h
      obtain ⟨za, ea, va⟩ := iha hx
      rw [← va, ← val_update] at hb
      obtain ⟨z, ez, vz⟩ := ihb hb
      exact ⟨z, by simp only [exec, ea, bind_tc_ok, ez], vz⟩

private theorem binary_of_run_none {ty : IScalarTy} {ra rb : Result (IScalar ty)}
    {oa ob : Option ℤ} {f : ℤ → ℤ → ℤ} {op : IScalar ty → IScalar ty → Result (IScalar ty)}
    (hop : ∀ x y, op x y = IScalar.tryMk ty (f x.val y.val))
    (iha : ∀ {v}, oa = some v → ∃ z, ra = ok z ∧ z.val = v)
    (ihb : ∀ {v}, ob = some v → ∃ z, rb = ok z ∧ z.val = v)
    (nonea : oa = none → ra = fail .integerOverflow)
    (noneb : ob = none → rb = fail .integerOverflow)
    (h : (oa.bind fun x => ob.bind fun y => word (wordBox ty) (f x y)) = none) :
    (do let x ← ra; let y ← rb; op x y) = fail .integerOverflow := by
  cases hx : oa with
  | none => rw [nonea hx, bind_tc_fail]
  | some x =>
      obtain ⟨za, ea, va⟩ := iha hx
      cases hy : ob with
      | none => rw [ea, bind_tc_ok, noneb hy, bind_tc_fail]
      | some y =>
          obtain ⟨zb, eb, vb⟩ := ihb hy
          simp only [hx, hy, Option.bind_some, word] at h
          split_ifs at h with inside
          rw [ea, eb, bind_tc_ok, bind_tc_ok, hop, va, vb]
          exact tryMk_of_not_mem inside

/-- Checked execution fails with `integerOverflow` wherever `run` fails. -/
theorem exec_of_run_none {ty : IScalarTy} {σ : ℕ → IScalar ty} {e : Expr}
    (h : run (wordBox ty) (fun i => (σ i).val) e = none) :
    exec σ e = fail .integerOverflow := by
  induction e generalizing σ with
  | const n =>
      simp only [run, word] at h
      split_ifs at h with inside
      exact tryMk_of_not_mem inside
  | var i => simp only [run, word_of_mem (val_mem_wordBox (σ i)), reduceCtorEq] at h
  | add a b iha ihb => exact binary_of_run_none add_eq_tryMk exec_of_run exec_of_run iha ihb h
  | sub a b iha ihb => exact binary_of_run_none sub_eq_tryMk exec_of_run exec_of_run iha ihb h
  | mul a b iha ihb => exact binary_of_run_none mul_eq_tryMk exec_of_run exec_of_run iha ihb h
  | pos a iha =>
      cases hx : run (wordBox ty) (fun i => (σ i).val) a with
      | none => simp only [exec, iha hx, bind_tc_fail]
      | some x =>
          simp only [run, hx, Option.bind_some,
            word_of_mem (clamp_mem_wordBox (run_mem hx)), reduceCtorEq] at h
  | share n a b iha ihb =>
      cases hx : run (wordBox ty) (fun i => (σ i).val) a with
      | none => simp only [exec, iha hx, bind_tc_fail]
      | some x =>
          obtain ⟨za, ea, va⟩ := exec_of_run hx
          simp only [run, hx, Option.bind_some] at h
          rw [← va, ← val_update] at h
          simp only [exec, ea, bind_tc_ok, ihb h]

/-- An expression that fits the word executes in Aeneas checked arithmetic without failure, to
its value, whenever each input word lies in its box. -/
theorem exec_of_fits {ty : IScalarTy} {env : ℕ → Box} {σ : ℕ → IScalar ty}
    (hσ : ∀ i, (env i).Mem (σ i).val) {e : Expr} (h : fits (wordBox ty) env e = true) :
    ∃ z, exec σ e = ok z ∧ z.val = eval (fun i => (σ i).val) e :=
  exec_of_run (run_eq_eval hσ e h)

/-- A word that enters as input `n` keeps the other input words in their boxes. -/
theorem mem_update_val {ty : IScalarTy} {env : ℕ → Box} {σ : ℕ → IScalar ty}
    (hσ : ∀ i, (env i).Mem (σ i).val) {n : ℕ} {b : Box} {z : IScalar ty} (hz : b.Mem z.val)
    (i : ℕ) : (Function.update env n b i).Mem (Function.update σ n z i).val := by
  rw [congrFun (val_update σ n z) i]
  exact mem_update hσ hz i

/-- Unfold `exec` and the monad laws, read `Function.update` at literals and reduce natural
number arithmetic. The listed lemmas unfold the extracted function, the transcription and the
input words. An equation between an extraction and `exec` of a transcription in the same order
closes by reflexivity. -/
syntax "range_exec" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| range_exec [$args,*]) =>
    `(tactic| simp only [lift, bind_tc_ok, bind_assoc_eq, exec, Expr.add_def, Expr.sub_def,
      Expr.mul_def, Function.update_apply, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, $args,*])

end Navier.HangingFaceFluxSource.RangeKernel
