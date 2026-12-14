import Navier.HangingFaceFluxSource.RangeKernel.Checked
import Navier.HangingFaceFluxSource.RangeKernel.Term

/-!
# Range terms in the Aeneas model: shifts, casts and forms

`Term.exec` evaluates a `Term` with the Aeneas checked signed operations. A shift is the Aeneas
operator `x <<< s` with the amount word `σ j`; a form is five checked steps, which for the sum
form are those of `leaf.segment_form` in `RT0Repair.Generated` (`Term.segment_form_eq_exec` in
`RangeKernel.FormBinding`). `Term.exec_of_run` and `Term.exec_of_fits` carry the
checker to the Aeneas model, as `exec_of_run` and `exec_of_fits` do for `Expr`
(`Term.exec_ofExpr`).

There is no counterpart of `exec_of_run_none`. In the Aeneas model a shift by a natural amount
below the width returns `ok` (`shiftLeft_ok`), also when its value leaves the word: on
`1 <<< 127` in `i128`, `Term.exec` returns `ok` with a negative value while `run` returns
`none` (`Term.Controls.shl_overflow_control` in `RangeKernel.TermControls`). So `fits` and `run`
are stronger than the absence of a failure.

The Aeneas casts `IScalar.hcast`, `IScalar.cast`, `UScalar.hcast` and `UScalar.cast` are
functions to words, outside `Result`. They keep the value exactly when it lies in the target
word: `hcast_val_eq_iff` (signed to unsigned), `cast_val_eq_iff`
(signed to signed), `uhcast_val_eq_iff` (unsigned to signed) and `ucast_val_eq_iff` (unsigned to
unsigned). `castFits` decides that obligation for the result of a term
(`exec_hcast_of_castFits`, `exec_cast_of_castFits`). Shift amounts of another type enter through
`shiftLeft_congr` and `shiftLeft_uscalar_congr`. `shiftLeft_of_wide` and
`shiftLeft_uscalar_of_wide` state the failure of an amount not below the width.

The theorems of this module are statements about the Aeneas model, not about Rust.
-/

open Aeneas Aeneas.Std Result WP

namespace Navier.HangingFaceFluxSource.RangeKernel

/-! ## Casts -/

/-- The values of an Aeneas unsigned word type. -/
def unsignedBox (ty : UScalarTy) : Box := .unsigned ty.numBits

theorem mem_unsignedBox_iff {ty : UScalarTy} {x : ℤ} :
    (unsignedBox ty).Mem x ↔ 0 ≤ x ∧ x ≤ (UScalar.max ty : ℤ) := by
  have cast : ((2 ^ ty.numBits - 1 : ℕ) : ℤ) = 2 ^ ty.numBits - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  simp only [unsignedBox, Box.unsigned, Box.Mem, UScalar.max_def, cast]

theorem uval_mem_unsignedBox {ty : UScalarTy} (x : UScalar ty) :
    (unsignedBox ty).Mem (x.val : ℤ) := by
  have below : (x.val : ℤ) < 2 ^ ty.numBits := by exact_mod_cast x.hBounds
  simp only [unsignedBox, Box.unsigned, Box.Mem]
  omega

/-- The Aeneas cast of a signed word to an unsigned type keeps the value exactly when the value
lies in the unsigned word. -/
theorem hcast_val_eq_iff {src : IScalarTy} {tgt : UScalarTy} (x : IScalar src) :
    ((IScalar.hcast tgt x).val : ℤ) = x.val ↔ (unsignedBox tgt).Mem x.val := by
  constructor
  · intro h
    rw [← h]
    exact uval_mem_unsignedBox _
  · intro h
    have spec := IScalar.hcast_inBounds_spec tgt x (mem_unsignedBox_iff.1 h)
    simpa only [lift, WP.spec_ok] using spec

/-- The Aeneas cast of a signed word to a signed type keeps the value exactly when the value lies
in the target word. -/
theorem cast_val_eq_iff {src tgt : IScalarTy} (x : IScalar src) :
    (IScalar.cast tgt x).val = x.val ↔ (wordBox tgt).Mem x.val := by
  constructor
  · intro h
    rw [← h]
    exact val_mem_wordBox _
  · intro h
    have bounds : IScalar.min tgt ≤ x.val ∧ x.val ≤ IScalar.max tgt := by
      have := mem_wordBox_iff.1 h
      simp only [IScalar.inBounds] at this
      simp only [IScalar.min_def, IScalar.max_def]
      omega
    have spec := IScalar.cast_inBounds_spec tgt x bounds
    simpa only [lift, WP.spec_ok] using spec

/-- The Aeneas cast of an unsigned word to a signed type keeps the value exactly when the value
lies in the target word. -/
theorem uhcast_val_eq_iff {src : UScalarTy} {tgt : IScalarTy} (x : UScalar src) :
    (UScalar.hcast tgt x).val = (x.val : ℤ) ↔ (wordBox tgt).Mem x.val := by
  constructor
  · intro h
    rw [← h]
    exact val_mem_wordBox _
  · intro h
    have bound : (x.val : ℤ) ≤ IScalar.max tgt := by
      have := mem_wordBox_iff.1 h
      simp only [IScalar.inBounds] at this
      simp only [IScalar.max_def]
      omega
    have spec := UScalar.hcast_inBounds_spec tgt x bound
    simpa only [lift, WP.spec_ok] using spec

/-- The Aeneas cast of an unsigned word to an unsigned type keeps the value exactly when the value
lies in the target word. -/
theorem ucast_val_eq_iff {src tgt : UScalarTy} (x : UScalar src) :
    ((UScalar.cast tgt x).val : ℤ) = x.val ↔ (unsignedBox tgt).Mem x.val := by
  constructor
  · intro h
    rw [← h]
    exact uval_mem_unsignedBox _
  · intro h
    have bound : x.val ≤ UScalar.max tgt := by
      have := (mem_unsignedBox_iff.1 h).2
      omega
    have spec := UScalar.cast_inBounds_spec tgt x bound
    have value : (UScalar.cast tgt x).val = x.val := by simpa only [lift, WP.spec_ok] using spec
    rw [value]

/-! ## Shifts -/

/-- The Aeneas shift `x <<< s` returns `ok` with value `x.val * 2 ^ s.val.toNat` when the amount
is a natural number below the width and that value lies in the word. -/
theorem shiftLeft_of_mem {ty tys : IScalarTy} (x : IScalar ty) (s : IScalar tys)
    (amount : AmountOk ty.numBits s.val) (h : (wordBox ty).Mem (x.val * 2 ^ s.val.toNat)) :
    ∃ z, x <<< s = ok z ∧ z.val = x.val * 2 ^ s.val.toNat := by
  obtain ⟨z, call, value, _⟩ :=
    spec_imp_exists (IScalar.ShiftLeft_IScalar_spec x s amount.1 amount.2)
  refine ⟨z, call, ?_⟩
  rw [value, Int.shiftLeft_eq]
  have inside := mem_wordBox_iff.1 h
  simp only [IScalar.inBounds] at inside
  exact Arith.Int.bmod_pow2_eq_of_inBounds' _ _ (IScalarTy.numBits_nonzero ty) inside.1 inside.2

/-- The Aeneas shift returns `ok` when the amount is a natural number below the width, whatever
the value. -/
theorem shiftLeft_ok {ty tys : IScalarTy} (x : IScalar ty) (s : IScalar tys)
    (natural : 0 ≤ s.val) (below : s.val < ty.numBits) : ∃ z, x <<< s = ok z := by
  obtain ⟨z, call, _⟩ := spec_imp_exists (IScalar.ShiftLeft_IScalar_spec x s natural below)
  exact ⟨z, call⟩

/-- The Aeneas shift fails with `integerOverflow` when the amount is a natural number not below
the width. -/
theorem shiftLeft_of_wide {ty tys : IScalarTy} (x : IScalar ty) (s : IScalar tys)
    (natural : 0 ≤ s.val) (wide : (ty.numBits : ℤ) ≤ s.val) :
    x <<< s = fail .integerOverflow := by
  have notBelow : ¬ s.toNat < ty.numBits := by
    simp only [IScalar.toNat]
    omega
  change IScalar.shiftLeft_IScalar x s = _
  simp only [IScalar.shiftLeft_IScalar, ge_iff_le, natural, ↓reduceIte, IScalar.shiftLeft,
    notBelow]

/-- The Aeneas shift by an unsigned amount fails with `integerOverflow` when the amount is not
below the width. -/
theorem shiftLeft_uscalar_of_wide {ty : IScalarTy} {tys : UScalarTy} (x : IScalar ty)
    (s : UScalar tys) (wide : ty.numBits ≤ s.val) : x <<< s = fail .integerOverflow := by
  change IScalar.shiftLeft_UScalar x s = _
  simp only [IScalar.shiftLeft_UScalar, IScalar.shiftLeft, not_lt.2 wide, ↓reduceIte]

/-- Two signed amounts with one value shift alike. -/
theorem shiftLeft_congr {ty tys tys' : IScalarTy} (x : IScalar ty) (s : IScalar tys)
    (s' : IScalar tys') (h : s.val = s'.val) : x <<< s = x <<< s' := by
  change IScalar.shiftLeft_IScalar x s = IScalar.shiftLeft_IScalar x s'
  simp only [IScalar.shiftLeft_IScalar, IScalar.toNat, h]

/-- An unsigned amount shifts like a signed amount of the same value. -/
theorem shiftLeft_uscalar_congr {ty tys' : IScalarTy} {tys : UScalarTy} (x : IScalar ty)
    (s : UScalar tys) (s' : IScalar tys') (h : (s.val : ℤ) = s'.val) : x <<< s = x <<< s' := by
  change IScalar.shiftLeft_UScalar x s = IScalar.shiftLeft_IScalar x s'
  have natural : s'.val ≥ 0 := h ▸ Int.natCast_nonneg _
  unfold IScalar.shiftLeft_UScalar IScalar.shiftLeft_IScalar
  rw [if_pos natural]
  simp only [IScalar.toNat, ← h, Int.toNat_natCast]

namespace Term

/-! ## Checked execution -/

/-- Evaluation of a `Term` with Aeneas checked signed arithmetic on the input words `σ`. A shift
is `x <<< σ j`. A form is `x * x`, `x * y`, their difference or sum, `y * y` and the final sum,
each a checked step. -/
noncomputable def exec {ty : IScalarTy} (σ : ℕ → IScalar ty) : Term → Result (IScalar ty)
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
  | .shl a j => do
      let x ← exec σ a
      x <<< σ j
  | .form minus a b => do
      let x ← exec σ a
      let y ← exec σ b
      let p ← x * x
      let q ← x * y
      let r ← if minus then p - q else p + q
      let t ← y * y
      r + t

private theorem tryMk_of_word {ty : IScalarTy} {x v : ℤ}
    (h : word (Box.signed ty.numBits) x = some v) :
    ∃ z, IScalar.tryMk ty x = ok z ∧ z.val = v := by
  simp only [word] at h
  split_ifs at h with inside
  cases h
  exact tryMk_of_mem inside

private theorem binary_of_run {ty : IScalarTy} {ra rb : Result (IScalar ty)}
    {oa ob : Option ℤ} {f : ℤ → ℤ → ℤ} {op : IScalar ty → IScalar ty → Result (IScalar ty)}
    (hop : ∀ x y, op x y = IScalar.tryMk ty (f x.val y.val))
    (iha : ∀ {v}, oa = some v → ∃ z, ra = ok z ∧ z.val = v)
    (ihb : ∀ {v}, ob = some v → ∃ z, rb = ok z ∧ z.val = v) {v : ℤ}
    (h : (oa.bind fun x => ob.bind fun y => word (Box.signed ty.numBits) (f x y)) = some v) :
    ∃ z, (do let x ← ra; let y ← rb; op x y) = ok z ∧ z.val = v := by
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  obtain ⟨za, ea, va⟩ := iha hx
  obtain ⟨zb, eb, vb⟩ := ihb hy
  rw [ea, eb, bind_tc_ok, bind_tc_ok, hop, va, vb]
  exact tryMk_of_word hxy

/-- Checked execution in the Aeneas model succeeds wherever `run` does in the width of the word
type, with the same value. -/
theorem exec_of_run {ty : IScalarTy} {σ : ℕ → IScalar ty} {e : Term} {v : ℤ}
    (h : run ty.numBits (fun i => (σ i).val) e = some v) :
    ∃ z, exec σ e = ok z ∧ z.val = v := by
  induction e generalizing σ v with
  | const n => exact tryMk_of_word h
  | var i =>
      have inside : (Box.signed ty.numBits).Mem (σ i).val := val_mem_wordBox (σ i)
      simp only [run, word_of_mem inside, Option.some.injEq] at h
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
  | shl a j iha =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, shifted⟩ := h
      obtain ⟨za, ea, va⟩ := iha hx
      split_ifs at shifted with amount
      subst va
      have shiftedValue := eq_of_word shifted
      have inside : (wordBox ty).Mem (za.val * 2 ^ (σ j).val.toNat) :=
        shiftedValue ▸ mem_of_word shifted
      obtain ⟨z, call, value⟩ := shiftLeft_of_mem za (σ j) amount inside
      exact ⟨z, by simp only [exec, ea, bind_tc_ok, call], value.trans shiftedValue⟩
  | form minus a b iha ihb =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, p, hp, q, hq, r, hr, t, ht, hv⟩ := h
      obtain ⟨za, ea, va⟩ := iha hx
      obtain ⟨zb, eb, vb⟩ := ihb hy
      subst va vb
      obtain ⟨zp, ep, vp⟩ := tryMk_of_word hp
      obtain ⟨zq, eq, vq⟩ := tryMk_of_word hq
      obtain ⟨zt, et, vt⟩ := tryMk_of_word ht
      subst vp vq vt
      cases minus
      · rw [if_neg Bool.false_ne_true] at hr
        obtain ⟨zr, er, vr⟩ := tryMk_of_word hr
        subst vr
        obtain ⟨z, ez, vz⟩ := tryMk_of_word hv
        refine ⟨z, ?_, vz⟩
        simp only [exec, ea, eb, bind_tc_ok, mul_eq_tryMk, ep, eq, Bool.false_eq_true,
          ↓reduceIte, add_eq_tryMk, er, et, ez]
      · rw [if_pos rfl] at hr
        obtain ⟨zr, er, vr⟩ := tryMk_of_word hr
        subst vr
        obtain ⟨z, ez, vz⟩ := tryMk_of_word hv
        refine ⟨z, ?_, vz⟩
        simp only [exec, ea, eb, bind_tc_ok, mul_eq_tryMk, ep, eq, ↓reduceIte, sub_eq_tryMk,
          er, et, add_eq_tryMk, ez]

/-- A term that fits the word executes in the Aeneas model without failure, to its value,
whenever each input word lies in its box. -/
theorem exec_of_fits {ty : IScalarTy} {env : ℕ → Box} {σ : ℕ → IScalar ty}
    (hσ : ∀ i, (env i).Mem (σ i).val) {e : Term} (h : fits ty.numBits env e = true) :
    ∃ z, exec σ e = ok z ∧ z.val = eval (fun i => (σ i).val) e :=
  exec_of_run (run_eq_eval hσ e h)

/-- Checked execution of an embedded `Expr` is its checked execution. -/
theorem exec_ofExpr {ty : IScalarTy} (σ : ℕ → IScalar ty) (e : Expr) :
    exec σ (ofExpr e) = RangeKernel.exec σ e := by
  induction e generalizing σ with
  | const n => rfl
  | var i => rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      simp only [ofExpr, exec, RangeKernel.exec, iha, ihb]
  | pos a iha => simp only [ofExpr, exec, RangeKernel.exec, iha]
  | share n a b iha ihb => simp only [ofExpr, exec, RangeKernel.exec, iha, ihb]

/-! ## Casts of results -/

/-- The term fits the signed word of `bits` bits and its interval lies in the cast target
`target`. -/
noncomputable def castFits (bits : ℕ) (target : Box) (env : ℕ → Box) (e : Term) : Bool :=
  fits bits env e && (bound env e).within target

/-- If `castFits` holds for an unsigned target, the term executes to a word whose Aeneas cast to
that type keeps the value of the term, whenever each input word lies in its box. -/
theorem exec_hcast_of_castFits {ty : IScalarTy} {tgt : UScalarTy} {env : ℕ → Box}
    {σ : ℕ → IScalar ty} (hσ : ∀ i, (env i).Mem (σ i).val) {e : Term}
    (h : castFits ty.numBits (unsignedBox tgt) env e = true) :
    ∃ z, exec σ e = ok z ∧ ((IScalar.hcast tgt z).val : ℤ) = eval (fun i => (σ i).val) e := by
  simp only [castFits, Bool.and_eq_true] at h
  obtain ⟨z, call, value⟩ := exec_of_fits hσ h.1
  refine ⟨z, call, ?_⟩
  rw [(hcast_val_eq_iff z).2 (value ▸ Box.mem_of_within h.2 (eval_mem_bound hσ e)), value]

/-- If `castFits` holds for a signed target, the term executes to a word whose Aeneas cast to
that type keeps the value of the term, whenever each input word lies in its box. -/
theorem exec_cast_of_castFits {ty tgt : IScalarTy} {env : ℕ → Box} {σ : ℕ → IScalar ty}
    (hσ : ∀ i, (env i).Mem (σ i).val) {e : Term}
    (h : castFits ty.numBits (wordBox tgt) env e = true) :
    ∃ z, exec σ e = ok z ∧ (IScalar.cast tgt z).val = eval (fun i => (σ i).val) e := by
  simp only [castFits, Bool.and_eq_true] at h
  obtain ⟨z, call, value⟩ := exec_of_fits hσ h.1
  refine ⟨z, call, ?_⟩
  rw [(cast_val_eq_iff z).2 (value ▸ Box.mem_of_within h.2 (eval_mem_bound hσ e)), value]

end Term

end Navier.HangingFaceFluxSource.RangeKernel
