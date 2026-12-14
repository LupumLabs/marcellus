import Max.Heat.RollingCapture
import Max.Heat.HarmonicLiftTwoLies
import Max.Heat.HarmonicLiftMinimax

/-! # From an accepted Rust schedule to a physical experiment bound -/

namespace Max.HarmonicLiftVerified

open Aeneas Aeneas.Std Result MaxRollingSource.rolling
open AdaptiveProbes HarmonicLiftBatches HarmonicLiftRobust RollingCapture

set_option autoImplicit false

variable {digits budget : U32} {blocks : Slice U32}

/-- Every erasure retries the current probe. The verified budget covers
the nonerased answers, including up to two hidden errors. -/
theorem sufficient {Q : Type*} {ask : Q → Word → Prop}
    (sel : Selects ask digits.val)
    (run : verify_rolling_schedule digits budget blocks = ok (core.result.Result.Ok ())) (u : ℕ) :
    Sequential ask {w | w.length = digits.val} (budget.val + u) u 2 :=
  HarmonicLiftRolling.sufficient sel (fits_of_verified run) u

theorem experiments
    (run : verify_rolling_schedule digits budget blocks = ok (core.result.Result.Ok ())) (u : ℕ) :
    Sequential mixed {w | w.length = digits.val} (budget.val + u) u 2 ∧
    Sequential (bounded digits.val) {w | w.length = digits.val} (budget.val + u) u 2 :=
  ⟨sufficient (mixed_selects _) run u, sufficient (bounded_selects _) run u⟩

/-- Whenever the all-length upper bound fits the word budget, the
verifier accepts some certificate with that budget. -/
theorem certificate_exists (room : RollingBound.budget digits.val ≤ budget.val) :
    ∃ cs, verify_rolling_schedule digits budget cs = ok (core.result.Result.Ok ()) :=
  (certificate_iff digits budget).mpr (HarmonicLiftTwoLies.fits_budget _ room)

/-- Existence of an accepted slice decides the unrestricted experiment
budget, including the empty word and any number of visible erasures. -/
theorem certificate_iff_win {Q : Type*} {ask : Q → Word → Prop}
    (model : Represented ask digits.val) (sel : Selects ask digits.val) (u : ℕ) :
    (∃ cs, verify_rolling_schedule digits budget cs = ok (core.result.Result.Ok ())) ↔
      Sequential ask {w | w.length = digits.val} (budget.val+u) u 2 := by
  rw [certificate_iff, HarmonicLiftMinimax.uniform_iff model sel, Nat.add_sub_cancel]

/-- The synthesized list itself has an accepted representation. -/
theorem synthesized {cs : List ℕ} {q : ℕ} (room : digits.val+q = budget.val)
    (plan : HarmonicLiftRolling.synthesize digits.val 0 q = some cs) :
    ∃ blocks : Slice U32, blocks.val.map UScalar.val = cs ∧
      verify_rolling_schedule digits budget blocks = ok (core.result.Result.Ok ()) := by
  apply verified_of_accepts
  simpa only [Nat.add_zero, room] using HarmonicLiftRolling.synthesize_accepts plan

/-- A successful list gives the upper bound. Recomputing just the
preceding capacity excludes every cheaper strategy, even outside
the rolling family. The empty word needs no such lower certificate. -/
theorem optimal {Q : Type*} {ask : Q → Word → Prop} {q cap : ℕ}
    (model : Represented ask digits.val) (sel : Selects ask digits.val)
    (cost : budget.val = digits.val + q + 1)
    (run : verify_rolling_schedule digits budget blocks = ok (core.result.Result.Ok ()))
    (prev : HarmonicLiftRolling.capacity q 0 = some cap) (miss : cap < digits.val)
    (k u : ℕ) :
    Sequential ask {x | x.length = digits.val} k u 2 ↔ budget.val + u ≤ k := by
  rw [HarmonicLiftMinimax.uniform_iff model sel]
  constructor
  · intro fit
    by_contra short
    have smaller := (fit.recheck.pad (show k-u ≤ digits.val+q by omega)).uniform
    obtain ⟨_, read, le⟩ :=
      (HarmonicLiftRolling.fits_iff_capacity (h := digits.val) (g := 0) (q := q)).mp smaller
    rw [prev, Option.some.injEq] at read
    omega
  exact fun room => ((fits_of_verified run).recheck.pad (by omega)).uniform

def hundred : Slice U32 :=
  ⟨[9#u32, 9#u32, 8#u32, 8#u32, 8#u32, 7#u32, 7#u32, 6#u32, 6#u32,
    5#u32, 5#u32, 5#u32, 4#u32, 4#u32, 3#u32, 3#u32, 2#u32, 1#u32],
    by change 18 ≤ Usize.max; scalar_tac⟩

theorem hundred_verified :
    verify_rolling_schedule 100#u32 126#u32 hundred = ok (core.result.Result.Ok ()) := by
  obtain ⟨r, run, iffOk⟩ := verify_rolling_schedule_spec 100#u32 126#u32 hundred
  exact run.trans (congrArg _ (iffOk.mpr (by decide +kernel)))

theorem hundred_digits (u : ℕ) :
    Sequential (bounded 100) {w | w.length = 100} (126 + u) u 2 :=
  (experiments hundred_verified u).2

theorem hundred_optimal (k u : ℕ) :
    Sequential (bounded 100) {w | w.length = 100} k u 2 ↔ 126 + u ≤ k :=
  optimal (ask := bounded 100) (digits := 100#u32) (budget := 126#u32) (q := 25)
    (fun d => HarmonicLiftExterior.divider_drive 100 d.val) (bounded_selects 100)
    rfl hundred_verified HarmonicLiftRolling.capacity_25 (by decide) k u

end Max.HarmonicLiftVerified
