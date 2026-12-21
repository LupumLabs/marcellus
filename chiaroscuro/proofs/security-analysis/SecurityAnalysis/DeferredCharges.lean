/-
  Machine-checked proofs of multi-period deferred charges, balance-sheet
  roll-forward conservation, Kraft Cheese / International Telephone &
  Telegraph permanent surplus-bypass overstatement, pure income-account
  cycle self-cancellation, capitalization buildup illusion, L1/L_inf period
  distortion bounds with first-peak attainment, zero-deferral immediate
  expensing identity, and surplus-writeoff / capitalization monotonicity
  (Graham and Dodd, Security Analysis, Ch. 32, pp. 431-433).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.deferred_charges

namespace SecurityAnalysis

/-- Per-period newly capitalized deferred charge `cash_outlay - expensed`. -/
def dcCap (p : KernelDeferredChargePeriod) : ℕ :=
  p.cash_outlay_incurred.val - p.expensed_to_income.val

/-- Per-period absolute income-account deferral distortion `|cap - amort|`. -/
def dcAbsDist (p : KernelDeferredChargePeriod) : ℕ :=
  ((dcCap p : ℤ) - (p.amortized_to_income.val : ℤ)).natAbs

/-- Sum of `cash_outlay_incurred` over a list of periods. -/
def dcOutlaySum : List KernelDeferredChargePeriod → ℕ
  | [] => 0
  | p :: ps => p.cash_outlay_incurred.val + dcOutlaySum ps

/-- Sum of `expensed_to_income` over a list of periods. -/
def dcExpensedSum : List KernelDeferredChargePeriod → ℕ
  | [] => 0
  | p :: ps => p.expensed_to_income.val + dcExpensedSum ps

/-- Sum of newly capitalized additions `cash_outlay - expensed` over a list. -/
def dcCapSum : List KernelDeferredChargePeriod → ℕ
  | [] => 0
  | p :: ps => dcCap p + dcCapSum ps

/-- Sum of `amortized_to_income` over a list of periods. -/
def dcAmortSum : List KernelDeferredChargePeriod → ℕ
  | [] => 0
  | p :: ps => p.amortized_to_income.val + dcAmortSum ps

/-- Sum of `written_off_to_surplus` over a list of periods. -/
def dcSurplusSum : List KernelDeferredChargePeriod → ℕ
  | [] => 0
  | p :: ps => p.written_off_to_surplus.val + dcSurplusSum ps

/-- Sum of `reported_earnings` over a list of periods. -/
def dcReportedSum : List KernelDeferredChargePeriod → ℤ
  | [] => 0
  | p :: ps => p.reported_earnings.val + dcReportedSum ps

/-- Sum of immediate cash-expensed earnings `reported + amort - cap` over a list. -/
def dcCashExpensedSum : List KernelDeferredChargePeriod → ℤ
  | [] => 0
  | p :: ps =>
      (p.reported_earnings.val + (p.amortized_to_income.val : ℤ) - (dcCap p : ℤ)) +
        dcCashExpensedSum ps

/-- `L1` sum of per-period absolute deferral distortions `|cap - amort|`. -/
def dcTotalAbsDist : List KernelDeferredChargePeriod → ℕ
  | [] => 0
  | p :: ps => dcAbsDist p + dcTotalAbsDist ps

/-- `L_inf` maximum of per-period absolute deferral distortions `|cap - amort|`. -/
def dcMaxAbsDist : List KernelDeferredChargePeriod → ℕ
  | [] => 0
  | p :: ps => max (dcAbsDist p) (dcMaxAbsDist ps)

/-- Exact signed mathematical balance after running a prefix of periods from `opening`. -/
def dcBalanceInt (opening : ℕ) (ps : List KernelDeferredChargePeriod) : ℤ :=
  (opening : ℤ) + (dcCapSum ps : ℤ) - (dcAmortSum ps : ℤ) - (dcSurplusSum ps : ℤ)

private theorem dcOutlaySum_append (l1 l2 : List KernelDeferredChargePeriod) :
    dcOutlaySum (l1 ++ l2) = dcOutlaySum l1 + dcOutlaySum l2 := by
  induction l1 with
  | nil => simp [dcOutlaySum]
  | cons x xs ih => simp [dcOutlaySum, ih]; omega

private theorem dcExpensedSum_append (l1 l2 : List KernelDeferredChargePeriod) :
    dcExpensedSum (l1 ++ l2) = dcExpensedSum l1 + dcExpensedSum l2 := by
  induction l1 with
  | nil => simp [dcExpensedSum]
  | cons x xs ih => simp [dcExpensedSum, ih]; omega

private theorem dcCapSum_append (l1 l2 : List KernelDeferredChargePeriod) :
    dcCapSum (l1 ++ l2) = dcCapSum l1 + dcCapSum l2 := by
  induction l1 with
  | nil => simp [dcCapSum]
  | cons x xs ih => simp [dcCapSum, ih]; omega

private theorem dcAmortSum_append (l1 l2 : List KernelDeferredChargePeriod) :
    dcAmortSum (l1 ++ l2) = dcAmortSum l1 + dcAmortSum l2 := by
  induction l1 with
  | nil => simp [dcAmortSum]
  | cons x xs ih => simp [dcAmortSum, ih]; omega

private theorem dcSurplusSum_append (l1 l2 : List KernelDeferredChargePeriod) :
    dcSurplusSum (l1 ++ l2) = dcSurplusSum l1 + dcSurplusSum l2 := by
  induction l1 with
  | nil => simp [dcSurplusSum]
  | cons x xs ih => simp [dcSurplusSum, ih]; omega

private theorem dcReportedSum_append (l1 l2 : List KernelDeferredChargePeriod) :
    dcReportedSum (l1 ++ l2) = dcReportedSum l1 + dcReportedSum l2 := by
  induction l1 with
  | nil => simp [dcReportedSum]
  | cons x xs ih => simp [dcReportedSum, ih]; ring

private theorem dcCashExpensedSum_append (l1 l2 : List KernelDeferredChargePeriod) :
    dcCashExpensedSum (l1 ++ l2) = dcCashExpensedSum l1 + dcCashExpensedSum l2 := by
  induction l1 with
  | nil => simp [dcCashExpensedSum]
  | cons x xs ih => simp [dcCashExpensedSum, ih]; ring

private theorem dcTotalAbsDist_append (l1 l2 : List KernelDeferredChargePeriod) :
    dcTotalAbsDist (l1 ++ l2) = dcTotalAbsDist l1 + dcTotalAbsDist l2 := by
  induction l1 with
  | nil => simp [dcTotalAbsDist]
  | cons x xs ih => simp [dcTotalAbsDist, ih]; omega

private theorem dcMaxAbsDist_append (l1 l2 : List KernelDeferredChargePeriod) :
    dcMaxAbsDist (l1 ++ l2) = max (dcMaxAbsDist l1) (dcMaxAbsDist l2) := by
  induction l1 with
  | nil => simp [dcMaxAbsDist]
  | cons x xs ih => simp [dcMaxAbsDist, ih, Nat.max_assoc]

private theorem dcOutlaySum_take_succ (l : List KernelDeferredChargePeriod) (k : ℕ) (hk : k < l.length) :
    dcOutlaySum (l.take (k + 1)) = dcOutlaySum (l.take k) + l[k].cash_outlay_incurred.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, dcOutlaySum_append]
  simp [dcOutlaySum]

private theorem dcExpensedSum_take_succ (l : List KernelDeferredChargePeriod) (k : ℕ) (hk : k < l.length) :
    dcExpensedSum (l.take (k + 1)) = dcExpensedSum (l.take k) + l[k].expensed_to_income.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, dcExpensedSum_append]
  simp [dcExpensedSum]

private theorem dcCapSum_take_succ (l : List KernelDeferredChargePeriod) (k : ℕ) (hk : k < l.length) :
    dcCapSum (l.take (k + 1)) = dcCapSum (l.take k) + dcCap l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, dcCapSum_append]
  simp [dcCapSum]

private theorem dcAmortSum_take_succ (l : List KernelDeferredChargePeriod) (k : ℕ) (hk : k < l.length) :
    dcAmortSum (l.take (k + 1)) = dcAmortSum (l.take k) + l[k].amortized_to_income.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, dcAmortSum_append]
  simp [dcAmortSum]

private theorem dcSurplusSum_take_succ (l : List KernelDeferredChargePeriod) (k : ℕ) (hk : k < l.length) :
    dcSurplusSum (l.take (k + 1)) = dcSurplusSum (l.take k) + l[k].written_off_to_surplus.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, dcSurplusSum_append]
  simp [dcSurplusSum]

private theorem dcReportedSum_take_succ (l : List KernelDeferredChargePeriod) (k : ℕ) (hk : k < l.length) :
    dcReportedSum (l.take (k + 1)) = dcReportedSum (l.take k) + l[k].reported_earnings.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, dcReportedSum_append]
  simp [dcReportedSum]

private theorem dcCashExpensedSum_take_succ (l : List KernelDeferredChargePeriod) (k : ℕ) (hk : k < l.length) :
    dcCashExpensedSum (l.take (k + 1)) =
      dcCashExpensedSum (l.take k) +
        (l[k].reported_earnings.val + (l[k].amortized_to_income.val : ℤ) - (dcCap l[k] : ℤ)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, dcCashExpensedSum_append]
  simp [dcCashExpensedSum]

private theorem dcTotalAbsDist_take_succ (l : List KernelDeferredChargePeriod) (k : ℕ) (hk : k < l.length) :
    dcTotalAbsDist (l.take (k + 1)) = dcTotalAbsDist (l.take k) + dcAbsDist l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, dcTotalAbsDist_append]
  simp [dcTotalAbsDist]

private theorem dcMaxAbsDist_take_succ (l : List KernelDeferredChargePeriod) (k : ℕ) (hk : k < l.length) :
    dcMaxAbsDist (l.take (k + 1)) = max (dcMaxAbsDist (l.take k)) (dcAbsDist l[k]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, dcMaxAbsDist_append]
  simp [dcMaxAbsDist]

private theorem dcCashExpensedSum_bridge (l : List KernelDeferredChargePeriod) :
    dcCashExpensedSum l = dcReportedSum l + (dcAmortSum l : ℤ) - (dcCapSum l : ℤ) := by
  induction l with
  | nil => simp [dcCashExpensedSum, dcReportedSum, dcAmortSum, dcCapSum]
  | cons x xs ih =>
    simp [dcCashExpensedSum, dcReportedSum, dcAmortSum, dcCapSum, ih]
    ring

private theorem dcOutlaySum_partition (l : List KernelDeferredChargePeriod)
    (hvalid : ∀ k, (hk : k < l.length) → l[k].expensed_to_income.val ≤ l[k].cash_outlay_incurred.val) :
    dcOutlaySum l = dcExpensedSum l + dcCapSum l := by
  induction l with
  | nil => simp [dcOutlaySum, dcExpensedSum, dcCapSum]
  | cons x xs ih =>
    have hx : x.expensed_to_income.val ≤ x.cash_outlay_incurred.val := by
      have h0 := hvalid 0 (by simp)
      simpa using h0
    have hxs : ∀ k, (hk : k < xs.length) →
        xs[k].expensed_to_income.val ≤ xs[k].cash_outlay_incurred.val := by
      intro k hk
      have hk1 := hvalid (k + 1) (by simp; omega)
      simpa using hk1
    have hrest := ih hxs
    simp [dcOutlaySum, dcExpensedSum, dcCapSum, dcCap]
    omega

private theorem dcTotalAbsDist_triangle (l : List KernelDeferredChargePeriod) :
    ((dcCapSum l : ℤ) - (dcAmortSum l : ℤ)).natAbs ≤ dcTotalAbsDist l := by
  induction l with
  | nil => simp [dcCapSum, dcAmortSum, dcTotalAbsDist]
  | cons x xs ih =>
    simp only [dcCapSum, dcAmortSum, dcTotalAbsDist, dcAbsDist, Nat.cast_add]
    have hsplit :
        ((dcCap x : ℤ) + (dcCapSum xs : ℤ)) -
          ((x.amortized_to_income.val : ℤ) + (dcAmortSum xs : ℤ)) =
        ((dcCap x : ℤ) - (x.amortized_to_income.val : ℤ)) +
          ((dcCapSum xs : ℤ) - (dcAmortSum xs : ℤ)) := by ring
    rw [hsplit]
    have htri := Int.natAbs_add_le
      ((dcCap x : ℤ) - (x.amortized_to_income.val : ℤ))
      ((dcCapSum xs : ℤ) - (dcAmortSum xs : ℤ))
    omega

private theorem dcTotalAbsDist_le_mul_max (l : List KernelDeferredChargePeriod) :
    dcTotalAbsDist l ≤ l.length * dcMaxAbsDist l := by
  induction l with
  | nil => simp [dcTotalAbsDist, dcMaxAbsDist]
  | cons x xs ih =>
    simp only [dcTotalAbsDist, dcMaxAbsDist, List.length_cons]
    have h1 : dcAbsDist x ≤ max (dcAbsDist x) (dcMaxAbsDist xs) := Nat.le_max_left _ _
    have h2 : dcMaxAbsDist xs ≤ max (dcAbsDist x) (dcMaxAbsDist xs) := Nat.le_max_right _ _
    have h3 : xs.length * dcMaxAbsDist xs ≤ xs.length * max (dcAbsDist x) (dcMaxAbsDist xs) :=
      Nat.mul_le_mul_left xs.length h2
    calc dcAbsDist x + dcTotalAbsDist xs
        ≤ max (dcAbsDist x) (dcMaxAbsDist xs) + xs.length * dcMaxAbsDist xs := by omega
      _ ≤ max (dcAbsDist x) (dcMaxAbsDist xs) +
            xs.length * max (dcAbsDist x) (dcMaxAbsDist xs) := by omega
      _ = (xs.length + 1) * max (dcAbsDist x) (dcMaxAbsDist xs) := by ring

private theorem dcMaxAbsDist_le_total (l : List KernelDeferredChargePeriod) :
    dcMaxAbsDist l ≤ dcTotalAbsDist l := by
  induction l with
  | nil => simp [dcMaxAbsDist, dcTotalAbsDist]
  | cons x xs ih =>
    simp only [dcMaxAbsDist, dcTotalAbsDist]
    omega

private theorem dcAbsDist_le_dcMaxAbsDist {l : List KernelDeferredChargePeriod}
    {p : KernelDeferredChargePeriod} (hmem : p ∈ l) :
    dcAbsDist p ≤ dcMaxAbsDist l := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [dcMaxAbsDist]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact Nat.le_max_left _ _
    · exact le_trans (ih hmem') (Nat.le_max_right _ _)

private theorem dc_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem dc_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

private theorem dc_loop_unfold_done {α β : Type} {f : α → Result (ControlFlow α β)}
    {x : α} {r : β} (h : f x = ok (done r)) :
    loop f x = ok r := by
  rw [loop]; simp [h]

private theorem dc_loop_unfold_cont {α β : Type} {f : α → Result (ControlFlow α β)}
    {x x' : α} (h : f x = ok (cont x')) :
    loop f x = loop f x' := by
  rw [loop]; simp [h]

private theorem dc_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem dc_usize_add_one_wp (i : Std.Usize) (h : i.val + 1 ≤ UScalar.max UScalarTy.Usize) :
    (i + 1#usize) ⦃ j => j.val = i.val + 1 ⦄ := by
  have hspec := UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  obtain ⟨j, hj_eq, hj_val⟩ := WP.spec_imp_exists hspec
  rw [hj_eq, WP.spec_ok]; simpa using hj_val

private theorem dc_slice_index_wp {α : Type} (s : Slice α) (i : Std.Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i ⦃ x => x = s.val[i.val]'hi ⦄ := by
  have hspec := Slice.index_usize_spec s i (by scalar_tac)
  obtain ⟨x, hx_eq, hx_val⟩ := WP.spec_imp_exists hspec
  rw [hx_eq, WP.spec_ok]; simpa using hx_val

private theorem dc_slice_is_empty_wp {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s ⦃ b => b = true ↔ s.val.length = 0 ⦄ := by
  have hspec := core.slice.Slice.is_empty_spec s
  obtain ⟨b, hb_eq, hb_val⟩ := WP.spec_imp_exists hspec
  rw [hb_eq, WP.spec_ok, hb_val]

private theorem dc_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem dc_u128_gt_zero_iff (x : Std.U128) :
    decide (x > 0#u128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem dc_i128_gt_zero_iff (x : Std.I128) :
    decide (x > 0#i128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem dc_i128_eq_zero_iff (x : Std.I128) :
    decide (x = 0#i128) = true ↔ x.val = 0 := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; subst h; decide
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem dc_zero_acc_val : accVal wide.SignedAcc256.ZERO = 0 := by
  have h : wide.SignedAcc256.ZERO =
      { pos := { hi := 0#u128, lo := 0#u128 }, neg := { hi := 0#u128, lo := 0#u128 } } := by
    unfold wide.SignedAcc256.ZERO; rfl
  rw [h]; unfold accVal u256Val; decide

private theorem dc_u256_zero_hi (lo : Std.U128) :
    u256Val { hi := 0#u128, lo } = lo.val := by
  unfold u256Val
  have h0 : (0#u128).val = 0 := by decide
  simp [h0]

private theorem dc_u256_hi_eq_zero (u : U256) (h : ¬ (u.hi != 0#u128) = true) :
    u256Val u = u.lo.val := by
  have hhi : u.hi.val = 0 := by simpa [bne_iff_ne] using h
  unfold u256Val; rw [hhi, zero_mul, zero_add]

private theorem dc_ratio_ordering_eq_less (ro : RatioOrdering) :
    wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq ro RatioOrdering.Less ⦃ b =>
      b = true ↔ ro = RatioOrdering.Less ⦄ := by
  unfold wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq
  rw [WP.spec_ok]
  cases ro <;> simp [wide.RatioOrdering.read_discriminant]

private theorem dc_u128_abs_diff_spec (a b : Std.U128) :
    deferred_charges.u128_abs_diff a b ⦃ d =>
      d.val = ((a.val : ℤ) - (b.val : ℤ)).natAbs ⦄ := by
  unfold deferred_charges.u128_abs_diff
  by_cases hge : a >= b
  · simp only [hge, ↓reduceIte]
    have hle : b.val ≤ a.val := by scalar_tac
    apply dc_mono_wp (dc_u128_sub_wp a b hle); intro d hd
    omega
  · simp only [hge, ↓reduceIte]
    have hle : a.val ≤ b.val := by scalar_tac
    apply dc_mono_wp (dc_u128_sub_wp b a hle); intro d hd
    omega

private theorem dc_acc_add_u128_diff_spec (acc : wide.SignedAcc256) (add_val sub_val : Std.U128) :
    deferred_charges.acc_add_u128_diff acc add_val sub_val ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc + (add_val.val : ℤ) - (sub_val.val : ℤ) ⦄ := by
  unfold deferred_charges.acc_add_u128_diff
  apply dc_bind_wp (add_u256_u128_spec acc.pos add_val); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some pos =>
    dsimp only at ho
    apply dc_bind_wp (add_u256_u128_spec acc.neg sub_val); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some neg =>
      dsimp only at ho1
      rw [WP.spec_ok]
      unfold accVal
      have hp : (u256Val pos : ℤ) = (u256Val acc.pos : ℤ) + (add_val.val : ℤ) := by
        exact_mod_cast ho
      have hn : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (sub_val.val : ℤ) := by
        exact_mod_cast ho1
      linarith

private theorem dc_sub_i128_checked_spec (a b : Std.I128) :
    deferred_charges.sub_i128_checked a b ⦃ o =>
      match o with
      | none => True
      | some d => d.val = a.val - b.val ⦄ := by
  unfold deferred_charges.sub_i128_checked
  apply dc_bind_wp (acc_add_i128_spec wide.SignedAcc256.ZERO a); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some acc1 =>
    dsimp only at ho
    apply dc_bind_wp (non_negative_i128_to_u128_spec b); intro o1 ho1
    cases o1 with
    | none =>
      dsimp only at ho1
      apply dc_bind_wp (negative_i128_magnitude_spec b); intro o2 ho2
      cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some b_mag =>
        dsimp only at ho2
        apply dc_bind_wp (add_u256_u128_spec acc1.pos b_mag); intro o3 ho3
        cases o3 with
        | none => rw [WP.spec_ok]; trivial
        | some pos =>
          dsimp only at ho3
          apply dc_mono_wp (acc_to_i128_spec { acc1 with pos }); intro o4 ho4
          cases o4 with
          | none => trivial
          | some d =>
            dsimp only at ho4
            have hp : (u256Val pos : ℤ) = (u256Val acc1.pos : ℤ) + (b_mag.val : ℤ) := by
              exact_mod_cast ho3
            have hz := dc_zero_acc_val
            unfold accVal at hz ho4 ho
            linarith [hz, ho, ho2.1, ho4, hp]
    | some b_u =>
      dsimp only at ho1
      apply dc_bind_wp (add_u256_u128_spec acc1.neg b_u); intro o2 ho2
      cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some neg =>
        dsimp only at ho2
        apply dc_mono_wp (acc_to_i128_spec { acc1 with neg }); intro o3 ho3
        cases o3 with
        | none => trivial
        | some d =>
          dsimp only at ho3
          have hn : (u256Val neg : ℤ) = (u256Val acc1.neg : ℤ) + (b_u.val : ℤ) := by
            exact_mod_cast ho2
          have hz := dc_zero_acc_val
          unfold accVal at hz ho3 ho
          linarith [hz, ho, ho1.1, ho3, hn]

private theorem dc_sub_i128_u128_checked_spec (a : Std.I128) (b : Std.U128) :
    deferred_charges.sub_i128_u128_checked a b ⦃ o =>
      match o with
      | none => True
      | some d => d.val = a.val - (b.val : ℤ) ⦄ := by
  unfold deferred_charges.sub_i128_u128_checked
  apply dc_bind_wp (acc_add_i128_spec wide.SignedAcc256.ZERO a); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some acc1 =>
    dsimp only at ho
    apply dc_bind_wp (add_u256_u128_spec acc1.neg b); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some neg =>
      dsimp only at ho1
      apply dc_mono_wp (acc_to_i128_spec { acc1 with neg }); intro o2 ho2
      cases o2 with
      | none => trivial
      | some d =>
        dsimp only at ho2
        have hn : (u256Val neg : ℤ) = (u256Val acc1.neg : ℤ) + (b.val : ℤ) := by
          exact_mod_cast ho1
        have hz := dc_zero_acc_val
        unfold accVal at hz ho2 ho
        linarith [hz, ho, ho2, hn]

private theorem dc_validate_periods_loop_spec
    (periods : Slice KernelDeferredChargePeriod)
    (n : ℕ) :
    ∀ (i : Std.Usize) (hi : i.val ≤ periods.val.length),
      periods.val.length - i.val = n →
      (∀ k, (hk : k < i.val) →
        (periods.val[k]'(Nat.lt_of_lt_of_le hk hi)).expensed_to_income.val ≤
          (periods.val[k]'(Nat.lt_of_lt_of_le hk hi)).cash_outlay_incurred.val) →
      deferred_charges.validate_deferred_periods_loop periods i ⦃ res =>
        match res with
        | core.result.Result.Ok _ =>
          ∀ k, (hk : k < periods.val.length) →
            periods.val[k].expensed_to_income.val ≤ periods.val[k].cash_outlay_incurred.val
        | core.result.Result.Err (DeferredChargeKernelError.ExpensedExceedsOutlay idx) =>
          ∃ hidx : idx.val < periods.val.length,
            (periods.val[idx.val]'hidx).cash_outlay_incurred.val <
              (periods.val[idx.val]'hidx).expensed_to_income.val ∧
            ∀ k, (hk : k < idx.val) →
              (periods.val[k]'(Nat.lt_trans hk hidx)).expensed_to_income.val ≤
                (periods.val[k]'(Nat.lt_trans hk hidx)).cash_outlay_incurred.val
        | core.result.Result.Err _ => False ⦄ := by
  induction n with
  | zero =>
    intro i hi hdiff hprev
    have hnotlt : ¬ (i < Slice.len periods) := by scalar_tac
    have hbody : deferred_charges.validate_deferred_periods_loop.body periods i =
        ok (done (core.result.Result.Ok ())) := by
      unfold deferred_charges.validate_deferred_periods_loop.body
      simp [hnotlt]
    unfold deferred_charges.validate_deferred_periods_loop
    rw [dc_loop_unfold_done hbody, WP.spec_ok]
    intro k hk
    exact hprev k (by omega)
  | succ m ih =>
    intro i hi hdiff hprev
    have hlt_nat : i.val < periods.val.length := by omega
    have hlt : i < Slice.len periods := by scalar_tac
    obtain ⟨p, hp_eq, hp_get⟩ := WP.spec_imp_exists (dc_slice_index_wp periods i hlt_nat)
    by_cases hexp : p.expensed_to_income > p.cash_outlay_incurred
    · have hbody : deferred_charges.validate_deferred_periods_loop.body periods i =
          ok (done (core.result.Result.Err
            (DeferredChargeKernelError.ExpensedExceedsOutlay i))) := by
        unfold deferred_charges.validate_deferred_periods_loop.body
        rw [if_pos hlt, hp_eq, bind_tc_ok, if_pos hexp]
      unfold deferred_charges.validate_deferred_periods_loop
      rw [dc_loop_unfold_done hbody, WP.spec_ok]
      refine ⟨hlt_nat, ?_, hprev⟩
      rw [← hp_get]; scalar_tac
    · have hp_le : p.expensed_to_income.val ≤ p.cash_outlay_incurred.val := by scalar_tac
      have hi1_bound : i.val + 1 ≤ UScalar.max UScalarTy.Usize := by
        have hlen_le : periods.val.length ≤ UScalar.max UScalarTy.Usize := by scalar_tac
        omega
      obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists (dc_usize_add_one_wp i hi1_bound)
      have hbody : deferred_charges.validate_deferred_periods_loop.body periods i =
          ok (cont i2) := by
        unfold deferred_charges.validate_deferred_periods_loop.body
        rw [if_pos hlt, hp_eq, bind_tc_ok, if_neg hexp, hi2_eq, bind_tc_ok]
      unfold deferred_charges.validate_deferred_periods_loop
      rw [dc_loop_unfold_cont hbody]
      apply ih i2 (by omega) (by omega)
      intro k hk
      by_cases hki : k < i.val
      · exact hprev k hki
      · have hkeq : k = i.val := by omega
        subst hkeq
        simpa [hp_get] using hp_le

private theorem dcCapSum_le_mul_pow (l : List KernelDeferredChargePeriod) :
    dcCapSum l ≤ l.length * 2 ^ 128 := by
  induction l with
  | nil => simp [dcCapSum]
  | cons x xs ih =>
    simp only [dcCapSum, List.length_cons]
    have hx : dcCap x < 2 ^ 128 := by
      unfold dcCap
      have hco : x.cash_outlay_incurred.val < 2 ^ 128 := by scalar_tac
      omega
    have hmul : (xs.length + 1) * 2 ^ 128 = xs.length * 2 ^ 128 + 2 ^ 128 := by ring
    omega

private theorem dc_step_balance_roll_forward_spec
    (bal : U256) (p : KernelDeferredChargePeriod) (i : Std.Usize)
    (hvalid : p.expensed_to_income.val ≤ p.cash_outlay_incurred.val)
    (hbal_ub : u256Val bal ≤ 33 * 2 ^ 128) :
    deferred_charges.step_balance_roll_forward bal p i ⦃ res =>
      match res with
      | core.result.Result.Ok next =>
        p.amortized_to_income.val + p.written_off_to_surplus.val ≤ u256Val bal + dcCap p ∧
        (u256Val next : ℤ) =
          (u256Val bal : ℤ) + (dcCap p : ℤ) -
            (p.amortized_to_income.val : ℤ) - (p.written_off_to_surplus.val : ℤ)
      | core.result.Result.Err (DeferredChargeKernelError.DeferredBalanceOverdraft idx) =>
        idx = i ∧ u256Val bal + dcCap p < p.amortized_to_income.val + p.written_off_to_surplus.val
      | core.result.Result.Err _ => False ⦄ := by
  unfold deferred_charges.step_balance_roll_forward
  apply dc_bind_wp (dc_u128_sub_wp p.cash_outlay_incurred p.expensed_to_income hvalid)
  intro cap_add hcap
  apply dc_bind_wp (add_u256_u128_spec bal cap_add); intro o ho
  cases o with
  | none =>
    exfalso
    have hca_lt : cap_add.val < 2 ^ 128 := by scalar_tac
    have hpow : 34 * 2 ^ 128 < 2 ^ 256 := by norm_num
    have hlt : u256Val bal + cap_add.val < 2 ^ 256 := by omega
    exact Nat.not_le_of_lt hlt ho
  | some avail =>
    dsimp only at ho
    have havail : u256Val avail = u256Val bal + dcCap p := by rw [ho, hcap]; rfl
    apply dc_bind_wp (add_u256_u128_spec { hi := 0#u128, lo := p.amortized_to_income }
      p.written_off_to_surplus); intro o1 ho1
    cases o1 with
    | none =>
      exfalso
      rw [dc_u256_zero_hi] at ho1
      have ha_lt : p.amortized_to_income.val < 2 ^ 128 := by scalar_tac
      have hs_lt : p.written_off_to_surplus.val < 2 ^ 128 := by scalar_tac
      have hpow : 2 * 2 ^ 128 < 2 ^ 256 := by norm_num
      have hlt : p.amortized_to_income.val + p.written_off_to_surplus.val < 2 ^ 256 := by omega
      exact Nat.not_le_of_lt hlt ho1
    | some draw =>
      dsimp only at ho1
      have hdraw : u256Val draw = p.amortized_to_income.val + p.written_off_to_surplus.val := by
        rw [ho1, dc_u256_zero_hi]
      apply dc_bind_wp (cmp_u256_spec avail draw); intro ro hro
      apply dc_bind_wp (dc_ratio_ordering_eq_less ro); intro b hb
      by_cases hbt : b = true
      · rw [if_pos hbt, WP.spec_ok]
        have hless : u256Val avail < u256Val draw := hro.1.mp (hb.mp hbt)
        exact ⟨rfl, by omega⟩
      · rw [if_neg hbt]
        have hnot_less : ro ≠ RatioOrdering.Less := fun h => hbt (hb.mpr h)
        have hge : u256Val draw ≤ u256Val avail := by
          cases ro with
          | Less => exact absurd rfl hnot_less
          | Equal => have := hro.2.1.mp rfl; unfold u256Val; omega
          | Greater => have := hro.2.2.mp rfl; unfold u256Val; omega
        apply dc_bind_wp (sub_u256_spec avail draw); intro o2 ho2
        cases o2 with
        | none => exact absurd ho2 (Nat.not_lt_of_ge hge)
        | some next =>
          dsimp only at ho2
          rw [WP.spec_ok]
          refine ⟨by omega, ?_⟩
          have hsub : (u256Val next : ℤ) + (u256Val draw : ℤ) = (u256Val avail : ℤ) := by
            exact_mod_cast ho2
          have havail_z : (u256Val avail : ℤ) = (u256Val bal : ℤ) + (dcCap p : ℤ) := by
            exact_mod_cast havail
          have hdraw_z : (u256Val draw : ℤ) =
              (p.amortized_to_income.val : ℤ) + (p.written_off_to_surplus.val : ℤ) := by
            exact_mod_cast hdraw
          linarith

private theorem dc_validate_roll_forward_loop_spec
    (opening : Std.U128)
    (periods : Slice KernelDeferredChargePeriod)
    (hlen32 : periods.val.length ≤ 32)
    (hvalid : ∀ k, (hk : k < periods.val.length) →
      periods.val[k].expensed_to_income.val ≤ periods.val[k].cash_outlay_incurred.val)
    (n : ℕ) :
    ∀ (bal : U256) (i : Std.Usize),
      i.val ≤ periods.val.length →
      periods.val.length - i.val = n →
      (u256Val bal : ℤ) = dcBalanceInt opening.val (periods.val.take i.val) →
      (∀ k, k ≤ i.val → 0 ≤ dcBalanceInt opening.val (periods.val.take k)) →
      deferred_charges.validate_deferred_roll_forward_loop periods bal i ⦃ res =>
        match res with
        | core.result.Result.Ok end_bal =>
          (u256Val end_bal : ℤ) = dcBalanceInt opening.val periods.val ∧
          ∀ k, k ≤ periods.val.length → 0 ≤ dcBalanceInt opening.val (periods.val.take k)
        | core.result.Result.Err (DeferredChargeKernelError.DeferredBalanceOverdraft idx) =>
          idx.val < periods.val.length ∧
          dcBalanceInt opening.val (periods.val.take (idx.val + 1)) < 0 ∧
          ∀ k, k ≤ idx.val → 0 ≤ dcBalanceInt opening.val (periods.val.take k)
        | core.result.Result.Err _ => False ⦄ := by
  induction n with
  | zero =>
    intro bal i hi hdiff hbal hnonneg
    have hnotlt : ¬ (i < Slice.len periods) := by scalar_tac
    have hieq : i.val = periods.val.length := by omega
    have hbody : deferred_charges.validate_deferred_roll_forward_loop.body periods bal i =
        ok (done (core.result.Result.Ok bal)) := by
      unfold deferred_charges.validate_deferred_roll_forward_loop.body
      simp [hnotlt]
    unfold deferred_charges.validate_deferred_roll_forward_loop
    rw [dc_loop_unfold_done hbody, WP.spec_ok]
    rw [hieq, List.take_length] at hbal
    exact ⟨hbal, fun k hk => hnonneg k (by omega)⟩
  | succ m ih =>
    intro bal i hi hdiff hbal hnonneg
    have hlt_nat : i.val < periods.val.length := by omega
    have hlt : i < Slice.len periods := by scalar_tac
    obtain ⟨p, hp_eq, hp_get⟩ := WP.spec_imp_exists (dc_slice_index_wp periods i hlt_nat)
    have hp_valid : p.expensed_to_income.val ≤ p.cash_outlay_incurred.val := by
      rw [hp_get]; exact hvalid i.val hlt_nat
    have hbal_ub : u256Val bal ≤ 33 * 2 ^ 128 := by
      have hop_lt : opening.val < 2 ^ 128 := by scalar_tac
      have hcap_le : dcCapSum (periods.val.take i.val) ≤ (periods.val.take i.val).length * 2 ^ 128 :=
        dcCapSum_le_mul_pow _
      have htake_le : (periods.val.take i.val).length ≤ 32 := by simp; omega
      have hcap_32 : dcCapSum (periods.val.take i.val) ≤ 32 * 2 ^ 128 :=
        Nat.le_trans hcap_le (Nat.mul_le_mul_right _ htake_le)
      unfold dcBalanceInt at hbal
      omega
    obtain ⟨r, hr_eq, hr_spec⟩ :=
      WP.spec_imp_exists (dc_step_balance_roll_forward_spec bal p i hp_valid hbal_ub)
    have hbal_succ : dcBalanceInt opening.val (periods.val.take (i.val + 1)) =
        (u256Val bal : ℤ) + (dcCap p : ℤ) -
          (p.amortized_to_income.val : ℤ) - (p.written_off_to_surplus.val : ℤ) := by
      unfold dcBalanceInt at hbal ⊢
      rw [dcCapSum_take_succ periods.val i.val hlt_nat,
          dcAmortSum_take_succ periods.val i.val hlt_nat,
          dcSurplusSum_take_succ periods.val i.val hlt_nat]
      rw [← hp_get]
      push_cast
      linarith
    cases r with
    | Ok next =>
      dsimp only at hr_spec
      have hi1_bound : i.val + 1 ≤ UScalar.max UScalarTy.Usize := by
        have hlen_le : periods.val.length ≤ UScalar.max UScalarTy.Usize := by scalar_tac
        omega
      obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists (dc_usize_add_one_wp i hi1_bound)
      have hbody : deferred_charges.validate_deferred_roll_forward_loop.body periods bal i =
          ok (cont (next, i2)) := by
        unfold deferred_charges.validate_deferred_roll_forward_loop.body
        simp [hlt, hp_eq, hr_eq, hi2_eq,
          core.result.Result.Insts.CoreOpsTry.branch]
      unfold deferred_charges.validate_deferred_roll_forward_loop
      rw [dc_loop_unfold_cont hbody]
      apply ih next i2 (by omega) (by omega)
      · rw [hi2_val, hbal_succ, hr_spec.2]
      · intro k hk
        by_cases hki : k ≤ i.val
        · exact hnonneg k hki
        · have hkeq : k = i.val + 1 := by omega
          subst hkeq
          rw [hbal_succ, ← hr_spec.2]
          omega
    | Err e =>
      have hbody : deferred_charges.validate_deferred_roll_forward_loop.body periods bal i =
          ok (done (core.result.Result.Err e)) := by
        unfold deferred_charges.validate_deferred_roll_forward_loop.body
        simp [hlt, hp_eq, hr_eq,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      unfold deferred_charges.validate_deferred_roll_forward_loop
      rw [dc_loop_unfold_done hbody, WP.spec_ok]
      cases e with
      | DeferredBalanceOverdraft idx =>
        dsimp only at hr_spec
        rcases hr_spec with ⟨hidx_eq, hover⟩
        subst hidx_eq
        refine ⟨hlt_nat, ?_, hnonneg⟩
        omega
      | Overflow => exact hr_spec
      | EmptyPeriods => exact hr_spec
      | TooManyPeriods => exact hr_spec
      | ExpensedExceedsOutlay _ => exact hr_spec

private theorem dc_step_deferred_period_spec
    (state : DeferredLoopAcc) (p : KernelDeferredChargePeriod) (i : Std.Usize)
    (hvalid : p.expensed_to_income.val ≤ p.cash_outlay_incurred.val) :
    deferred_charges.step_deferred_period state p i ⦃ o =>
      match o with
      | none => True
      | some next =>
        next.total_outlays.val = state.total_outlays.val + p.cash_outlay_incurred.val ∧
        next.total_expensed.val = state.total_expensed.val + p.expensed_to_income.val ∧
        next.total_capitalized.val = state.total_capitalized.val + dcCap p ∧
        next.total_amortized.val = state.total_amortized.val + p.amortized_to_income.val ∧
        next.total_surplus_writeoffs.val =
          state.total_surplus_writeoffs.val + p.written_off_to_surplus.val ∧
        accVal next.reported_acc = accVal state.reported_acc + p.reported_earnings.val ∧
        accVal next.cash_expensed_acc =
          accVal state.cash_expensed_acc +
            (p.reported_earnings.val + (p.amortized_to_income.val : ℤ) - (dcCap p : ℤ)) ∧
        next.total_abs_distortion.val = state.total_abs_distortion.val + dcAbsDist p ∧
        (if i.val = 0 then
            next.max_abs_distortion.val = dcAbsDist p ∧ next.peak_index.val = 0
         else if dcAbsDist p > state.max_abs_distortion.val then
            next.max_abs_distortion.val = dcAbsDist p ∧ next.peak_index.val = i.val
         else
            next.max_abs_distortion.val = state.max_abs_distortion.val ∧
              next.peak_index.val = state.peak_index.val) ⦄ := by
  unfold deferred_charges.step_deferred_period
  apply dc_bind_wp (dc_u128_sub_wp p.cash_outlay_incurred p.expensed_to_income hvalid)
  intro cap_add hcap
  have hcap_eq : cap_add.val = dcCap p := hcap
  apply dc_bind_wp (dc_checked_add_wp state.total_outlays p.cash_outlay_incurred); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some total_outlays =>
    dsimp only at ho
    apply dc_bind_wp (dc_checked_add_wp state.total_expensed p.expensed_to_income); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some total_expensed =>
      dsimp only at ho1
      apply dc_bind_wp (dc_checked_add_wp state.total_capitalized cap_add); intro o2 ho2
      cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some total_capitalized =>
        dsimp only at ho2
        apply dc_bind_wp (dc_checked_add_wp state.total_amortized p.amortized_to_income); intro o3 ho3
        cases o3 with
        | none => rw [WP.spec_ok]; trivial
        | some total_amortized =>
          dsimp only at ho3
          apply dc_bind_wp (dc_checked_add_wp state.total_surplus_writeoffs
            p.written_off_to_surplus); intro o4 ho4
          cases o4 with
          | none => rw [WP.spec_ok]; trivial
          | some total_surplus_writeoffs =>
            dsimp only at ho4
            apply dc_bind_wp (acc_add_i128_spec state.reported_acc p.reported_earnings)
            intro o5 ho5
            cases o5 with
            | none => rw [WP.spec_ok]; trivial
            | some reported_acc =>
              dsimp only at ho5
              apply dc_bind_wp (acc_add_i128_spec state.cash_expensed_acc p.reported_earnings)
              intro o6 ho6
              cases o6 with
              | none => rw [WP.spec_ok]; trivial
              | some c1 =>
                dsimp only at ho6
                apply dc_bind_wp (dc_acc_add_u128_diff_spec c1 p.amortized_to_income cap_add)
                intro o7 ho7
                cases o7 with
                | none => rw [WP.spec_ok]; trivial
                | some cash_expensed_acc =>
                  dsimp only at ho7
                  apply dc_bind_wp (dc_u128_abs_diff_spec cap_add p.amortized_to_income)
                  intro abs_dist habs
                  have habs_eq : abs_dist.val = dcAbsDist p := by
                    rw [habs, hcap_eq]; rfl
                  apply dc_bind_wp (dc_checked_add_wp state.total_abs_distortion abs_dist)
                  intro o8 ho8
                  cases o8 with
                  | none => rw [WP.spec_ok]; trivial
                  | some total_abs_distortion =>
                    dsimp only at ho8
                    by_cases hi0 : i = 0#usize
                    · simp only [hi0, ↓reduceIte, WP.spec_ok]
                      have hiz : (0#usize).val = 0 := by decide
                      refine ⟨ho, ho1, by rw [ho2, hcap_eq], ho3, ho4, ho5, ?_,
                        by rw [ho8, habs_eq], ?_⟩
                      · rw [ho7, ho6, hcap_eq]; ring
                      · simp [hiz, habs_eq]
                    · simp only [hi0, ↓reduceIte]
                      have hi_ne : i.val ≠ 0 := by intro h; apply hi0; scalar_tac
                      by_cases hgt : abs_dist > state.max_abs_distortion
                      · simp only [hgt, ↓reduceIte, WP.spec_ok]
                        have hgt_nat : dcAbsDist p > state.max_abs_distortion.val := by
                          rw [← habs_eq]; scalar_tac
                        refine ⟨ho, ho1, by rw [ho2, hcap_eq], ho3, ho4, ho5, ?_,
                          by rw [ho8, habs_eq], ?_⟩
                        · rw [ho7, ho6, hcap_eq]; ring
                        · simp [hi_ne, hgt_nat, habs_eq]
                      · simp only [hgt, ↓reduceIte, WP.spec_ok]
                        have hle_nat : ¬ (dcAbsDist p > state.max_abs_distortion.val) := by
                          rw [← habs_eq]; scalar_tac
                        refine ⟨ho, ho1, by rw [ho2, hcap_eq], ho3, ho4, ho5, ?_,
                          by rw [ho8, habs_eq], ?_⟩
                        · rw [ho7, ho6, hcap_eq]; ring
                        · simp [hi_ne, hle_nat]

private theorem dc_accumulate_loop_spec
    (periods : Slice KernelDeferredChargePeriod)
    (hvalid : ∀ k, (hk : k < periods.val.length) →
      periods.val[k].expensed_to_income.val ≤ periods.val[k].cash_outlay_incurred.val)
    (n : ℕ) :
    ∀ (state : DeferredLoopAcc) (i : Std.Usize) (hi : i.val ≤ periods.val.length),
      periods.val.length - i.val = n →
      state.total_outlays.val = dcOutlaySum (periods.val.take i.val) →
      state.total_expensed.val = dcExpensedSum (periods.val.take i.val) →
      state.total_capitalized.val = dcCapSum (periods.val.take i.val) →
      state.total_amortized.val = dcAmortSum (periods.val.take i.val) →
      state.total_surplus_writeoffs.val = dcSurplusSum (periods.val.take i.val) →
      accVal state.reported_acc = dcReportedSum (periods.val.take i.val) →
      accVal state.cash_expensed_acc = dcCashExpensedSum (periods.val.take i.val) →
      state.total_abs_distortion.val = dcTotalAbsDist (periods.val.take i.val) →
      state.max_abs_distortion.val = dcMaxAbsDist (periods.val.take i.val) →
      (0 < i.val →
        ∃ hp : state.peak_index.val < i.val,
          dcAbsDist (periods.val[state.peak_index.val]'(Nat.lt_of_lt_of_le hp hi)) =
            state.max_abs_distortion.val ∧
          ∀ j, (hj : j < state.peak_index.val) →
            dcAbsDist (periods.val[j]'(Nat.lt_of_lt_of_le (Nat.lt_trans hj hp) hi)) <
              state.max_abs_distortion.val) →
      deferred_charges.accumulate_deferred_periods_loop periods state i ⦃ o =>
        match o with
        | none => True
        | some acc =>
          acc.total_outlays.val = dcOutlaySum periods.val ∧
          acc.total_expensed.val = dcExpensedSum periods.val ∧
          acc.total_capitalized.val = dcCapSum periods.val ∧
          acc.total_amortized.val = dcAmortSum periods.val ∧
          acc.total_surplus_writeoffs.val = dcSurplusSum periods.val ∧
          accVal acc.reported_acc = dcReportedSum periods.val ∧
          accVal acc.cash_expensed_acc = dcCashExpensedSum periods.val ∧
          acc.total_abs_distortion.val = dcTotalAbsDist periods.val ∧
          acc.max_abs_distortion.val = dcMaxAbsDist periods.val ∧
          (0 < periods.val.length →
            ∃ hp : acc.peak_index.val < periods.val.length,
              dcAbsDist (periods.val[acc.peak_index.val]'hp) = acc.max_abs_distortion.val ∧
              ∀ j, (hj : j < acc.peak_index.val) →
                dcAbsDist (periods.val[j]'(Nat.lt_trans hj hp)) < acc.max_abs_distortion.val) ⦄ := by
  induction n with
  | zero =>
    intro state i hi hdiff hout hexp hcap ham hsur hrep hce htot hmax hpeak
    have hnotlt : ¬ (i < Slice.len periods) := by scalar_tac
    have hieq : i.val = periods.val.length := by omega
    have hbody : deferred_charges.accumulate_deferred_periods_loop.body periods state i =
        ok (done (some state)) := by
      unfold deferred_charges.accumulate_deferred_periods_loop.body
      simp [hnotlt]
    unfold deferred_charges.accumulate_deferred_periods_loop
    rw [dc_loop_unfold_done hbody, WP.spec_ok]
    rw [hieq, List.take_length] at hout hexp hcap ham hsur hrep hce htot hmax
    refine ⟨hout, hexp, hcap, ham, hsur, hrep, hce, htot, hmax, ?_⟩
    intro hpos
    obtain ⟨hp, h1, h2⟩ := hpeak (by omega)
    exact ⟨by omega, h1, h2⟩
  | succ m ih =>
    intro state i hi hdiff hout hexp hcap ham hsur hrep hce htot hmax hpeak
    have hlt_nat : i.val < periods.val.length := by omega
    have hlt : i < Slice.len periods := by scalar_tac
    obtain ⟨p, hp_eq, hp_get⟩ := WP.spec_imp_exists (dc_slice_index_wp periods i hlt_nat)
    have hp_valid : p.expensed_to_income.val ≤ p.cash_outlay_incurred.val := by
      rw [hp_get]; exact hvalid i.val hlt_nat
    obtain ⟨o, ho_eq, ho_spec⟩ :=
      WP.spec_imp_exists (dc_step_deferred_period_spec state p i hp_valid)
    cases o with
    | none =>
      have hbody : deferred_charges.accumulate_deferred_periods_loop.body periods state i =
          ok (done none) := by
        unfold deferred_charges.accumulate_deferred_periods_loop.body
        simp [hlt, hp_eq, ho_eq]
      unfold deferred_charges.accumulate_deferred_periods_loop
      rw [dc_loop_unfold_done hbody, WP.spec_ok]
      trivial
    | some next =>
      dsimp only at ho_spec
      rcases ho_spec with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      have hi1_bound : i.val + 1 ≤ UScalar.max UScalarTy.Usize := by
        have hlen_le : periods.val.length ≤ UScalar.max UScalarTy.Usize := by scalar_tac
        omega
      obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists (dc_usize_add_one_wp i hi1_bound)
      have hbody : deferred_charges.accumulate_deferred_periods_loop.body periods state i =
          ok (cont (next, i2)) := by
        unfold deferred_charges.accumulate_deferred_periods_loop.body
        simp [hlt, hp_eq, ho_eq, hi2_eq]
      unfold deferred_charges.accumulate_deferred_periods_loop
      rw [dc_loop_unfold_cont hbody]
      have hmax_next : next.max_abs_distortion.val = dcMaxAbsDist (periods.val.take (i.val + 1)) := by
        rw [dcMaxAbsDist_take_succ periods.val i.val hlt_nat, ← hmax, ← hp_get]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte] at h9
          have htake0 : dcMaxAbsDist (periods.val.take 0) = 0 := by simp [dcMaxAbsDist]
          rw [hi0, htake0] at hmax
          omega
        · simp only [hi0, ↓reduceIte] at h9
          by_cases hgt : dcAbsDist p > state.max_abs_distortion.val
          · simp only [hgt, ↓reduceIte] at h9; omega
          · simp only [hgt, ↓reduceIte] at h9; omega
      have hi2_le : i2.val ≤ periods.val.length := by omega
      have hpeak_next : 0 < i2.val →
          ∃ hp : next.peak_index.val < i2.val,
            dcAbsDist (periods.val[next.peak_index.val]'(Nat.lt_of_lt_of_le hp hi2_le)) =
              next.max_abs_distortion.val ∧
            ∀ j, (hj : j < next.peak_index.val) →
              dcAbsDist (periods.val[j]'(Nat.lt_of_lt_of_le (Nat.lt_trans hj hp) hi2_le)) <
                next.max_abs_distortion.val := by
        intro _
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte] at h9
          refine ⟨by omega, ?_, fun j hj => by omega⟩
          rw [h9.1]
          have h0eq : next.peak_index.val = i.val := by omega
          simp [h0eq, ← hp_get]
        · simp only [hi0, ↓reduceIte] at h9
          by_cases hgt : dcAbsDist p > state.max_abs_distortion.val
          · simp only [hgt, ↓reduceIte] at h9
            refine ⟨by omega, ?_, ?_⟩
            · rw [h9.1]
              have heq : next.peak_index.val = i.val := h9.2
              simp [heq, ← hp_get]
            · intro j hj
              have hjlt : j < i.val := by omega
              have hmem : periods.val[j]'(by omega) ∈ periods.val.take i.val := by
                rw [List.mem_iff_getElem]
                refine ⟨j, by simp; omega, by simp⟩
              have hle_max := dcAbsDist_le_dcMaxAbsDist hmem
              omega
          · simp only [hgt, ↓reduceIte] at h9
            obtain ⟨hp, hp1, hp2⟩ := hpeak (by omega)
            refine ⟨by omega, ?_, ?_⟩
            · rw [h9.1]; simpa [h9.2] using hp1
            · intro j hj
              rw [h9.1]
              exact hp2 j (by omega)
      have hi2_diff : periods.val.length - i2.val = m := by
        rw [hi2_val, ← Nat.sub_sub, hdiff]; rfl
      apply ih next i2 hi2_le hi2_diff
      · rw [hi2_val, dcOutlaySum_take_succ periods.val i.val hlt_nat, ← hout, ← hp_get]; exact h1
      · rw [hi2_val, dcExpensedSum_take_succ periods.val i.val hlt_nat, ← hexp, ← hp_get]; exact h2
      · rw [hi2_val, dcCapSum_take_succ periods.val i.val hlt_nat, ← hcap, ← hp_get]; exact h3
      · rw [hi2_val, dcAmortSum_take_succ periods.val i.val hlt_nat, ← ham, ← hp_get]; exact h4
      · rw [hi2_val, dcSurplusSum_take_succ periods.val i.val hlt_nat, ← hsur, ← hp_get]; exact h5
      · rw [hi2_val, dcReportedSum_take_succ periods.val i.val hlt_nat, ← hrep, ← hp_get]; exact h6
      · rw [hi2_val, dcCashExpensedSum_take_succ periods.val i.val hlt_nat, ← hce, ← hp_get]; exact h7
      · rw [hi2_val, dcTotalAbsDist_take_succ periods.val i.val hlt_nat, ← htot, ← hp_get]; exact h8
      · rw [hi2_val]; exact hmax_next
      · exact hpeak_next

/-- Theorem 1: Complete functional specification and strict validation precedence for
    `evaluate_deferred_charges` (`EmptyPeriods` < `TooManyPeriods` <
    first-offending `ExpensedExceedsOutlay` < first-offending `DeferredBalanceOverdraft` <
    `Overflow`). -/
theorem evaluate_deferred_charges_spec
    (opening : Std.U128)
    (periods : Slice KernelDeferredChargePeriod) :
    evaluate_deferred_charges opening periods ⦃ res =>
      match res with
      | core.result.Result.Err DeferredChargeKernelError.EmptyPeriods =>
        periods.val.length = 0
      | core.result.Result.Err DeferredChargeKernelError.TooManyPeriods =>
        32 < periods.val.length
      | core.result.Result.Err (DeferredChargeKernelError.ExpensedExceedsOutlay idx) =>
        0 < periods.val.length ∧ periods.val.length ≤ 32 ∧
        ∃ hidx : idx.val < periods.val.length,
          (periods.val[idx.val]'hidx).cash_outlay_incurred.val <
            (periods.val[idx.val]'hidx).expensed_to_income.val ∧
          ∀ k, (hk : k < idx.val) →
            (periods.val[k]'(by omega)).expensed_to_income.val ≤
              (periods.val[k]'(by omega)).cash_outlay_incurred.val
      | core.result.Result.Err (DeferredChargeKernelError.DeferredBalanceOverdraft idx) =>
        0 < periods.val.length ∧ periods.val.length ≤ 32 ∧
        (∀ k, (hk : k < periods.val.length) →
          periods.val[k].expensed_to_income.val ≤ periods.val[k].cash_outlay_incurred.val) ∧
        idx.val < periods.val.length ∧
        dcBalanceInt opening.val (periods.val.take (idx.val + 1)) < 0 ∧
        ∀ k, k ≤ idx.val → 0 ≤ dcBalanceInt opening.val (periods.val.take k)
      | core.result.Result.Err DeferredChargeKernelError.Overflow =>
        0 < periods.val.length ∧ periods.val.length ≤ 32 ∧
        (∀ k, (hk : k < periods.val.length) →
          periods.val[k].expensed_to_income.val ≤ periods.val[k].cash_outlay_incurred.val) ∧
        ∀ k, k ≤ periods.val.length → 0 ≤ dcBalanceInt opening.val (periods.val.take k)
      | core.result.Result.Ok audit =>
        0 < periods.val.length ∧ periods.val.length ≤ 32 ∧
        (∀ k, (hk : k < periods.val.length) →
          periods.val[k].expensed_to_income.val ≤ periods.val[k].cash_outlay_incurred.val) ∧
        (∀ k, k ≤ periods.val.length → 0 ≤ dcBalanceInt opening.val (periods.val.take k)) ∧
        audit.period_count.val = periods.val.length ∧
        audit.opening_deferred_balance = opening ∧
        (audit.ending_deferred_balance.val : ℤ) = dcBalanceInt opening.val periods.val ∧
        audit.net_deferred_balance_change.val =
          (audit.ending_deferred_balance.val : ℤ) - (opening.val : ℤ) ∧
        audit.total_cash_outlays.val = dcOutlaySum periods.val ∧
        audit.total_expensed_to_income.val = dcExpensedSum periods.val ∧
        audit.total_capitalized_additions.val = dcCapSum periods.val ∧
        audit.total_amortized_to_income.val = dcAmortSum periods.val ∧
        audit.total_written_off_to_surplus.val = dcSurplusSum periods.val ∧
        audit.total_reported_earnings.val = dcReportedSum periods.val ∧
        audit.total_surplus_restored_earnings.val =
          audit.total_reported_earnings.val - (audit.total_written_off_to_surplus.val : ℤ) ∧
        audit.total_cash_expensed_earnings.val = dcCashExpensedSum periods.val ∧
        audit.cumulative_overstatement_vs_cash_expensing.val =
          audit.total_reported_earnings.val - audit.total_cash_expensed_earnings.val ∧
        audit.total_abs_period_deferral_distortion.val = dcTotalAbsDist periods.val ∧
        audit.max_abs_period_deferral_distortion.val = dcMaxAbsDist periods.val ∧
        (∃ hp : audit.peak_distortion_period_index.val < periods.val.length,
          dcAbsDist (periods.val[audit.peak_distortion_period_index.val]'hp) =
            audit.max_abs_period_deferral_distortion.val ∧
          ∀ j, (hj : j < audit.peak_distortion_period_index.val) →
            dcAbsDist (periods.val[j]'(by omega)) <
              audit.max_abs_period_deferral_distortion.val) ∧
        (audit.surplus_bypass_detected = true ↔ 0 < audit.total_written_off_to_surplus.val) ∧
        (audit.reported_overstates_cash_expensing = true ↔
          0 < audit.cumulative_overstatement_vs_cash_expensing.val) ∧
        (audit.deferral_cycle_self_canceled = true ↔
          audit.cumulative_overstatement_vs_cash_expensing.val = 0) ⦄ := by
  unfold evaluate_deferred_charges
  apply dc_bind_wp (dc_slice_is_empty_wp periods); intro b hb
  by_cases hbt : b = true
  · rw [if_pos hbt, WP.spec_ok]
    exact hb.mp hbt
  · rw [if_neg hbt]
    have hpos : 0 < periods.val.length := by
      have hne : periods.val.length ≠ 0 := fun h => hbt (hb.mpr h)
      omega
    have hmax_val : deferred_charges.MAX_DEFERRED_CHARGE_PERIODS.val = 32 := by
      unfold deferred_charges.MAX_DEFERRED_CHARGE_PERIODS; decide
    by_cases htoo : Slice.len periods > deferred_charges.MAX_DEFERRED_CHARGE_PERIODS
    · rw [if_pos htoo, WP.spec_ok]
      have hlen : (Slice.len periods).val = periods.val.length := by simp [Slice.len]
      have hgt : deferred_charges.MAX_DEFERRED_CHARGE_PERIODS.val < (Slice.len periods).val := by
        scalar_tac
      omega
    · rw [if_neg htoo]
      have hle32 : periods.val.length ≤ 32 := by
        have hlen : (Slice.len periods).val = periods.val.length := by simp [Slice.len]
        have hle : (Slice.len periods).val ≤ deferred_charges.MAX_DEFERRED_CHARGE_PERIODS.val := by
          scalar_tac
        omega
      have hval_wp := dc_validate_periods_loop_spec periods periods.val.length 0#usize
        (by simp) (by simp) (fun k hk => by simp at hk)
      apply dc_bind_wp hval_wp; intro r hr
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok]
        cases e with
        | ExpensedExceedsOutlay idx =>
          rcases hr with ⟨hidx, hlt, hprev⟩
          exact ⟨hpos, hle32, hidx, hlt, hprev⟩
        | EmptyPeriods => exact hr.elim
        | TooManyPeriods => exact hr.elim
        | DeferredBalanceOverdraft _ => exact hr.elim
        | Overflow => exact hr.elim
      | Ok _ =>
        dsimp only at hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        have hrf_wp := dc_validate_roll_forward_loop_spec opening periods hle32 hr periods.val.length
          { hi := 0#u128, lo := opening } 0#usize (by simp) (by simp)
          (by rw [dc_u256_zero_hi]; simp [dcBalanceInt, dcCapSum, dcAmortSum, dcSurplusSum])
          (fun k hk => by
            have hk0 : k = 0 := by simp at hk; exact hk
            subst hk0; simp [dcBalanceInt, dcCapSum, dcAmortSum, dcSurplusSum])
        apply dc_bind_wp hrf_wp; intro r1 hr1
        cases r1 with
        | Err e =>
          simp only [
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok, WP.spec_ok]
          cases e with
          | DeferredBalanceOverdraft idx => exact ⟨hpos, hle32, hr, hr1⟩
          | Overflow => exact hr1.elim
          | EmptyPeriods => exact hr1.elim
          | TooManyPeriods => exact hr1.elim
          | ExpensedExceedsOutlay _ => exact hr1.elim
        | Ok end_bal =>
          dsimp only at hr1
          simp only [bind_tc_ok]
          by_cases hhi : (end_bal.hi != 0#u128) = true
          · rw [if_pos hhi, WP.spec_ok]; exact ⟨hpos, hle32, hr, hr1.2⟩
          · rw [if_neg hhi]
            have hend_lo : (end_bal.lo.val : ℤ) = dcBalanceInt opening.val periods.val := by
              rw [← dc_u256_hi_eq_zero end_bal hhi]; exact hr1.1
            have hacc_wp := dc_accumulate_loop_spec periods hr periods.val.length
              { total_outlays := 0#u128, total_expensed := 0#u128,
                total_capitalized := 0#u128, total_amortized := 0#u128,
                total_surplus_writeoffs := 0#u128,
                reported_acc := wide.SignedAcc256.ZERO,
                cash_expensed_acc := wide.SignedAcc256.ZERO,
                total_abs_distortion := 0#u128, max_abs_distortion := 0#u128,
                peak_index := 0#usize } 0#usize
              (by simp) (by simp)
              (by simp [dcOutlaySum])
              (by simp [dcExpensedSum])
              (by simp [dcCapSum])
              (by simp [dcAmortSum])
              (by simp [dcSurplusSum])
              (by simp [dcReportedSum, dc_zero_acc_val])
              (by simp [dcCashExpensedSum, dc_zero_acc_val])
              (by simp [dcTotalAbsDist])
              (by simp [dcMaxAbsDist])
              (fun h => by simp at h)
            apply dc_bind_wp hacc_wp; intro o ho
            cases o with
            | none => rw [WP.spec_ok]; exact ⟨hpos, hle32, hr, hr1.2⟩
            | some acc =>
              dsimp only at ho
              apply dc_bind_wp (checked_sub_u128_to_i128_spec end_bal.lo opening); intro o1 ho1
              cases o1 with
              | none => rw [WP.spec_ok]; exact ⟨hpos, hle32, hr, hr1.2⟩
              | some net_chg =>
                dsimp only at ho1
                apply dc_bind_wp (acc_to_i128_spec acc.reported_acc); intro o2 ho2
                cases o2 with
                | none => rw [WP.spec_ok]; exact ⟨hpos, hle32, hr, hr1.2⟩
                | some tot_rep =>
                  dsimp only at ho2
                  apply dc_bind_wp (dc_sub_i128_u128_checked_spec tot_rep
                    acc.total_surplus_writeoffs); intro o3 ho3
                  cases o3 with
                  | none => rw [WP.spec_ok]; exact ⟨hpos, hle32, hr, hr1.2⟩
                  | some sur_rest =>
                    dsimp only at ho3
                    apply dc_bind_wp (acc_to_i128_spec acc.cash_expensed_acc); intro o4 ho4
                    cases o4 with
                    | none => rw [WP.spec_ok]; exact ⟨hpos, hle32, hr, hr1.2⟩
                    | some tot_ce =>
                      dsimp only at ho4
                      apply dc_bind_wp (dc_sub_i128_checked_spec tot_rep tot_ce); intro o5 ho5
                      cases o5 with
                      | none => rw [WP.spec_ok]; exact ⟨hpos, hle32, hr, hr1.2⟩
                      | some over =>
                        dsimp only at ho5
                        rw [WP.spec_ok]
                        rcases ho with ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, hpk⟩
                        refine ⟨hpos, hle32, hr, hr1.2, by simp [Slice.len], rfl, hend_lo, ho1,
                          ha1, ha2, ha3, ha4, ha5, by rw [ho2, ha6], ho3, by rw [ho4, ha7], ho5,
                          ha8, ha9, hpk hpos, dc_u128_gt_zero_iff _, dc_i128_gt_zero_iff _,
                          dc_i128_eq_zero_iff _⟩

/-- Theorem 2: Deferred-asset roll-forward and two-part cumulative earnings overstatement
    conservation:
    `ending = opening + total_cap - total_amort - total_surplus`,
    `total_outlays = total_expensed + total_cap`,
    `cumulative_overstatement = net_balance_change + total_surplus = total_cap - total_amort`,
    and `total_surplus_restored - total_cash_expensed = net_balance_change`. -/
theorem deferred_charges_roll_forward_and_overstatement_conservation
    (opening : Std.U128)
    (periods : Slice KernelDeferredChargePeriod)
    (audit : KernelDeferredChargeAudit)
    (h : evaluate_deferred_charges opening periods = ok (core.result.Result.Ok audit)) :
    (audit.ending_deferred_balance.val : ℤ) =
      (opening.val : ℤ) + (audit.total_capitalized_additions.val : ℤ) -
        (audit.total_amortized_to_income.val : ℤ) -
        (audit.total_written_off_to_surplus.val : ℤ) ∧
    audit.total_cash_outlays.val =
      audit.total_expensed_to_income.val + audit.total_capitalized_additions.val ∧
    audit.cumulative_overstatement_vs_cash_expensing.val =
      audit.net_deferred_balance_change.val + (audit.total_written_off_to_surplus.val : ℤ) ∧
    audit.cumulative_overstatement_vs_cash_expensing.val =
      (audit.total_capitalized_additions.val : ℤ) - (audit.total_amortized_to_income.val : ℤ) ∧
    audit.total_reported_earnings.val - audit.total_surplus_restored_earnings.val =
      (audit.total_written_off_to_surplus.val : ℤ) ∧
    audit.total_surplus_restored_earnings.val - audit.total_cash_expensed_earnings.val =
      audit.net_deferred_balance_change.val := by
  have hspec := evaluate_deferred_charges_spec opening periods
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, hval, _, _, _, hend, hnet, hout, hexp, hcap, ham, hsur,
    hrep, hrest, hce, hover, _, _, _, _, _, _⟩
  have hbridge := dcCashExpensedSum_bridge periods.val
  have hpart := dcOutlaySum_partition periods.val hval
  unfold dcBalanceInt at hend
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · omega
  · linarith
  · linarith
  · linarith
  · linarith

/-- Theorem 3: Pure income-account deferral cycle self-cancellation:
    when no deferred charges are bypassed to surplus (`total_surplus = 0`) and the ending
    deferred balance returns to the opening balance (`ending = opening`), cumulative
    reported earnings equal immediate cash-expensing earnings exactly (`overstatement = 0`
    and `deferral_cycle_self_canceled = true`). -/
theorem deferred_charges_pure_income_cycle_self_cancellation
    (opening : Std.U128)
    (periods : Slice KernelDeferredChargePeriod)
    (audit : KernelDeferredChargeAudit)
    (h : evaluate_deferred_charges opening periods = ok (core.result.Result.Ok audit))
    (hno_surplus : audit.total_written_off_to_surplus.val = 0)
    (hbal_return : audit.ending_deferred_balance.val = opening.val) :
    audit.net_deferred_balance_change.val = 0 ∧
    audit.cumulative_overstatement_vs_cash_expensing.val = 0 ∧
    audit.total_cash_expensed_earnings.val = audit.total_reported_earnings.val ∧
    audit.total_surplus_restored_earnings.val = audit.total_reported_earnings.val ∧
    audit.surplus_bypass_detected = false ∧
    audit.reported_overstates_cash_expensing = false ∧
    audit.deferral_cycle_self_canceled = true := by
  have hcons := deferred_charges_roll_forward_and_overstatement_conservation opening periods audit h
  have hspec := evaluate_deferred_charges_spec opening periods
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, hnet, _, _, _, _, _, _, hrest, _, hover, _, _, _,
    hsur_f, hover_f, hself_f⟩
  have hnet0 : audit.net_deferred_balance_change.val = 0 := by omega
  have hover0 : audit.cumulative_overstatement_vs_cash_expensing.val = 0 := by linarith [hcons.2.2.1]
  have hsur_false : audit.surplus_bypass_detected = false := by
    cases hb : audit.surplus_bypass_detected
    · rfl
    · have := hsur_f.mp hb; omega
  have hover_false : audit.reported_overstates_cash_expensing = false := by
    cases hb : audit.reported_overstates_cash_expensing
    · rfl
    · have := hover_f.mp hb; omega
  exact ⟨hnet0, hover0, by linarith, by linarith, hsur_false, hover_false, hself_f.mpr hover0⟩

/-- Theorem 4: Kraft Cheese / International Telephone & Telegraph permanent surplus-bypass
    overstatement law:
    whenever any deferred charge is written off directly to surplus (`total_surplus > 0`)
    and `ending >= opening`, cumulative earnings are permanently overstated by at least
    `total_surplus` (`> 0`), even if the ending deferred balance returns to opening. -/
theorem deferred_charges_kraft_cheese_permanent_surplus_bypass
    (opening : Std.U128)
    (periods : Slice KernelDeferredChargePeriod)
    (audit : KernelDeferredChargeAudit)
    (h : evaluate_deferred_charges opening periods = ok (core.result.Result.Ok audit))
    (hsur_pos : 0 < audit.total_written_off_to_surplus.val)
    (hbal_ge : opening.val ≤ audit.ending_deferred_balance.val) :
    audit.surplus_bypass_detected = true ∧
    (audit.total_written_off_to_surplus.val : ℤ) ≤
      audit.cumulative_overstatement_vs_cash_expensing.val ∧
    0 < audit.cumulative_overstatement_vs_cash_expensing.val ∧
    audit.total_cash_expensed_earnings.val < audit.total_reported_earnings.val ∧
    audit.reported_overstates_cash_expensing = true ∧
    audit.deferral_cycle_self_canceled = false ∧
    (audit.ending_deferred_balance.val = opening.val →
      audit.cumulative_overstatement_vs_cash_expensing.val =
        (audit.total_written_off_to_surplus.val : ℤ)) := by
  have hcons := deferred_charges_roll_forward_and_overstatement_conservation opening periods audit h
  have hspec := evaluate_deferred_charges_spec opening periods
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, hnet, _, _, _, _, _, _, _, _, hover, _, _, _,
    hsur_f, hover_f, hself_f⟩
  have hnet_nn : 0 ≤ audit.net_deferred_balance_change.val := by omega
  have hover_ge : (audit.total_written_off_to_surplus.val : ℤ) ≤
      audit.cumulative_overstatement_vs_cash_expensing.val := by
    linarith [hcons.2.2.1]
  have hover_pos : 0 < audit.cumulative_overstatement_vs_cash_expensing.val := by omega
  have hself_false : audit.deferral_cycle_self_canceled = false := by
    cases hb : audit.deferral_cycle_self_canceled
    · rfl
    · have := hself_f.mp hb; omega
  refine ⟨hsur_f.mpr hsur_pos, hover_ge, hover_pos, by linarith, hover_f.mpr hover_pos,
    hself_false, ?_⟩
  intro heq
  have hnet0 : audit.net_deferred_balance_change.val = 0 := by omega
  linarith [hcons.2.2.1]

/-- Theorem 5: Capitalization buildup illusion law:
    whenever the deferred-charge asset grows (`ending > opening`), reported cumulative
    earnings strictly overstate immediate cash-expensing earnings by at least the balance
    buildup (`net_deferred_balance_change > 0`). -/
theorem deferred_charges_capitalization_buildup_illusion
    (opening : Std.U128)
    (periods : Slice KernelDeferredChargePeriod)
    (audit : KernelDeferredChargeAudit)
    (h : evaluate_deferred_charges opening periods = ok (core.result.Result.Ok audit))
    (hgrow : opening.val < audit.ending_deferred_balance.val) :
    0 < audit.net_deferred_balance_change.val ∧
    audit.net_deferred_balance_change.val ≤
      audit.cumulative_overstatement_vs_cash_expensing.val ∧
    0 < audit.cumulative_overstatement_vs_cash_expensing.val ∧
    audit.total_cash_expensed_earnings.val < audit.total_reported_earnings.val ∧
    audit.reported_overstates_cash_expensing = true ∧
    audit.deferral_cycle_self_canceled = false := by
  have hcons := deferred_charges_roll_forward_and_overstatement_conservation opening periods audit h
  have hspec := evaluate_deferred_charges_spec opening periods
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, hnet, _, _, _, _, _, _, _, _, hover, _, _, _,
    _, hover_f, hself_f⟩
  have hnet_pos : 0 < audit.net_deferred_balance_change.val := by omega
  have hover_ge : audit.net_deferred_balance_change.val ≤
      audit.cumulative_overstatement_vs_cash_expensing.val := by
    linarith [hcons.2.2.1]
  have hover_pos : 0 < audit.cumulative_overstatement_vs_cash_expensing.val := by omega
  have hself_false : audit.deferral_cycle_self_canceled = false := by
    cases hb : audit.deferral_cycle_self_canceled
    · rfl
    · have := hself_f.mp hb; omega
  exact ⟨hnet_pos, hover_ge, hover_pos, by linarith, hover_f.mpr hover_pos, hself_false⟩

/-- Theorem 6: `L1`/`L_inf` period deferral distortion bounds and first-peak attainment:
    `|cumulative_overstatement| <= L1 <= period_count * L_inf`, `L_inf <= L1`,
    and `peak_distortion_period_index` is the first period attaining `L_inf`. -/
theorem deferred_charges_distortion_l1_linf_and_peak_attainment
    (opening : Std.U128)
    (periods : Slice KernelDeferredChargePeriod)
    (audit : KernelDeferredChargeAudit)
    (h : evaluate_deferred_charges opening periods = ok (core.result.Result.Ok audit)) :
    audit.cumulative_overstatement_vs_cash_expensing.val.natAbs ≤
      audit.total_abs_period_deferral_distortion.val ∧
    audit.max_abs_period_deferral_distortion.val ≤
      audit.total_abs_period_deferral_distortion.val ∧
    audit.total_abs_period_deferral_distortion.val ≤
      audit.period_count.val * audit.max_abs_period_deferral_distortion.val ∧
    ∃ hp : audit.peak_distortion_period_index.val < periods.val.length,
      dcAbsDist (periods.val[audit.peak_distortion_period_index.val]'hp) =
        audit.max_abs_period_deferral_distortion.val ∧
      ∀ j, (hj : j < audit.peak_distortion_period_index.val) →
        dcAbsDist (periods.val[j]'(by omega)) <
          audit.max_abs_period_deferral_distortion.val := by
  have hcons := deferred_charges_roll_forward_and_overstatement_conservation opening periods audit h
  have hspec := evaluate_deferred_charges_spec opening periods
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, hlen, _, _, _, _, _, hcap, ham, _, _, _, _, _, htot, hmax, hpeak,
    _, _, _⟩
  refine ⟨?_, ?_, ?_, hpeak⟩
  · rw [hcons.2.2.2.1, hcap, ham, htot]
    exact dcTotalAbsDist_triangle periods.val
  · rw [hmax, htot]; exact dcMaxAbsDist_le_total periods.val
  · rw [hlen, htot, hmax]; exact dcTotalAbsDist_le_mul_max periods.val

/-- Theorem 7: Zero-deferral immediate-expensing identity:
    when every period expenses all outlays directly (`expensed = outlay`), amortizes zero,
    and writes off zero to surplus, the deferred balance stays flat at `opening`,
    all distortions vanish (`L1 = L_inf = 0`, `peak_index = 0`), and reported earnings
    match immediate cash-expensing earnings exactly. -/
theorem deferred_charges_zero_deferral_immediate_expensing_identity
    (opening : Std.U128)
    (periods : Slice KernelDeferredChargePeriod)
    (audit : KernelDeferredChargeAudit)
    (h : evaluate_deferred_charges opening periods = ok (core.result.Result.Ok audit))
    (hzero : ∀ k, (hk : k < periods.val.length) →
      periods.val[k].expensed_to_income = periods.val[k].cash_outlay_incurred ∧
      periods.val[k].amortized_to_income.val = 0 ∧
      periods.val[k].written_off_to_surplus.val = 0) :
    audit.ending_deferred_balance.val = opening.val ∧
    audit.net_deferred_balance_change.val = 0 ∧
    audit.total_capitalized_additions.val = 0 ∧
    audit.total_amortized_to_income.val = 0 ∧
    audit.total_written_off_to_surplus.val = 0 ∧
    audit.total_cash_expensed_earnings.val = audit.total_reported_earnings.val ∧
    audit.cumulative_overstatement_vs_cash_expensing.val = 0 ∧
    audit.total_abs_period_deferral_distortion.val = 0 ∧
    audit.max_abs_period_deferral_distortion.val = 0 ∧
    audit.peak_distortion_period_index.val = 0 ∧
    audit.deferral_cycle_self_canceled = true := by
  have hspec := evaluate_deferred_charges_spec opening periods
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, hend, hnet, _, _, hcap, ham, hsur, hrep, _, hce, hover,
    htot, hmax, hpeak, _, _, hself⟩
  have hall_zero : ∀ l : List KernelDeferredChargePeriod,
      (∀ k, (hk : k < l.length) →
        l[k].expensed_to_income = l[k].cash_outlay_incurred ∧
        l[k].amortized_to_income.val = 0 ∧
        l[k].written_off_to_surplus.val = 0) →
      dcCapSum l = 0 ∧ dcAmortSum l = 0 ∧ dcSurplusSum l = 0 ∧
        dcTotalAbsDist l = 0 ∧ dcMaxAbsDist l = 0 := by
    intro l
    induction l with
    | nil => intro _; simp [dcCapSum, dcAmortSum, dcSurplusSum, dcTotalAbsDist, dcMaxAbsDist]
    | cons x xs ih =>
      intro hz
      have hx : x.expensed_to_income = x.cash_outlay_incurred ∧
          x.amortized_to_income.val = 0 ∧ x.written_off_to_surplus.val = 0 := by
        have h0 := hz 0 (by simp)
        simpa using h0
      have hxs := ih (fun k hk => by
        have hk1 := hz (k + 1) (by simp; omega)
        simpa using hk1)
      have hxc : dcCap x = 0 := by unfold dcCap; rw [hx.1]; omega
      have hxd : dcAbsDist x = 0 := by unfold dcAbsDist; rw [hxc, hx.2.1]; decide
      simp [dcCapSum, dcAmortSum, dcSurplusSum, dcTotalAbsDist, dcMaxAbsDist,
        hxc, hxd, hx.2.1, hx.2.2, hxs.1, hxs.2.1, hxs.2.2.1, hxs.2.2.2.1, hxs.2.2.2.2]
  obtain ⟨hc0, ha0, hs0, ht0, hm0⟩ := hall_zero periods.val hzero
  have hend_eq : audit.ending_deferred_balance.val = opening.val := by
    unfold dcBalanceInt at hend; rw [hc0, ha0, hs0] at hend; omega
  have hnet0 : audit.net_deferred_balance_change.val = 0 := by omega
  have hce_eq : audit.total_cash_expensed_earnings.val = audit.total_reported_earnings.val := by
    rw [hce, hrep, dcCashExpensedSum_bridge, hc0, ha0]; omega
  have hover0 : audit.cumulative_overstatement_vs_cash_expensing.val = 0 := by omega
  have hpk0 : audit.peak_distortion_period_index.val = 0 := by
    obtain ⟨hp, _, hlt⟩ := hpeak
    by_contra hne
    have h0lt : 0 < audit.peak_distortion_period_index.val := by omega
    have hlt0 := hlt 0 h0lt
    rw [hmax, hm0] at hlt0
    omega
  exact ⟨hend_eq, hnet0, by omega, by omega, by omega, hce_eq, hover0,
    by omega, by omega, hpk0, hself.mpr hover0⟩

/-- Theorem 8: Surplus-writeoff and capitalization monotonicity:
    comparing two valid schedules with identical cumulative reported earnings,
    (a) higher net capitalization (`total_cap - total_amort`, equivalently higher
        `net_balance_change + total_surplus`) increases `cumulative_overstatement_vs_cash_expensing`
        and decreases `total_cash_expensed_earnings`, and
    (b) higher `total_written_off_to_surplus` decreases `total_surplus_restored_earnings`. -/
theorem deferred_charges_surplus_writeoff_and_capitalization_monotonicity
    (op1 op2 : Std.U128)
    (p1 p2 : Slice KernelDeferredChargePeriod)
    (a1 a2 : KernelDeferredChargeAudit)
    (h1 : evaluate_deferred_charges op1 p1 = ok (core.result.Result.Ok a1))
    (h2 : evaluate_deferred_charges op2 p2 = ok (core.result.Result.Ok a2))
    (hrep : a1.total_reported_earnings.val = a2.total_reported_earnings.val)
    (hnet_cap_le :
      (a1.total_capitalized_additions.val : ℤ) - (a1.total_amortized_to_income.val : ℤ) ≤
      (a2.total_capitalized_additions.val : ℤ) - (a2.total_amortized_to_income.val : ℤ))
    (hsur_le : a1.total_written_off_to_surplus.val ≤ a2.total_written_off_to_surplus.val) :
    a1.cumulative_overstatement_vs_cash_expensing.val ≤
      a2.cumulative_overstatement_vs_cash_expensing.val ∧
    a2.total_cash_expensed_earnings.val ≤ a1.total_cash_expensed_earnings.val ∧
    a2.total_surplus_restored_earnings.val ≤ a1.total_surplus_restored_earnings.val := by
  have hc1 := deferred_charges_roll_forward_and_overstatement_conservation op1 p1 a1 h1
  have hc2 := deferred_charges_roll_forward_and_overstatement_conservation op2 p2 a2 h2
  have hs1 := evaluate_deferred_charges_spec op1 p1
  have hs2 := evaluate_deferred_charges_spec op2 p2
  rw [h1, WP.spec_ok] at hs1
  rw [h2, WP.spec_ok] at hs2
  rcases hs1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hrest1, _, hover1, _, _, _, _, _, _⟩
  rcases hs2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hrest2, _, hover2, _, _, _, _, _, _⟩
  refine ⟨by linarith [hc1.2.2.2.1, hc2.2.2.2.1], by linarith [hc1.2.2.2.1, hc2.2.2.2.1],
    by linarith⟩

end SecurityAnalysis
