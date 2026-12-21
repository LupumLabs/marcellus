/-
  Machine-checked proofs of Ch. 31 nonrecurrent income restatement,
  three-way earnings bridge, overstatement decomposition, reclassification
  invariance, Manhattan Electrical Supply asymmetric cherry-picking law,
  Gulf Oil profit sign-reversal law, and L1/L-infinity distortion bound
  (Graham and Dodd, Security Analysis, Ch. 31, pp. 412-423).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.nonrecurrent

namespace SecurityAnalysis

private theorem nr_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem nr_usize_checked_add_wp (a b : Std.Usize) :
    lift (Usize.checked_add a b) ⦃ o =>
      match o with
      | some c => c.val = a.val + b.val
      | none => True ⦄ := by
  have h := Usize.checked_add_bv_spec a b
  simp only [lift, WP.spec_ok]
  cases hm : Usize.checked_add a b with
  | none => trivial
  | some c => rw [hm] at h; exact h.2.1

/-- True iff a disclosed item distorts recurring operating earnings
    (`(IncludedInIncome, Nonrecurrent)` or `(DirectToSurplus, OperatingRecurring)`). -/
def nrIsDistorting (item : KernelSpecialItem) : Bool :=
  match item.booking, item.nature with
  | .IncludedInIncome, .Nonrecurrent => true
  | .DirectToSurplus, .OperatingRecurring => true
  | _, _ => false

/-- Exact boolean bucket matcher for `(booking, nature)`. -/
def nrBucketMatch (b : KernelItemBooking) (n : KernelItemNature) (item : KernelSpecialItem) : Bool :=
  match b, item.booking, n, item.nature with
  | .IncludedInIncome, .IncludedInIncome, .Nonrecurrent, .Nonrecurrent => true
  | .IncludedInIncome, .IncludedInIncome, .OperatingRecurring, .OperatingRecurring => true
  | .DirectToSurplus, .DirectToSurplus, .Nonrecurrent, .Nonrecurrent => true
  | .DirectToSurplus, .DirectToSurplus, .OperatingRecurring, .OperatingRecurring => true
  | _, _, _, _ => false

/-- Exact signed sum of disclosed items in bucket `(b, n)`. -/
def nrBucketSum (b : KernelItemBooking) (n : KernelItemNature) :
    List KernelSpecialItem → Int
  | [] => 0
  | x :: xs =>
    (if nrBucketMatch b n x then x.amount.val else 0) + nrBucketSum b n xs

/-- Exact count of distorting items in a list. -/
def nrDistortCount : List KernelSpecialItem → ℕ
  | [] => 0
  | x :: xs => (if nrIsDistorting x then 1 else 0) + nrDistortCount xs

private theorem nrBucketSum_append (b : KernelItemBooking) (n : KernelItemNature)
    (xs ys : List KernelSpecialItem) :
    nrBucketSum b n (xs ++ ys) = nrBucketSum b n xs + nrBucketSum b n ys := by
  induction xs with
  | nil => simp [nrBucketSum]
  | cons x xs ih =>
    simp only [List.cons_append, nrBucketSum, ih]
    omega

private theorem nrBucketSum_singleton (b : KernelItemBooking) (n : KernelItemNature)
    (x : KernelSpecialItem) :
    nrBucketSum b n [x] = if nrBucketMatch b n x then x.amount.val else 0 := by
  simp [nrBucketSum]

private theorem nrDistortCount_append (xs ys : List KernelSpecialItem) :
    nrDistortCount (xs ++ ys) = nrDistortCount xs + nrDistortCount ys := by
  induction xs with
  | nil => simp [nrDistortCount]
  | cons x xs ih =>
    simp only [List.cons_append, nrDistortCount, ih]
    omega

private theorem nr_take_succ (xs : List KernelSpecialItem) (idx : ℕ) (hlt : idx < xs.length) :
    xs.take (idx + 1) = xs.take idx ++ [xs[idx]'hlt] :=
  List.take_succ_eq_append_getElem hlt

/-- Exact specification of `acc_sub_i128`: subtracts a signed `i128` from a
    256-bit signed accumulator without negating `i128::MIN`. -/
@[step]
theorem acc_sub_i128_spec (acc : SignedAcc256) (value : Std.I128) :
    acc_sub_i128 acc value ⦃ o =>
      match o with
      | some acc' => accVal acc' = accVal acc - value.val
      | none => True ⦄ := by
  unfold acc_sub_i128
  apply nr_bind_wp (abs_i128_to_u128_spec value)
  intro mag hmag
  by_cases hge : value >= 0#i128
  · rw [if_pos hge]
    have hnn : 0 ≤ value.val := by
      have := (IScalar.le_equiv (x := 0#i128) (y := value)).mp hge
      simpa using this
    apply nr_bind_wp (add_u256_u128_spec acc.neg mag)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some neg' =>
      simp only [WP.spec_ok]
      simp only [accVal]
      omega
  · rw [if_neg hge]
    have hlt : value.val < 0 := by
      by_contra h
      apply hge
      exact (IScalar.le_equiv (x := 0#i128) (y := value)).mpr (by simp; omega)
    apply nr_bind_wp (add_u256_u128_spec acc.pos mag)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some pos' =>
      simp only [WP.spec_ok]
      simp only [accVal]
      omega

private structure NonrecurrentLoopInv
    (reported : Std.I128) (items : List KernelSpecialItem)
    (st : NonrecurrentLoopState) (idx : ℕ) : Prop where
  idx_le : idx ≤ items.length
  inc_nonrec_eq :
    accVal st.inc_nonrec_acc = nrBucketSum .IncludedInIncome .Nonrecurrent (items.take idx)
  inc_oper_eq :
    accVal st.inc_oper_acc = nrBucketSum .IncludedInIncome .OperatingRecurring (items.take idx)
  sur_oper_eq :
    accVal st.sur_oper_acc = nrBucketSum .DirectToSurplus .OperatingRecurring (items.take idx)
  sur_nonrec_eq :
    accVal st.sur_nonrec_acc = nrBucketSum .DirectToSurplus .Nonrecurrent (items.take idx)
  special_eq : accVal st.special_acc = accVal st.inc_nonrec_acc + accVal st.sur_nonrec_acc
  surplus_eq : accVal st.surplus_acc = accVal st.sur_oper_acc + accVal st.sur_nonrec_acc
  recurring_eq :
    accVal st.recurring_acc = reported.val - accVal st.inc_nonrec_acc + accVal st.sur_oper_acc
  all_inclusive_eq :
    accVal st.all_inclusive_acc =
      reported.val + accVal st.sur_oper_acc + accVal st.sur_nonrec_acc
  overstatement_eq :
    accVal st.overstatement_acc = accVal st.inc_nonrec_acc - accVal st.sur_oper_acc
  distort_count_eq : st.distorting_item_count.val = nrDistortCount (items.take idx)
  max_ge : ∀ (k : ℕ) (hk : k < idx),
    nrIsDistorting (items[k]'(by omega)) = true →
    (items[k]'(by omega)).amount.val.natAbs ≤ st.max_abs_distortion_item.val
  max_spec :
    match st.max_abs_distortion_index with
    | none =>
      st.distorting_item_count.val = 0 ∧ st.max_abs_distortion_item.val = 0 ∧
      ∀ (j : ℕ) (hj : j < idx), nrIsDistorting (items[j]'(by omega)) = false
    | some mi =>
      0 < st.distorting_item_count.val ∧
      ∃ (hmi : mi.val < idx),
        nrIsDistorting (items[mi.val]'(by omega)) = true ∧
        (items[mi.val]'(by omega)).amount.val.natAbs = st.max_abs_distortion_item.val ∧
        ∀ (j : ℕ) (hj : j < mi.val),
          nrIsDistorting (items[j]'(by omega)) = true →
          (items[j]'(by omega)).amount.val.natAbs < st.max_abs_distortion_item.val
  l1_bound :
    (accVal st.overstatement_acc).natAbs ≤
      st.distorting_item_count.val * st.max_abs_distortion_item.val

private theorem update_max_distortion_spec
    (st : NonrecurrentLoopState) (amount : Std.I128) (idx : Std.Usize) :
    update_max_distortion st amount idx ⦃ pair =>
      match pair.1 with
      | .Err _ => True
      | .Ok () =>
        let st' := pair.2
        st'.inc_nonrec_acc = st.inc_nonrec_acc ∧
        st'.inc_oper_acc = st.inc_oper_acc ∧
        st'.sur_oper_acc = st.sur_oper_acc ∧
        st'.sur_nonrec_acc = st.sur_nonrec_acc ∧
        st'.special_acc = st.special_acc ∧
        st'.surplus_acc = st.surplus_acc ∧
        st'.recurring_acc = st.recurring_acc ∧
        st'.all_inclusive_acc = st.all_inclusive_acc ∧
        st'.overstatement_acc = st.overstatement_acc ∧
        st'.distorting_item_count.val = st.distorting_item_count.val + 1 ∧
        (match st.max_abs_distortion_index with
        | none =>
          st'.max_abs_distortion_item.val = amount.val.natAbs ∧
          st'.max_abs_distortion_index = some idx
        | some old_idx =>
          (amount.val.natAbs > st.max_abs_distortion_item.val ∧
            st'.max_abs_distortion_item.val = amount.val.natAbs ∧
            st'.max_abs_distortion_index = some idx) ∨
          (amount.val.natAbs ≤ st.max_abs_distortion_item.val ∧
            st'.max_abs_distortion_item = st.max_abs_distortion_item ∧
            st'.max_abs_distortion_index = some old_idx)) ⦄ := by
  unfold update_max_distortion
  apply nr_bind_wp (nr_usize_checked_add_wp st.distorting_item_count 1#usize)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some next_count =>
    dsimp only at ho ⊢
    have h1u : (1#usize : Std.Usize).val = 1 := by simp
    have hnc : next_count.val = st.distorting_item_count.val + 1 := by omega
    apply nr_bind_wp (abs_i128_to_u128_spec amount)
    intro abs_amt habs
    cases hmi : st.max_abs_distortion_index with
    | none =>
      rw [WP.spec_ok]; dsimp only
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnc, habs, rfl⟩
    | some old_idx =>
      by_cases hgt : abs_amt > st.max_abs_distortion_item
      · rw [if_pos hgt, WP.spec_ok]; dsimp only
        have hgt_nat : amount.val.natAbs > st.max_abs_distortion_item.val := by
          have := (UScalar.lt_equiv (x := st.max_abs_distortion_item) (y := abs_amt)).mp hgt
          omega
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnc, Or.inl ⟨hgt_nat, habs, rfl⟩⟩
      · rw [if_neg hgt, WP.spec_ok]; dsimp only
        have hle_nat : amount.val.natAbs ≤ st.max_abs_distortion_item.val := by
          by_contra h
          apply hgt
          exact (UScalar.lt_equiv (x := st.max_abs_distortion_item) (y := abs_amt)).mpr (by omega)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnc, Or.inr ⟨hle_nat, rfl, rfl⟩⟩

private theorem nr_l1_step (old_over new_over amt : Int) (old_cnt old_max new_max : ℕ)
    (hstep : new_over = old_over + amt ∨ new_over = old_over - amt)
    (hold : old_over.natAbs ≤ old_cnt * old_max)
    (hmax_old : old_max ≤ new_max)
    (hmax_amt : amt.natAbs ≤ new_max) :
    new_over.natAbs ≤ (old_cnt + 1) * new_max := by
  have htri : new_over.natAbs ≤ old_over.natAbs + amt.natAbs := by
    rcases hstep with h | h <;> rw [h] <;> omega
  have hmul : old_cnt * old_max ≤ old_cnt * new_max := Nat.mul_le_mul_left old_cnt hmax_old
  have hadd : old_over.natAbs + amt.natAbs ≤ old_cnt * new_max + new_max := by omega
  have hrhs : (old_cnt + 1) * new_max = old_cnt * new_max + new_max := by ring
  omega

private theorem nr_distorting_max_pres
    (items : List KernelSpecialItem)
    (st st' : NonrecurrentLoopState) (idx : Std.Usize)
    (hlt : idx.val < items.length)
    (hdist : nrIsDistorting (items[idx.val]'hlt) = true)
    (hmax_ge : ∀ (k : ℕ) (hk : k < idx.val),
      nrIsDistorting (items[k]'(by omega)) = true →
      (items[k]'(by omega)).amount.val.natAbs ≤ st.max_abs_distortion_item.val)
    (hmax_spec :
      match st.max_abs_distortion_index with
      | none =>
        st.distorting_item_count.val = 0 ∧ st.max_abs_distortion_item.val = 0 ∧
        ∀ (j : ℕ) (hj : j < idx.val), nrIsDistorting (items[j]'(by omega)) = false
      | some mi =>
        0 < st.distorting_item_count.val ∧
        ∃ (hmi : mi.val < idx.val),
          nrIsDistorting (items[mi.val]'(by omega)) = true ∧
          (items[mi.val]'(by omega)).amount.val.natAbs = st.max_abs_distortion_item.val ∧
          ∀ (j : ℕ) (hj : j < mi.val),
            nrIsDistorting (items[j]'(by omega)) = true →
            (items[j]'(by omega)).amount.val.natAbs < st.max_abs_distortion_item.val)
    (hcnt : st'.distorting_item_count.val = st.distorting_item_count.val + 1)
    (hupd : match st.max_abs_distortion_index with
      | none =>
        st'.max_abs_distortion_item.val = (items[idx.val]'hlt).amount.val.natAbs ∧
        st'.max_abs_distortion_index = some idx
      | some old_idx =>
        ((items[idx.val]'hlt).amount.val.natAbs > st.max_abs_distortion_item.val ∧
          st'.max_abs_distortion_item.val = (items[idx.val]'hlt).amount.val.natAbs ∧
          st'.max_abs_distortion_index = some idx) ∨
        ((items[idx.val]'hlt).amount.val.natAbs ≤ st.max_abs_distortion_item.val ∧
          st'.max_abs_distortion_item = st.max_abs_distortion_item ∧
          st'.max_abs_distortion_index = some old_idx)) :
    (∀ (k : ℕ) (hk : k < idx.val + 1),
      nrIsDistorting (items[k]'(by omega)) = true →
      (items[k]'(by omega)).amount.val.natAbs ≤ st'.max_abs_distortion_item.val) ∧
    (match st'.max_abs_distortion_index with
    | none =>
      st'.distorting_item_count.val = 0 ∧ st'.max_abs_distortion_item.val = 0 ∧
      ∀ (j : ℕ) (hj : j < idx.val + 1), nrIsDistorting (items[j]'(by omega)) = false
    | some mi =>
      0 < st'.distorting_item_count.val ∧
      ∃ (hmi : mi.val < idx.val + 1),
        nrIsDistorting (items[mi.val]'(by omega)) = true ∧
        (items[mi.val]'(by omega)).amount.val.natAbs = st'.max_abs_distortion_item.val ∧
        ∀ (j : ℕ) (hj : j < mi.val),
          nrIsDistorting (items[j]'(by omega)) = true →
          (items[j]'(by omega)).amount.val.natAbs < st'.max_abs_distortion_item.val) ∧
    st.max_abs_distortion_item.val ≤ st'.max_abs_distortion_item.val ∧
    (items[idx.val]'hlt).amount.val.natAbs ≤ st'.max_abs_distortion_item.val := by
  cases hmi_old : st.max_abs_distortion_index with
  | none =>
    rw [hmi_old] at hmax_spec hupd
    rcases hmax_spec with ⟨hcnt0, hmax0, hnone_prev⟩
    rcases hupd with ⟨hmax_new, hidx_new⟩
    refine ⟨?_, ?_, by omega, by omega⟩
    · intro k hk hkd
      by_cases hkeq : k = idx.val
      · subst hkeq; omega
      · have hprev := hmax_ge k (by omega) hkd; omega
    · rw [hidx_new]
      refine ⟨by omega, ⟨by omega, hdist, hmax_new.symm, ?_⟩⟩
      intro j hj hjd
      have hf := hnone_prev j hj
      rw [hf] at hjd
      exact Bool.noConfusion hjd
  | some old_idx =>
    rw [hmi_old] at hmax_spec hupd
    rcases hmax_spec with ⟨_, ⟨hmi_lt, hmi_dist, hmi_eq, hmi_first⟩⟩
    rcases hupd with ⟨hgt, hmax_new, hidx_new⟩ | ⟨hle, hmax_eq, hidx_eq⟩
    · refine ⟨?_, ?_, by omega, by omega⟩
      · intro k hk hkd
        by_cases hkeq : k = idx.val
        · subst hkeq; omega
        · have hprev := hmax_ge k (by omega) hkd; omega
      · rw [hidx_new]
        refine ⟨by omega, ⟨by omega, hdist, hmax_new.symm, ?_⟩⟩
        intro j hj hjd
        have hprev := hmax_ge j hj hjd
        omega
    · refine ⟨?_, ?_, by rw [hmax_eq], by rw [hmax_eq]; omega⟩
      · intro k hk hkd
        by_cases hkeq : k = idx.val
        · subst hkeq; rw [hmax_eq]; omega
        · have hprev := hmax_ge k (by omega) hkd; rw [hmax_eq]; omega
      · rw [hidx_eq, hmax_eq]
        exact ⟨by omega, ⟨by omega, hmi_dist, hmi_eq, hmi_first⟩⟩

private theorem step_nonrecurrent_state_spec
    (reported : Std.I128) (items : List KernelSpecialItem)
    (st : NonrecurrentLoopState) (idx : Std.Usize)
    (hinv : NonrecurrentLoopInv reported items st idx.val)
    (hlt : idx.val < items.length) :
    step_nonrecurrent_state st (items[idx.val]'hlt) idx ⦃ res =>
      match res with
      | .Ok st' => NonrecurrentLoopInv reported items st' (idx.val + 1)
      | .Err _ => True ⦄ := by
  unfold step_nonrecurrent_state
  set item := items[idx.val]'hlt
  have htake : items.take (idx.val + 1) = items.take idx.val ++ [item] := nr_take_succ items idx.val hlt
  have hinc_nr_eq := hinv.inc_nonrec_eq
  have hinc_op_eq := hinv.inc_oper_eq
  have hsur_op_eq := hinv.sur_oper_eq
  have hsur_nr_eq := hinv.sur_nonrec_eq
  have hsp_eq := hinv.special_eq
  have hsu_eq := hinv.surplus_eq
  have hrec_eq := hinv.recurring_eq
  have hall_eq := hinv.all_inclusive_eq
  have hover_eq := hinv.overstatement_eq
  have hdc_eq := hinv.distort_count_eq
  have hl1 := hinv.l1_bound
  cases hb : item.booking with
  | IncludedInIncome =>
    cases hn : item.nature with
    | Nonrecurrent =>
      have hdist_item : nrIsDistorting item = true := by simp [nrIsDistorting, hb, hn]
      apply nr_bind_wp (acc_add_i128_spec st.inc_nonrec_acc item.amount)
      intro o ho; cases o with | none => simp only [WP.spec_ok] | some a1 =>
      dsimp only at ho ⊢
      apply nr_bind_wp (acc_add_i128_spec st.special_acc item.amount)
      intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok] | some a2 =>
      dsimp only at ho1 ⊢
      apply nr_bind_wp (acc_sub_i128_spec st.recurring_acc item.amount)
      intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok] | some a3 =>
      dsimp only at ho2 ⊢
      apply nr_bind_wp (acc_add_i128_spec st.overstatement_acc item.amount)
      intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok] | some a4 =>
      dsimp only at ho3 ⊢
      set st_mid : NonrecurrentLoopState := { st with
        inc_nonrec_acc := a1, special_acc := a2, recurring_acc := a3, overstatement_acc := a4 }
      apply nr_bind_wp (update_max_distortion_spec st_mid item.amount idx)
      intro pair hpair
      rcases pair with ⟨r, st1⟩
      dsimp only at hpair ⊢
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        trivial
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        rcases hpair with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hcnt, hupd⟩
        have hpres := nr_distorting_max_pres items st st1 idx hlt hdist_item
          hinv.max_ge hinv.max_spec hcnt hupd
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpres.1, hpres.2.1, ?_⟩
        · rw [htake, nrBucketSum_append, nrBucketSum_singleton, h1]
          simp only [st_mid, nrBucketMatch, hb, hn, ↓reduceIte]; linarith
        · rw [htake, nrBucketSum_append, nrBucketSum_singleton, h2]
          simp only [st_mid, nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hinc_op_eq
        · rw [htake, nrBucketSum_append, nrBucketSum_singleton, h3]
          simp only [st_mid, nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hsur_op_eq
        · rw [htake, nrBucketSum_append, nrBucketSum_singleton, h4]
          simp only [st_mid, nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hsur_nr_eq
        · rw [h5, h1, h4]; simp only [st_mid]; linarith
        · rw [h6, h3, h4]; simp only [st_mid]; exact hsu_eq
        · rw [h7, h1, h3]; simp only [st_mid]; linarith
        · rw [h8, h3, h4]; simp only [st_mid]; exact hall_eq
        · rw [h9, h1, h3]; simp only [st_mid]; linarith
        · rw [htake, nrDistortCount_append]; simp only [nrDistortCount, hdist_item, ↓reduceIte, add_zero]; linarith
        · rw [h9, hcnt]; simp only [st_mid]
          exact nr_l1_step (accVal st.overstatement_acc) (accVal a4) item.amount.val
            st.distorting_item_count.val st.max_abs_distortion_item.val
            st1.max_abs_distortion_item.val (Or.inl ho3) hl1 hpres.2.2.1 hpres.2.2.2
    | OperatingRecurring =>
      have hdist_item : nrIsDistorting item = false := by simp [nrIsDistorting, hb, hn]
      apply nr_bind_wp (acc_add_i128_spec st.inc_oper_acc item.amount)
      intro o ho; cases o with | none => simp only [WP.spec_ok] | some a1 =>
      simp only [WP.spec_ok]
      refine ⟨by omega, ?_, ?_, ?_, ?_, hsp_eq, hsu_eq, hrec_eq, hall_eq, hover_eq, ?_, ?_, ?_, hl1⟩
      · rw [htake, nrBucketSum_append, nrBucketSum_singleton]
        simp only [nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hinc_nr_eq
      · rw [htake, nrBucketSum_append, nrBucketSum_singleton]
        simp only [nrBucketMatch, hb, hn, ↓reduceIte]; linarith
      · rw [htake, nrBucketSum_append, nrBucketSum_singleton]
        simp only [nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hsur_op_eq
      · rw [htake, nrBucketSum_append, nrBucketSum_singleton]
        simp only [nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hsur_nr_eq
      · rw [htake, nrDistortCount_append]
        simp only [nrDistortCount, hdist_item, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hdc_eq
      · intro k hk hkd
        by_cases hkeq : k = idx.val
        · subst hkeq; rw [hdist_item] at hkd; exact Bool.noConfusion hkd
        · exact hinv.max_ge k (by omega) hkd
      · have hms := hinv.max_spec
        cases hmi : st.max_abs_distortion_index with
        | none =>
          rw [hmi] at hms
          rcases hms with ⟨hc0, hm0, hprev⟩
          refine ⟨hc0, hm0, ?_⟩
          intro j hj
          by_cases hjeq : j = idx.val
          · subst hjeq; exact hdist_item
          · exact hprev j (by omega)
        | some mi =>
          rw [hmi] at hms
          rcases hms with ⟨hc, ⟨hlt_mi, hd_mi, heq_mi, hfirst_mi⟩⟩
          exact ⟨hc, ⟨by omega, hd_mi, heq_mi, hfirst_mi⟩⟩
  | DirectToSurplus =>
    cases hn : item.nature with
    | Nonrecurrent =>
      have hdist_item : nrIsDistorting item = false := by simp [nrIsDistorting, hb, hn]
      apply nr_bind_wp (acc_add_i128_spec st.sur_nonrec_acc item.amount)
      intro o ho; cases o with | none => simp only [WP.spec_ok] | some a1 =>
      dsimp only at ho ⊢
      apply nr_bind_wp (acc_add_i128_spec st.special_acc item.amount)
      intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok] | some a2 =>
      dsimp only at ho1 ⊢
      apply nr_bind_wp (acc_add_i128_spec st.surplus_acc item.amount)
      intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok] | some a3 =>
      dsimp only at ho2 ⊢
      apply nr_bind_wp (acc_add_i128_spec st.all_inclusive_acc item.amount)
      intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok] | some a4 =>
      simp only [WP.spec_ok]
      refine ⟨by omega, ?_, ?_, ?_, ?_, by linarith, by linarith, hrec_eq, by linarith, hover_eq, ?_, ?_, ?_, hl1⟩
      · rw [htake, nrBucketSum_append, nrBucketSum_singleton]
        simp only [nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hinc_nr_eq
      · rw [htake, nrBucketSum_append, nrBucketSum_singleton]
        simp only [nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hinc_op_eq
      · rw [htake, nrBucketSum_append, nrBucketSum_singleton]
        simp only [nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hsur_op_eq
      · rw [htake, nrBucketSum_append, nrBucketSum_singleton]
        simp only [nrBucketMatch, hb, hn, ↓reduceIte]; linarith
      · rw [htake, nrDistortCount_append]
        simp only [nrDistortCount, hdist_item, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hdc_eq
      · intro k hk hkd
        by_cases hkeq : k = idx.val
        · subst hkeq; rw [hdist_item] at hkd; exact Bool.noConfusion hkd
        · exact hinv.max_ge k (by omega) hkd
      · have hms := hinv.max_spec
        cases hmi : st.max_abs_distortion_index with
        | none =>
          rw [hmi] at hms
          rcases hms with ⟨hc0, hm0, hprev⟩
          refine ⟨hc0, hm0, ?_⟩
          intro j hj
          by_cases hjeq : j = idx.val
          · subst hjeq; exact hdist_item
          · exact hprev j (by omega)
        | some mi =>
          rw [hmi] at hms
          rcases hms with ⟨hc, ⟨hlt_mi, hd_mi, heq_mi, hfirst_mi⟩⟩
          exact ⟨hc, ⟨by omega, hd_mi, heq_mi, hfirst_mi⟩⟩
    | OperatingRecurring =>
      have hdist_item : nrIsDistorting item = true := by simp [nrIsDistorting, hb, hn]
      apply nr_bind_wp (acc_add_i128_spec st.sur_oper_acc item.amount)
      intro o ho; cases o with | none => simp only [WP.spec_ok] | some a1 =>
      dsimp only at ho ⊢
      apply nr_bind_wp (acc_add_i128_spec st.surplus_acc item.amount)
      intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok] | some a2 =>
      dsimp only at ho1 ⊢
      apply nr_bind_wp (acc_add_i128_spec st.recurring_acc item.amount)
      intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok] | some a3 =>
      dsimp only at ho2 ⊢
      apply nr_bind_wp (acc_add_i128_spec st.all_inclusive_acc item.amount)
      intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok] | some a4 =>
      dsimp only at ho3 ⊢
      apply nr_bind_wp (acc_sub_i128_spec st.overstatement_acc item.amount)
      intro o4 ho4; cases o4 with | none => simp only [WP.spec_ok] | some a5 =>
      dsimp only at ho4 ⊢
      set st_mid : NonrecurrentLoopState := { st with
        sur_oper_acc := a1, surplus_acc := a2, recurring_acc := a3,
        all_inclusive_acc := a4, overstatement_acc := a5 }
      apply nr_bind_wp (update_max_distortion_spec st_mid item.amount idx)
      intro pair hpair
      rcases pair with ⟨r, st1⟩
      dsimp only at hpair ⊢
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        trivial
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        rcases hpair with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hcnt, hupd⟩
        have hpres := nr_distorting_max_pres items st st1 idx hlt hdist_item
          hinv.max_ge hinv.max_spec hcnt hupd
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpres.1, hpres.2.1, ?_⟩
        · rw [htake, nrBucketSum_append, nrBucketSum_singleton, h1]
          simp only [st_mid, nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hinc_nr_eq
        · rw [htake, nrBucketSum_append, nrBucketSum_singleton, h2]
          simp only [st_mid, nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hinc_op_eq
        · rw [htake, nrBucketSum_append, nrBucketSum_singleton, h3]
          simp only [st_mid, nrBucketMatch, hb, hn, ↓reduceIte]; linarith
        · rw [htake, nrBucketSum_append, nrBucketSum_singleton, h4]
          simp only [st_mid, nrBucketMatch, hb, hn, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hsur_nr_eq
        · rw [h5, h1, h4]; simp only [st_mid]; exact hsp_eq
        · rw [h6, h3, h4]; simp only [st_mid]; linarith
        · rw [h7, h1, h3]; simp only [st_mid]; linarith
        · rw [h8, h3, h4]; simp only [st_mid]; linarith
        · rw [h9, h1, h3]; simp only [st_mid]; linarith
        · rw [htake, nrDistortCount_append]; simp only [nrDistortCount, hdist_item, ↓reduceIte, add_zero]; linarith
        · rw [h9, hcnt]; simp only [st_mid]
          exact nr_l1_step (accVal st.overstatement_acc) (accVal a5) item.amount.val
            st.distorting_item_count.val st.max_abs_distortion_item.val
            st1.max_abs_distortion_item.val (Or.inr ho4) hl1 hpres.2.2.1 hpres.2.2.2

private theorem accumulate_nonrecurrent_items_loop_spec :
    ∀ (rem : ℕ) (reported : Std.I128) (items : Slice KernelSpecialItem)
      (st : NonrecurrentLoopState) (idx : Std.Usize),
      items.val.length - idx.val = rem →
      NonrecurrentLoopInv reported items.val st idx.val →
      accumulate_nonrecurrent_items_loop items st idx ⦃ res =>
        match res with
        | .Ok st' => NonrecurrentLoopInv reported items.val st' items.val.length
        | .Err _ => True ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro reported items st idx hrem hinv
    have hge : idx.val = items.val.length := by have := hinv.idx_le; omega
    unfold accumulate_nonrecurrent_items_loop
    rw [loop]
    have hbody :
        accumulate_nonrecurrent_items_loop.body items st idx ⦃ cf =>
          cf = done (core.result.Result.Ok st) ⦄ := by
      unfold accumulate_nonrecurrent_items_loop.body
      have hnotlt : ¬(idx < Slice.len items) := by
        intro hlt
        have : idx.val < items.val.length := by simpa [UScalar.lt_equiv, Slice.len] using hlt
        omega
      rw [if_neg hnotlt]; simp only [WP.spec_ok]
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    dsimp only
    rw [hcf_eq, hcf_prop]
    simp only [WP.spec_ok]
    simpa [hge] using hinv
  | succ rem' ih =>
    intro reported items st idx hrem hinv
    have hlt : idx.val < items.val.length := by omega
    unfold accumulate_nonrecurrent_items_loop
    rw [loop]
    have hbody :
        accumulate_nonrecurrent_items_loop.body items st idx ⦃ cf =>
          match cf with
          | cont (next_st, next_idx) =>
            next_idx.val = idx.val + 1 ∧
            NonrecurrentLoopInv reported items.val next_st next_idx.val
          | done res =>
            match res with
            | .Ok final_st => NonrecurrentLoopInv reported items.val final_st items.val.length
            | .Err _ => True ⦄ := by
      unfold accumulate_nonrecurrent_items_loop.body
      have hlt_u : idx < Slice.len items := by
        simpa [UScalar.lt_equiv, Slice.len] using hlt
      rw [if_pos hlt_u]
      apply nr_bind_wp (Slice.index_usize_spec items idx (by omega))
      intro ksi hksi
      have hksi' : ksi = items.val[idx.val]'hlt := by simpa using hksi
      rw [hksi']
      apply nr_bind_wp (step_nonrecurrent_state_spec reported items.val st idx hinv hlt)
      intro r hr
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      | Ok next_st =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        have hlen_max : items.val.length ≤ Usize.max := items.property
        have h1u : (1#usize : Std.Usize).val = 1 := by simp
        apply nr_bind_wp (Std.Usize.add_spec (x := idx) (y := 1#usize) (by omega))
        intro idx1 hidx1
        simp only [WP.spec_ok]
        have hidx1' : idx1.val = idx.val + 1 := by omega
        exact ⟨hidx1', by simpa [hidx1'] using hr⟩
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    dsimp only
    rw [hcf_eq]
    cases cf with
    | done res =>
      simp only [WP.spec_ok]; exact hcf_prop
    | cont next =>
      rcases next with ⟨next_st, next_idx⟩
      rcases hcf_prop with ⟨hidx_step, hinv_next⟩
      dsimp only
      exact ih reported items next_st next_idx (by omega) hinv_next

/-- Exact postcondition bundle for a successful `evaluate_nonrecurrent_audit` run. -/
structure NonrecurrentOk (reported : Std.I128) (items : List KernelSpecialItem)
    (a : KernelNonrecurrentAudit) : Prop where
  len_le : items.length ≤ 64
  item_count_eq : a.item_count.val = items.length
  distorting_count_eq : a.distorting_item_count.val = nrDistortCount items
  reported_eq : a.reported_net_income = reported
  inc_nonrec_eq : a.income_nonrecurrent_total.val = nrBucketSum .IncludedInIncome .Nonrecurrent items
  inc_oper_eq : a.income_operating_total.val = nrBucketSum .IncludedInIncome .OperatingRecurring items
  sur_oper_eq : a.surplus_operating_total.val = nrBucketSum .DirectToSurplus .OperatingRecurring items
  sur_nonrec_eq : a.surplus_nonrecurrent_total.val = nrBucketSum .DirectToSurplus .Nonrecurrent items
  special_eq :
    a.total_special_items_net.val =
      a.income_nonrecurrent_total.val + a.surplus_nonrecurrent_total.val
  surplus_eq :
    a.total_direct_surplus_net.val =
      a.surplus_operating_total.val + a.surplus_nonrecurrent_total.val
  recurring_eq :
    a.recurring_operating_earnings.val =
      reported.val - a.income_nonrecurrent_total.val + a.surplus_operating_total.val
  all_inclusive_eq :
    a.all_inclusive_earnings.val =
      reported.val + a.surplus_operating_total.val + a.surplus_nonrecurrent_total.val
  overstatement_eq :
    a.headline_overstatement.val =
      a.income_nonrecurrent_total.val - a.surplus_operating_total.val
  cherry_picking_iff :
    a.asymmetric_cherry_picking = true ↔
      0 < a.income_nonrecurrent_total.val ∧ a.total_direct_surplus_net.val < 0
  sign_reversal_iff :
    a.profit_sign_reversal = true ↔
      0 < reported.val ∧ a.recurring_operating_earnings.val ≤ 0
  max_ge : ∀ (k : ℕ) (hk : k < items.length),
    nrIsDistorting (items[k]'hk) = true →
    (items[k]'hk).amount.val.natAbs ≤ a.max_abs_distortion_item.val
  max_spec :
    match a.max_abs_distortion_index with
    | none =>
      a.distorting_item_count.val = 0 ∧ a.max_abs_distortion_item.val = 0 ∧
      ∀ (j : ℕ) (hj : j < items.length), nrIsDistorting (items[j]'hj) = false
    | some mi =>
      0 < a.distorting_item_count.val ∧
      ∃ (hmi : mi.val < items.length),
        nrIsDistorting (items[mi.val]'hmi) = true ∧
        (items[mi.val]'hmi).amount.val.natAbs = a.max_abs_distortion_item.val ∧
        ∀ (j : ℕ) (hj : j < mi.val),
          nrIsDistorting (items[j]'(by omega)) = true →
          (items[j]'(by omega)).amount.val.natAbs < a.max_abs_distortion_item.val
  l1_bound :
    a.headline_overstatement.val.natAbs ≤
      a.distorting_item_count.val * a.max_abs_distortion_item.val

private theorem accumulate_nonrecurrent_items_spec
    (reported_net_income : Std.I128) (items : Slice KernelSpecialItem) :
    accumulate_nonrecurrent_items reported_net_income items ⦃ res =>
      match res with
      | .Ok st => NonrecurrentLoopInv reported_net_income items.val st items.val.length
      | .Err _ => True ⦄ := by
  unfold accumulate_nonrecurrent_items
  apply nr_bind_wp (acc_add_i128_spec SignedAcc256.ZERO reported_net_income)
  intro o_base ho_base
  cases o_base with
  | none => simp only [WP.spec_ok]
  | some base_acc =>
    dsimp only at ho_base ⊢
    have hbase_val : accVal base_acc = reported_net_income.val := by
      rw [ho_base, accVal_zero, zero_add]
    have h0u : (0#usize : Std.Usize).val = 0 := by simp
    have h0u128 : (0#u128 : Std.U128).val = 0 := by simp
    have hinit : NonrecurrentLoopInv reported_net_income items.val
        { inc_nonrec_acc := SignedAcc256.ZERO, inc_oper_acc := SignedAcc256.ZERO,
          sur_oper_acc := SignedAcc256.ZERO, sur_nonrec_acc := SignedAcc256.ZERO,
          special_acc := SignedAcc256.ZERO, surplus_acc := SignedAcc256.ZERO,
          recurring_acc := base_acc, all_inclusive_acc := base_acc,
          overstatement_acc := SignedAcc256.ZERO, distorting_item_count := 0#usize,
          max_abs_distortion_item := 0#u128, max_abs_distortion_index := none }
        (0#usize).val := by
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [accVal_zero, h0u, nrBucketSum]
      · simp [accVal_zero, h0u, nrBucketSum]
      · simp [accVal_zero, h0u, nrBucketSum]
      · simp [accVal_zero, h0u, nrBucketSum]
      · simp [accVal_zero]
      · simp [accVal_zero]
      · simp [accVal_zero, hbase_val]
      · simp [accVal_zero, hbase_val]
      · simp [accVal_zero]
      · simp [h0u, nrDistortCount]
      · intro k hk; omega
      · refine ⟨by simp [h0u], by simp [h0u128], fun j hj => by omega⟩
      · simp [accVal_zero]
    exact accumulate_nonrecurrent_items_loop_spec items.val.length reported_net_income
      items _ 0#usize (by omega) hinit

/-- Exact functional specification of `evaluate_nonrecurrent_audit`. -/
@[step]
theorem evaluate_nonrecurrent_audit_spec
    (reported_net_income : Std.I128) (items : Slice KernelSpecialItem) :
    evaluate_nonrecurrent_audit reported_net_income items ⦃ res =>
      match res with
      | .Ok a => NonrecurrentOk reported_net_income items.val a
      | .Err _ => True ⦄ := by
  unfold evaluate_nonrecurrent_audit
  dsimp only
  by_cases hgt : Slice.len items > MAX_NONRECURRENT_ITEMS
  · rw [if_pos hgt]; simp only [WP.spec_ok]
  · rw [if_neg hgt]
    have hlen_le : items.val.length ≤ 64 := by
      have hmax_val : MAX_NONRECURRENT_ITEMS.val = 64 := by
        unfold MAX_NONRECURRENT_ITEMS; simp
      by_contra h
      apply hgt
      exact (UScalar.lt_equiv (x := MAX_NONRECURRENT_ITEMS) (y := Slice.len items)).mpr
        (by simp [Slice.len]; omega)
    apply nr_bind_wp (accumulate_nonrecurrent_items_spec reported_net_income items)
    intro r hr
    cases r with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      dsimp only at hr ⊢
      apply nr_bind_wp (acc_to_i128_spec val.inc_nonrec_acc)
      intro o ho; cases o with | none => simp only [WP.spec_ok] | some inc_nr =>
      dsimp only at ho ⊢
      apply nr_bind_wp (acc_to_i128_spec val.inc_oper_acc)
      intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok] | some inc_op =>
      dsimp only at ho1 ⊢
      apply nr_bind_wp (acc_to_i128_spec val.sur_oper_acc)
      intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok] | some sur_op =>
      dsimp only at ho2 ⊢
      apply nr_bind_wp (acc_to_i128_spec val.sur_nonrec_acc)
      intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok] | some sur_nr =>
      dsimp only at ho3 ⊢
      apply nr_bind_wp (acc_to_i128_spec val.special_acc)
      intro o4 ho4; cases o4 with | none => simp only [WP.spec_ok] | some special =>
      dsimp only at ho4 ⊢
      apply nr_bind_wp (acc_to_i128_spec val.surplus_acc)
      intro o5 ho5; cases o5 with | none => simp only [WP.spec_ok] | some surplus =>
      dsimp only at ho5 ⊢
      apply nr_bind_wp (acc_to_i128_spec val.recurring_acc)
      intro o6 ho6; cases o6 with | none => simp only [WP.spec_ok] | some recurring =>
      dsimp only at ho6 ⊢
      apply nr_bind_wp (acc_to_i128_spec val.all_inclusive_acc)
      intro o7 ho7; cases o7 with | none => simp only [WP.spec_ok] | some all_inc =>
      dsimp only at ho7 ⊢
      apply nr_bind_wp (acc_to_i128_spec val.overstatement_acc)
      intro o8 ho8; cases o8 with | none => simp only [WP.spec_ok] | some over =>
      dsimp only at ho8 ⊢
      have htake_all : items.val.take items.val.length = items.val := List.take_length
      have h_inc_nr : inc_nr.val = nrBucketSum .IncludedInIncome .Nonrecurrent items.val := by
        have := hr.inc_nonrec_eq; rw [htake_all] at this; linarith
      have h_inc_op : inc_op.val = nrBucketSum .IncludedInIncome .OperatingRecurring items.val := by
        have := hr.inc_oper_eq; rw [htake_all] at this; linarith
      have h_sur_op : sur_op.val = nrBucketSum .DirectToSurplus .OperatingRecurring items.val := by
        have := hr.sur_oper_eq; rw [htake_all] at this; linarith
      have h_sur_nr : sur_nr.val = nrBucketSum .DirectToSurplus .Nonrecurrent items.val := by
        have := hr.sur_nonrec_eq; rw [htake_all] at this; linarith
      have h_sp : special.val = inc_nr.val + sur_nr.val := by have := hr.special_eq; linarith
      have h_su : surplus.val = sur_op.val + sur_nr.val := by have := hr.surplus_eq; linarith
      have h_rec : recurring.val = reported_net_income.val - inc_nr.val + sur_op.val := by
        have := hr.recurring_eq; linarith
      have h_all : all_inc.val = reported_net_income.val + sur_op.val + sur_nr.val := by
        have := hr.all_inclusive_eq; linarith
      have h_ov : over.val = inc_nr.val - sur_op.val := by have := hr.overstatement_eq; linarith
      have h_dc : val.distorting_item_count.val = nrDistortCount items.val := by
        have := hr.distort_count_eq; rw [htake_all] at this; exact this
      have h_l1 : over.val.natAbs ≤ val.distorting_item_count.val * val.max_abs_distortion_item.val := by
        have := hr.l1_bound; rw [ho8]; exact this
      have hlen_eq : (Slice.len items).val = items.val.length := by simp [Slice.len]
      have h0i : (0#i128 : Std.I128).val = 0 := by simp
      clear ho ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8 htake_all
      have h_cherry_branch :
          (if inc_nr > 0#i128 then ok (decide (surplus < 0#i128)) else ok false) ⦃ b =>
            b = true ↔ 0 < inc_nr.val ∧ surplus.val < 0 ⦄ := by
        by_cases hc1 : inc_nr > 0#i128
        · rw [if_pos hc1]; simp only [WP.spec_ok]
          have hc1_pos : 0 < inc_nr.val := by
            have := (IScalar.lt_equiv (x := 0#i128) (y := inc_nr)).mp hc1; simpa using this
          rw [decide_eq_true_eq, IScalar.lt_equiv, h0i]
          exact ⟨fun h => ⟨hc1_pos, h⟩, fun h => h.2⟩
        · rw [if_neg hc1]; simp only [WP.spec_ok]
          have hc1_le : inc_nr.val ≤ 0 := by
            by_contra h; apply hc1
            exact (IScalar.lt_equiv (x := 0#i128) (y := inc_nr)).mpr (by rw [h0i]; linarith)
          exact ⟨fun h => Bool.noConfusion h, fun h => by linarith⟩
      apply nr_bind_wp h_cherry_branch
      intro b hb_iff
      by_cases hrp : reported_net_income > 0#i128
      · rw [if_pos hrp]; simp only [WP.spec_ok]
        have hrp_pos : 0 < reported_net_income.val := by
          have := (IScalar.lt_equiv (x := 0#i128) (y := reported_net_income)).mp hrp; simpa using this
        have hsr_iff : (decide (recurring <= 0#i128)) = true ↔
            0 < reported_net_income.val ∧ recurring.val ≤ 0 := by
          rw [decide_eq_true_eq, IScalar.le_equiv, h0i]
          exact ⟨fun h => ⟨hrp_pos, h⟩, fun h => h.2⟩
        exact ⟨hlen_le, hlen_eq, h_dc, rfl, h_inc_nr, h_inc_op, h_sur_op, h_sur_nr,
          h_sp, h_su, h_rec, h_all, h_ov, hb_iff, hsr_iff, hr.max_ge, hr.max_spec, h_l1⟩
      · rw [if_neg hrp]; simp only [WP.spec_ok]
        have hrp_le : reported_net_income.val ≤ 0 := by
          by_contra h; apply hrp
          exact (IScalar.lt_equiv (x := 0#i128) (y := reported_net_income)).mpr (by rw [h0i]; linarith)
        have hsr_iff : false = true ↔ 0 < reported_net_income.val ∧ recurring.val ≤ 0 :=
          ⟨fun h => Bool.noConfusion h, fun h => by linarith⟩
        exact ⟨hlen_le, hlen_eq, h_dc, rfl, h_inc_nr, h_inc_op, h_sur_op, h_sur_nr,
          h_sp, h_su, h_rec, h_all, h_ov, hb_iff, hsr_iff, hr.max_ge, hr.max_spec, h_l1⟩

/-- **Three-Way Earnings Bridge (Ch. 31)**: on every `.Ok` outcome,
    `all_inclusive_earnings - recurring_operating_earnings = total_special_items_net`,
    reconciling comprehensive earnings and restated operating earning power
    through the net total of all nonrecurrent items regardless of booking location. -/
theorem nonrecurrent_three_way_bridge
    (reported : Std.I128) (items : Slice KernelSpecialItem)
    (a : KernelNonrecurrentAudit)
    (hok : evaluate_nonrecurrent_audit reported items = ok (.Ok a)) :
    a.all_inclusive_earnings.val - a.recurring_operating_earnings.val =
      a.total_special_items_net.val := by
  have hs := evaluate_nonrecurrent_audit_spec reported items
  rw [hok, WP.spec_ok] at hs
  have h1 := hs.all_inclusive_eq
  have h2 := hs.recurring_eq
  have h3 := hs.special_eq
  omega

/-- **Headline Overstatement Decomposition (Ch. 31)**: on every `.Ok` outcome,
    `reported_net_income - recurring_operating_earnings = headline_overstatement`
    and `headline_overstatement = income_nonrecurrent_total - surplus_operating_total`. -/
theorem nonrecurrent_overstatement_decomposition
    (reported : Std.I128) (items : Slice KernelSpecialItem)
    (a : KernelNonrecurrentAudit)
    (hok : evaluate_nonrecurrent_audit reported items = ok (.Ok a)) :
    a.reported_net_income.val - a.recurring_operating_earnings.val =
      a.headline_overstatement.val ∧
    a.headline_overstatement.val =
      a.income_nonrecurrent_total.val - a.surplus_operating_total.val := by
  have hs := evaluate_nonrecurrent_audit_spec reported items
  rw [hok, WP.spec_ok] at hs
  have h1 := hs.reported_eq
  have h2 := hs.recurring_eq
  have h3 := hs.overstatement_eq
  rw [h1]
  exact ⟨by omega, h3⟩

private theorem nrBucketSum_set_reclassify_inc_to_sur
    (xs : List KernelSpecialItem) (k : ℕ) (hk : k < xs.length)
    (hb : (xs[k]'hk).booking = .IncludedInIncome)
    (hn : (xs[k]'hk).nature = .Nonrecurrent) :
    nrBucketSum .IncludedInIncome .Nonrecurrent
      (xs.set k { xs[k]'hk with booking := .DirectToSurplus }) =
      nrBucketSum .IncludedInIncome .Nonrecurrent xs - (xs[k]'hk).amount.val ∧
    nrBucketSum .DirectToSurplus .Nonrecurrent
      (xs.set k { xs[k]'hk with booking := .DirectToSurplus }) =
      nrBucketSum .DirectToSurplus .Nonrecurrent xs + (xs[k]'hk).amount.val ∧
    nrBucketSum .DirectToSurplus .OperatingRecurring
      (xs.set k { xs[k]'hk with booking := .DirectToSurplus }) =
      nrBucketSum .DirectToSurplus .OperatingRecurring xs := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hb hn ⊢
      simp only [List.set_cons_zero, nrBucketSum, nrBucketMatch, hb, hn]
      refine ⟨by simp, by simp; omega, by simp⟩
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < xs.length := by omega
      simp only [List.getElem_cons_succ] at hb hn ⊢
      have hih := ih k' hk' hb hn
      simp only [List.set_cons_succ, nrBucketSum]
      refine ⟨by linarith, by linarith, by linarith⟩

/-- **Reclassification Invariance Theorem (Ch. 31, pp. 412-423)**: moving a
    disclosed `Nonrecurrent` item from `IncludedInIncome` to `DirectToSurplus`
    (with the corresponding shift `reported2 = reported1 - item.amount` in
    reported net income) leaves BOTH `recurring_operating_earnings` AND
    `all_inclusive_earnings` identically invariant. Management cannot manufacture
    restated earning power or comprehensive income by routing a special item
    between the income account and surplus. -/
theorem nonrecurrent_reclassification_invariance
    (reported1 reported2 : Std.I128)
    (items1 items2 : Slice KernelSpecialItem)
    (a1 a2 : KernelNonrecurrentAudit)
    (k : ℕ) (hk : k < items1.val.length)
    (hok1 : evaluate_nonrecurrent_audit reported1 items1 = ok (.Ok a1))
    (hok2 : evaluate_nonrecurrent_audit reported2 items2 = ok (.Ok a2))
    (hb : (items1.val[k]'hk).booking = .IncludedInIncome)
    (hn : (items1.val[k]'hk).nature = .Nonrecurrent)
    (hrep : reported2.val = reported1.val - (items1.val[k]'hk).amount.val)
    (hitems : items2.val = items1.val.set k { items1.val[k]'hk with booking := .DirectToSurplus }) :
    a2.recurring_operating_earnings.val = a1.recurring_operating_earnings.val ∧
    a2.all_inclusive_earnings.val = a1.all_inclusive_earnings.val ∧
    a2.total_special_items_net.val = a1.total_special_items_net.val := by
  have hs1 := evaluate_nonrecurrent_audit_spec reported1 items1
  have hs2 := evaluate_nonrecurrent_audit_spec reported2 items2
  rw [hok1, WP.spec_ok] at hs1
  rw [hok2, WP.spec_ok] at hs2
  have hshift := nrBucketSum_set_reclassify_inc_to_sur items1.val k hk hb hn
  have h1_in := hs1.inc_nonrec_eq
  have h1_so := hs1.sur_oper_eq
  have h1_sn := hs1.sur_nonrec_eq
  have h2_in := hs2.inc_nonrec_eq
  have h2_so := hs2.sur_oper_eq
  have h2_sn := hs2.sur_nonrec_eq
  rw [hitems] at h2_in h2_so h2_sn
  have hr1 := hs1.recurring_eq
  have hr2 := hs2.recurring_eq
  have ha1 := hs1.all_inclusive_eq
  have ha2 := hs2.all_inclusive_eq
  have hsp1 := hs1.special_eq
  have hsp2 := hs2.special_eq
  exact ⟨by omega, by omega, by omega⟩

/-- **Manhattan Electrical Supply Asymmetric Cherry-Picking Law (Ch. 31, p. 414)**:
    `asymmetric_cherry_picking = true ↔ (0 < income_nonrecurrent_total ∧ total_direct_surplus_net < 0)`.
    Whenever this flag holds on an `.Ok` outcome, comprehensive earnings fall
    strictly below reported net income (`all_inclusive_earnings < reported_net_income`),
    and if `surplus_operating_total ≤ 0`, headline earnings strictly overstate
    recurring operating earnings (`0 < headline_overstatement`). -/
theorem nonrecurrent_manhattan_asymmetry_law
    (reported : Std.I128) (items : Slice KernelSpecialItem)
    (a : KernelNonrecurrentAudit)
    (hok : evaluate_nonrecurrent_audit reported items = ok (.Ok a)) :
    (a.asymmetric_cherry_picking = true ↔
      0 < a.income_nonrecurrent_total.val ∧ a.total_direct_surplus_net.val < 0) ∧
    (a.asymmetric_cherry_picking = true →
      a.all_inclusive_earnings.val < a.reported_net_income.val ∧
      (a.surplus_operating_total.val ≤ 0 → 0 < a.headline_overstatement.val)) := by
  have hs := evaluate_nonrecurrent_audit_spec reported items
  rw [hok, WP.spec_ok] at hs
  refine ⟨hs.cherry_picking_iff, ?_⟩
  intro hflag
  rcases hs.cherry_picking_iff.mp hflag with ⟨hinc_pos, hsur_neg⟩
  have h1 := hs.reported_eq
  have h2 := hs.all_inclusive_eq
  have h3 := hs.surplus_eq
  have h4 := hs.overstatement_eq
  rw [h1]
  exact ⟨by omega, fun hso => by omega⟩

/-- **Gulf Oil / U.S. Steel Profit Sign-Reversal Law (Ch. 31, pp. 418-420)**:
    `profit_sign_reversal = true ↔ (0 < reported_net_income ∧ recurring_operating_earnings ≤ 0)`,
    and whenever this flag holds on an `.Ok` outcome, headline net income
    strictly overstates recurring operating earning power (`0 < headline_overstatement`). -/
theorem nonrecurrent_gulf_oil_sign_reversal
    (reported : Std.I128) (items : Slice KernelSpecialItem)
    (a : KernelNonrecurrentAudit)
    (hok : evaluate_nonrecurrent_audit reported items = ok (.Ok a)) :
    (a.profit_sign_reversal = true ↔
      0 < a.reported_net_income.val ∧ a.recurring_operating_earnings.val ≤ 0) ∧
    (a.profit_sign_reversal = true → 0 < a.headline_overstatement.val) := by
  have hs := evaluate_nonrecurrent_audit_spec reported items
  rw [hok, WP.spec_ok] at hs
  have hrep := hs.reported_eq
  have hsr := hs.sign_reversal_iff
  rw [← hrep] at hsr
  refine ⟨hsr, ?_⟩
  intro hflag
  rcases hsr.mp hflag with ⟨hpos, hle⟩
  have h1 := hs.recurring_eq
  have h2 := hs.overstatement_eq
  rw [← hrep] at h1
  omega

/-- **Clean-Restatement Identity & L1/L-infinity Distortion Bound (Ch. 31)**:
    - When `income_nonrecurrent_total = 0` and `surplus_operating_total = 0`,
      `recurring_operating_earnings = reported_net_income` and `headline_overstatement = 0`.
    - Unconditionally on every `.Ok` outcome,
      `|headline_overstatement| ≤ distorting_item_count * max_abs_distortion_item`.
    - Whenever `distorting_item_count > 0`, `max_abs_distortion_index` is `some mi`
      identifying an in-bounds distorting item attaining `max_abs_distortion_item`. -/
theorem nonrecurrent_clean_and_l1_linf_bound
    (reported : Std.I128) (items : Slice KernelSpecialItem)
    (a : KernelNonrecurrentAudit)
    (hok : evaluate_nonrecurrent_audit reported items = ok (.Ok a)) :
    (a.income_nonrecurrent_total.val = 0 →
      a.surplus_operating_total.val = 0 →
      a.recurring_operating_earnings.val = a.reported_net_income.val ∧
      a.headline_overstatement.val = 0) ∧
    a.headline_overstatement.val.natAbs ≤
      a.distorting_item_count.val * a.max_abs_distortion_item.val ∧
    (0 < a.distorting_item_count.val →
      ∃ (mi : Std.Usize) (hmi : mi.val < items.val.length),
        a.max_abs_distortion_index = some mi ∧
        nrIsDistorting (items.val[mi.val]'hmi) = true ∧
        (items.val[mi.val]'hmi).amount.val.natAbs = a.max_abs_distortion_item.val ∧
        ∀ (j : ℕ) (hj : j < mi.val),
          nrIsDistorting (items.val[j]'(by omega)) = true →
          (items.val[j]'(by omega)).amount.val.natAbs < a.max_abs_distortion_item.val) := by
  have hs := evaluate_nonrecurrent_audit_spec reported items
  rw [hok, WP.spec_ok] at hs
  refine ⟨?_, hs.l1_bound, ?_⟩
  · intro h1 h2
    have hrep := hs.reported_eq
    have hrec := hs.recurring_eq
    have hov := hs.overstatement_eq
    rw [hrep]; omega
  · intro hpos
    have hms := hs.max_spec
    cases hmi : a.max_abs_distortion_index with
    | none => rw [hmi] at hms; omega
    | some mi =>
      rw [hmi] at hms
      rcases hms with ⟨_, ⟨hlt_mi, hd_mi, heq_mi, hfirst_mi⟩⟩
      exact ⟨mi, hlt_mi, rfl, hd_mi, heq_mi, hfirst_mi⟩

end SecurityAnalysis
