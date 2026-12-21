/-
  Machine-checked proofs of Ch. 33 multi-period goodwill, trademark, and
  leasehold write-up income-padding artifice, orthogonal opening/artificial
  intangible pool roll-forward, Park and Tilford (1929-1930 and 1939) tangible
  equity invariance and masked loss laws, direct-to-surplus write-off bypass vs.
  income-account amortization reversal cycles, L1/L_inf period overstatement
  bounds with first-peak attainment, clean accounting exactness, and padding
  monotonicity (Graham and Dodd, Security Analysis, Ch. 33, pp. 435-439).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.intangible_writeup_artifice

namespace SecurityAnalysis

/-- Per-period positive earnings overstatement `max(wu + other_surplus - wu_amort, 0)`. -/
def iwPeriodOver (p : KernelIntangibleWriteupPeriod) : ℕ :=
  (p.intangible_writeup_credited_to_income.val + p.other_direct_surplus_charges.val) -
    p.writeup_amortization_charged_to_income.val

/-- Sum of `intangible_writeup_credited_to_income` over a list of periods. -/
def iwWriteupSum : List KernelIntangibleWriteupPeriod → ℕ
  | [] => 0
  | p :: ps => p.intangible_writeup_credited_to_income.val + iwWriteupSum ps

/-- Sum of `opening_intangible_amortization_charged_to_income` over a list of periods. -/
def iwOpenAmortSum : List KernelIntangibleWriteupPeriod → ℕ
  | [] => 0
  | p :: ps => p.opening_intangible_amortization_charged_to_income.val + iwOpenAmortSum ps

/-- Sum of `writeup_amortization_charged_to_income` over a list of periods. -/
def iwWriteupAmortSum : List KernelIntangibleWriteupPeriod → ℕ
  | [] => 0
  | p :: ps => p.writeup_amortization_charged_to_income.val + iwWriteupAmortSum ps

/-- Sum of `opening_intangible_written_off_to_surplus` over a list of periods. -/
def iwOpenSurplusSum : List KernelIntangibleWriteupPeriod → ℕ
  | [] => 0
  | p :: ps => p.opening_intangible_written_off_to_surplus.val + iwOpenSurplusSum ps

/-- Sum of `writeup_written_off_to_surplus` over a list of periods. -/
def iwWriteupSurplusSum : List KernelIntangibleWriteupPeriod → ℕ
  | [] => 0
  | p :: ps => p.writeup_written_off_to_surplus.val + iwWriteupSurplusSum ps

/-- Sum of `other_direct_surplus_charges` over a list of periods. -/
def iwOtherSurplusSum : List KernelIntangibleWriteupPeriod → ℕ
  | [] => 0
  | p :: ps => p.other_direct_surplus_charges.val + iwOtherSurplusSum ps

/-- Sum of `reported_earnings` over a list of periods. -/
def iwReportedSum : List KernelIntangibleWriteupPeriod → ℤ
  | [] => 0
  | p :: ps => p.reported_earnings.val + iwReportedSum ps

/-- `L_inf` maximum of `iwPeriodOver` over a list of periods. -/
def iwMaxPeriodOver : List KernelIntangibleWriteupPeriod → ℕ
  | [] => 0
  | p :: ps => max (iwPeriodOver p) (iwMaxPeriodOver ps)

/-- Exact signed opening-pool balance after a prefix of periods. -/
def iwOpenPoolInt (opening : ℕ) (ps : List KernelIntangibleWriteupPeriod) : ℤ :=
  (opening : ℤ) - (iwOpenAmortSum ps : ℤ) - (iwOpenSurplusSum ps : ℤ)

/-- Exact signed artificial-pool balance after a prefix of periods. -/
def iwArtPoolInt (ps : List KernelIntangibleWriteupPeriod) : ℤ :=
  (iwWriteupSum ps : ℤ) - (iwWriteupAmortSum ps : ℤ) - (iwWriteupSurplusSum ps : ℤ)

private theorem iwWriteupSum_append (l1 l2 : List KernelIntangibleWriteupPeriod) :
    iwWriteupSum (l1 ++ l2) = iwWriteupSum l1 + iwWriteupSum l2 := by
  induction l1 with
  | nil => simp [iwWriteupSum]
  | cons _ _ ih => simp [iwWriteupSum, ih]; omega

private theorem iwOpenAmortSum_append (l1 l2 : List KernelIntangibleWriteupPeriod) :
    iwOpenAmortSum (l1 ++ l2) = iwOpenAmortSum l1 + iwOpenAmortSum l2 := by
  induction l1 with
  | nil => simp [iwOpenAmortSum]
  | cons _ _ ih => simp [iwOpenAmortSum, ih]; omega

private theorem iwWriteupAmortSum_append (l1 l2 : List KernelIntangibleWriteupPeriod) :
    iwWriteupAmortSum (l1 ++ l2) = iwWriteupAmortSum l1 + iwWriteupAmortSum l2 := by
  induction l1 with
  | nil => simp [iwWriteupAmortSum]
  | cons _ _ ih => simp [iwWriteupAmortSum, ih]; omega

private theorem iwOpenSurplusSum_append (l1 l2 : List KernelIntangibleWriteupPeriod) :
    iwOpenSurplusSum (l1 ++ l2) = iwOpenSurplusSum l1 + iwOpenSurplusSum l2 := by
  induction l1 with
  | nil => simp [iwOpenSurplusSum]
  | cons _ _ ih => simp [iwOpenSurplusSum, ih]; omega

private theorem iwWriteupSurplusSum_append (l1 l2 : List KernelIntangibleWriteupPeriod) :
    iwWriteupSurplusSum (l1 ++ l2) = iwWriteupSurplusSum l1 + iwWriteupSurplusSum l2 := by
  induction l1 with
  | nil => simp [iwWriteupSurplusSum]
  | cons _ _ ih => simp [iwWriteupSurplusSum, ih]; omega

private theorem iwOtherSurplusSum_append (l1 l2 : List KernelIntangibleWriteupPeriod) :
    iwOtherSurplusSum (l1 ++ l2) = iwOtherSurplusSum l1 + iwOtherSurplusSum l2 := by
  induction l1 with
  | nil => simp [iwOtherSurplusSum]
  | cons _ _ ih => simp [iwOtherSurplusSum, ih]; omega

private theorem iwReportedSum_append (l1 l2 : List KernelIntangibleWriteupPeriod) :
    iwReportedSum (l1 ++ l2) = iwReportedSum l1 + iwReportedSum l2 := by
  induction l1 with
  | nil => simp [iwReportedSum]
  | cons _ _ ih => simp [iwReportedSum, ih]; ring

private theorem iwMaxPeriodOver_append (l1 l2 : List KernelIntangibleWriteupPeriod) :
    iwMaxPeriodOver (l1 ++ l2) = max (iwMaxPeriodOver l1) (iwMaxPeriodOver l2) := by
  induction l1 with
  | nil => simp [iwMaxPeriodOver]
  | cons _ _ ih => simp [iwMaxPeriodOver, ih, Nat.max_assoc]

private theorem iwWriteupSum_take_succ (l : List KernelIntangibleWriteupPeriod) (k : ℕ) (hk : k < l.length) :
    iwWriteupSum (l.take (k + 1)) = iwWriteupSum (l.take k) + l[k].intangible_writeup_credited_to_income.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, iwWriteupSum_append]
  simp [iwWriteupSum]

private theorem iwOpenAmortSum_take_succ (l : List KernelIntangibleWriteupPeriod) (k : ℕ) (hk : k < l.length) :
    iwOpenAmortSum (l.take (k + 1)) = iwOpenAmortSum (l.take k) + l[k].opening_intangible_amortization_charged_to_income.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, iwOpenAmortSum_append]
  simp [iwOpenAmortSum]

private theorem iwWriteupAmortSum_take_succ (l : List KernelIntangibleWriteupPeriod) (k : ℕ) (hk : k < l.length) :
    iwWriteupAmortSum (l.take (k + 1)) = iwWriteupAmortSum (l.take k) + l[k].writeup_amortization_charged_to_income.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, iwWriteupAmortSum_append]
  simp [iwWriteupAmortSum]

private theorem iwOpenSurplusSum_take_succ (l : List KernelIntangibleWriteupPeriod) (k : ℕ) (hk : k < l.length) :
    iwOpenSurplusSum (l.take (k + 1)) = iwOpenSurplusSum (l.take k) + l[k].opening_intangible_written_off_to_surplus.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, iwOpenSurplusSum_append]
  simp [iwOpenSurplusSum]

private theorem iwWriteupSurplusSum_take_succ (l : List KernelIntangibleWriteupPeriod) (k : ℕ) (hk : k < l.length) :
    iwWriteupSurplusSum (l.take (k + 1)) = iwWriteupSurplusSum (l.take k) + l[k].writeup_written_off_to_surplus.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, iwWriteupSurplusSum_append]
  simp [iwWriteupSurplusSum]

private theorem iwOtherSurplusSum_take_succ (l : List KernelIntangibleWriteupPeriod) (k : ℕ) (hk : k < l.length) :
    iwOtherSurplusSum (l.take (k + 1)) = iwOtherSurplusSum (l.take k) + l[k].other_direct_surplus_charges.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, iwOtherSurplusSum_append]
  simp [iwOtherSurplusSum]

private theorem iwReportedSum_take_succ (l : List KernelIntangibleWriteupPeriod) (k : ℕ) (hk : k < l.length) :
    iwReportedSum (l.take (k + 1)) = iwReportedSum (l.take k) + l[k].reported_earnings.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, iwReportedSum_append]
  simp [iwReportedSum]

private theorem iwMaxPeriodOver_take_succ (l : List KernelIntangibleWriteupPeriod) (k : ℕ) (hk : k < l.length) :
    iwMaxPeriodOver (l.take (k + 1)) = max (iwMaxPeriodOver (l.take k)) (iwPeriodOver l[k]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, iwMaxPeriodOver_append]
  simp [iwMaxPeriodOver]

private theorem iw_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem iw_loop_unfold_done {α β : Type} {f : α → Result (ControlFlow α β)}
    {x : α} {r : β} (h : f x = ok (done r)) :
    loop f x = ok r := by
  rw [loop]; simp [h]

private theorem iw_loop_unfold_cont {α β : Type} {f : α → Result (ControlFlow α β)}
    {x x' : α} (h : f x = ok (cont x')) :
    loop f x = loop f x' := by
  rw [loop]; simp [h]

private theorem iw_slice_is_empty_wp {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s ⦃ b => b = true ↔ s.val.length = 0 ⦄ := by
  have hspec := core.slice.Slice.is_empty_spec s
  obtain ⟨b, hb_eq, hb_val⟩ := WP.spec_imp_exists hspec
  rw [hb_eq, WP.spec_ok, hb_val]

private theorem iw_slice_index_wp {α : Type} (s : Slice α) (i : Std.Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i ⦃ x => x = s.val[i.val]'hi ⦄ := by
  have hspec := Slice.index_usize_spec s i (by scalar_tac)
  obtain ⟨x, hx_eq, hx_val⟩ := WP.spec_imp_exists hspec
  rw [hx_eq, WP.spec_ok]; simpa using hx_val

private theorem iw_usize_add_one_wp (i : Std.Usize) (h : i.val + 1 ≤ UScalar.max UScalarTy.Usize) :
    (i + 1#usize) ⦃ j => j.val = i.val + 1 ⦄ := by
  have hspec := UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  obtain ⟨j, hj_eq, hj_val⟩ := WP.spec_imp_exists hspec
  rw [hj_eq, WP.spec_ok]; simpa using hj_val

private theorem iw_rat_i128_cross_eq {n1 n2 d1 d2 k g : ℤ}
    (hk : k ≠ 0) (h1 : n1 * k = g * d1) (h2 : n2 * k = g * d2) :
    n1 * d2 = n2 * d1 := by
  apply mul_right_cancel₀ hk
  calc
    n1 * d2 * k = (n1 * k) * d2 := by ring
    _ = (g * d1) * d2 := by rw [h1]
    _ = (g * d2) * d1 := by ring
    _ = (n2 * k) * d1 := by rw [← h2]
    _ = n2 * d1 * k := by ring

private theorem iw_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem iw_ratio_ord_eq_spec (a b : RatioOrdering) :
    wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq
  rw [WP.spec_ok]
  cases a <;> cases b <;> simp [wide.RatioOrdering.read_discriminant]

private theorem iw_cmp_u256_wp (lhs rhs : U256) :
    wide.cmp_u256 lhs rhs ⦃ ord =>
      (ord = RatioOrdering.Less ↔ u256Val lhs < u256Val rhs) ∧
      (ord = RatioOrdering.Equal ↔ u256Val lhs = u256Val rhs) ∧
      (ord = RatioOrdering.Greater ↔ u256Val lhs > u256Val rhs) ⦄ := by
  obtain ⟨ord, hord_eq, hord_spec⟩ := WP.spec_imp_exists (cmp_u256_spec lhs rhs)
  rw [hord_eq, WP.spec_ok]; unfold u256Val; exact hord_spec

private theorem iw_checked_add_u128_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem iw_checked_sub_u128_wp (a b : Std.U128) :
    lift (U128.checked_sub a b) ⦃ o =>
      match o with
      | none => True
      | some s => b.val ≤ a.val ∧ s.val = a.val - b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem iw_u256_of_u128 (x : Std.U128) :
    u256Val { hi := 0#u128, lo := x } = x.val := by
  unfold u256Val; have h0 : (0#u128).val = 0 := by scalar_tac
  simp [h0]

private theorem iw_step_roll_forward_spec (state : IntangiblePoolState)
    (p : KernelIntangibleWriteupPeriod) (i : Std.Usize)
    (hart_bound : u256Val state.artificial_pool ≤ i.val * 2 ^ 128)
    (hi_bound : i.val < 32) :
    intangible_writeup_artifice.step_intangible_roll_forward state p i ⦃ r =>
      match r with
      | core.result.Result.Err (IntangibleWriteupKernelError.IntangibleBalanceOverdraft idx) =>
        idx = i ∧
        (u256Val state.opening_pool <
          p.opening_intangible_amortization_charged_to_income.val +
            p.opening_intangible_written_off_to_surplus.val ∨
         u256Val state.artificial_pool + p.intangible_writeup_credited_to_income.val <
          p.writeup_amortization_charged_to_income.val +
            p.writeup_written_off_to_surplus.val)
      | core.result.Result.Err _ => False
      | core.result.Result.Ok next =>
        p.opening_intangible_amortization_charged_to_income.val +
          p.opening_intangible_written_off_to_surplus.val ≤ u256Val state.opening_pool ∧
        u256Val next.opening_pool =
          u256Val state.opening_pool -
            (p.opening_intangible_amortization_charged_to_income.val +
              p.opening_intangible_written_off_to_surplus.val) ∧
        p.writeup_amortization_charged_to_income.val +
          p.writeup_written_off_to_surplus.val ≤
          u256Val state.artificial_pool + p.intangible_writeup_credited_to_income.val ∧
        u256Val next.artificial_pool =
          u256Val state.artificial_pool + p.intangible_writeup_credited_to_income.val -
            (p.writeup_amortization_charged_to_income.val +
              p.writeup_written_off_to_surplus.val) ⦄ := by
  unfold intangible_writeup_artifice.step_intangible_roll_forward
  have hoa_lt : p.opening_intangible_amortization_charged_to_income.val < 2 ^ 128 := by scalar_tac
  have hos_lt : p.opening_intangible_written_off_to_surplus.val < 2 ^ 128 := by scalar_tac
  have hwu_lt : p.intangible_writeup_credited_to_income.val < 2 ^ 128 := by scalar_tac
  have hwa_lt : p.writeup_amortization_charged_to_income.val < 2 ^ 128 := by scalar_tac
  have hws_lt : p.writeup_written_off_to_surplus.val < 2 ^ 128 := by scalar_tac
  apply iw_bind_wp (add_u256_u128_spec
    { hi := 0#u128, lo := p.opening_intangible_amortization_charged_to_income }
    p.opening_intangible_written_off_to_surplus)
  intro o ho
  cases o with
  | none =>
    dsimp only at ho; rw [iw_u256_of_u128] at ho
    rw [WP.spec_ok]; omega
  | some open_draw =>
    dsimp only at ho; rw [iw_u256_of_u128] at ho
    apply iw_bind_wp (iw_cmp_u256_wp state.opening_pool open_draw); intro ro hro
    apply iw_bind_wp (iw_ratio_ord_eq_spec ro RatioOrdering.Less); intro b hb
    rcases hro with ⟨hlt_o, _, _⟩
    split
    next hb_t =>
      rw [WP.spec_ok]
      have hro_eq : ro = RatioOrdering.Less := hb.mp hb_t
      have hlt : u256Val state.opening_pool < u256Val open_draw := hlt_o.mp hro_eq
      rw [ho] at hlt
      exact ⟨rfl, Or.inl hlt⟩
    next hb_f =>
      have hge_o : u256Val open_draw ≤ u256Val state.opening_pool := by
        by_contra hlt
        have hlt' : u256Val state.opening_pool < u256Val open_draw := by omega
        have hbt := hb.mpr (hlt_o.mpr hlt')
        exact hb_f hbt
      apply iw_bind_wp (sub_u256_spec state.opening_pool open_draw); intro o1 ho1
      cases o1 with
      | none => dsimp only at ho1; rw [WP.spec_ok]; omega
      | some next_open =>
        dsimp only at ho1; rw [ho] at hge_o ho1
        have hno_val : u256Val next_open = u256Val state.opening_pool -
            (p.opening_intangible_amortization_charged_to_income.val +
             p.opening_intangible_written_off_to_surplus.val) := by omega
        apply iw_bind_wp (add_u256_u128_spec state.artificial_pool
          p.intangible_writeup_credited_to_income); intro o2 ho2
        cases o2 with
        | none =>
          dsimp only at ho2; rw [WP.spec_ok]
          have hpow : 32 * 2 ^ 128 < 2 ^ 256 := by norm_num
          have hmul : i.val * 2 ^ 128 + 2 ^ 128 ≤ 32 * 2 ^ 128 := by
            have : (i.val + 1) * 2 ^ 128 ≤ 32 * 2 ^ 128 := Nat.mul_le_mul_right _ hi_bound
            linarith
          omega
        | some art_avail =>
          dsimp only at ho2
          apply iw_bind_wp (add_u256_u128_spec
            { hi := 0#u128, lo := p.writeup_amortization_charged_to_income }
            p.writeup_written_off_to_surplus); intro o3 ho3
          cases o3 with
          | none =>
            dsimp only at ho3; rw [iw_u256_of_u128] at ho3
            rw [WP.spec_ok]; omega
          | some art_draw =>
            dsimp only at ho3; rw [iw_u256_of_u128] at ho3
            apply iw_bind_wp (iw_cmp_u256_wp art_avail art_draw); intro ro1 hro1
            apply iw_bind_wp (iw_ratio_ord_eq_spec ro1 RatioOrdering.Less); intro b1 hb1
            rcases hro1 with ⟨hlt_a, _, _⟩
            split
            next hb1_t =>
              rw [WP.spec_ok]
              have hro1_eq : ro1 = RatioOrdering.Less := hb1.mp hb1_t
              have hlt : u256Val art_avail < u256Val art_draw := hlt_a.mp hro1_eq
              rw [ho2, ho3] at hlt
              exact ⟨rfl, Or.inr hlt⟩
            next hb1_f =>
              have hge_a : u256Val art_draw ≤ u256Val art_avail := by
                by_contra hlt
                have hlt' : u256Val art_avail < u256Val art_draw := by omega
                have hb1t := hb1.mpr (hlt_a.mpr hlt')
                exact hb1_f hb1t
              apply iw_bind_wp (sub_u256_spec art_avail art_draw); intro o4 ho4
              cases o4 with
              | none => dsimp only at ho4; rw [WP.spec_ok]; omega
              | some next_art =>
                dsimp only at ho4
                rw [ho2, ho3] at hge_a ho4
                have hna_val : u256Val next_art =
                    u256Val state.artificial_pool + p.intangible_writeup_credited_to_income.val -
                    (p.writeup_amortization_charged_to_income.val +
                     p.writeup_written_off_to_surplus.val) := by omega
                rw [WP.spec_ok]
                exact ⟨hge_o, hno_val, hge_a, hna_val⟩

private theorem iw_validate_roll_forward_loop_spec
    (opening : ℕ) (periods : Slice KernelIntangibleWriteupPeriod)
    (hlen_le : periods.val.length ≤ 32)
    (n : ℕ) (state : IntangiblePoolState) (i : Std.Usize)
    (hi_le : i.val ≤ periods.val.length)
    (hn : n = periods.val.length - i.val)
    (hopen : (u256Val state.opening_pool : ℤ) = iwOpenPoolInt opening (periods.val.take i.val))
    (hart : (u256Val state.artificial_pool : ℤ) = iwArtPoolInt (periods.val.take i.val))
    (hart_bound : u256Val state.artificial_pool ≤ i.val * 2 ^ 128)
    (hpref : ∀ k < i.val,
      0 ≤ iwOpenPoolInt opening (periods.val.take (k + 1)) ∧
      0 ≤ iwArtPoolInt (periods.val.take (k + 1))) :
    intangible_writeup_artifice.validate_intangible_roll_forward_loop periods state i ⦃ r =>
      match r with
      | core.result.Result.Err (IntangibleWriteupKernelError.IntangibleBalanceOverdraft idx) =>
        idx.val < periods.val.length ∧
        (iwOpenPoolInt opening (periods.val.take (idx.val + 1)) < 0 ∨
         iwArtPoolInt (periods.val.take (idx.val + 1)) < 0) ∧
        (∀ k < idx.val,
          0 ≤ iwOpenPoolInt opening (periods.val.take (k + 1)) ∧
          0 ≤ iwArtPoolInt (periods.val.take (k + 1)))
      | core.result.Result.Err IntangibleWriteupKernelError.Overflow =>
        ∀ k < periods.val.length,
          0 ≤ iwOpenPoolInt opening (periods.val.take (k + 1)) ∧
          0 ≤ iwArtPoolInt (periods.val.take (k + 1))
      | core.result.Result.Err _ => False
      | core.result.Result.Ok ending =>
        (∀ k < periods.val.length,
          0 ≤ iwOpenPoolInt opening (periods.val.take (k + 1)) ∧
          0 ≤ iwArtPoolInt (periods.val.take (k + 1))) ∧
        (u256Val ending : ℤ) =
          iwOpenPoolInt opening periods.val + iwArtPoolInt periods.val ⦄ := by
  induction n generalizing state i with
  | zero =>
    have hi_eq : i.val = periods.val.length := by omega
    unfold intangible_writeup_artifice.validate_intangible_roll_forward_loop
    have hnotlt : ¬(i < Slice.len periods) := by
      intro hlt; have : i.val < periods.val.length := by scalar_tac
      omega
    have htake : periods.val.take i.val = periods.val := by rw [hi_eq, List.take_length]
    rw [htake] at hopen hart
    have hbody : intangible_writeup_artifice.validate_intangible_roll_forward_loop.body
        periods state i ⦃ cf =>
        ∃ res, cf = done res ∧
          match res with
          | core.result.Result.Err (IntangibleWriteupKernelError.IntangibleBalanceOverdraft idx) =>
            idx.val < periods.val.length ∧
            (iwOpenPoolInt opening (periods.val.take (idx.val + 1)) < 0 ∨
             iwArtPoolInt (periods.val.take (idx.val + 1)) < 0) ∧
            (∀ k < idx.val,
              0 ≤ iwOpenPoolInt opening (periods.val.take (k + 1)) ∧
              0 ≤ iwArtPoolInt (periods.val.take (k + 1)))
          | core.result.Result.Err IntangibleWriteupKernelError.Overflow =>
            ∀ k < periods.val.length,
              0 ≤ iwOpenPoolInt opening (periods.val.take (k + 1)) ∧
              0 ≤ iwArtPoolInt (periods.val.take (k + 1))
          | core.result.Result.Err _ => False
          | core.result.Result.Ok ending =>
            (∀ k < periods.val.length,
              0 ≤ iwOpenPoolInt opening (periods.val.take (k + 1)) ∧
              0 ≤ iwArtPoolInt (periods.val.take (k + 1))) ∧
            (u256Val ending : ℤ) =
              iwOpenPoolInt opening periods.val + iwArtPoolInt periods.val ⦄ := by
      unfold intangible_writeup_artifice.validate_intangible_roll_forward_loop.body
      simp only [hnotlt, ↓reduceIte]
      apply iw_bind_wp (add_u256_spec state.opening_pool state.artificial_pool); intro o ho
      cases o with
      | none =>
        rw [WP.spec_ok]
        exact ⟨_, rfl, fun k hk => hpref k (by omega)⟩
      | some ending =>
        dsimp only at ho; rw [WP.spec_ok]
        refine ⟨_, rfl, ?_, ?_⟩
        · intro k hk; exact hpref k (by omega)
        · have he : (u256Val ending : ℤ) = (u256Val state.opening_pool : ℤ) + (u256Val state.artificial_pool : ℤ) := by
            exact_mod_cast ho
          linarith
    obtain ⟨cf, hcf_eq, res, hres_eq, hres_spec⟩ := WP.spec_imp_exists hbody
    rw [hres_eq] at hcf_eq
    rw [iw_loop_unfold_done hcf_eq, WP.spec_ok]
    exact hres_spec
  | succ m ih =>
    have hi_lt : i.val < periods.val.length := by omega
    have hi_lt32 : i.val < 32 := by omega
    unfold intangible_writeup_artifice.validate_intangible_roll_forward_loop
    have hlt_b : i < Slice.len periods := by
      clear * - hi_lt; scalar_tac
    obtain ⟨p, hp_eq, hp_val⟩ := WP.spec_imp_exists (iw_slice_index_wp periods i hi_lt)
    obtain ⟨r, hr_eq, hr_spec⟩ := WP.spec_imp_exists (iw_step_roll_forward_spec state p i hart_bound hi_lt32)
    have hopen_succ : iwOpenPoolInt opening (periods.val.take (i.val + 1)) =
        iwOpenPoolInt opening (periods.val.take i.val) -
          (p.opening_intangible_amortization_charged_to_income.val : ℤ) -
          (p.opening_intangible_written_off_to_surplus.val : ℤ) := by
      unfold iwOpenPoolInt
      rw [iwOpenAmortSum_take_succ periods.val i.val hi_lt,
          iwOpenSurplusSum_take_succ periods.val i.val hi_lt, ← hp_val]
      push_cast; ring
    have hart_succ : iwArtPoolInt (periods.val.take (i.val + 1)) =
        iwArtPoolInt (periods.val.take i.val) +
          (p.intangible_writeup_credited_to_income.val : ℤ) -
          (p.writeup_amortization_charged_to_income.val : ℤ) -
          (p.writeup_written_off_to_surplus.val : ℤ) := by
      unfold iwArtPoolInt
      rw [iwWriteupSum_take_succ periods.val i.val hi_lt,
          iwWriteupAmortSum_take_succ periods.val i.val hi_lt,
          iwWriteupSurplusSum_take_succ periods.val i.val hi_lt, ← hp_val]
      push_cast; ring
    cases r with
    | Err err =>
      have hbody_eq : intangible_writeup_artifice.validate_intangible_roll_forward_loop.body
          periods state i = ok (done (core.result.Result.Err err)) := by
        unfold intangible_writeup_artifice.validate_intangible_roll_forward_loop.body
        simp only [hlt_b, ↓reduceIte, hp_eq, bind_tc_ok, hr_eq]
      rw [iw_loop_unfold_done hbody_eq, WP.spec_ok]
      cases err with
      | IntangibleBalanceOverdraft idx =>
        rcases hr_spec with ⟨hidx_eq, hlt_or⟩
        subst hidx_eq
        refine ⟨hi_lt, ?_, hpref⟩
        rcases hlt_or with hlt_o | hlt_a
        · left; linarith
        · right; linarith
      | ZeroCommonShares => exact False.elim hr_spec
      | EmptyPeriods => exact False.elim hr_spec
      | TooManyPeriods => exact False.elim hr_spec
      | Overflow => exact False.elim hr_spec
    | Ok next_state =>
      rcases hr_spec with ⟨hge_o, hno_val, hge_a, hna_val⟩
      have hinc_bound : i.val + 1 ≤ UScalar.max .Usize := by
        have hlen_bound : periods.val.length ≤ UScalar.max .Usize := by scalar_tac
        omega
      obtain ⟨i2, hi2_eq, hi2_succ⟩ := WP.spec_imp_exists (iw_usize_add_one_wp i hinc_bound)
      have hbody_eq : intangible_writeup_artifice.validate_intangible_roll_forward_loop.body
          periods state i = ok (cont (next_state, i2)) := by
        unfold intangible_writeup_artifice.validate_intangible_roll_forward_loop.body
        simp only [hlt_b, ↓reduceIte, hp_eq, bind_tc_ok, hr_eq, hi2_eq]
      rw [iw_loop_unfold_cont hbody_eq]
      have hnext_open : (u256Val next_state.opening_pool : ℤ) =
          iwOpenPoolInt opening (periods.val.take i2.val) := by
        rw [hi2_succ, hopen_succ, ← hopen]
        have : (u256Val next_state.opening_pool : ℤ) =
            (u256Val state.opening_pool : ℤ) -
              ((p.opening_intangible_amortization_charged_to_income.val +
                p.opening_intangible_written_off_to_surplus.val : ℕ) : ℤ) := by
          omega
        push_cast at this; linarith
      have hnext_art : (u256Val next_state.artificial_pool : ℤ) =
          iwArtPoolInt (periods.val.take i2.val) := by
        rw [hi2_succ, hart_succ, ← hart]
        have : (u256Val next_state.artificial_pool : ℤ) =
            ((u256Val state.artificial_pool + p.intangible_writeup_credited_to_income.val : ℕ) : ℤ) -
              ((p.writeup_amortization_charged_to_income.val +
                p.writeup_written_off_to_surplus.val : ℕ) : ℤ) := by
          omega
        push_cast at this; linarith
      have hnext_art_bound : u256Val next_state.artificial_pool ≤ i2.val * 2 ^ 128 := by
        have hwu_lt : p.intangible_writeup_credited_to_income.val < 2 ^ 128 := by scalar_tac
        rw [hi2_succ, Nat.add_mul, one_mul]
        omega
      have hnext_pref : ∀ k < i2.val,
          0 ≤ iwOpenPoolInt opening (periods.val.take (k + 1)) ∧
          0 ≤ iwArtPoolInt (periods.val.take (k + 1)) := by
        intro k hk
        by_cases hlt : k < i.val
        · exact hpref k hlt
        · have hk_eq : k = i.val := by omega
          subst hk_eq
          constructor
          · rw [← hi2_succ, ← hnext_open]; exact Nat.cast_nonneg _
          · rw [← hi2_succ, ← hnext_art]; exact Nat.cast_nonneg _
      exact ih next_state i2 (by omega) (by omega) hnext_open hnext_art hnext_art_bound hnext_pref

private theorem iw_step_period_spec (acc : IntangibleLoopAcc)
    (p : KernelIntangibleWriteupPeriod) (i : Std.Usize) :
    intangible_writeup_artifice.step_intangible_period acc p i ⦃ o =>
      match o with
      | none => True
      | some next =>
        next.total_writeups.val = acc.total_writeups.val + p.intangible_writeup_credited_to_income.val ∧
        next.total_opening_amortized.val =
          acc.total_opening_amortized.val + p.opening_intangible_amortization_charged_to_income.val ∧
        next.total_writeup_amortized.val =
          acc.total_writeup_amortized.val + p.writeup_amortization_charged_to_income.val ∧
        next.total_opening_surplus_writeoffs.val =
          acc.total_opening_surplus_writeoffs.val + p.opening_intangible_written_off_to_surplus.val ∧
        next.total_writeup_surplus_writeoffs.val =
          acc.total_writeup_surplus_writeoffs.val + p.writeup_written_off_to_surplus.val ∧
        next.total_other_surplus.val =
          acc.total_other_surplus.val + p.other_direct_surplus_charges.val ∧
        accVal next.reported_acc = accVal acc.reported_acc + p.reported_earnings.val ∧
        next.max_period_overstatement.val = max acc.max_period_overstatement.val (iwPeriodOver p) ∧
        next.peak_index = (if acc.max_period_overstatement.val < iwPeriodOver p then i else acc.peak_index) ⦄ := by
  unfold intangible_writeup_artifice.step_intangible_period
  apply iw_bind_wp (iw_checked_add_u128_wp acc.total_writeups p.intangible_writeup_credited_to_income)
  intro o ho; cases o with | none => rw [WP.spec_ok]; trivial | some tw =>
  dsimp only at ho
  apply iw_bind_wp (iw_checked_add_u128_wp acc.total_opening_amortized p.opening_intangible_amortization_charged_to_income)
  intro o1 ho1; cases o1 with | none => rw [WP.spec_ok]; trivial | some toa =>
  dsimp only at ho1
  apply iw_bind_wp (iw_checked_add_u128_wp acc.total_writeup_amortized p.writeup_amortization_charged_to_income)
  intro o2 ho2; cases o2 with | none => rw [WP.spec_ok]; trivial | some twa =>
  dsimp only at ho2
  apply iw_bind_wp (iw_checked_add_u128_wp acc.total_opening_surplus_writeoffs p.opening_intangible_written_off_to_surplus)
  intro o3 ho3; cases o3 with | none => rw [WP.spec_ok]; trivial | some tosw =>
  dsimp only at ho3
  apply iw_bind_wp (iw_checked_add_u128_wp acc.total_writeup_surplus_writeoffs p.writeup_written_off_to_surplus)
  intro o4 ho4; cases o4 with | none => rw [WP.spec_ok]; trivial | some twsw =>
  dsimp only at ho4
  apply iw_bind_wp (iw_checked_add_u128_wp acc.total_other_surplus p.other_direct_surplus_charges)
  intro o5 ho5; cases o5 with | none => rw [WP.spec_ok]; trivial | some tos =>
  dsimp only at ho5
  apply iw_bind_wp (acc_add_i128_spec acc.reported_acc p.reported_earnings)
  intro o6 ho6; cases o6 with | none => rw [WP.spec_ok]; trivial | some rep =>
  dsimp only at ho6
  apply iw_bind_wp (add_u256_u128_spec
    { hi := 0#u128, lo := p.intangible_writeup_credited_to_income }
    p.other_direct_surplus_charges)
  intro o7 ho7; cases o7 with | none => rw [WP.spec_ok]; trivial | some gross_w =>
  dsimp only at ho7; rw [iw_u256_of_u128] at ho7
  apply iw_bind_wp (iw_cmp_u256_wp gross_w { hi := 0#u128, lo := p.writeup_amortization_charged_to_income })
  intro ro hro
  apply iw_bind_wp (iw_ratio_ord_eq_spec ro RatioOrdering.Less); intro b hb
  rcases hro with ⟨hlt_g, _, _⟩
  rw [iw_u256_of_u128, ho7] at hlt_g
  split
  next hb_t =>
    have hlt_val : p.intangible_writeup_credited_to_income.val + p.other_direct_surplus_charges.val <
        p.writeup_amortization_charged_to_income.val := hlt_g.mp (hb.mp hb_t)
    have hpo0 : iwPeriodOver p = 0 := by unfold iwPeriodOver; omega
    split
    next hgt0 =>
      exfalso; have h0gt : acc.max_period_overstatement.val < 0 := by scalar_tac
      omega
    next _ =>
      rw [WP.spec_ok]; dsimp only
      refine ⟨ho, ho1, ho2, ho3, ho4, ho5, ho6, by rw [hpo0]; omega, by rw [hpo0]; simp⟩
  next hb_f =>
    have hge_val : p.writeup_amortization_charged_to_income.val ≤
        p.intangible_writeup_credited_to_income.val + p.other_direct_surplus_charges.val := by
      by_contra hlt
      have hlt' : p.intangible_writeup_credited_to_income.val + p.other_direct_surplus_charges.val <
          p.writeup_amortization_charged_to_income.val := by omega
      exact hb_f (hb.mpr (hlt_g.mpr hlt'))
    apply iw_bind_wp (sub_u256_spec gross_w { hi := 0#u128, lo := p.writeup_amortization_charged_to_income })
    intro o8 ho8; cases o8 with | none => rw [WP.spec_ok]; trivial | some net_w =>
    dsimp only at ho8 ⊢
    rw [iw_u256_of_u128, ho7] at ho8
    have hnet_val : u256Val net_w =
        p.intangible_writeup_credited_to_income.val + p.other_direct_surplus_charges.val -
        p.writeup_amortization_charged_to_income.val := by omega
    split
    next _ => rw [WP.spec_ok]; trivial
    next hhi0 =>
      have hhi_val : net_w.hi.val = 0 := by scalar_tac
      have hlo_eq : net_w.lo.val = iwPeriodOver p := by
        unfold u256Val at hnet_val
        unfold iwPeriodOver
        rw [hhi_val] at hnet_val; simp at hnet_val; exact hnet_val
      split
      next hgt =>
        have hgt_v : acc.max_period_overstatement.val < iwPeriodOver p := by
          rw [← hlo_eq]; scalar_tac
        rw [WP.spec_ok]; dsimp only
        refine ⟨ho, ho1, ho2, ho3, ho4, ho5, ho6, by rw [hlo_eq]; omega, by simp [hgt_v]⟩
      next hngt =>
        have hle_v : iwPeriodOver p ≤ acc.max_period_overstatement.val := by
          rw [← hlo_eq]; scalar_tac
        have hnotlt : ¬(acc.max_period_overstatement.val < iwPeriodOver p) := by omega
        rw [WP.spec_ok]; dsimp only
        refine ⟨ho, ho1, ho2, ho3, ho4, ho5, ho6, by omega, by simp [hnotlt]⟩

private theorem iw_accumulate_loop_spec
    (periods : Slice KernelIntangibleWriteupPeriod)
    (n : ℕ) (acc : IntangibleLoopAcc) (i : Std.Usize)
    (hi_le : i.val ≤ periods.val.length)
    (hn : n = periods.val.length - i.val)
    (htw : acc.total_writeups.val = iwWriteupSum (periods.val.take i.val))
    (htoa : acc.total_opening_amortized.val = iwOpenAmortSum (periods.val.take i.val))
    (htwa : acc.total_writeup_amortized.val = iwWriteupAmortSum (periods.val.take i.val))
    (htosw : acc.total_opening_surplus_writeoffs.val = iwOpenSurplusSum (periods.val.take i.val))
    (htwsw : acc.total_writeup_surplus_writeoffs.val = iwWriteupSurplusSum (periods.val.take i.val))
    (htos : acc.total_other_surplus.val = iwOtherSurplusSum (periods.val.take i.val))
    (hrep : accVal acc.reported_acc = iwReportedSum (periods.val.take i.val))
    (hmax : acc.max_period_overstatement.val = iwMaxPeriodOver (periods.val.take i.val))
    (hpeak_lt : i.val = 0 ∧ acc.peak_index.val = 0 ∨
      ∃ hpk : acc.peak_index.val < i.val,
        iwPeriodOver (periods.val[acc.peak_index.val]'(by omega)) = acc.max_period_overstatement.val ∧
        ∀ j (hj : j < acc.peak_index.val),
          iwPeriodOver (periods.val[j]'(by omega)) < acc.max_period_overstatement.val) :
    intangible_writeup_artifice.accumulate_intangible_periods_loop periods acc i ⦃ o =>
      match o with
      | none => True
      | some out =>
        out.total_writeups.val = iwWriteupSum periods.val ∧
        out.total_opening_amortized.val = iwOpenAmortSum periods.val ∧
        out.total_writeup_amortized.val = iwWriteupAmortSum periods.val ∧
        out.total_opening_surplus_writeoffs.val = iwOpenSurplusSum periods.val ∧
        out.total_writeup_surplus_writeoffs.val = iwWriteupSurplusSum periods.val ∧
        out.total_other_surplus.val = iwOtherSurplusSum periods.val ∧
        accVal out.reported_acc = iwReportedSum periods.val ∧
        out.max_period_overstatement.val = iwMaxPeriodOver periods.val ∧
        (0 < periods.val.length →
          ∃ hpk : out.peak_index.val < periods.val.length,
            iwPeriodOver (periods.val[out.peak_index.val]'hpk) = out.max_period_overstatement.val ∧
            ∀ j (hj : j < out.peak_index.val),
              iwPeriodOver (periods.val[j]'(by omega)) < out.max_period_overstatement.val) ⦄ := by
  induction n generalizing acc i with
  | zero =>
    have hi_eq : i.val = periods.val.length := by omega
    unfold intangible_writeup_artifice.accumulate_intangible_periods_loop
    have hnotlt : ¬(i < Slice.len periods) := by
      intro hlt; have : i.val < periods.val.length := by scalar_tac
      omega
    have hbody_eq : intangible_writeup_artifice.accumulate_intangible_periods_loop.body
        periods acc i = ok (done (some acc)) := by
      unfold intangible_writeup_artifice.accumulate_intangible_periods_loop.body
      simp only [hnotlt, ↓reduceIte]
    rw [iw_loop_unfold_done hbody_eq, WP.spec_ok]
    have htake : periods.val.take i.val = periods.val := by rw [hi_eq, List.take_length]
    rw [htake] at htw htoa htwa htosw htwsw htos hrep hmax
    refine ⟨htw, htoa, htwa, htosw, htwsw, htos, hrep, hmax, fun hlen_pos => ?_⟩
    rcases hpeak_lt with ⟨hi0, _⟩ | ⟨hpk_lt, hpk_eq, hpk_first⟩
    · omega
    · exact ⟨by omega, hpk_eq, hpk_first⟩
  | succ m ih =>
    have hi_lt : i.val < periods.val.length := by omega
    unfold intangible_writeup_artifice.accumulate_intangible_periods_loop
    have hlt_b : i < Slice.len periods := by
      clear * - hi_lt; scalar_tac
    obtain ⟨p, hp_eq, hp_val⟩ := WP.spec_imp_exists (iw_slice_index_wp periods i hi_lt)
    obtain ⟨o, ho_eq, ho_spec⟩ := WP.spec_imp_exists (iw_step_period_spec acc p i)
    cases o with
    | none =>
      have hbody_eq : intangible_writeup_artifice.accumulate_intangible_periods_loop.body
          periods acc i = ok (done none) := by
        unfold intangible_writeup_artifice.accumulate_intangible_periods_loop.body
        simp only [hlt_b, ↓reduceIte, hp_eq, bind_tc_ok, ho_eq]
      rw [iw_loop_unfold_done hbody_eq, WP.spec_ok]; trivial
    | some next =>
      rcases ho_spec with ⟨ntw, ntoa, ntwa, ntosw, ntwsw, ntos, nrep, nmax, npeak⟩
      have hinc_bound : i.val + 1 ≤ UScalar.max .Usize := by
        have hlen_bound : periods.val.length ≤ UScalar.max .Usize := by scalar_tac
        omega
      obtain ⟨i2, hi2_eq, hi2_succ⟩ := WP.spec_imp_exists (iw_usize_add_one_wp i hinc_bound)
      have hbody_eq : intangible_writeup_artifice.accumulate_intangible_periods_loop.body
          periods acc i = ok (cont (next, i2)) := by
        unfold intangible_writeup_artifice.accumulate_intangible_periods_loop.body
        simp only [hlt_b, ↓reduceIte, hp_eq, bind_tc_ok, ho_eq, hi2_eq]
      rw [iw_loop_unfold_cont hbody_eq]
      have htw' : next.total_writeups.val = iwWriteupSum (periods.val.take i2.val) := by
        rw [hi2_succ, iwWriteupSum_take_succ periods.val i.val hi_lt, ← hp_val, ← htw]; exact ntw
      have htoa' : next.total_opening_amortized.val = iwOpenAmortSum (periods.val.take i2.val) := by
        rw [hi2_succ, iwOpenAmortSum_take_succ periods.val i.val hi_lt, ← hp_val, ← htoa]; exact ntoa
      have htwa' : next.total_writeup_amortized.val = iwWriteupAmortSum (periods.val.take i2.val) := by
        rw [hi2_succ, iwWriteupAmortSum_take_succ periods.val i.val hi_lt, ← hp_val, ← htwa]; exact ntwa
      have htosw' : next.total_opening_surplus_writeoffs.val = iwOpenSurplusSum (periods.val.take i2.val) := by
        rw [hi2_succ, iwOpenSurplusSum_take_succ periods.val i.val hi_lt, ← hp_val, ← htosw]; exact ntosw
      have htwsw' : next.total_writeup_surplus_writeoffs.val = iwWriteupSurplusSum (periods.val.take i2.val) := by
        rw [hi2_succ, iwWriteupSurplusSum_take_succ periods.val i.val hi_lt, ← hp_val, ← htwsw]; exact ntwsw
      have htos' : next.total_other_surplus.val = iwOtherSurplusSum (periods.val.take i2.val) := by
        rw [hi2_succ, iwOtherSurplusSum_take_succ periods.val i.val hi_lt, ← hp_val, ← htos]; exact ntos
      have hrep' : accVal next.reported_acc = iwReportedSum (periods.val.take i2.val) := by
        rw [hi2_succ, iwReportedSum_take_succ periods.val i.val hi_lt, ← hp_val, ← hrep]; exact nrep
      have hmax' : next.max_period_overstatement.val = iwMaxPeriodOver (periods.val.take i2.val) := by
        rw [hi2_succ, iwMaxPeriodOver_take_succ periods.val i.val hi_lt, ← hp_val, ← hmax]; exact nmax
      have hle_all : ∀ j (hj : j < i.val), iwPeriodOver (periods.val[j]'(by omega)) ≤ iwMaxPeriodOver (periods.val.take i.val) := by
        intro j hj
        have hmem : periods.val[j]'(by omega) ∈ periods.val.take i.val := by
          have : (periods.val.take i.val)[j]'(by simp; omega) = periods.val[j]'(by omega) := by simp
          rw [← this]; exact List.getElem_mem _
        have hgen : ∀ (l : List KernelIntangibleWriteupPeriod) (x : KernelIntangibleWriteupPeriod),
            x ∈ l → iwPeriodOver x ≤ iwMaxPeriodOver l := by
          intro l x hx
          induction l with
          | nil => cases hx
          | cons y ys ihy =>
            simp only [iwMaxPeriodOver]
            rcases List.mem_cons.mp hx with rfl | hm
            · exact le_max_left _ _
            · exact le_trans (ihy hm) (le_max_right _ _)
        exact hgen _ _ hmem
      have hpeak' : i2.val = 0 ∧ next.peak_index.val = 0 ∨
          ∃ hpk : next.peak_index.val < i2.val,
            iwPeriodOver (periods.val[next.peak_index.val]'(by omega)) = next.max_period_overstatement.val ∧
            ∀ j (hj : j < next.peak_index.val),
              iwPeriodOver (periods.val[j]'(by omega)) < next.max_period_overstatement.val := by
        right
        by_cases hgt : acc.max_period_overstatement.val < iwPeriodOver p
        · simp only [hgt, ↓reduceIte] at npeak
          have hmax_eq : next.max_period_overstatement.val = iwPeriodOver p := by omega
          refine ⟨by rw [npeak]; omega, by simp only [npeak, hmax_eq, hp_val], fun j hj => ?_⟩
          rw [npeak] at hj
          have hj_le := hle_all j hj
          rw [← hmax] at hj_le
          omega
        · simp only [hgt, ↓reduceIte] at npeak
          have hmax_eq : next.max_period_overstatement.val = acc.max_period_overstatement.val := by omega
          rcases hpeak_lt with ⟨hi0, hpk0⟩ | ⟨hpk_lt, hpk_eq, hpk_first⟩
          · have hacc0 : acc.max_period_overstatement.val = 0 := by rw [hmax, hi0]; simp [iwMaxPeriodOver]
            have hpo0 : iwPeriodOver p = 0 := by omega
            refine ⟨by rw [npeak, hpk0]; omega, ?_, fun j hj => by rw [npeak, hpk0] at hj; omega⟩
            have hidx0 : next.peak_index.val = i.val := by rw [npeak, hpk0, hi0]
            simp only [hidx0, ← hp_val, hmax_eq, hacc0, hpo0]
          · refine ⟨by rw [npeak]; omega, by simp only [npeak, hmax_eq, hpk_eq], fun j hj => ?_⟩
            rw [npeak] at hj; rw [hmax_eq]; exact hpk_first j hj
      have hi2_le : i2.val ≤ periods.val.length := by clear * - hi_lt hi2_succ; omega
      have hm_eq : m = periods.val.length - i2.val := by clear * - hn hi2_succ hi_lt; omega
      exact ih next i2 hi2_le hm_eq htw' htoa' htwa' htosw' htwsw' htos' hrep' hmax' hpeak'

private theorem iw_has_surplus_writeoff_bypass_spec (a b c : Std.U128) :
    intangible_writeup_artifice.has_surplus_writeoff_bypass a b c ⦃ r =>
      r = decide (0 < a.val ∨ 0 < b.val ∨ 0 < c.val) ⦄ := by
  unfold intangible_writeup_artifice.has_surplus_writeoff_bypass
  split
  next ha =>
    rw [WP.spec_ok]; have : 0 < a.val := by scalar_tac
    simp [this]
  next hna =>
    have ha0 : ¬(0 < a.val) := by scalar_tac
    split
    next hb =>
      rw [WP.spec_ok]; have : 0 < b.val := by scalar_tac
      simp [ha0, this]
    next hnb =>
      have hb0 : ¬(0 < b.val) := by scalar_tac
      rw [WP.spec_ok]
      by_cases hc : c > 0#u128
      · have hcv : 0 < c.val := by scalar_tac
        simp [ha0, hb0, hc, hcv]
      · have hcv : ¬(0 < c.val) := by scalar_tac
        simp [ha0, hb0, hc, hcv]

/-- Exact specification predicate for `compute_per_share_outputs`. -/
def IwPerShareSpec (rep corr : Std.I128) (over : Std.U128) (tang eq : Std.I128)
    (ending shares : Std.U128) (ps : PerShareOutputs) : Prop :=
  0 < ps.reported_eps.den.val ∧
  Nat.Coprime ps.reported_eps.num.val.natAbs ps.reported_eps.den.val ∧
  ps.reported_eps.num.val * (shares.val : ℤ) = rep.val * (ps.reported_eps.den.val : ℤ) ∧
  0 < ps.corrected_eps.den.val ∧
  Nat.Coprime ps.corrected_eps.num.val.natAbs ps.corrected_eps.den.val ∧
  ps.corrected_eps.num.val * (shares.val : ℤ) = corr.val * (ps.corrected_eps.den.val : ℤ) ∧
  0 < ps.overstatement_per_share.den.val ∧
  Nat.Coprime ps.overstatement_per_share.num.val ps.overstatement_per_share.den.val ∧
  ps.overstatement_per_share.num.val * shares.val = over.val * ps.overstatement_per_share.den.val ∧
  0 < ps.tangible_bvps.den.val ∧
  Nat.Coprime ps.tangible_bvps.num.val.natAbs ps.tangible_bvps.den.val ∧
  ps.tangible_bvps.num.val * (shares.val : ℤ) = tang.val * (ps.tangible_bvps.den.val : ℤ) ∧
  (if 0 < eq.val
   then ∃ r : RationalU128,
     ps.intangible_to_reported_equity = some r ∧
     0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
     (r.num.val : ℤ) * eq.val = (ending.val : ℤ) * (r.den.val : ℤ)
   else ps.intangible_to_reported_equity = none)

private theorem iw_compute_per_share_outputs_spec (rep corr : Std.I128) (over : Std.U128)
    (tang eq : Std.I128) (ending shares : Std.U128) :
    intangible_writeup_artifice.compute_per_share_outputs rep corr over tang eq ending shares ⦃ o =>
      match o with
      | none => True
      | some ps => IwPerShareSpec rep corr over tang eq ending shares ps ⦄ := by
  unfold intangible_writeup_artifice.compute_per_share_outputs
  apply iw_bind_wp (reduce_rational_i128_spec rep shares); intro r hr
  cases r with | Err _ => rw [WP.spec_ok]; trivial | Ok reps =>
  dsimp only at hr ⊢
  rcases hr with ⟨_, hreps_d, hreps_x, hreps_c, _⟩
  apply iw_bind_wp (reduce_rational_i128_spec corr shares); intro r1 hr1
  cases r1 with | Err _ => rw [WP.spec_ok]; trivial | Ok ceps =>
  dsimp only at hr1 ⊢
  rcases hr1 with ⟨_, hceps_d, hceps_x, hceps_c, _⟩
  apply iw_bind_wp (reduce_rational_u128_spec over shares); intro r2 hr2
  cases r2 with | Err _ => rw [WP.spec_ok]; trivial | Ok oeps =>
  dsimp only at hr2 ⊢
  rcases hr2 with ⟨_, hoeps_d, hoeps_x, hoeps_c⟩
  apply iw_bind_wp (reduce_rational_i128_spec tang shares); intro r3 hr3
  cases r3 with | Err _ => rw [WP.spec_ok]; trivial | Ok tbvps =>
  dsimp only at hr3 ⊢
  rcases hr3 with ⟨_, htb_d, htb_x, htb_c, _⟩
  apply iw_bind_wp (non_negative_i128_to_u128_spec eq); intro o ho
  cases o with
  | none =>
    dsimp only at ho ⊢
    rw [WP.spec_ok]
    refine ⟨hreps_d, hreps_c, hreps_x, hceps_d, hceps_c, hceps_x,
      hoeps_d, hoeps_c, hoeps_x, htb_d, htb_c, htb_x, ?_⟩
    have hnot : ¬(0 < eq.val) := by omega
    simp [hnot]
  | some eq_u =>
    dsimp only at ho ⊢
    rcases ho with ⟨heq_eq, _⟩
    split
    next hgt0 =>
      have heq_pos : 0 < eq.val := by
        have : 0 < eq_u.val := by scalar_tac
        omega
      apply iw_bind_wp (reduce_rational_u128_spec ending eq_u); intro r4 hr4
      cases r4 with | Err _ => rw [WP.spec_ok]; trivial | Ok ratio =>
      dsimp only at hr4 ⊢
      rcases hr4 with ⟨_, hr_d, hr_x, hr_c⟩
      rw [WP.spec_ok]
      refine ⟨hreps_d, hreps_c, hreps_x, hceps_d, hceps_c, hceps_x,
        hoeps_d, hoeps_c, hoeps_x, htb_d, htb_c, htb_x, ?_⟩
      simp only [heq_pos, ↓reduceIte]
      refine ⟨ratio, rfl, hr_d, hr_c, ?_⟩
      have hx_z : (ratio.num.val : ℤ) * (eq_u.val : ℤ) = (ending.val : ℤ) * (ratio.den.val : ℤ) := by
        exact_mod_cast hr_x
      rw [heq_eq] at hx_z; exact hx_z
    next hngt0 =>
      have heq_npos : ¬(0 < eq.val) := by
        have : eq_u.val = 0 := by scalar_tac
        omega
      rw [WP.spec_ok]
      refine ⟨hreps_d, hreps_c, hreps_x, hceps_d, hceps_c, hceps_x,
        hoeps_d, hoeps_c, hoeps_x, htb_d, htb_c, htb_x, ?_⟩
      simp [heq_npos]

/-- Full exact specification predicate for a successful Ch. 33 intangible write-up audit. -/
def IntangibleWriteupAuditSpec (input : KernelIntangibleWriteupInput)
    (periods : Slice KernelIntangibleWriteupPeriod)
    (out : KernelIntangibleWriteupAudit) : Prop :=
  0 < input.common_shares.val ∧
  0 < periods.val.length ∧
  periods.val.length ≤ 32 ∧
  (∀ k < periods.val.length,
    0 ≤ iwOpenPoolInt input.opening_intangible_balance.val (periods.val.take (k + 1)) ∧
    0 ≤ iwArtPoolInt (periods.val.take (k + 1))) ∧
  out.period_count.val = periods.val.length ∧
  out.opening_intangible_balance = input.opening_intangible_balance ∧
  (out.ending_intangible_balance.val : ℤ) =
    iwOpenPoolInt input.opening_intangible_balance.val periods.val + iwArtPoolInt periods.val ∧
  out.net_intangible_balance_change.val =
    (out.ending_intangible_balance.val : ℤ) - (input.opening_intangible_balance.val : ℤ) ∧
  out.total_writeups_credited_to_income.val = iwWriteupSum periods.val ∧
  out.total_opening_amortization_charged_to_income.val = iwOpenAmortSum periods.val ∧
  out.total_writeup_amortization_charged_to_income.val = iwWriteupAmortSum periods.val ∧
  out.total_opening_written_off_to_surplus.val = iwOpenSurplusSum periods.val ∧
  out.total_writeup_written_off_to_surplus.val = iwWriteupSurplusSum periods.val ∧
  out.total_other_direct_surplus_charges.val = iwOtherSurplusSum periods.val ∧
  out.total_reported_earnings.val = iwReportedSum periods.val ∧
  out.total_writeup_amortization_charged_to_income.val ≤ out.total_writeups_credited_to_income.val ∧
  out.total_earnings_overstatement.val =
    (out.total_writeups_credited_to_income.val - out.total_writeup_amortization_charged_to_income.val) +
      out.total_other_direct_surplus_charges.val ∧
  out.total_corrected_earnings.val =
    out.total_reported_earnings.val - (out.total_earnings_overstatement.val : ℤ) ∧
  out.tangible_ending_common_equity.val =
    input.reported_ending_common_equity.val - (out.ending_intangible_balance.val : ℤ) ∧
  IwPerShareSpec out.total_reported_earnings out.total_corrected_earnings
    out.total_earnings_overstatement out.tangible_ending_common_equity
    input.reported_ending_common_equity out.ending_intangible_balance input.common_shares
    { reported_eps := out.reported_eps,
      corrected_eps := out.corrected_eps,
      overstatement_per_share := out.overstatement_per_share,
      tangible_bvps := out.tangible_bvps,
      intangible_to_reported_equity := out.intangible_to_reported_equity } ∧
  out.max_period_earnings_overstatement.val = iwMaxPeriodOver periods.val ∧
  (∃ hpk : out.peak_overstatement_period_index.val < periods.val.length,
    iwPeriodOver (periods.val[out.peak_overstatement_period_index.val]'hpk) =
      out.max_period_earnings_overstatement.val ∧
    ∀ j (hj : j < out.peak_overstatement_period_index.val),
      iwPeriodOver (periods.val[j]'(by omega)) < out.max_period_earnings_overstatement.val) ∧
  out.writeup_padding_detected = decide (0 < out.total_writeups_credited_to_income.val) ∧
  out.surplus_writeoff_bypass_detected =
    decide (0 < out.total_opening_written_off_to_surplus.val ∨
            0 < out.total_writeup_written_off_to_surplus.val ∨
            0 < out.total_other_direct_surplus_charges.val) ∧
  out.masked_cumulative_loss =
    decide (0 ≤ out.total_reported_earnings.val ∧ out.total_corrected_earnings.val < 0) ∧
  out.tangible_equity_deficit = decide (out.tangible_ending_common_equity.val < 0)

/-- Theorem 1: Full exact specification and validation precedence for
    `evaluate_intangible_writeup_artifice`. -/
theorem evaluate_intangible_writeup_artifice_spec
    (input : KernelIntangibleWriteupInput)
    (periods : Slice KernelIntangibleWriteupPeriod) :
    intangible_writeup_artifice.evaluate_intangible_writeup_artifice input periods ⦃ res =>
      match res with
      | core.result.Result.Err IntangibleWriteupKernelError.ZeroCommonShares =>
        input.common_shares.val = 0
      | core.result.Result.Err IntangibleWriteupKernelError.EmptyPeriods =>
        0 < input.common_shares.val ∧ periods.val.length = 0
      | core.result.Result.Err IntangibleWriteupKernelError.TooManyPeriods =>
        0 < input.common_shares.val ∧ 32 < periods.val.length
      | core.result.Result.Err (IntangibleWriteupKernelError.IntangibleBalanceOverdraft idx) =>
        0 < input.common_shares.val ∧
        0 < periods.val.length ∧
        periods.val.length ≤ 32 ∧
        idx.val < periods.val.length ∧
        (iwOpenPoolInt input.opening_intangible_balance.val (periods.val.take (idx.val + 1)) < 0 ∨
         iwArtPoolInt (periods.val.take (idx.val + 1)) < 0) ∧
        (∀ k < idx.val,
          0 ≤ iwOpenPoolInt input.opening_intangible_balance.val (periods.val.take (k + 1)) ∧
          0 ≤ iwArtPoolInt (periods.val.take (k + 1)))
      | core.result.Result.Err IntangibleWriteupKernelError.Overflow =>
        0 < input.common_shares.val ∧
        0 < periods.val.length ∧
        periods.val.length ≤ 32 ∧
        (∀ k < periods.val.length,
          0 ≤ iwOpenPoolInt input.opening_intangible_balance.val (periods.val.take (k + 1)) ∧
          0 ≤ iwArtPoolInt (periods.val.take (k + 1)))
      | core.result.Result.Ok out => IntangibleWriteupAuditSpec input periods out ⦄ := by
  unfold intangible_writeup_artifice.evaluate_intangible_writeup_artifice
  split
  next hsh0 => rw [WP.spec_ok]; scalar_tac
  next hsh_ne =>
    have hsh_pos : 0 < input.common_shares.val := iw_u128_pos hsh_ne
    apply iw_bind_wp (iw_slice_is_empty_wp periods); intro b hb
    split
    next hb_t =>
      rw [WP.spec_ok]; exact ⟨hsh_pos, hb.mp hb_t⟩
    next hb_f =>
      have hlen_pos : 0 < periods.val.length := by
        by_contra h0; have : periods.val.length = 0 := by omega
        exact hb_f (hb.mpr this)
      dsimp only
      split
      next hgt32 =>
        rw [WP.spec_ok]
        have h32 : (intangible_writeup_artifice.MAX_INTANGIBLE_WRITEUP_PERIODS).val = 32 := by
          unfold intangible_writeup_artifice.MAX_INTANGIBLE_WRITEUP_PERIODS; scalar_tac
        have hlen_eq : (Slice.len periods).val = periods.val.length := by scalar_tac
        have : 32 < periods.val.length := by
          have : (Slice.len periods).val > intangible_writeup_artifice.MAX_INTANGIBLE_WRITEUP_PERIODS.val := by scalar_tac
          omega
        exact ⟨hsh_pos, this⟩
      next hle32 =>
        have h32 : (intangible_writeup_artifice.MAX_INTANGIBLE_WRITEUP_PERIODS).val = 32 := by
          unfold intangible_writeup_artifice.MAX_INTANGIBLE_WRITEUP_PERIODS; scalar_tac
        have hlen_eq : (Slice.len periods).val = periods.val.length := by scalar_tac
        have hlen_le : periods.val.length ≤ 32 := by
          have : (Slice.len periods).val ≤ intangible_writeup_artifice.MAX_INTANGIBLE_WRITEUP_PERIODS.val := by scalar_tac
          omega
        have h0_val : (0#usize).val = 0 := by scalar_tac
        have hrf := iw_validate_roll_forward_loop_spec
          input.opening_intangible_balance.val periods hlen_le periods.val.length
          { opening_pool := { hi := 0#u128, lo := input.opening_intangible_balance },
            artificial_pool := { hi := 0#u128, lo := 0#u128 } }
          0#usize (by omega) (by omega)
          (by rw [iw_u256_of_u128, h0_val]; simp [iwOpenPoolInt, iwOpenAmortSum, iwOpenSurplusSum])
          (by rw [iw_u256_of_u128, h0_val]; have hz : (0#u128).val = 0 := by scalar_tac
              simp [hz, iwArtPoolInt, iwWriteupSum, iwWriteupAmortSum, iwWriteupSurplusSum])
          (by rw [iw_u256_of_u128, h0_val]; have hz : (0#u128).val = 0 := by scalar_tac
              simp [hz])
          (fun k hk => by omega)
        apply iw_bind_wp hrf; intro r hr
        cases r with
        | Err err =>
          dsimp only at hr ⊢
          rw [WP.spec_ok]
          cases err with
          | IntangibleBalanceOverdraft idx =>
            rcases hr with ⟨hidx_lt, hov, hprev⟩
            exact ⟨hsh_pos, hlen_pos, hlen_le, hidx_lt, hov, hprev⟩
          | ZeroCommonShares => exact False.elim hr
          | EmptyPeriods => exact False.elim hr
          | TooManyPeriods => exact False.elim hr
          | Overflow => exact ⟨hsh_pos, hlen_pos, hlen_le, hr⟩
        | Ok w =>
          dsimp only at hr ⊢
          rcases hr with ⟨hpref_all, hw_eq⟩
          split
          next _ => rw [WP.spec_ok]; exact ⟨hsh_pos, hlen_pos, hlen_le, hpref_all⟩
          next whi0 =>
            have hw_hi0 : w.hi.val = 0 := by scalar_tac
            have hw_lo : (w.lo.val : ℤ) =
                iwOpenPoolInt input.opening_intangible_balance.val periods.val + iwArtPoolInt periods.val := by
              unfold u256Val at hw_eq; rw [hw_hi0] at hw_eq; simp at hw_eq; exact hw_eq
            have hacc_spec := iw_accumulate_loop_spec periods periods.val.length
              { total_writeups := 0#u128, total_opening_amortized := 0#u128,
                total_writeup_amortized := 0#u128, total_opening_surplus_writeoffs := 0#u128,
                total_writeup_surplus_writeoffs := 0#u128, total_other_surplus := 0#u128,
                reported_acc := { pos := { hi := 0#u128, lo := 0#u128 },
                                  neg := { hi := 0#u128, lo := 0#u128 } },
                max_period_overstatement := 0#u128, peak_index := 0#usize }
              0#usize (by omega) (by omega)
              (by rw [h0_val]; simp [iwWriteupSum])
              (by rw [h0_val]; simp [iwOpenAmortSum])
              (by rw [h0_val]; simp [iwWriteupAmortSum])
              (by rw [h0_val]; simp [iwOpenSurplusSum])
              (by rw [h0_val]; simp [iwWriteupSurplusSum])
              (by rw [h0_val]; simp [iwOtherSurplusSum])
              (by rw [h0_val]; simp [accVal, u256Val, iwReportedSum])
              (by rw [h0_val]; simp [iwMaxPeriodOver])
              (Or.inl ⟨h0_val, h0_val⟩)
            apply iw_bind_wp hacc_spec; intro o ho
            cases o with
            | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hlen_pos, hlen_le, hpref_all⟩
            | some acc =>
            dsimp only at ho ⊢
            rcases ho with ⟨htw, htoa, htwa, htosw, htwsw, htos, hrep_acc, hmax, hpeak_fn⟩
            rcases hpeak_fn hlen_pos with ⟨hpk_lt, hpk_eq, hpk_first⟩
            apply iw_bind_wp (checked_sub_u128_to_i128_spec w.lo input.opening_intangible_balance)
            intro o1 ho1; cases o1 with
            | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hlen_pos, hlen_le, hpref_all⟩
            | some net_chg =>
            dsimp only at ho1 ⊢
            apply iw_bind_wp (iw_checked_sub_u128_wp acc.total_writeups acc.total_writeup_amortized)
            intro o2 ho2; cases o2 with
            | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hlen_pos, hlen_le, hpref_all⟩
            | some net_wu =>
            dsimp only at ho2 ⊢
            rcases ho2 with ⟨hwua_le, hnet_wu⟩
            apply iw_bind_wp (iw_checked_add_u128_wp net_wu acc.total_other_surplus)
            intro o3 ho3; cases o3 with
            | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hlen_pos, hlen_le, hpref_all⟩
            | some tot_over =>
            dsimp only at ho3 ⊢
            apply iw_bind_wp (acc_to_i128_spec acc.reported_acc)
            intro o4 ho4; cases o4 with
            | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hlen_pos, hlen_le, hpref_all⟩
            | some tot_rep =>
            dsimp only at ho4 ⊢
            apply iw_bind_wp (checked_sub_i128_u128_spec tot_rep tot_over)
            intro o5 ho5; cases o5 with
            | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hlen_pos, hlen_le, hpref_all⟩
            | some tot_corr =>
            dsimp only at ho5 ⊢
            apply iw_bind_wp (checked_sub_i128_u128_spec input.reported_ending_common_equity w.lo)
            intro o6 ho6; cases o6 with
            | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hlen_pos, hlen_le, hpref_all⟩
            | some tang_eq =>
            dsimp only at ho6 ⊢
            apply iw_bind_wp (iw_compute_per_share_outputs_spec tot_rep tot_corr tot_over tang_eq
              input.reported_ending_common_equity w.lo input.common_shares)
            intro o7 ho7; cases o7 with
            | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hlen_pos, hlen_le, hpref_all⟩
            | some ps =>
            dsimp only at ho7 ⊢
            apply iw_bind_wp (iw_has_surplus_writeoff_bypass_spec
              acc.total_opening_surplus_writeoffs acc.total_writeup_surplus_writeoffs acc.total_other_surplus)
            intro sw_b hsw_b
            have hmask_wp : (if tot_rep ≥ 0#i128 then ok (decide (tot_corr < 0#i128)) else ok false) ⦃ m =>
                m = decide (0 ≤ tot_rep.val ∧ tot_corr.val < 0) ⦄ := by
              split
              next hge =>
                rw [WP.spec_ok]; have hge_v : 0 ≤ tot_rep.val := by scalar_tac
                by_cases hlt : tot_corr < 0#i128
                · have hlt_v : tot_corr.val < 0 := by scalar_tac
                  simp [hge_v, hlt, hlt_v]
                · have hlt_v : ¬(tot_corr.val < 0) := by scalar_tac
                  simp [hge_v, hlt, hlt_v]
              next hnge =>
                rw [WP.spec_ok]; have hnge_v : ¬(0 ≤ tot_rep.val) := by scalar_tac
                simp [hnge_v]
            apply iw_bind_wp hmask_wp; intro mask_b hmask_b
            rw [WP.spec_ok]
            refine ⟨hsh_pos, hlen_pos, hlen_le, hpref_all, by scalar_tac, rfl, hw_lo, ho1,
              htw, htoa, htwa, htosw, htwsw, htos, by dsimp only; rw [ho4, hrep_acc], hwua_le,
              by dsimp only; rw [ho3, hnet_wu], ho5, ho6, ho7, hmax, ⟨hpk_lt, hpk_eq, hpk_first⟩, ?_,
              hsw_b, hmask_b, ?_⟩
            · by_cases h : acc.total_writeups > 0#u128
              · have hv : 0 < acc.total_writeups.val := by scalar_tac
                simp [h, hv]
              · have hv : ¬(0 < acc.total_writeups.val) := by scalar_tac
                simp [h, hv]
            · by_cases h : tang_eq < 0#i128
              · have hv : tang_eq.val < 0 := by scalar_tac
                simp [h, hv]
              · have hv : ¬(tang_eq.val < 0) := by scalar_tac
                simp [h, hv]

/-- Theorem 2: Orthogonal pool roll-forward, earnings overstatement, per-share,
    and tangible-equity conservation laws. -/
theorem intangible_writeup_roll_forward_and_earnings_conservation
    (input : KernelIntangibleWriteupInput)
    (periods : Slice KernelIntangibleWriteupPeriod)
    (out : KernelIntangibleWriteupAudit)
    (hspec : IntangibleWriteupAuditSpec input periods out) :
    out.total_opening_amortization_charged_to_income.val +
      out.total_opening_written_off_to_surplus.val ≤ input.opening_intangible_balance.val ∧
    out.total_writeup_amortization_charged_to_income.val +
      out.total_writeup_written_off_to_surplus.val ≤ out.total_writeups_credited_to_income.val ∧
    (out.ending_intangible_balance.val : ℤ) =
      (input.opening_intangible_balance.val : ℤ) +
      (out.total_writeups_credited_to_income.val : ℤ) -
      (out.total_opening_amortization_charged_to_income.val : ℤ) -
      (out.total_writeup_amortization_charged_to_income.val : ℤ) -
      (out.total_opening_written_off_to_surplus.val : ℤ) -
      (out.total_writeup_written_off_to_surplus.val : ℤ) ∧
    out.total_corrected_earnings.val + (out.total_earnings_overstatement.val : ℤ) =
      out.total_reported_earnings.val ∧
    out.tangible_ending_common_equity.val + (out.ending_intangible_balance.val : ℤ) =
      input.reported_ending_common_equity.val ∧
    out.reported_eps.num.val * ((out.corrected_eps.den.val : ℤ) * (out.overstatement_per_share.den.val : ℤ)) =
      (out.corrected_eps.num.val * (out.overstatement_per_share.den.val : ℤ) +
       (out.overstatement_per_share.num.val : ℤ) * (out.corrected_eps.den.val : ℤ)) *
        (out.reported_eps.den.val : ℤ) := by
  rcases hspec with ⟨hsh, hlen_pos, _, hpref, _, _, hend, _, htw, htoa, htwa, htosw, htwsw, _, _, _, _,
    hcorr, htang, hps, _, _, _, _, _, _⟩
  rcases hps with ⟨_, _, hreps_x, _, _, hceps_x, _, _, hoeps_x, _, _, _, _⟩
  have hlast := hpref (periods.val.length - 1) (by omega)
  have htake : periods.val.take (periods.val.length - 1 + 1) = periods.val := by
    rw [Nat.sub_add_cancel hlen_pos, List.take_length]
  rw [htake] at hlast
  rcases hlast with ⟨hopen_nn, hart_nn⟩
  unfold iwOpenPoolInt at hopen_nn hend
  unfold iwArtPoolInt at hart_nn hend
  have hsh_z_ne : (input.common_shares.val : ℤ) ≠ 0 := by positivity
  have hoeps_z : (out.overstatement_per_share.num.val : ℤ) * (input.common_shares.val : ℤ) =
      (out.total_earnings_overstatement.val : ℤ) * (out.overstatement_per_share.den.val : ℤ) := by
    exact_mod_cast hoeps_x
  refine ⟨by omega, by omega, by linarith, by omega, by omega, ?_⟩
  apply mul_right_cancel₀ hsh_z_ne
  calc
    out.reported_eps.num.val * ((out.corrected_eps.den.val : ℤ) * (out.overstatement_per_share.den.val : ℤ)) *
        (input.common_shares.val : ℤ)
        = (out.reported_eps.num.val * (input.common_shares.val : ℤ)) *
            (out.corrected_eps.den.val : ℤ) * (out.overstatement_per_share.den.val : ℤ) := by ring
    _ = (out.total_reported_earnings.val * (out.reported_eps.den.val : ℤ)) *
            (out.corrected_eps.den.val : ℤ) * (out.overstatement_per_share.den.val : ℤ) := by rw [hreps_x]
    _ = ((out.total_corrected_earnings.val + (out.total_earnings_overstatement.val : ℤ)) *
            (out.reported_eps.den.val : ℤ)) *
            (out.corrected_eps.den.val : ℤ) * (out.overstatement_per_share.den.val : ℤ) := by
          have : out.total_reported_earnings.val =
              out.total_corrected_earnings.val + (out.total_earnings_overstatement.val : ℤ) := by omega
          rw [this]
    _ = (out.total_corrected_earnings.val * (out.corrected_eps.den.val : ℤ)) *
            (out.overstatement_per_share.den.val : ℤ) * (out.reported_eps.den.val : ℤ) +
        ((out.total_earnings_overstatement.val : ℤ) * (out.overstatement_per_share.den.val : ℤ)) *
            (out.corrected_eps.den.val : ℤ) * (out.reported_eps.den.val : ℤ) := by ring
    _ = (out.corrected_eps.num.val * (input.common_shares.val : ℤ)) *
            (out.overstatement_per_share.den.val : ℤ) * (out.reported_eps.den.val : ℤ) +
        ((out.overstatement_per_share.num.val : ℤ) * (input.common_shares.val : ℤ)) *
            (out.corrected_eps.den.val : ℤ) * (out.reported_eps.den.val : ℤ) := by rw [← hceps_x, ← hoeps_z]
    _ = (out.corrected_eps.num.val * (out.overstatement_per_share.den.val : ℤ) +
         (out.overstatement_per_share.num.val : ℤ) * (out.corrected_eps.den.val : ℤ)) *
          (out.reported_eps.den.val : ℤ) * (input.common_shares.val : ℤ) := by ring

/-- Theorem 3: Park and Tilford tangible-equity and corrected-earnings invariance law
    (Ch. 33, pp. 435-437). Adding `delta` of artificial intangible write-ups credited
    to income (simultaneously inflating cumulative reported earnings and ending
    reported common equity by `+delta`, while holding opening intangibles,
    amortizations, surplus write-offs, other surplus charges, and share count fixed)
    leaves corrected earnings, corrected EPS, tangible ending common equity, and
    tangible BVPS identically invariant. -/
theorem intangible_writeup_park_tilford_tangible_invariance_law
    (i1 i2 : KernelIntangibleWriteupInput)
    (p1 p2 : Slice KernelIntangibleWriteupPeriod)
    (o1 o2 : KernelIntangibleWriteupAudit)
    (h1 : IntangibleWriteupAuditSpec i1 p1 o1)
    (h2 : IntangibleWriteupAuditSpec i2 p2 o2)
    (delta : ℕ)
    (hopen : i2.opening_intangible_balance = i1.opening_intangible_balance)
    (hsh : i2.common_shares = i1.common_shares)
    (heq : i2.reported_ending_common_equity.val = i1.reported_ending_common_equity.val + (delta : ℤ))
    (hwu : iwWriteupSum p2.val = iwWriteupSum p1.val + delta)
    (hrep : iwReportedSum p2.val = iwReportedSum p1.val + (delta : ℤ))
    (hoa : iwOpenAmortSum p2.val = iwOpenAmortSum p1.val)
    (hwa : iwWriteupAmortSum p2.val = iwWriteupAmortSum p1.val)
    (hosw : iwOpenSurplusSum p2.val = iwOpenSurplusSum p1.val)
    (hwsw : iwWriteupSurplusSum p2.val = iwWriteupSurplusSum p1.val)
    (hos : iwOtherSurplusSum p2.val = iwOtherSurplusSum p1.val) :
    o2.ending_intangible_balance.val = o1.ending_intangible_balance.val + delta ∧
    o2.total_earnings_overstatement.val = o1.total_earnings_overstatement.val + delta ∧
    o2.total_corrected_earnings = o1.total_corrected_earnings ∧
    o2.corrected_eps = o1.corrected_eps ∧
    o2.tangible_ending_common_equity = o1.tangible_ending_common_equity ∧
    o2.tangible_bvps = o1.tangible_bvps := by
  rcases h1 with ⟨hsh1, _, _, _, _, _, hend1, _, htw1, htoa1, htwa1, htosw1, htwsw1, htos1, hrep1,
    hwua1, hover1, hcorr1, htang1, hps1, _, _, _, _, _, _⟩
  rcases h2 with ⟨_, _, _, _, _, _, hend2, _, htw2, htoa2, htwa2, htosw2, htwsw2, htos2, hrep2,
    hwua2, hover2, hcorr2, htang2, hps2, _, _, _, _, _, _⟩
  rcases hps1 with ⟨_, _, _, hc1_d, hc1_c, hc1_x, _, _, _, ht1_d, ht1_c, ht1_x, _⟩
  rcases hps2 with ⟨_, _, _, hc2_d, hc2_c, hc2_x, _, _, _, ht2_d, ht2_c, ht2_x, _⟩
  unfold iwOpenPoolInt iwArtPoolInt at hend1 hend2
  have hend_eq : o2.ending_intangible_balance.val = o1.ending_intangible_balance.val + delta := by
    rw [hopen, hoa, hosw, hwu, hwa, hwsw] at hend2; omega
  have hover_eq : o2.total_earnings_overstatement.val = o1.total_earnings_overstatement.val + delta := by
    omega
  have hcorr_val : o2.total_corrected_earnings.val = o1.total_corrected_earnings.val := by omega
  have htang_val : o2.tangible_ending_common_equity.val = o1.tangible_ending_common_equity.val := by omega
  have hsh_z_ne : (i1.common_shares.val : ℤ) ≠ 0 := by positivity
  have hcop_eq : ∀ a b : RationalI128, 0 < a.den.val → 0 < b.den.val →
      Nat.Coprime a.num.val.natAbs a.den.val → Nat.Coprime b.num.val.natAbs b.den.val →
      a.num.val * (b.den.val : ℤ) = b.num.val * (a.den.val : ℤ) → a = b := by
    intro a b had hbd hac hbc hcr
    have hnat : a.num.val.natAbs * b.den.val = b.num.val.natAbs * a.den.val := by
      have h := congrArg Int.natAbs hcr; simp only [Int.natAbs_mul, Int.natAbs_natCast] at h; exact h
    have hd1 : a.den.val ∣ b.den.val := hac.symm.dvd_of_dvd_mul_left ⟨b.num.val.natAbs, by linarith⟩
    have hd2 : b.den.val ∣ a.den.val := hbc.symm.dvd_of_dvd_mul_left ⟨a.num.val.natAbs, by linarith⟩
    have hden : a.den.val = b.den.val := Nat.dvd_antisymm hd1 hd2
    have hnum : a.num.val = b.num.val := by
      rw [hden] at hcr; exact mul_right_cancel₀ (by positivity : (b.den.val : ℤ) ≠ 0) hcr
    cases a; cases b; simp only [RationalI128.mk.injEq]; exact ⟨by scalar_tac, by scalar_tac⟩
  refine ⟨hend_eq, hover_eq, by scalar_tac, ?_, by scalar_tac, ?_⟩
  · apply hcop_eq _ _ hc2_d hc1_d hc2_c hc1_c
    rw [hsh, hcorr_val] at hc2_x
    exact iw_rat_i128_cross_eq hsh_z_ne hc2_x hc1_x
  · apply hcop_eq _ _ ht2_d ht1_d ht2_c ht1_c
    rw [hsh, htang_val] at ht2_x
    exact iw_rat_i128_cross_eq hsh_z_ne ht2_x ht1_x

/-- Theorem 4: Park and Tilford masked cumulative loss and tangible-equity deficit law.
    1. `masked_cumulative_loss = true` if and only if cumulative reported earnings
       are non-negative yet strictly smaller than cumulative earnings overstatement.
    2. `tangible_equity_deficit = true` if and only if reported ending common equity
       is strictly less than the ending intangible balance.
    3. Whenever reported ending common equity is strictly positive, the
       intangible-to-reported-equity ratio exceeds `1` if and only if tangible
       ending common equity is in deficit. -/
theorem intangible_writeup_park_tilford_masked_loss_law
    (input : KernelIntangibleWriteupInput)
    (periods : Slice KernelIntangibleWriteupPeriod)
    (out : KernelIntangibleWriteupAudit)
    (hspec : IntangibleWriteupAuditSpec input periods out) :
    (out.masked_cumulative_loss = true ↔
      0 ≤ out.total_reported_earnings.val ∧
      out.total_reported_earnings.val < (out.total_earnings_overstatement.val : ℤ)) ∧
    (out.tangible_equity_deficit = true ↔
      input.reported_ending_common_equity.val < (out.ending_intangible_balance.val : ℤ)) ∧
    (0 < input.reported_ending_common_equity.val →
      ∃ r : RationalU128,
        out.intangible_to_reported_equity = some r ∧
        (r.den.val < r.num.val ↔ out.tangible_equity_deficit = true)) := by
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcorr, htang, hps,
    _, _, _, _, hmask, hdef⟩
  rcases hps with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hratio⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hmask, decide_eq_true_iff]; omega
  · rw [hdef, decide_eq_true_iff]; omega
  · intro heq_pos
    simp only [heq_pos, ↓reduceIte] at hratio
    rcases hratio with ⟨r, hr_eq, hr_den, _, hr_x⟩
    refine ⟨r, hr_eq, ?_⟩
    rw [hdef, decide_eq_true_iff]
    have hden_z : (0 : ℤ) < (r.den.val : ℤ) := by positivity
    constructor <;> intro h <;> nlinarith only [h, hr_x, heq_pos, hden_z, htang]

/-- Theorem 5: Direct-to-surplus write-off bypass vs. income-account amortization
    reversal cycle law.
    1. Income-account reversal: if cumulative `writeup_amortization_charged_to_income`
       equals cumulative write-ups and `other_direct_surplus_charges = 0`, then
       cumulative earnings overstatement is identically zero, corrected earnings
       and EPS equal reported earnings and EPS, and `masked_cumulative_loss = false`.
    2. Surplus-write-off bypass (Park and Tilford 1939): if cumulative
       `writeup_written_off_to_surplus` equals cumulative write-ups while
       `writeup_amortization_charged_to_income = 0`, then the artificial pool is
       wiped back to zero on the balance sheet yet cumulative earnings overstatement
       remains permanently `total_writeups + total_other_surplus` (strictly positive
       whenever `total_writeups > 0`) and `surplus_writeoff_bypass_detected = true`. -/
theorem intangible_writeup_surplus_bypass_cycle_law
    (input : KernelIntangibleWriteupInput)
    (periods : Slice KernelIntangibleWriteupPeriod)
    (out : KernelIntangibleWriteupAudit)
    (hspec : IntangibleWriteupAuditSpec input periods out) :
    (out.total_writeup_amortization_charged_to_income.val = out.total_writeups_credited_to_income.val →
     out.total_other_direct_surplus_charges.val = 0 →
     out.total_earnings_overstatement.val = 0 ∧
     out.total_corrected_earnings = out.total_reported_earnings ∧
     out.corrected_eps = out.reported_eps ∧
     out.masked_cumulative_loss = false) ∧
    (0 < out.total_writeups_credited_to_income.val →
     out.total_writeup_amortization_charged_to_income.val = 0 →
     out.total_writeup_written_off_to_surplus.val = out.total_writeups_credited_to_income.val →
     (out.ending_intangible_balance.val : ℤ) =
       iwOpenPoolInt input.opening_intangible_balance.val periods.val ∧
     out.total_earnings_overstatement.val =
       out.total_writeups_credited_to_income.val + out.total_other_direct_surplus_charges.val ∧
     0 < out.total_earnings_overstatement.val ∧
     out.surplus_writeoff_bypass_detected = true) := by
  rcases hspec with ⟨hsh, _, _, _, _, _, hend, _, htw, _, htwa, _, htwsw, _, _, _, hover, hcorr,
    _, hps, _, _, _, hsw_b, hmask, _⟩
  rcases hps with ⟨hr_d, hr_c, hr_x, hc_d, hc_c, hc_x, _, _, _, _, _, _, _⟩
  have hsh_z_ne : (input.common_shares.val : ℤ) ≠ 0 := by positivity
  constructor
  · intro ham_eq hos0
    have hover0 : out.total_earnings_overstatement.val = 0 := by omega
    have hcorr_eq : out.total_corrected_earnings.val = out.total_reported_earnings.val := by omega
    have hceps_eq : out.corrected_eps = out.reported_eps := by
      rw [hcorr_eq] at hc_x
      have hcr : out.corrected_eps.num.val * (out.reported_eps.den.val : ℤ) =
          out.reported_eps.num.val * (out.corrected_eps.den.val : ℤ) :=
        iw_rat_i128_cross_eq hsh_z_ne hc_x hr_x
      have hnat : out.corrected_eps.num.val.natAbs * out.reported_eps.den.val =
          out.reported_eps.num.val.natAbs * out.corrected_eps.den.val := by
        have h := congrArg Int.natAbs hcr; simp only [Int.natAbs_mul, Int.natAbs_natCast] at h; exact h
      have hd1 : out.corrected_eps.den.val ∣ out.reported_eps.den.val :=
        hc_c.symm.dvd_of_dvd_mul_left ⟨out.reported_eps.num.val.natAbs, by linarith⟩
      have hd2 : out.reported_eps.den.val ∣ out.corrected_eps.den.val :=
        hr_c.symm.dvd_of_dvd_mul_left ⟨out.corrected_eps.num.val.natAbs, by linarith⟩
      have hden : out.corrected_eps.den.val = out.reported_eps.den.val := Nat.dvd_antisymm hd1 hd2
      have hnum : out.corrected_eps.num.val = out.reported_eps.num.val := by
        rw [hden] at hcr; exact mul_right_cancel₀ (by positivity : (out.reported_eps.den.val : ℤ) ≠ 0) hcr
      cases hc : out.corrected_eps; cases hr : out.reported_eps
      rw [hc, hr] at hden hnum
      simp only [RationalI128.mk.injEq]
      exact ⟨by clear * - hnum; scalar_tac, by clear * - hden; scalar_tac⟩
    refine ⟨hover0, by clear * - hcorr_eq; scalar_tac, hceps_eq, ?_⟩
    rw [hmask]; simp; omega
  · intro hwu_pos ham0 hsw_eq
    have hart0 : iwArtPoolInt periods.val = 0 := by
      unfold iwArtPoolInt; omega
    refine ⟨by linarith, by omega, by omega, ?_⟩
    rw [hsw_b]; simp [show 0 < out.total_writeup_written_off_to_surplus.val by omega]

/-- Theorem 6: `L1`/`L_inf` period overstatement bound and strictly first-peak attainment.
    The reported `peak_overstatement_period_index` is the earliest period achieving
    `max_period_earnings_overstatement`, every period is bounded above by it,
    cumulative overstatement never exceeds `period_count * max_period_earnings_overstatement`,
    and whenever `total_writeup_amortization = 0` the maximum period overstatement
    never exceeds cumulative overstatement. -/
theorem intangible_writeup_l1_linf_and_peak_attainment
    (input : KernelIntangibleWriteupInput)
    (periods : Slice KernelIntangibleWriteupPeriod)
    (out : KernelIntangibleWriteupAudit)
    (hspec : IntangibleWriteupAuditSpec input periods out) :
    out.peak_overstatement_period_index.val < periods.val.length ∧
    iwPeriodOver (periods.val[out.peak_overstatement_period_index.val]'(by
      rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hpk, _, _⟩, _, _, _, _⟩
      exact hpk)) = out.max_period_earnings_overstatement.val ∧
    (∀ j (hj : j < periods.val.length),
      iwPeriodOver periods.val[j] ≤ out.max_period_earnings_overstatement.val) ∧
    (∀ j (hj : j < out.peak_overstatement_period_index.val),
      iwPeriodOver (periods.val[j]'(by
        rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hpk, _, _⟩, _, _, _, _⟩
        omega)) < out.max_period_earnings_overstatement.val) ∧
    out.total_earnings_overstatement.val ≤
      out.period_count.val * out.max_period_earnings_overstatement.val ∧
    (out.total_writeup_amortization_charged_to_income.val = 0 →
      out.max_period_earnings_overstatement.val ≤ out.total_earnings_overstatement.val) := by
  rcases hspec with ⟨_, _, _, _, hpc, _, _, _, htw, _, htwa, _, _, htos, _, hwua_le, hover,
    _, _, _, hmax, ⟨hpk_lt, hpk_eq, hpk_first⟩, _, _, _, _⟩
  have hle_all : ∀ (l : List KernelIntangibleWriteupPeriod),
      (∀ j (hj : j < l.length), iwPeriodOver l[j] ≤ iwMaxPeriodOver l) ∧
      (iwWriteupSum l + iwOtherSurplusSum l) - iwWriteupAmortSum l ≤ l.length * iwMaxPeriodOver l := by
    intro l
    induction l with
    | nil => simp [iwWriteupSum, iwOtherSurplusSum, iwWriteupAmortSum, iwMaxPeriodOver]
    | cons x xs ih =>
      rcases ih with ⟨ih_all, ih_sum⟩
      constructor
      · intro j hj
        cases j with
        | zero => simp [iwMaxPeriodOver]
        | succ k =>
          simp only [List.getElem_cons_succ, iwMaxPeriodOver]
          exact le_trans (ih_all k (by simp at hj; omega)) (le_max_right _ _)
      · simp only [iwWriteupSum, iwOtherSurplusSum, iwWriteupAmortSum, iwMaxPeriodOver, List.length_cons]
        have hstep : (x.intangible_writeup_credited_to_income.val + iwWriteupSum xs +
            (x.other_direct_surplus_charges.val + iwOtherSurplusSum xs)) -
            (x.writeup_amortization_charged_to_income.val + iwWriteupAmortSum xs) ≤
            iwPeriodOver x + ((iwWriteupSum xs + iwOtherSurplusSum xs) - iwWriteupAmortSum xs) := by
          unfold iwPeriodOver; omega
        have hmul : xs.length * iwMaxPeriodOver xs ≤ xs.length * max (iwPeriodOver x) (iwMaxPeriodOver xs) :=
          Nat.mul_le_mul_left _ (le_max_right _ _)
        have hhead : iwPeriodOver x ≤ max (iwPeriodOver x) (iwMaxPeriodOver xs) := le_max_left _ _
        nlinarith
  rcases hle_all periods.val with ⟨hall, hsum_le⟩
  refine ⟨hpk_lt, hpk_eq, fun j hj => by rw [hmax]; exact hall j hj, hpk_first, ?_, ?_⟩
  · rw [hpc, hmax, hover, htw, htwa, htos]
    have : (iwWriteupSum periods.val - iwWriteupAmortSum periods.val) + iwOtherSurplusSum periods.val =
        (iwWriteupSum periods.val + iwOtherSurplusSum periods.val) - iwWriteupAmortSum periods.val := by
      rw [← htw, ← htwa]; omega
    rw [this]; exact hsum_le
  · intro ham0
    have hpk_le : iwPeriodOver (periods.val[out.peak_overstatement_period_index.val]'hpk_lt) ≤
        iwWriteupSum periods.val + iwOtherSurplusSum periods.val := by
      have hmem : periods.val[out.peak_overstatement_period_index.val]'hpk_lt ∈ periods.val :=
        List.getElem_mem _
      have hgen : ∀ (l : List KernelIntangibleWriteupPeriod) (x : KernelIntangibleWriteupPeriod),
          x ∈ l → iwPeriodOver x ≤ iwWriteupSum l + iwOtherSurplusSum l := by
        intro l x hx
        induction l with
        | nil => cases hx
        | cons y ys ihy =>
          simp only [iwWriteupSum, iwOtherSurplusSum]
          rcases List.mem_cons.mp hx with rfl | hm
          · unfold iwPeriodOver; omega
          · have := ihy hm; omega
      exact hgen periods.val _ hmem
    rw [← hpk_eq]; omega

/-- Theorem 7: Clean accounting exact match.
    When every period has zero write-ups, zero write-up amortization, zero
    surplus write-offs, and zero other direct surplus charges, cumulative
    overstatement is zero, corrected earnings and EPS equal reported earnings
    and EPS, all artifice flags are `false`, and ending intangibles equal
    opening intangibles less cumulative legitimate opening amortization. -/
theorem intangible_writeup_clean_accounting_exact_match
    (input : KernelIntangibleWriteupInput)
    (periods : Slice KernelIntangibleWriteupPeriod)
    (out : KernelIntangibleWriteupAudit)
    (hspec : IntangibleWriteupAuditSpec input periods out)
    (hclean : ∀ p ∈ periods.val,
      p.intangible_writeup_credited_to_income.val = 0 ∧
      p.writeup_amortization_charged_to_income.val = 0 ∧
      p.opening_intangible_written_off_to_surplus.val = 0 ∧
      p.writeup_written_off_to_surplus.val = 0 ∧
      p.other_direct_surplus_charges.val = 0) :
    out.total_earnings_overstatement.val = 0 ∧
    out.total_corrected_earnings = out.total_reported_earnings ∧
    out.corrected_eps = out.reported_eps ∧
    out.overstatement_per_share = { num := 0#u128, den := 1#u128 } ∧
    out.max_period_earnings_overstatement.val = 0 ∧
    out.writeup_padding_detected = false ∧
    out.surplus_writeoff_bypass_detected = false ∧
    out.masked_cumulative_loss = false ∧
    out.ending_intangible_balance.val + out.total_opening_amortization_charged_to_income.val =
      input.opening_intangible_balance.val := by
  have hsums : ∀ (l : List KernelIntangibleWriteupPeriod),
      (∀ p ∈ l,
        p.intangible_writeup_credited_to_income.val = 0 ∧
        p.writeup_amortization_charged_to_income.val = 0 ∧
        p.opening_intangible_written_off_to_surplus.val = 0 ∧
        p.writeup_written_off_to_surplus.val = 0 ∧
        p.other_direct_surplus_charges.val = 0) →
      iwWriteupSum l = 0 ∧ iwWriteupAmortSum l = 0 ∧ iwOpenSurplusSum l = 0 ∧
      iwWriteupSurplusSum l = 0 ∧ iwOtherSurplusSum l = 0 ∧ iwMaxPeriodOver l = 0 := by
    intro l hl
    induction l with
    | nil => simp [iwWriteupSum, iwWriteupAmortSum, iwOpenSurplusSum, iwWriteupSurplusSum, iwOtherSurplusSum, iwMaxPeriodOver]
    | cons x xs ih =>
      rcases hl x (by simp) with ⟨h1, h2, h3, h4, h5⟩
      rcases ih (fun p hp => hl p (by simp [hp])) with ⟨s1, s2, s3, s4, s5, s6⟩
      refine ⟨by simp [iwWriteupSum, h1, s1], by simp [iwWriteupAmortSum, h2, s2],
        by simp [iwOpenSurplusSum, h3, s3], by simp [iwWriteupSurplusSum, h4, s4],
        by simp [iwOtherSurplusSum, h5, s5], by simp [iwMaxPeriodOver, iwPeriodOver, h1, h5, s6]⟩
  rcases hsums periods.val hclean with ⟨swu, swa, sosw, swsw, sos, smax⟩
  have hcyc := (intangible_writeup_surplus_bypass_cycle_law input periods out hspec).1
  rcases hspec with ⟨hsh, _, _, _, _, _, hend, _, htw, htoa, htwa, htosw, htwsw, htos, _, _, hover,
    _, _, hps, hmax, _, hwu_b, hsw_b, _, _⟩
  rcases hcyc (by omega) (by omega) with ⟨hover0, hcorr_eq, hceps_eq, hmask_f⟩
  rcases hps with ⟨_, _, _, _, _, _, ho_d, ho_c, ho_x, _, _, _, _⟩
  have hoeps_eq : out.overstatement_per_share = { num := 0#u128, den := 1#u128 } := by
    rw [hover0, zero_mul] at ho_x
    have hnum0 : out.overstatement_per_share.num.val = 0 := by
      rcases Nat.mul_eq_zero.mp ho_x with h | h
      · exact h
      · omega
    rw [hnum0] at ho_c
    have hden1 : out.overstatement_per_share.den.val = 1 := by simpa using ho_c
    cases ho_s : out.overstatement_per_share
    rw [ho_s] at hnum0 hden1
    simp only [RationalU128.mk.injEq]
    exact ⟨by clear * - hnum0; scalar_tac, by clear * - hden1; scalar_tac⟩
  unfold iwOpenPoolInt iwArtPoolInt at hend
  refine ⟨hover0, hcorr_eq, hceps_eq, hoeps_eq, by omega, ?_, ?_, hmask_f, by omega⟩
  · rw [hwu_b]; simp; omega
  · rw [hsw_b]; simp; omega

/-- Theorem 8: Padding, surplus-charge, and reversal-amortization monotonicity.
    1. Holding reported earnings, write-up amortization, and share count fixed,
       raising cumulative write-ups or other direct surplus charges weakly
       increases cumulative overstatement and overstatement per share while
       weakly decreasing corrected earnings and corrected EPS.
    2. Holding reported earnings, write-ups, other direct surplus charges, and
       share count fixed, raising cumulative income-account write-up amortization
       weakly decreases cumulative overstatement and weakly increases corrected
       earnings. -/
theorem intangible_writeup_padding_and_surplus_charge_monotonicity
    (i1 i2 : KernelIntangibleWriteupInput)
    (p1 p2 : Slice KernelIntangibleWriteupPeriod)
    (o1 o2 : KernelIntangibleWriteupAudit)
    (h1 : IntangibleWriteupAuditSpec i1 p1 o1)
    (h2 : IntangibleWriteupAuditSpec i2 p2 o2)
    (hsh : i1.common_shares = i2.common_shares)
    (hrep : iwReportedSum p1.val = iwReportedSum p2.val) :
    (iwWriteupAmortSum p1.val = iwWriteupAmortSum p2.val →
     iwWriteupSum p1.val ≤ iwWriteupSum p2.val →
     iwOtherSurplusSum p1.val ≤ iwOtherSurplusSum p2.val →
     o1.total_earnings_overstatement.val ≤ o2.total_earnings_overstatement.val ∧
     o2.total_corrected_earnings.val ≤ o1.total_corrected_earnings.val ∧
     o1.overstatement_per_share.num.val * o2.overstatement_per_share.den.val ≤
       o2.overstatement_per_share.num.val * o1.overstatement_per_share.den.val ∧
     o2.corrected_eps.num.val * (o1.corrected_eps.den.val : ℤ) ≤
       o1.corrected_eps.num.val * (o2.corrected_eps.den.val : ℤ)) ∧
    (iwWriteupSum p1.val = iwWriteupSum p2.val →
     iwOtherSurplusSum p1.val = iwOtherSurplusSum p2.val →
     iwWriteupAmortSum p1.val ≤ iwWriteupAmortSum p2.val →
     o2.total_earnings_overstatement.val ≤ o1.total_earnings_overstatement.val ∧
     o1.total_corrected_earnings.val ≤ o2.total_corrected_earnings.val) := by
  rcases h1 with ⟨hsh1, _, _, _, _, _, _, _, htw1, _, htwa1, _, _, htos1, hrep1, hwua1, hover1,
    hcorr1, _, hps1, _, _, _, _, _, _⟩
  rcases h2 with ⟨_, _, _, _, _, _, _, _, htw2, _, htwa2, _, _, htos2, hrep2, hwua2, hover2,
    hcorr2, _, hps2, _, _, _, _, _, _⟩
  rcases hps1 with ⟨_, _, _, hc1_d, _, hc1_x, ho1_d, _, ho1_x, _, _, _, _⟩
  rcases hps2 with ⟨_, _, _, hc2_d, _, hc2_x, ho2_d, _, ho2_x, _, _, _, _⟩
  rw [← hsh] at hc2_x ho2_x
  constructor
  · intro hwa_eq hwu_le hos_le
    have hover_le : o1.total_earnings_overstatement.val ≤ o2.total_earnings_overstatement.val := by omega
    have hcorr_le : o2.total_corrected_earnings.val ≤ o1.total_corrected_earnings.val := by omega
    refine ⟨hover_le, hcorr_le, ?_, ?_⟩
    · apply Nat.le_of_mul_le_mul_right _ hsh1
      calc
        o1.overstatement_per_share.num.val * o2.overstatement_per_share.den.val * i1.common_shares.val
            = (o1.overstatement_per_share.num.val * i1.common_shares.val) * o2.overstatement_per_share.den.val := by ring
        _ = (o1.total_earnings_overstatement.val * o1.overstatement_per_share.den.val) * o2.overstatement_per_share.den.val := by rw [ho1_x]
        _ ≤ (o2.total_earnings_overstatement.val * o1.overstatement_per_share.den.val) * o2.overstatement_per_share.den.val :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hover_le)
        _ = (o2.total_earnings_overstatement.val * o2.overstatement_per_share.den.val) * o1.overstatement_per_share.den.val := by ring
        _ = (o2.overstatement_per_share.num.val * i1.common_shares.val) * o1.overstatement_per_share.den.val := by rw [← ho2_x]
        _ = o2.overstatement_per_share.num.val * o1.overstatement_per_share.den.val * i1.common_shares.val := by ring
    · have hsh_z : (0 : ℤ) < (i1.common_shares.val : ℤ) := by positivity
      have hden_nn : (0 : ℤ) ≤ (o1.corrected_eps.den.val : ℤ) * (o2.corrected_eps.den.val : ℤ) := by positivity
      have hmul : o2.corrected_eps.num.val * (o1.corrected_eps.den.val : ℤ) * (i1.common_shares.val : ℤ) ≤
          o1.corrected_eps.num.val * (o2.corrected_eps.den.val : ℤ) * (i1.common_shares.val : ℤ) := by
        calc
          o2.corrected_eps.num.val * (o1.corrected_eps.den.val : ℤ) * (i1.common_shares.val : ℤ)
              = (o2.corrected_eps.num.val * (i1.common_shares.val : ℤ)) * (o1.corrected_eps.den.val : ℤ) := by ring
          _ = (o2.total_corrected_earnings.val * (o2.corrected_eps.den.val : ℤ)) * (o1.corrected_eps.den.val : ℤ) := by rw [hc2_x]
          _ = o2.total_corrected_earnings.val * ((o1.corrected_eps.den.val : ℤ) * (o2.corrected_eps.den.val : ℤ)) := by ring
          _ ≤ o1.total_corrected_earnings.val * ((o1.corrected_eps.den.val : ℤ) * (o2.corrected_eps.den.val : ℤ)) :=
                mul_le_mul_of_nonneg_right hcorr_le hden_nn
          _ = (o1.total_corrected_earnings.val * (o1.corrected_eps.den.val : ℤ)) * (o2.corrected_eps.den.val : ℤ) := by ring
          _ = (o1.corrected_eps.num.val * (i1.common_shares.val : ℤ)) * (o2.corrected_eps.den.val : ℤ) := by rw [← hc1_x]
          _ = o1.corrected_eps.num.val * (o2.corrected_eps.den.val : ℤ) * (i1.common_shares.val : ℤ) := by ring
      nlinarith only [hmul, hsh_z]
  · intro hwu_eq hos_eq hwa_le
    exact ⟨by omega, by omega⟩

end SecurityAnalysis
