import SecurityAnalysis.Wide

namespace SecurityAnalysis

open Aeneas Aeneas.Std Result ControlFlow
open Generated
open Generated.long_range_capital_productivity

private theorem lrc_loop_unfold_done {α β : Type} {f : α → Result (ControlFlow α β)}
    {x : α} {r : β} (h : f x = ok (done r)) :
    loop f x = ok r := by
  rw [loop]; simp [h]

private theorem lrc_loop_unfold_cont {α β : Type} {f : α → Result (ControlFlow α β)}
    {x x' : α} (h : f x = ok (cont x')) :
    loop f x = loop f x' := by
  rw [loop]; simp [h]

private theorem lrc_bind_wp {α β : Type} {e : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (he : e ⦃ x => P x ⦄) (hf : ∀ x, P x → f x ⦃ y => Q y ⦄) :
    (e >>= f) ⦃ y => Q y ⦄ := by
  obtain ⟨x, hx_eq, hx_p⟩ := WP.spec_imp_exists he
  rw [hx_eq, bind_tc_ok]
  exact hf x hx_p

private theorem lrc_checked_add_u128_spec (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ opt =>
      match opt with
      | some s => s.val = a.val + b.val
      | none => True ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem lrc_checked_mul_u128_spec (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ opt =>
      match opt with
      | some s => s.val = a.val * b.val
      | none => True ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem lrc_checked_sub_i128_spec (a b : Std.I128) :
    lift (I128.checked_sub a b) ⦃ opt =>
      match opt with
      | some s => s.val = a.val - b.val
      | none => True ⦄ := by
  have h := core.num.checked_sub_IScalar_bv_spec a b
  rw [lift, WP.spec_ok]
  cases hq : I128.checked_sub a b with
  | none => trivial
  | some s => simp only [I128.checked_sub] at hq; rw [hq] at h; exact h.2.2.1

private theorem lrc_rat_le_of_cross {a b c d x : ℤ} {y : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hy : 0 < y)
    (h1 : a * (y : ℤ) ≤ x * b) (h2 : c * (y : ℤ) = x * d) :
    a * d ≤ c * b := by
  have hyz : (0 : ℤ) < (y : ℤ) := by omega
  nlinarith

private theorem lrc_rat_ge_of_cross {a b c d x : ℤ} {y : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hy : 0 < y)
    (h1 : x * b ≤ a * (y : ℤ)) (h2 : c * (y : ℤ) = x * d) :
    c * b ≤ a * d := by
  have hyz : (0 : ℤ) < (y : ℤ) := by omega
  nlinarith

private theorem lrc_rat_mono_of_num_le {n1 n2 d1 d2 x1 x2 : ℤ} {y : ℕ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hy : 0 < y)
    (h1 : n1 * (y : ℤ) = x1 * d1) (h2 : n2 * (y : ℤ) = x2 * d2)
    (hle : x1 ≤ x2) :
    n1 * d2 ≤ n2 * d1 := by
  have hyz : (0 : ℤ) < (y : ℤ) := by omega
  have hd12 : 0 < d1 * d2 := by nlinarith
  have hx : x1 * (d1 * d2) ≤ x2 * (d1 * d2) := by nlinarith
  have hm1 : (n1 * d2) * (y : ℤ) = x1 * (d1 * d2) := by
    calc (n1 * d2) * (y : ℤ) = (n1 * (y : ℤ)) * d2 := by ring
      _ = (x1 * d1) * d2 := by rw [h1]
      _ = x1 * (d1 * d2) := by ring
  have hm2 : (n2 * d1) * (y : ℤ) = x2 * (d1 * d2) := by
    calc (n2 * d1) * (y : ℤ) = (n2 * (y : ℤ)) * d1 := by ring
      _ = (x2 * d2) * d1 := by rw [h2]
      _ = x2 * (d1 * d2) := by ring
  nlinarith

/-- Reduced non-negative rational witness `r = num / den` in lowest terms. -/
def LrcReducedU128 (r : antidilution.RationalU128) (num den : ℕ) : Prop :=
  0 < den ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
  r.num.val * den = num * r.den.val

/-- Reduced signed rational witness `r = num / den` in lowest terms. -/
def LrcReducedI128 (r : subsidiary_earnings.RationalI128) (num : ℤ) (den : ℕ) : Prop :=
  0 < den ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val ∧
  r.num.val * (den : ℤ) = num * (r.den.val : ℤ)

private theorem lrc_reduced_u128_unique {r1 r2 : antidilution.RationalU128} {n d : ℕ}
    (h1 : LrcReducedU128 r1 n d) (h2 : LrcReducedU128 r2 n d) : r1 = r2 := by
  rcases h1 with ⟨hd, hd1, hc1, hcr1⟩
  rcases h2 with ⟨_, hd2, hc2, hcr2⟩
  have hcross : r1.num.val * r2.den.val = r2.num.val * r1.den.val := by
    have hmul : (r1.num.val * r2.den.val) * d = (r2.num.val * r1.den.val) * d := by
      calc (r1.num.val * r2.den.val) * d
          = (r1.num.val * d) * r2.den.val := by ring
        _ = (n * r1.den.val) * r2.den.val := by rw [hcr1]
        _ = (n * r2.den.val) * r1.den.val := by ring
        _ = (r2.num.val * d) * r1.den.val := by rw [← hcr2]
        _ = (r2.num.val * r1.den.val) * d := by ring
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  have hdvd1 : r1.den.val ∣ r2.den.val := by
    have h : r1.den.val ∣ r1.num.val * r2.den.val := ⟨r2.num.val, by linarith⟩
    exact hc1.symm.dvd_of_dvd_mul_left h
  have hdvd2 : r2.den.val ∣ r1.den.val := by
    have h : r2.den.val ∣ r2.num.val * r1.den.val := ⟨r1.num.val, by linarith⟩
    exact hc2.symm.dvd_of_dvd_mul_left h
  have hden_eq : r1.den.val = r2.den.val := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum_eq : r1.num.val = r2.num.val := by
    rw [hden_eq] at hcross
    exact Nat.eq_of_mul_eq_mul_right hd2 hcross
  cases r1; cases r2
  congr 1
  · scalar_tac
  · scalar_tac

private theorem lrc_reduced_i128_unique {r1 r2 : subsidiary_earnings.RationalI128}
    {n : ℤ} {d : ℕ}
    (h1 : LrcReducedI128 r1 n d) (h2 : LrcReducedI128 r2 n d) : r1 = r2 := by
  rcases h1 with ⟨hd, hd1, hc1, hcr1⟩
  rcases h2 with ⟨_, hd2, hc2, hcr2⟩
  have hcross_z : r1.num.val * (r2.den.val : ℤ) = r2.num.val * (r1.den.val : ℤ) := by
    have hdz : (d : ℤ) ≠ 0 := by omega
    have hmul : (r1.num.val * (r2.den.val : ℤ)) * (d : ℤ) =
        (r2.num.val * (r1.den.val : ℤ)) * (d : ℤ) := by
      calc (r1.num.val * (r2.den.val : ℤ)) * (d : ℤ)
          = (r1.num.val * (d : ℤ)) * (r2.den.val : ℤ) := by ring
        _ = (n * (r1.den.val : ℤ)) * (r2.den.val : ℤ) := by rw [hcr1]
        _ = (n * (r2.den.val : ℤ)) * (r1.den.val : ℤ) := by ring
        _ = (r2.num.val * (d : ℤ)) * (r1.den.val : ℤ) := by rw [← hcr2]
        _ = (r2.num.val * (r1.den.val : ℤ)) * (d : ℤ) := by ring
    exact mul_right_cancel₀ hdz hmul
  have hcross_n : r1.num.val.natAbs * r2.den.val = r2.num.val.natAbs * r1.den.val := by
    have habs := congrArg Int.natAbs hcross_z
    simpa [Int.natAbs_mul] using habs
  have hdvd1 : r1.den.val ∣ r2.den.val := by
    have h : r1.den.val ∣ r1.num.val.natAbs * r2.den.val := ⟨r2.num.val.natAbs, by linarith⟩
    exact hc1.symm.dvd_of_dvd_mul_left h
  have hdvd2 : r2.den.val ∣ r1.den.val := by
    have h : r2.den.val ∣ r2.num.val.natAbs * r1.den.val := ⟨r1.num.val.natAbs, by linarith⟩
    exact hc2.symm.dvd_of_dvd_mul_left h
  have hden_eq : r1.den.val = r2.den.val := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum_eq : r1.num.val = r2.num.val := by
    rw [hden_eq] at hcross_z
    exact mul_right_cancel₀ (by omega : (r2.den.val : ℤ) ≠ 0) hcross_z
  cases r1; cases r2
  congr 1
  · scalar_tac
  · scalar_tac

/-- Ending total capital after walking a prefix of eras starting from `init_cap`. -/
def lrc_last_cap (init_cap : ℕ) : List KernelCapitalEraSpec → ℕ
  | [] => init_cap
  | e :: rest => lrc_last_cap e.ending_total_capital.val rest

/-- Ending common equity after walking a prefix of eras starting from `init_eq`. -/
def lrc_last_eq (init_eq : ℕ) : List KernelCapitalEraSpec → ℕ
  | [] => init_eq
  | e :: rest => lrc_last_eq e.ending_common_equity.val rest

/-- Opening total capital entering era `k`. -/
def lrc_prev_cap (init_cap : ℕ) (eras : List KernelCapitalEraSpec) (k : ℕ) : ℕ :=
  lrc_last_cap init_cap (eras.take k)

/-- Opening common equity entering era `k`. -/
def lrc_prev_eq (init_eq : ℕ) (eras : List KernelCapitalEraSpec) (k : ℕ) : ℕ :=
  lrc_last_eq init_eq (eras.take k)

/-- Sum of era year durations. -/
def lrc_sum_years : List KernelCapitalEraSpec → ℕ
  | [] => 0
  | e :: rest => e.years.val + lrc_sum_years rest

/-- Twice the year-weighted total capital sum `Σ years_k * (prev_cap_k + end_cap_k)`. -/
def lrc_sum_cap_years_2 (prev_cap : ℕ) : List KernelCapitalEraSpec → ℕ
  | [] => 0
  | e :: rest =>
      e.years.val * (prev_cap + e.ending_total_capital.val) +
        lrc_sum_cap_years_2 e.ending_total_capital.val rest

/-- Twice the year-weighted common equity sum `Σ years_k * (prev_eq_k + end_eq_k)`. -/
def lrc_sum_eq_years_2 (prev_eq : ℕ) : List KernelCapitalEraSpec → ℕ
  | [] => 0
  | e :: rest =>
      e.years.val * (prev_eq + e.ending_common_equity.val) +
        lrc_sum_eq_years_2 e.ending_common_equity.val rest

/-- Per-era common earnings `net_earnings - bond_interest - preferred_dividends`. -/
def lrc_era_common_earnings (e : KernelCapitalEraSpec) : ℤ :=
  e.net_earnings.val - (e.bond_interest.val : ℤ) - (e.preferred_dividends.val : ℤ)

/-- Per-era retained earnings `common_earnings - cash_common_dividends`. -/
def lrc_era_retained_earnings (e : KernelCapitalEraSpec) : ℤ :=
  lrc_era_common_earnings e - (e.cash_common_dividends.val : ℤ)

/-- Per-era cash distributions `bond_interest + preferred_dividends + cash_common_dividends`. -/
def lrc_era_cash_dist (e : KernelCapitalEraSpec) : ℕ :=
  e.bond_interest.val + e.preferred_dividends.val + e.cash_common_dividends.val

/-- Cumulative net earnings across eras. -/
def lrc_sum_net_earnings : List KernelCapitalEraSpec → ℤ
  | [] => 0
  | e :: rest => e.net_earnings.val + lrc_sum_net_earnings rest

/-- Cumulative common earnings across eras. -/
def lrc_sum_common_earnings : List KernelCapitalEraSpec → ℤ
  | [] => 0
  | e :: rest => lrc_era_common_earnings e + lrc_sum_common_earnings rest

/-- Cumulative retained earnings across eras. -/
def lrc_sum_retained_earnings : List KernelCapitalEraSpec → ℤ
  | [] => 0
  | e :: rest => lrc_era_retained_earnings e + lrc_sum_retained_earnings rest

/-- Cumulative cash distributions across eras. -/
def lrc_sum_cash_dist : List KernelCapitalEraSpec → ℕ
  | [] => 0
  | e :: rest => lrc_era_cash_dist e + lrc_sum_cash_dist rest

/-- Cumulative cash common dividends across eras. -/
def lrc_sum_cash_common_div : List KernelCapitalEraSpec → ℕ
  | [] => 0
  | e :: rest => e.cash_common_dividends.val + lrc_sum_cash_common_div rest

/-- Cumulative nominal stock dividends across eras. -/
def lrc_sum_stock_div : List KernelCapitalEraSpec → ℕ
  | [] => 0
  | e :: rest => e.stock_dividends_nominal.val + lrc_sum_stock_div rest

private theorem lrc_last_cap_append (init : ℕ) (xs ys : List KernelCapitalEraSpec) :
    lrc_last_cap init (xs ++ ys) = lrc_last_cap (lrc_last_cap init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons e rest ih => exact ih e.ending_total_capital.val

private theorem lrc_last_eq_append (init : ℕ) (xs ys : List KernelCapitalEraSpec) :
    lrc_last_eq init (xs ++ ys) = lrc_last_eq (lrc_last_eq init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons e rest ih => exact ih e.ending_common_equity.val

private theorem lrc_prev_cap_zero (init : ℕ) (eras : List KernelCapitalEraSpec) :
    lrc_prev_cap init eras 0 = init := rfl

private theorem lrc_prev_eq_zero (init : ℕ) (eras : List KernelCapitalEraSpec) :
    lrc_prev_eq init eras 0 = init := rfl

private theorem lrc_prev_cap_succ (init : ℕ) (eras : List KernelCapitalEraSpec)
    (k : ℕ) (hk : k < eras.length) :
    lrc_prev_cap init eras (k + 1) = (eras[k]'hk).ending_total_capital.val := by
  unfold lrc_prev_cap
  rw [List.take_succ_eq_append_getElem hk, lrc_last_cap_append]
  rfl

private theorem lrc_prev_eq_succ (init : ℕ) (eras : List KernelCapitalEraSpec)
    (k : ℕ) (hk : k < eras.length) :
    lrc_prev_eq init eras (k + 1) = (eras[k]'hk).ending_common_equity.val := by
  unfold lrc_prev_eq
  rw [List.take_succ_eq_append_getElem hk, lrc_last_eq_append]
  rfl

private theorem lrc_sum_years_append (xs ys : List KernelCapitalEraSpec) :
    lrc_sum_years (xs ++ ys) = lrc_sum_years xs + lrc_sum_years ys := by
  induction xs with
  | nil => simp [lrc_sum_years]
  | cons e rest ih => simp [lrc_sum_years, ih, Nat.add_assoc]

private theorem lrc_sum_cap_years_2_append (init : ℕ) (xs ys : List KernelCapitalEraSpec) :
    lrc_sum_cap_years_2 init (xs ++ ys) =
      lrc_sum_cap_years_2 init xs + lrc_sum_cap_years_2 (lrc_last_cap init xs) ys := by
  induction xs generalizing init with
  | nil => simp [lrc_sum_cap_years_2, lrc_last_cap]
  | cons e rest ih =>
    simp only [List.cons_append, lrc_sum_cap_years_2, lrc_last_cap]
    rw [ih e.ending_total_capital.val, Nat.add_assoc]

private theorem lrc_sum_eq_years_2_append (init : ℕ) (xs ys : List KernelCapitalEraSpec) :
    lrc_sum_eq_years_2 init (xs ++ ys) =
      lrc_sum_eq_years_2 init xs + lrc_sum_eq_years_2 (lrc_last_eq init xs) ys := by
  induction xs generalizing init with
  | nil => simp [lrc_sum_eq_years_2, lrc_last_eq]
  | cons e rest ih =>
    simp only [List.cons_append, lrc_sum_eq_years_2, lrc_last_eq]
    rw [ih e.ending_common_equity.val, Nat.add_assoc]

private theorem lrc_sum_net_append (xs ys : List KernelCapitalEraSpec) :
    lrc_sum_net_earnings (xs ++ ys) = lrc_sum_net_earnings xs + lrc_sum_net_earnings ys := by
  induction xs with
  | nil => simp [lrc_sum_net_earnings]
  | cons e rest ih => simp [lrc_sum_net_earnings, ih]; ring

private theorem lrc_sum_common_append (xs ys : List KernelCapitalEraSpec) :
    lrc_sum_common_earnings (xs ++ ys) = lrc_sum_common_earnings xs + lrc_sum_common_earnings ys := by
  induction xs with
  | nil => simp [lrc_sum_common_earnings]
  | cons e rest ih => simp [lrc_sum_common_earnings, ih]; ring

private theorem lrc_sum_retained_append (xs ys : List KernelCapitalEraSpec) :
    lrc_sum_retained_earnings (xs ++ ys) =
      lrc_sum_retained_earnings xs + lrc_sum_retained_earnings ys := by
  induction xs with
  | nil => simp [lrc_sum_retained_earnings]
  | cons e rest ih => simp [lrc_sum_retained_earnings, ih]; ring

private theorem lrc_sum_cash_dist_append (xs ys : List KernelCapitalEraSpec) :
    lrc_sum_cash_dist (xs ++ ys) = lrc_sum_cash_dist xs + lrc_sum_cash_dist ys := by
  induction xs with
  | nil => simp [lrc_sum_cash_dist]
  | cons e rest ih => simp [lrc_sum_cash_dist, ih, Nat.add_assoc]

private theorem lrc_sum_cash_common_div_append (xs ys : List KernelCapitalEraSpec) :
    lrc_sum_cash_common_div (xs ++ ys) =
      lrc_sum_cash_common_div xs + lrc_sum_cash_common_div ys := by
  induction xs with
  | nil => simp [lrc_sum_cash_common_div]
  | cons e rest ih => simp [lrc_sum_cash_common_div, ih, Nat.add_assoc]

private theorem lrc_sum_stock_div_append (xs ys : List KernelCapitalEraSpec) :
    lrc_sum_stock_div (xs ++ ys) = lrc_sum_stock_div xs + lrc_sum_stock_div ys := by
  induction xs with
  | nil => simp [lrc_sum_stock_div]
  | cons e rest ih => simp [lrc_sum_stock_div, ih, Nat.add_assoc]

private theorem lrc_sum_net_eq_dist_plus_ret (xs : List KernelCapitalEraSpec) :
    lrc_sum_net_earnings xs =
      (lrc_sum_cash_dist xs : ℤ) + lrc_sum_retained_earnings xs := by
  induction xs with
  | nil => simp [lrc_sum_net_earnings, lrc_sum_cash_dist, lrc_sum_retained_earnings]
  | cons e rest ih =>
    simp only [lrc_sum_net_earnings, lrc_sum_cash_dist, lrc_sum_retained_earnings,
      lrc_era_cash_dist, lrc_era_retained_earnings, lrc_era_common_earnings]
    push_cast
    linarith

private theorem lrc_sum_common_eq_cdiv_plus_ret (xs : List KernelCapitalEraSpec) :
    lrc_sum_common_earnings xs =
      (lrc_sum_cash_common_div xs : ℤ) + lrc_sum_retained_earnings xs := by
  induction xs with
  | nil => simp [lrc_sum_common_earnings, lrc_sum_cash_common_div, lrc_sum_retained_earnings]
  | cons e rest ih =>
    simp only [lrc_sum_common_earnings, lrc_sum_cash_common_div, lrc_sum_retained_earnings,
      lrc_era_retained_earnings]
    push_cast
    linarith

/-- Per-era validation predicate for era `k`. -/
def lrc_era_valid (init_cap init_eq : ℕ) (eras : List KernelCapitalEraSpec)
    (k : ℕ) (hk : k < eras.length) : Prop :=
  0 < (eras[k]'hk).years.val ∧
  (eras[k]'hk).ending_common_equity.val ≤ (eras[k]'hk).ending_total_capital.val ∧
  0 < lrc_prev_cap init_cap eras k + (eras[k]'hk).ending_total_capital.val ∧
  0 < lrc_prev_eq init_eq eras k + (eras[k]'hk).ending_common_equity.val

/-- All input and per-era validation invariants hold. -/
def lrc_all_eras_valid (input : KernelLongRangeCapitalInput)
    (eras : List KernelCapitalEraSpec) : Prop :=
  1 ≤ eras.length ∧
  eras.length ≤ 16 ∧
  input.initial_common_equity.val ≤ input.initial_total_capital.val ∧
  ∀ (k : ℕ) (hk : k < eras.length),
    lrc_era_valid input.initial_total_capital.val input.initial_common_equity.val eras k hk

/-- Complete specification of a successful `KernelLongRangeCapitalAudit`. -/
structure LongRangeCapitalAuditSpec
    (input : KernelLongRangeCapitalInput)
    (eras : Slice KernelCapitalEraSpec)
    (a : KernelLongRangeCapitalAudit) : Prop where
  hvalid : lrc_all_eras_valid input eras.val
  hera_count : a.era_count.val = eras.val.length
  htotal_years : a.total_years.val = lrc_sum_years eras.val
  hinit_cap : a.initial_total_capital = input.initial_total_capital
  hfinal_cap : a.final_total_capital.val =
    lrc_last_cap input.initial_total_capital.val eras.val
  hnet_cap_added : a.net_total_capital_added.val =
    (a.final_total_capital.val : ℤ) - (input.initial_total_capital.val : ℤ)
  hinit_eq : a.initial_common_equity = input.initial_common_equity
  hfinal_eq : a.final_common_equity.val =
    lrc_last_eq input.initial_common_equity.val eras.val
  hnet_eq_added : a.net_common_equity_added.val =
    (a.final_common_equity.val : ℤ) - (input.initial_common_equity.val : ℤ)
  hcum_net : a.cumulative_net_earnings.val = lrc_sum_net_earnings eras.val
  hcum_common : a.cumulative_common_earnings.val = lrc_sum_common_earnings eras.val
  hcum_dist : a.cumulative_cash_distributions.val = lrc_sum_cash_dist eras.val
  hcum_cdiv : a.cumulative_cash_common_dividends.val = lrc_sum_cash_common_div eras.val
  hcum_ret : a.cumulative_retained_earnings.val = lrc_sum_retained_earnings eras.val
  hcum_sdiv : a.cumulative_stock_dividends_nominal.val = lrc_sum_stock_div eras.val
  hclean_gap : a.clean_surplus_equity_gap.val =
    a.net_common_equity_added.val - a.cumulative_retained_earnings.val
  havg_cap : LrcReducedU128 a.weighted_avg_total_capital
    (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val)
    (2 * lrc_sum_years eras.val)
  havg_eq : LrcReducedU128 a.weighted_avg_common_equity
    (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val)
    (2 * lrc_sum_years eras.val)
  hearned_cap : LrcReducedI128 a.earned_on_avg_capital
    (2 * a.cumulative_net_earnings.val)
    (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val)
  hpaid_cap : LrcReducedU128 a.paid_on_avg_capital
    (2 * a.cumulative_cash_distributions.val)
    (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val)
  hret_cap : LrcReducedI128 a.retained_on_avg_capital
    (2 * a.cumulative_retained_earnings.val)
    (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val)
  hearned_eq : LrcReducedI128 a.earned_on_avg_common_equity
    (2 * a.cumulative_common_earnings.val)
    (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val)
  hpaid_eq : LrcReducedU128 a.paid_on_avg_common_equity
    (2 * a.cumulative_cash_common_dividends.val)
    (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val)
  hret_eq : LrcReducedI128 a.retained_on_avg_common_equity
    (2 * a.cumulative_retained_earnings.val)
    (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val)
  hmin_roc_red : 0 < a.min_era_return_on_capital.den.val ∧
    Nat.Coprime a.min_era_return_on_capital.num.val.natAbs a.min_era_return_on_capital.den.val
  hmax_roc_red : 0 < a.max_era_return_on_capital.den.val ∧
    Nat.Coprime a.max_era_return_on_capital.num.val.natAbs a.max_era_return_on_capital.den.val
  hmin_roe_red : 0 < a.min_era_roe.den.val ∧
    Nat.Coprime a.min_era_roe.num.val.natAbs a.min_era_roe.den.val
  hmax_roe_red : 0 < a.max_era_roe.den.val ∧
    Nat.Coprime a.max_era_roe.num.val.natAbs a.max_era_roe.den.val
  hmin_roc_le : ∀ (k : ℕ) (hk : k < eras.val.length),
    a.min_era_return_on_capital.num.val *
      (((eras.val[k]'hk).years.val *
        (lrc_prev_cap input.initial_total_capital.val eras.val k +
          (eras.val[k]'hk).ending_total_capital.val) : ℕ) : ℤ) ≤
    (2 * (eras.val[k]'hk).net_earnings.val) * (a.min_era_return_on_capital.den.val : ℤ)
  hmax_roc_ge : ∀ (k : ℕ) (hk : k < eras.val.length),
    (2 * (eras.val[k]'hk).net_earnings.val) * (a.max_era_return_on_capital.den.val : ℤ) ≤
    a.max_era_return_on_capital.num.val *
      (((eras.val[k]'hk).years.val *
        (lrc_prev_cap input.initial_total_capital.val eras.val k +
          (eras.val[k]'hk).ending_total_capital.val) : ℕ) : ℤ)
  hmin_roc_attained : ∃ (k : ℕ) (hk : k < eras.val.length),
    LrcReducedI128 a.min_era_return_on_capital
      (2 * (eras.val[k]'hk).net_earnings.val)
      ((eras.val[k]'hk).years.val *
        (lrc_prev_cap input.initial_total_capital.val eras.val k +
          (eras.val[k]'hk).ending_total_capital.val))
  hmax_roc_attained : ∃ (k : ℕ) (hk : k < eras.val.length),
    LrcReducedI128 a.max_era_return_on_capital
      (2 * (eras.val[k]'hk).net_earnings.val)
      ((eras.val[k]'hk).years.val *
        (lrc_prev_cap input.initial_total_capital.val eras.val k +
          (eras.val[k]'hk).ending_total_capital.val))
  hmin_roe_le : ∀ (k : ℕ) (hk : k < eras.val.length),
    a.min_era_roe.num.val *
      (((eras.val[k]'hk).years.val *
        (lrc_prev_eq input.initial_common_equity.val eras.val k +
          (eras.val[k]'hk).ending_common_equity.val) : ℕ) : ℤ) ≤
    (2 * lrc_era_common_earnings (eras.val[k]'hk)) * (a.min_era_roe.den.val : ℤ)
  hmax_roe_ge : ∀ (k : ℕ) (hk : k < eras.val.length),
    (2 * lrc_era_common_earnings (eras.val[k]'hk)) * (a.max_era_roe.den.val : ℤ) ≤
    a.max_era_roe.num.val *
      (((eras.val[k]'hk).years.val *
        (lrc_prev_eq input.initial_common_equity.val eras.val k +
          (eras.val[k]'hk).ending_common_equity.val) : ℕ) : ℤ)
  hmin_roe_attained : ∃ (k : ℕ) (hk : k < eras.val.length),
    LrcReducedI128 a.min_era_roe
      (2 * lrc_era_common_earnings (eras.val[k]'hk))
      ((eras.val[k]'hk).years.val *
        (lrc_prev_eq input.initial_common_equity.val eras.val k +
          (eras.val[k]'hk).ending_common_equity.val))
  hmax_roe_attained : ∃ (k : ℕ) (hk : k < eras.val.length),
    LrcReducedI128 a.max_era_roe
      (2 * lrc_era_common_earnings (eras.val[k]'hk))
      ((eras.val[k]'hk).years.val *
        (lrc_prev_eq input.initial_common_equity.val eras.val k +
          (eras.val[k]'hk).ending_common_equity.val))
  hfirst_roc : ∀ (h0 : 0 < eras.val.length),
    LrcReducedI128 a.first_era_return_on_capital
      (2 * (eras.val[0]'h0).net_earnings.val)
      ((eras.val[0]'h0).years.val *
        (input.initial_total_capital.val + (eras.val[0]'h0).ending_total_capital.val))
  hfinal_roc : ∀ (hl : eras.val.length - 1 < eras.val.length),
    LrcReducedI128 a.final_era_return_on_capital
      (2 * (eras.val[eras.val.length - 1]'hl).net_earnings.val)
      ((eras.val[eras.val.length - 1]'hl).years.val *
        (lrc_prev_cap input.initial_total_capital.val eras.val (eras.val.length - 1) +
          (eras.val[eras.val.length - 1]'hl).ending_total_capital.val))
  hinc : ∀ (h0 : 0 < eras.val.length) (hl : eras.val.length - 1 < eras.val.length),
    let e0 := eras.val[0]'h0
    let eL := eras.val[eras.val.length - 1]'hl
    let first_cs := input.initial_total_capital.val + e0.ending_total_capital.val
    let final_cs :=
      lrc_prev_cap input.initial_total_capital.val eras.val (eras.val.length - 1) +
        eL.ending_total_capital.val
    (final_cs ≤ first_cs →
      a.incremental_return_on_added_capital = none ∧
      a.reinvestment_earnings_destructive = false) ∧
    (first_cs < final_cs →
      ∃ r, a.incremental_return_on_added_capital = some r ∧
        LrcReducedI128 r
          (2 * (eL.net_earnings.val * (e0.years.val : ℤ) -
            e0.net_earnings.val * (eL.years.val : ℤ)))
          (e0.years.val * eL.years.val * (final_cs - first_cs)) ∧
        (a.reinvestment_earnings_destructive = true ↔
          eL.net_earnings.val * (e0.years.val : ℤ) ≤
            e0.net_earnings.val * (eL.years.val : ℤ)))
  heroded : ∀ (h0 : 0 < eras.val.length) (hl : eras.val.length - 1 < eras.val.length),
    let e0 := eras.val[0]'h0
    let eL := eras.val[eras.val.length - 1]'hl
    let first_cs := input.initial_total_capital.val + e0.ending_total_capital.val
    let final_cs :=
      lrc_prev_cap input.initial_total_capital.val eras.val (eras.val.length - 1) +
        eL.ending_total_capital.val
    a.capital_productivity_eroded = true ↔
      first_cs < final_cs ∧
      a.final_era_return_on_capital.num.val * (a.first_era_return_on_capital.den.val : ℤ) <
        a.first_era_return_on_capital.num.val * (a.final_era_return_on_capital.den.val : ℤ)

/-- Full postcondition of `evaluate_long_range_capital_productivity`, including strict
    validation precedence across all seven validation errors and full era validation
    invariants on `Overflow`. -/
def LongRangeCapitalPost
    (input : KernelLongRangeCapitalInput)
    (eras : Slice KernelCapitalEraSpec)
    (res : core.result.Result KernelLongRangeCapitalAudit LongRangeCapitalKernelError) : Prop :=
  match res with
  | .Err .EmptyEras => eras.val.length = 0
  | .Err .TooManyEras => 16 < eras.val.length
  | .Err .InitialCommonEquityExceedsTotalCapital =>
      1 ≤ eras.val.length ∧ eras.val.length ≤ 16 ∧
      input.initial_total_capital.val < input.initial_common_equity.val
  | .Err (.ZeroEraYears idx) =>
      1 ≤ eras.val.length ∧ eras.val.length ≤ 16 ∧
      input.initial_common_equity.val ≤ input.initial_total_capital.val ∧
      ∃ (h : idx.val < eras.val.length),
        (∀ (k : ℕ) (hk : k < idx.val),
          lrc_era_valid input.initial_total_capital.val input.initial_common_equity.val
            eras.val k (lt_trans hk h)) ∧
        (eras.val[idx.val]'h).years.val = 0
  | .Err (.CommonEquityExceedsTotalCapital idx) =>
      1 ≤ eras.val.length ∧ eras.val.length ≤ 16 ∧
      input.initial_common_equity.val ≤ input.initial_total_capital.val ∧
      ∃ (h : idx.val < eras.val.length),
        (∀ (k : ℕ) (hk : k < idx.val),
          lrc_era_valid input.initial_total_capital.val input.initial_common_equity.val
            eras.val k (lt_trans hk h)) ∧
        0 < (eras.val[idx.val]'h).years.val ∧
        (eras.val[idx.val]'h).ending_total_capital.val <
          (eras.val[idx.val]'h).ending_common_equity.val
  | .Err (.ZeroAverageCapital idx) =>
      1 ≤ eras.val.length ∧ eras.val.length ≤ 16 ∧
      input.initial_common_equity.val ≤ input.initial_total_capital.val ∧
      ∃ (h : idx.val < eras.val.length),
        (∀ (k : ℕ) (hk : k < idx.val),
          lrc_era_valid input.initial_total_capital.val input.initial_common_equity.val
            eras.val k (lt_trans hk h)) ∧
        0 < (eras.val[idx.val]'h).years.val ∧
        (eras.val[idx.val]'h).ending_common_equity.val ≤
          (eras.val[idx.val]'h).ending_total_capital.val ∧
        lrc_prev_cap input.initial_total_capital.val eras.val idx.val +
          (eras.val[idx.val]'h).ending_total_capital.val = 0
  | .Err (.ZeroAverageCommonEquity idx) =>
      1 ≤ eras.val.length ∧ eras.val.length ≤ 16 ∧
      input.initial_common_equity.val ≤ input.initial_total_capital.val ∧
      ∃ (h : idx.val < eras.val.length),
        (∀ (k : ℕ) (hk : k < idx.val),
          lrc_era_valid input.initial_total_capital.val input.initial_common_equity.val
            eras.val k (lt_trans hk h)) ∧
        0 < (eras.val[idx.val]'h).years.val ∧
        (eras.val[idx.val]'h).ending_common_equity.val ≤
          (eras.val[idx.val]'h).ending_total_capital.val ∧
        0 < lrc_prev_cap input.initial_total_capital.val eras.val idx.val +
          (eras.val[idx.val]'h).ending_total_capital.val ∧
        lrc_prev_eq input.initial_common_equity.val eras.val idx.val +
          (eras.val[idx.val]'h).ending_common_equity.val = 0
  | .Err .Overflow => lrc_all_eras_valid input eras.val
  | .Ok a => LongRangeCapitalAuditSpec input eras a

private theorem lrc_u256_zero_spec :
    u256_zero ⦃ u => u256Val u = 0 ⦄ := by
  unfold u256_zero
  rw [WP.spec_ok]; unfold u256Val; decide

private theorem lrc_u256_of_u128_spec (v : Std.U128) :
    u256_of_u128 v ⦃ u => u256Val u = v.val ⦄ := by
  unfold u256_of_u128
  rw [WP.spec_ok]; unfold u256Val; dsimp only
  have h0 : (0#u128 : Std.U128).val = 0 := by decide
  rw [h0]; omega

private theorem lrc_signed_double_spec (value : Std.I128) :
    signed_double_to_u256_pair value ⦃ p =>
      (u256Val p.1 : ℤ) - (u256Val p.2 : ℤ) = 2 * value.val ⦄ := by
  unfold signed_double_to_u256_pair
  step as ⟨mag, hmag⟩
  step as ⟨doubled, hdoub⟩
  have hdval : u256Val doubled = 2 * value.val.natAbs := by
    unfold u256Val; rw [hdoub, hmag]
  split
  · rename_i hneg
    have hneg' : value.val < 0 := by clear * - hneg; scalar_tac
    apply lrc_bind_wp lrc_u256_zero_spec; intro z hz
    rw [WP.spec_ok]; dsimp only
    rw [hz, hdval]; push_cast; rw [abs_of_neg hneg']; ring
  · rename_i hnn
    have hnn' : 0 ≤ value.val := by clear * - hnn; scalar_tac
    apply lrc_bind_wp lrc_u256_zero_spec; intro z hz
    rw [WP.spec_ok]; dsimp only
    rw [hz, hdval]; push_cast; rw [abs_of_nonneg hnn']; ring

private theorem lrc_reduce_double_signed_spec (value : Std.I128) (den : Std.U128) :
    reduce_double_signed_over_u128 value den ⦃ res =>
      match res with
      | .Ok r => LrcReducedI128 r (2 * value.val) den.val
      | .Err .Overflow => True
      | .Err _ => False ⦄ := by
  unfold reduce_double_signed_over_u128
  apply lrc_bind_wp (lrc_signed_double_spec value)
  intro ⟨pos, neg⟩ hpair
  dsimp only at hpair
  step as ⟨opt, hopt⟩
  cases opt with
  | none => trivial
  | some p =>
    rcases p with ⟨num, rden⟩
    rcases hopt with ⟨hd_pos, hrden_pos, hcop, hcr⟩
    refine ⟨hd_pos, hrden_pos, hcop, ?_⟩
    rw [hpair] at hcr; exact hcr

private theorem lrc_reduce_double_u128_spec (value den : Std.U128) :
    reduce_double_u128_over_u128 value den ⦃ res =>
      match res with
      | .Ok r => LrcReducedU128 r (2 * value.val) den.val
      | .Err .Overflow => True
      | .Err _ => False ⦄ := by
  unfold reduce_double_u128_over_u128
  step as ⟨doubled, hdoub⟩
  have hdval : u256Val doubled = 2 * value.val := by
    unfold u256Val; rw [hdoub]
  step as ⟨opt, hopt⟩
  cases opt with
  | none => trivial
  | some p =>
    rcases p with ⟨num, rden⟩
    rcases hopt with ⟨hd_pos, hrden_pos, hcop, hcr⟩
    refine ⟨hd_pos, hrden_pos, hcop, ?_⟩
    rw [hdval] at hcr; exact hcr

private theorem lrc_cmp_u256_same_sign_neg
    (lhs rhs : subsidiary_earnings.RationalI128)
    (hl_neg : lhs.num.val < 0) (hr_neg : rhs.num.val < 0) :
    (do
      let lhs_mag ← wide.abs_i128_to_u128 lhs.num
      let rhs_mag ← wide.abs_i128_to_u128 rhs.num
      let lhs_prod ← wide.mul_u128_wide lhs_mag rhs.den
      let rhs_prod ← wide.mul_u128_wide rhs_mag lhs.den
      wide.cmp_u256 rhs_prod lhs_prod) ⦃ ro =>
      (ro = .Less ↔ lhs.num.val * (rhs.den.val : ℤ) < rhs.num.val * (lhs.den.val : ℤ)) ∧
      (ro = .Equal ↔ lhs.num.val * (rhs.den.val : ℤ) = rhs.num.val * (lhs.den.val : ℤ)) ∧
      (ro = .Greater ↔ lhs.num.val * (rhs.den.val : ℤ) > rhs.num.val * (lhs.den.val : ℤ)) ⦄ := by
  step as ⟨lm, hlm⟩
  step as ⟨rm, hrm⟩
  step as ⟨lp, hlp⟩
  step as ⟨rp, hrp⟩
  step as ⟨ro, hlt, heq, hgt⟩
  have hlz : (lm.val : ℤ) = -lhs.num.val := by rw [hlm]; omega
  have hrz : (rm.val : ℤ) = -rhs.num.val := by rw [hrm]; omega
  have hlpz : ((lp.hi.val * 2 ^ 128 + lp.lo.val : ℕ) : ℤ) = -lhs.num.val * (rhs.den.val : ℤ) := by
    rw [hlp]; push_cast; rw [hlz]
  have hrpz : ((rp.hi.val * 2 ^ 128 + rp.lo.val : ℕ) : ℤ) = -rhs.num.val * (lhs.den.val : ℤ) := by
    rw [hrp]; push_cast; rw [hrz]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlt, ← Int.ofNat_lt, hlpz, hrpz]; constructor <;> intro h <;> linarith
  · rw [heq, ← Int.ofNat_inj, hlpz, hrpz]; constructor <;> intro h <;> linarith
  · rw [hgt, gt_iff_lt, ← Int.ofNat_lt, hlpz, hrpz]
    constructor <;> intro h <;> linarith

private theorem lrc_cmp_u256_same_sign_nonneg
    (lhs rhs : subsidiary_earnings.RationalI128)
    (hl_nn : 0 ≤ lhs.num.val) (hr_nn : 0 ≤ rhs.num.val) :
    (do
      let lhs_mag ← wide.abs_i128_to_u128 lhs.num
      let rhs_mag ← wide.abs_i128_to_u128 rhs.num
      let lhs_prod ← wide.mul_u128_wide lhs_mag rhs.den
      let rhs_prod ← wide.mul_u128_wide rhs_mag lhs.den
      wide.cmp_u256 lhs_prod rhs_prod) ⦃ ro =>
      (ro = .Less ↔ lhs.num.val * (rhs.den.val : ℤ) < rhs.num.val * (lhs.den.val : ℤ)) ∧
      (ro = .Equal ↔ lhs.num.val * (rhs.den.val : ℤ) = rhs.num.val * (lhs.den.val : ℤ)) ∧
      (ro = .Greater ↔ lhs.num.val * (rhs.den.val : ℤ) > rhs.num.val * (lhs.den.val : ℤ)) ⦄ := by
  step as ⟨lm, hlm⟩
  step as ⟨rm, hrm⟩
  step as ⟨lp, hlp⟩
  step as ⟨rp, hrp⟩
  step as ⟨ro, hlt, heq, hgt⟩
  have hlz : (lm.val : ℤ) = lhs.num.val := by rw [hlm]; omega
  have hrz : (rm.val : ℤ) = rhs.num.val := by rw [hrm]; omega
  have hlpz : ((lp.hi.val * 2 ^ 128 + lp.lo.val : ℕ) : ℤ) = lhs.num.val * (rhs.den.val : ℤ) := by
    rw [hlp]; push_cast; rw [hlz]
  have hrpz : ((rp.hi.val * 2 ^ 128 + rp.lo.val : ℕ) : ℤ) = rhs.num.val * (lhs.den.val : ℤ) := by
    rw [hrp]; push_cast; rw [hrz]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlt, ← Int.ofNat_lt, hlpz, hrpz]
  · rw [heq, ← Int.ofNat_inj, hlpz, hrpz]
  · rw [hgt, gt_iff_lt, ← Int.ofNat_lt, hlpz, hrpz]

private theorem lrc_cmp_rational_i128_spec
    (lhs rhs : subsidiary_earnings.RationalI128)
    (hl_den : 0 < lhs.den.val) (hr_den : 0 < rhs.den.val) :
    cmp_rational_i128 lhs rhs ⦃ ro =>
      (ro = .Less ↔ lhs.num.val * (rhs.den.val : ℤ) < rhs.num.val * (lhs.den.val : ℤ)) ∧
      (ro = .Equal ↔ lhs.num.val * (rhs.den.val : ℤ) = rhs.num.val * (lhs.den.val : ℤ)) ∧
      (ro = .Greater ↔ lhs.num.val * (rhs.den.val : ℤ) > rhs.num.val * (lhs.den.val : ℤ)) ⦄ := by
  unfold cmp_rational_i128
  split
  · rename_i hl_neg
    have hl_neg' : lhs.num.val < 0 := by clear * - hl_neg; scalar_tac
    split
    · rename_i hr_nn
      have hr_nn' : 0 ≤ rhs.num.val := by clear * - hr_nn; scalar_tac
      have h1 : lhs.num.val * (rhs.den.val : ℤ) < 0 := by nlinarith
      have h2 : 0 ≤ rhs.num.val * (lhs.den.val : ℤ) := by nlinarith
      rw [WP.spec_ok]
      exact ⟨⟨fun _ => by omega, fun _ => rfl⟩,
             ⟨fun h => (by cases h), fun h => (by omega)⟩,
             ⟨fun h => (by cases h), fun h => (by omega)⟩⟩
    · rename_i hr_neg
      have hr_neg' : rhs.num.val < 0 := by clear * - hr_neg; scalar_tac
      have hnotge : ¬(lhs.num ≥ 0#i128) := by intro h; clear * - hl_neg h; scalar_tac
      simp only [hnotge, ↓reduceIte]
      exact lrc_cmp_u256_same_sign_neg lhs rhs hl_neg' hr_neg'
  · rename_i hl_nn
    have hl_nn' : 0 ≤ lhs.num.val := by clear * - hl_nn; scalar_tac
    have hge : lhs.num ≥ 0#i128 := by clear * - hl_nn; scalar_tac
    simp only [hge, ↓reduceIte]
    split
    · rename_i hr_neg
      have hr_neg' : rhs.num.val < 0 := by clear * - hr_neg; scalar_tac
      have h1 : 0 ≤ lhs.num.val * (rhs.den.val : ℤ) := by nlinarith
      have h2 : rhs.num.val * (lhs.den.val : ℤ) < 0 := by nlinarith
      rw [WP.spec_ok]
      exact ⟨⟨fun h => (by cases h), fun h => (by omega)⟩,
             ⟨fun h => (by cases h), fun h => (by omega)⟩,
             ⟨fun _ => by omega, fun _ => rfl⟩⟩
    · rename_i hr_nn
      have hr_nn' : 0 ≤ rhs.num.val := by clear * - hr_nn; scalar_tac
      exact lrc_cmp_u256_same_sign_nonneg lhs rhs hl_nn' hr_nn'

private theorem lrc_validate_eras_loop_aux
    (init_cap init_eq : ℕ)
    (eras : Slice KernelCapitalEraSpec)
    (_ : 1 ≤ eras.val.length) (hlen_hi : eras.val.length ≤ 16)
    (_ : init_eq ≤ init_cap) :
    ∀ (rem : ℕ) (prev_cap prev_eq : Std.U128) (idx : Std.Usize)
      (_ : idx.val + rem = eras.val.length),
      prev_cap.val = lrc_prev_cap init_cap eras.val idx.val →
      prev_eq.val = lrc_prev_eq init_eq eras.val idx.val →
      (∀ (k : ℕ) (_ : k < idx.val) (hkl : k < eras.val.length),
        lrc_era_valid init_cap init_eq eras.val k hkl) →
      validate_eras_loop eras prev_cap prev_eq idx ⦃ res =>
        match res with
        | .Ok () =>
            ∀ (k : ℕ) (hk : k < eras.val.length),
              lrc_era_valid init_cap init_eq eras.val k hk
        | .Err (.ZeroEraYears j) =>
            ∃ (h : j.val < eras.val.length),
              (∀ (k : ℕ) (hk : k < j.val),
                lrc_era_valid init_cap init_eq eras.val k (lt_trans hk h)) ∧
              (eras.val[j.val]'h).years.val = 0
        | .Err (.CommonEquityExceedsTotalCapital j) =>
            ∃ (h : j.val < eras.val.length),
              (∀ (k : ℕ) (hk : k < j.val),
                lrc_era_valid init_cap init_eq eras.val k (lt_trans hk h)) ∧
              0 < (eras.val[j.val]'h).years.val ∧
              (eras.val[j.val]'h).ending_total_capital.val <
                (eras.val[j.val]'h).ending_common_equity.val
        | .Err (.ZeroAverageCapital j) =>
            ∃ (h : j.val < eras.val.length),
              (∀ (k : ℕ) (hk : k < j.val),
                lrc_era_valid init_cap init_eq eras.val k (lt_trans hk h)) ∧
              0 < (eras.val[j.val]'h).years.val ∧
              (eras.val[j.val]'h).ending_common_equity.val ≤
                (eras.val[j.val]'h).ending_total_capital.val ∧
              lrc_prev_cap init_cap eras.val j.val +
                (eras.val[j.val]'h).ending_total_capital.val = 0
        | .Err (.ZeroAverageCommonEquity j) =>
            ∃ (h : j.val < eras.val.length),
              (∀ (k : ℕ) (hk : k < j.val),
                lrc_era_valid init_cap init_eq eras.val k (lt_trans hk h)) ∧
              0 < (eras.val[j.val]'h).years.val ∧
              (eras.val[j.val]'h).ending_common_equity.val ≤
                (eras.val[j.val]'h).ending_total_capital.val ∧
              0 < lrc_prev_cap init_cap eras.val j.val +
                (eras.val[j.val]'h).ending_total_capital.val ∧
              lrc_prev_eq init_eq eras.val j.val +
                (eras.val[j.val]'h).ending_common_equity.val = 0
        | .Err _ => False ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro prev_cap prev_eq idx hrem _ _ hprev
    unfold validate_eras_loop
    have hnotlt : ¬(idx < Slice.len eras) := by
      intro hlt; have : idx.val < eras.val.length := by scalar_tac
      omega
    have hbody : validate_eras_loop.body eras prev_cap prev_eq idx =
        ok (done (core.result.Result.Ok ())) := by
      unfold validate_eras_loop.body
      simp only [hnotlt, ↓reduceIte]
    rw [lrc_loop_unfold_done hbody, WP.spec_ok]
    intro k hk
    exact hprev k (by omega) hk
  | succ r ih =>
    intro prev_cap prev_eq idx hrem hpc hpe hprev
    unfold validate_eras_loop
    have hidx_lt : idx.val < eras.val.length := by omega
    have hlt_u : idx < Slice.len eras := by scalar_tac
    have hget_spec : Slice.index_usize eras idx ⦃ era => era = eras.val[idx.val]'hidx_lt ⦄ := by
      step as ⟨era, hera⟩
      exact hera
    obtain ⟨era, hget_eq, hera_eq⟩ := WP.spec_imp_exists hget_spec
    by_cases hy0 : era.years = 0#u128
    · have hbody : validate_eras_loop.body eras prev_cap prev_eq idx =
          ok (done (core.result.Result.Err (.ZeroEraYears idx))) := by
        unfold validate_eras_loop.body
        simp only [hlt_u, ↓reduceIte, hget_eq, bind_tc_ok, hy0]
      rw [lrc_loop_unfold_done hbody, WP.spec_ok]
      refine ⟨hidx_lt, fun k hk => hprev k hk (lt_trans hk hidx_lt), ?_⟩
      rw [← hera_eq, hy0]; decide
    · have hy_pos : 0 < (eras.val[idx.val]'hidx_lt).years.val := by
        rw [← hera_eq]
        by_contra h; apply hy0; clear * - h; scalar_tac
      by_cases heqgt : era.ending_common_equity > era.ending_total_capital
      · have hbody : validate_eras_loop.body eras prev_cap prev_eq idx =
            ok (done (core.result.Result.Err (.CommonEquityExceedsTotalCapital idx))) := by
          unfold validate_eras_loop.body
          simp only [hlt_u, ↓reduceIte, hget_eq, bind_tc_ok, hy0, heqgt]
        rw [lrc_loop_unfold_done hbody, WP.spec_ok]
        refine ⟨hidx_lt, fun k hk => hprev k hk (lt_trans hk hidx_lt), hy_pos, ?_⟩
        rw [← hera_eq]; clear * - heqgt; scalar_tac
      · have heq_le : (eras.val[idx.val]'hidx_lt).ending_common_equity.val ≤
            (eras.val[idx.val]'hidx_lt).ending_total_capital.val := by
          rw [← hera_eq]; clear * - heqgt; scalar_tac
        by_cases hcap0 : prev_cap = 0#u128 ∧ era.ending_total_capital = 0#u128
        · rcases hcap0 with ⟨hpc0, hec0⟩
          have hbody : validate_eras_loop.body eras prev_cap prev_eq idx =
              ok (done (core.result.Result.Err (.ZeroAverageCapital idx))) := by
            unfold validate_eras_loop.body
            simp only [hlt_u, ↓reduceIte, hget_eq, bind_tc_ok, if_neg hy0, if_neg heqgt,
              if_pos hpc0, if_pos hec0]
          rw [lrc_loop_unfold_done hbody, WP.spec_ok]
          refine ⟨hidx_lt, fun k hk => hprev k hk (lt_trans hk hidx_lt), hy_pos, heq_le, ?_⟩
          rw [← hpc, ← hera_eq, hpc0, hec0]; decide
        · have hcap_pos : 0 < lrc_prev_cap init_cap eras.val idx.val +
              (eras.val[idx.val]'hidx_lt).ending_total_capital.val := by
            rw [← hpc, ← hera_eq]
            by_contra h
            apply hcap0
            exact ⟨by clear * - h; scalar_tac, by clear * - h; scalar_tac⟩
          by_cases heqz : prev_eq = 0#u128 ∧ era.ending_common_equity = 0#u128
          · rcases heqz with ⟨hpe0, hee0⟩
            have hbody : validate_eras_loop.body eras prev_cap prev_eq idx =
                ok (done (core.result.Result.Err (.ZeroAverageCommonEquity idx))) := by
              unfold validate_eras_loop.body
              by_cases hpc0 : prev_cap = 0#u128
              · have hec_ne : era.ending_total_capital ≠ 0#u128 := fun h => hcap0 ⟨hpc0, h⟩
                simp only [hlt_u, ↓reduceIte, hget_eq, bind_tc_ok, if_neg hy0, if_neg heqgt,
                  if_pos hpc0, if_neg hec_ne, if_pos hpe0, if_pos hee0]
              · simp only [hlt_u, ↓reduceIte, hget_eq, bind_tc_ok, if_neg hy0, if_neg heqgt,
                  if_neg hpc0, if_pos hpe0, if_pos hee0]
            rw [lrc_loop_unfold_done hbody, WP.spec_ok]
            refine ⟨hidx_lt, fun k hk => hprev k hk (lt_trans hk hidx_lt),
              hy_pos, heq_le, hcap_pos, ?_⟩
            rw [← hpe, ← hera_eq, hpe0, hee0]; decide
          · have heq_pos : 0 < lrc_prev_eq init_eq eras.val idx.val +
                (eras.val[idx.val]'hidx_lt).ending_common_equity.val := by
              rw [← hpe, ← hera_eq]
              by_contra h
              apply heqz
              exact ⟨by clear * - h; scalar_tac, by clear * - h; scalar_tac⟩
            have hadd_spec : (idx + 1#usize) ⦃ idx1 => idx1.val = idx.val + 1 ⦄ := by
              step as ⟨idx1, hidx1⟩; scalar_tac
            obtain ⟨idx1, hadd_eq, hidx1_val⟩ := WP.spec_imp_exists hadd_spec
            have hbody : validate_eras_loop.body eras prev_cap prev_eq idx =
                ok (cont (era.ending_total_capital, era.ending_common_equity, idx1)) := by
              unfold validate_eras_loop.body
              by_cases hpc0 : prev_cap = 0#u128
              · have hec_ne : era.ending_total_capital ≠ 0#u128 := fun h => hcap0 ⟨hpc0, h⟩
                by_cases hpe0 : prev_eq = 0#u128
                · have hee_ne : era.ending_common_equity ≠ 0#u128 := fun h => heqz ⟨hpe0, h⟩
                  simp only [hlt_u, ↓reduceIte, hget_eq, bind_tc_ok, if_neg hy0, if_neg heqgt,
                    if_pos hpc0, if_neg hec_ne, if_pos hpe0, if_neg hee_ne, hadd_eq]
                · simp only [hlt_u, ↓reduceIte, hget_eq, bind_tc_ok, if_neg hy0, if_neg heqgt,
                    if_pos hpc0, if_neg hec_ne, if_neg hpe0, hadd_eq]
              · by_cases hpe0 : prev_eq = 0#u128
                · have hee_ne : era.ending_common_equity ≠ 0#u128 := fun h => heqz ⟨hpe0, h⟩
                  simp only [hlt_u, ↓reduceIte, hget_eq, bind_tc_ok, if_neg hy0, if_neg heqgt,
                    if_neg hpc0, if_pos hpe0, if_neg hee_ne, hadd_eq]
                · simp only [hlt_u, ↓reduceIte, hget_eq, bind_tc_ok, if_neg hy0, if_neg heqgt,
                    if_neg hpc0, if_neg hpe0, hadd_eq]
            rw [lrc_loop_unfold_cont hbody]
            have hnext_cap : era.ending_total_capital.val =
                lrc_prev_cap init_cap eras.val idx1.val := by
              rw [hidx1_val, lrc_prev_cap_succ init_cap eras.val idx.val hidx_lt, ← hera_eq]
            have hnext_eq : era.ending_common_equity.val =
                lrc_prev_eq init_eq eras.val idx1.val := by
              rw [hidx1_val, lrc_prev_eq_succ init_eq eras.val idx.val hidx_lt, ← hera_eq]
            have hnext_prev : ∀ (k : ℕ) (hk : k < idx1.val) (hkl : k < eras.val.length),
                lrc_era_valid init_cap init_eq eras.val k hkl := by
              intro k hk hkl
              by_cases hkl' : k < idx.val
              · exact hprev k hkl' hkl
              · have hkeq : k = idx.val := by omega
                subst hkeq
                exact ⟨hy_pos, heq_le, hcap_pos, heq_pos⟩
            exact ih era.ending_total_capital era.ending_common_equity idx1
              (by omega) hnext_cap hnext_eq hnext_prev

private theorem lrc_validate_eras_spec
    (input : KernelLongRangeCapitalInput) (eras : Slice KernelCapitalEraSpec) :
    validate_eras input eras ⦃ res =>
      match res with
      | .Ok () => lrc_all_eras_valid input eras.val
      | .Err .EmptyEras => eras.val.length = 0
      | .Err .TooManyEras => 16 < eras.val.length
      | .Err .InitialCommonEquityExceedsTotalCapital =>
          1 ≤ eras.val.length ∧ eras.val.length ≤ 16 ∧
          input.initial_total_capital.val < input.initial_common_equity.val
      | .Err (.ZeroEraYears idx) =>
          1 ≤ eras.val.length ∧ eras.val.length ≤ 16 ∧
          input.initial_common_equity.val ≤ input.initial_total_capital.val ∧
          ∃ (h : idx.val < eras.val.length),
            (∀ (k : ℕ) (hk : k < idx.val),
              lrc_era_valid input.initial_total_capital.val input.initial_common_equity.val
                eras.val k (lt_trans hk h)) ∧
            (eras.val[idx.val]'h).years.val = 0
      | .Err (.CommonEquityExceedsTotalCapital idx) =>
          1 ≤ eras.val.length ∧ eras.val.length ≤ 16 ∧
          input.initial_common_equity.val ≤ input.initial_total_capital.val ∧
          ∃ (h : idx.val < eras.val.length),
            (∀ (k : ℕ) (hk : k < idx.val),
              lrc_era_valid input.initial_total_capital.val input.initial_common_equity.val
                eras.val k (lt_trans hk h)) ∧
            0 < (eras.val[idx.val]'h).years.val ∧
            (eras.val[idx.val]'h).ending_total_capital.val <
              (eras.val[idx.val]'h).ending_common_equity.val
      | .Err (.ZeroAverageCapital idx) =>
          1 ≤ eras.val.length ∧ eras.val.length ≤ 16 ∧
          input.initial_common_equity.val ≤ input.initial_total_capital.val ∧
          ∃ (h : idx.val < eras.val.length),
            (∀ (k : ℕ) (hk : k < idx.val),
              lrc_era_valid input.initial_total_capital.val input.initial_common_equity.val
                eras.val k (lt_trans hk h)) ∧
            0 < (eras.val[idx.val]'h).years.val ∧
            (eras.val[idx.val]'h).ending_common_equity.val ≤
              (eras.val[idx.val]'h).ending_total_capital.val ∧
            lrc_prev_cap input.initial_total_capital.val eras.val idx.val +
              (eras.val[idx.val]'h).ending_total_capital.val = 0
      | .Err (.ZeroAverageCommonEquity idx) =>
          1 ≤ eras.val.length ∧ eras.val.length ≤ 16 ∧
          input.initial_common_equity.val ≤ input.initial_total_capital.val ∧
          ∃ (h : idx.val < eras.val.length),
            (∀ (k : ℕ) (hk : k < idx.val),
              lrc_era_valid input.initial_total_capital.val input.initial_common_equity.val
                eras.val k (lt_trans hk h)) ∧
            0 < (eras.val[idx.val]'h).years.val ∧
            (eras.val[idx.val]'h).ending_common_equity.val ≤
              (eras.val[idx.val]'h).ending_total_capital.val ∧
            0 < lrc_prev_cap input.initial_total_capital.val eras.val idx.val +
              (eras.val[idx.val]'h).ending_total_capital.val ∧
            lrc_prev_eq input.initial_common_equity.val eras.val idx.val +
              (eras.val[idx.val]'h).ending_common_equity.val = 0
      | .Err .Overflow => False ⦄ := by
  unfold validate_eras
  step as ⟨b, hb⟩
  split
  · rename_i hbt
    rw [WP.spec_ok]
    have h0 : eras.val.length = 0 := by
      simpa [hbt] using hb
    exact h0
  · rename_i hbf
    have hlen_lo : 1 ≤ eras.val.length := by
      have hne : eras.val.length ≠ 0 := by
        intro h0; have := hb; simp [hbf, h0] at this
      omega
    have hmax : (MAX_CAPITAL_ERAS : Std.Usize).val = 16 := by unfold MAX_CAPITAL_ERAS; decide
    split
    · rename_i hgt
      rw [WP.spec_ok]
      have hlen_eq : (Slice.len eras).val = eras.val.length := by scalar_tac
      have : (Slice.len eras).val > MAX_CAPITAL_ERAS.val := by clear * - hgt; scalar_tac
      omega
    · rename_i hle
      have hlen_hi : eras.val.length ≤ 16 := by
        have hlen_eq : (Slice.len eras).val = eras.val.length := by scalar_tac
        have : (Slice.len eras).val ≤ MAX_CAPITAL_ERAS.val := by clear * - hle; scalar_tac
        omega
      split
      · rename_i higt
        rw [WP.spec_ok]
        exact ⟨hlen_lo, hlen_hi, by clear * - higt; scalar_tac⟩
      · rename_i hile
        have hinit : input.initial_common_equity.val ≤ input.initial_total_capital.val := by
          clear * - hile; scalar_tac
        have hloop := lrc_validate_eras_loop_aux
          input.initial_total_capital.val input.initial_common_equity.val
          eras hlen_lo hlen_hi hinit
          eras.val.length input.initial_total_capital input.initial_common_equity 0#usize
          (by simp) rfl rfl (by intro k hk _; simp at hk)
        obtain ⟨res, hres_eq, hres_p⟩ := WP.spec_imp_exists hloop
        rw [hres_eq, WP.spec_ok]
        cases res with
        | Ok u =>
          cases u
          exact ⟨hlen_lo, hlen_hi, hinit, hres_p⟩
        | Err e =>
          cases e with
          | ZeroEraYears idx => exact ⟨hlen_lo, hlen_hi, hinit, hres_p⟩
          | CommonEquityExceedsTotalCapital idx => exact ⟨hlen_lo, hlen_hi, hinit, hres_p⟩
          | ZeroAverageCapital idx => exact ⟨hlen_lo, hlen_hi, hinit, hres_p⟩
          | ZeroAverageCommonEquity idx => exact ⟨hlen_lo, hlen_hi, hinit, hres_p⟩
          | _ => exact False.elim hres_p

private theorem lrc_acc_sub_u128_spec (acc : wide.SignedAcc256) (rhs : Std.U128) :
    acc_sub_u128 acc rhs ⦃ opt =>
      match opt with
      | some next => accVal next = accVal acc - (rhs.val : ℤ)
      | none => True ⦄ := by
  unfold acc_sub_u128
  step as ⟨opt, hopt⟩
  cases opt with
  | none => rw [WP.spec_ok]; trivial
  | some neg =>
    rw [WP.spec_ok]
    unfold accVal; dsimp only
    rw [hopt]; push_cast; ring

private theorem lrc_compute_era_common_and_retained_spec (era : KernelCapitalEraSpec) :
    compute_era_common_and_retained era ⦃ res =>
      match res with
      | .Ok (ce, re, td) =>
          ce.val = lrc_era_common_earnings era ∧
          re.val = lrc_era_retained_earnings era ∧
          td.val = lrc_era_cash_dist era
      | .Err .Overflow => True
      | .Err _ => False ⦄ := by
  unfold compute_era_common_and_retained
  apply lrc_bind_wp (lrc_checked_add_u128_spec era.bond_interest era.preferred_dividends)
  intro o ho; cases o with
  | none => rw [WP.spec_ok]; trivial
  | some sdist =>
    apply lrc_bind_wp (lrc_checked_add_u128_spec sdist era.cash_common_dividends)
    intro o1 ho1; cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some tdist =>
      step as ⟨o2, ho2⟩; cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some c0 =>
        apply lrc_bind_wp (lrc_acc_sub_u128_spec c0 sdist)
        intro o3 ho3; cases o3 with
        | none => rw [WP.spec_ok]; trivial
        | some c1 =>
          step as ⟨o4, ho4⟩; cases o4 with
          | none => rw [WP.spec_ok]; trivial
          | some ce =>
            apply lrc_bind_wp (lrc_acc_sub_u128_spec c1 era.cash_common_dividends)
            intro o5 ho5; cases o5 with
            | none => rw [WP.spec_ok]; trivial
            | some r1 =>
              step as ⟨o6, ho6⟩; cases o6 with
              | none => rw [WP.spec_ok]; trivial
              | some re =>
                rw [WP.spec_ok]
                rw [accVal_zero] at ho2
                unfold lrc_era_retained_earnings lrc_era_common_earnings lrc_era_cash_dist
                refine ⟨?_, ?_, ?_⟩
                · rw [ho4, ho3, ho2, ho]; push_cast; ring
                · rw [ho6, ho5, ho3, ho2, ho]; push_cast; ring
                · rw [ho1, ho]

/-- Loop invariant for `evaluate_long_range_capital_productivity_loop` after processing
    the prefix `eras.val.take idx.val`. -/
structure LrcLoopInv
    (init_cap init_eq : ℕ)
    (eras : List KernelCapitalEraSpec)
    (state : EraAccumState)
    (idx : ℕ) : Prop where
  hprev_cap : state.prev_cap.val = lrc_prev_cap init_cap eras idx
  hprev_eq : state.prev_eq.val = lrc_prev_eq init_eq eras idx
  htotal_years : state.total_years.val = lrc_sum_years (eras.take idx)
  hcap_years_2 : state.cap_years_2.val = lrc_sum_cap_years_2 init_cap (eras.take idx)
  heq_years_2 : state.eq_years_2.val = lrc_sum_eq_years_2 init_eq (eras.take idx)
  hcum_net : accVal state.cum_net_earnings = lrc_sum_net_earnings (eras.take idx)
  hcum_common : accVal state.cum_common_earnings = lrc_sum_common_earnings (eras.take idx)
  hcum_ret : accVal state.cum_retained_earnings = lrc_sum_retained_earnings (eras.take idx)
  hcum_dist : state.cum_cash_distributions.val = lrc_sum_cash_dist (eras.take idx)
  hcum_cdiv : state.cum_cash_common_dividends.val = lrc_sum_cash_common_div (eras.take idx)
  hcum_sdiv : state.cum_stock_dividends_nominal.val = lrc_sum_stock_div (eras.take idx)
  hnonempty : 0 < idx →
    (∃ (h0 : 0 < eras.length) (hl : idx - 1 < eras.length),
      state.first_era_cap_sum.val = init_cap + (eras[0]'h0).ending_total_capital.val ∧
      state.first_era_years = (eras[0]'h0).years ∧
      state.first_era_net_earnings = (eras[0]'h0).net_earnings ∧
      state.final_era_cap_sum.val =
        lrc_prev_cap init_cap eras (idx - 1) + (eras[idx - 1]'hl).ending_total_capital.val ∧
      state.final_era_years = (eras[idx - 1]'hl).years ∧
      state.final_era_net_earnings = (eras[idx - 1]'hl).net_earnings ∧
      LrcReducedI128 state.first_era_roc
        (2 * (eras[0]'h0).net_earnings.val)
        ((eras[0]'h0).years.val * (init_cap + (eras[0]'h0).ending_total_capital.val)) ∧
      LrcReducedI128 state.final_era_roc
        (2 * (eras[idx - 1]'hl).net_earnings.val)
        ((eras[idx - 1]'hl).years.val *
          (lrc_prev_cap init_cap eras (idx - 1) + (eras[idx - 1]'hl).ending_total_capital.val))) ∧
    (0 < state.min_era_roc.den.val ∧
      Nat.Coprime state.min_era_roc.num.val.natAbs state.min_era_roc.den.val) ∧
    (0 < state.max_era_roc.den.val ∧
      Nat.Coprime state.max_era_roc.num.val.natAbs state.max_era_roc.den.val) ∧
    (0 < state.min_era_roe.den.val ∧
      Nat.Coprime state.min_era_roe.num.val.natAbs state.min_era_roe.den.val) ∧
    (0 < state.max_era_roe.den.val ∧
      Nat.Coprime state.max_era_roe.num.val.natAbs state.max_era_roe.den.val) ∧
    (∀ (k : ℕ) (_ : k < idx) (hkl : k < eras.length),
      state.min_era_roc.num.val *
        (((eras[k]'hkl).years.val *
          (lrc_prev_cap init_cap eras k + (eras[k]'hkl).ending_total_capital.val) : ℕ) : ℤ) ≤
      (2 * (eras[k]'hkl).net_earnings.val) * (state.min_era_roc.den.val : ℤ)) ∧
    (∀ (k : ℕ) (_ : k < idx) (hkl : k < eras.length),
      (2 * (eras[k]'hkl).net_earnings.val) * (state.max_era_roc.den.val : ℤ) ≤
      state.max_era_roc.num.val *
        (((eras[k]'hkl).years.val *
          (lrc_prev_cap init_cap eras k + (eras[k]'hkl).ending_total_capital.val) : ℕ) : ℤ)) ∧
    (∃ (k : ℕ) (_ : k < idx) (hkl : k < eras.length),
      LrcReducedI128 state.min_era_roc
        (2 * (eras[k]'hkl).net_earnings.val)
        ((eras[k]'hkl).years.val *
          (lrc_prev_cap init_cap eras k + (eras[k]'hkl).ending_total_capital.val))) ∧
    (∃ (k : ℕ) (_ : k < idx) (hkl : k < eras.length),
      LrcReducedI128 state.max_era_roc
        (2 * (eras[k]'hkl).net_earnings.val)
        ((eras[k]'hkl).years.val *
          (lrc_prev_cap init_cap eras k + (eras[k]'hkl).ending_total_capital.val))) ∧
    (∀ (k : ℕ) (_ : k < idx) (hkl : k < eras.length),
      state.min_era_roe.num.val *
        (((eras[k]'hkl).years.val *
          (lrc_prev_eq init_eq eras k + (eras[k]'hkl).ending_common_equity.val) : ℕ) : ℤ) ≤
      (2 * lrc_era_common_earnings (eras[k]'hkl)) * (state.min_era_roe.den.val : ℤ)) ∧
    (∀ (k : ℕ) (_ : k < idx) (hkl : k < eras.length),
      (2 * lrc_era_common_earnings (eras[k]'hkl)) * (state.max_era_roe.den.val : ℤ) ≤
      state.max_era_roe.num.val *
        (((eras[k]'hkl).years.val *
          (lrc_prev_eq init_eq eras k + (eras[k]'hkl).ending_common_equity.val) : ℕ) : ℤ)) ∧
    (∃ (k : ℕ) (_ : k < idx) (hkl : k < eras.length),
      LrcReducedI128 state.min_era_roe
        (2 * lrc_era_common_earnings (eras[k]'hkl))
        ((eras[k]'hkl).years.val *
          (lrc_prev_eq init_eq eras k + (eras[k]'hkl).ending_common_equity.val))) ∧
    (∃ (k : ℕ) (_ : k < idx) (hkl : k < eras.length),
      LrcReducedI128 state.max_era_roe
        (2 * lrc_era_common_earnings (eras[k]'hkl))
        ((eras[k]'hkl).years.val *
          (lrc_prev_eq init_eq eras k + (eras[k]'hkl).ending_common_equity.val)))

private theorem lrc_cross_le_trans {a b : ℤ} {c d : ℕ} {x : ℤ} {y : ℕ}
    (hc : 0 < c) (hd : 0 < d)
    (h1 : a * (d : ℤ) ≤ b * (c : ℤ))
    (h2 : b * (y : ℤ) ≤ x * (d : ℤ)) :
    a * (y : ℤ) ≤ x * (c : ℤ) := by
  have hdz : (0 : ℤ) < (d : ℤ) := by omega
  have hcz : (0 : ℤ) < (c : ℤ) := by omega
  have hyz : (0 : ℤ) ≤ (y : ℤ) := Int.natCast_nonneg y
  nlinarith

private theorem lrc_cross_ge_trans {a b : ℤ} {c d : ℕ} {x : ℤ} {y : ℕ}
    (hc : 0 < c) (hd : 0 < d)
    (h1 : x * (c : ℤ) ≤ a * (y : ℤ))
    (h2 : a * (d : ℤ) ≤ b * (c : ℤ)) :
    x * (d : ℤ) ≤ b * (y : ℤ) := by
  have hdz : (0 : ℤ) < (d : ℤ) := by omega
  have hcz : (0 : ℤ) < (c : ℤ) := by omega
  have hyz : (0 : ℤ) ≤ (y : ℤ) := Int.natCast_nonneg y
  nlinarith

private theorem lrc_update_min_wp
    (num_of : ∀ k, k < n → ℤ) (den_of : ∀ k, k < n → ℕ)
    (v cur : subsidiary_earnings.RationalI128) (idx : ℕ) (hidx : idx < n)
    (hv : LrcReducedI128 v (num_of idx hidx) (den_of idx hidx))
    (hcur_d : 0 < cur.den.val) (hcur_c : Nat.Coprime cur.num.val.natAbs cur.den.val)
    (hcur_le : ∀ (k : ℕ) (_ : k < idx) (hkl : k < n),
      cur.num.val * (den_of k hkl : ℤ) ≤ num_of k hkl * (cur.den.val : ℤ))
    (hcur_att : ∃ (k : ℕ) (_ : k < idx) (hkl : k < n),
      LrcReducedI128 cur (num_of k hkl) (den_of k hkl)) :
    (do
      let ro ← cmp_rational_i128 v cur
      match ro with
      | .Less => ok v
      | .Equal => ok cur
      | .Greater => ok cur) ⦃ r =>
      (0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val) ∧
      (∀ (k : ℕ) (_ : k < idx + 1) (hkl : k < n),
        r.num.val * (den_of k hkl : ℤ) ≤ num_of k hkl * (r.den.val : ℤ)) ∧
      (∃ (k : ℕ) (_ : k < idx + 1) (hkl : k < n),
        LrcReducedI128 r (num_of k hkl) (den_of k hkl)) ⦄ := by
  apply lrc_bind_wp (lrc_cmp_rational_i128_spec v cur hv.2.1 hcur_d)
  intro ro ⟨hlt, heq, hgt⟩
  cases ro with
  | Less =>
    have hlt' := hlt.mp rfl
    rw [WP.spec_ok]
    refine ⟨⟨hv.2.1, hv.2.2.1⟩, ?_, ⟨idx, by omega, hidx, hv⟩⟩
    intro k hk hkl
    by_cases hki : k < idx
    · exact lrc_cross_le_trans hv.2.1 hcur_d (le_of_lt hlt') (hcur_le k hki hkl)
    · have hk_eq : k = idx := by omega
      subst hk_eq; exact le_of_eq hv.2.2.2
  | Equal =>
    have heq' := heq.mp rfl
    rw [WP.spec_ok]
    refine ⟨⟨hcur_d, hcur_c⟩, ?_, ?_⟩
    · intro k hk hkl
      by_cases hki : k < idx
      · exact hcur_le k hki hkl
      · have hk_eq : k = idx := by omega
        subst hk_eq
        exact lrc_cross_le_trans hcur_d hv.2.1 (le_of_eq heq'.symm) (le_of_eq hv.2.2.2)
    · rcases hcur_att with ⟨k, hk, hkl, hr⟩
      exact ⟨k, by omega, hkl, hr⟩
  | Greater =>
    have hgt' := hgt.mp rfl
    rw [WP.spec_ok]
    refine ⟨⟨hcur_d, hcur_c⟩, ?_, ?_⟩
    · intro k hk hkl
      by_cases hki : k < idx
      · exact hcur_le k hki hkl
      · have hk_eq : k = idx := by omega
        subst hk_eq
        exact lrc_cross_le_trans hcur_d hv.2.1 (le_of_lt hgt') (le_of_eq hv.2.2.2)
    · rcases hcur_att with ⟨k, hk, hkl, hr⟩
      exact ⟨k, by omega, hkl, hr⟩

private theorem lrc_update_max_wp
    (num_of : ∀ k, k < n → ℤ) (den_of : ∀ k, k < n → ℕ)
    (v cur : subsidiary_earnings.RationalI128) (idx : ℕ) (hidx : idx < n)
    (hv : LrcReducedI128 v (num_of idx hidx) (den_of idx hidx))
    (hcur_d : 0 < cur.den.val) (hcur_c : Nat.Coprime cur.num.val.natAbs cur.den.val)
    (hcur_ge : ∀ (k : ℕ) (_ : k < idx) (hkl : k < n),
      num_of k hkl * (cur.den.val : ℤ) ≤ cur.num.val * (den_of k hkl : ℤ))
    (hcur_att : ∃ (k : ℕ) (_ : k < idx) (hkl : k < n),
      LrcReducedI128 cur (num_of k hkl) (den_of k hkl)) :
    (do
      let ro ← cmp_rational_i128 v cur
      match ro with
      | .Less => ok cur
      | .Equal => ok cur
      | .Greater => ok v) ⦃ r =>
      (0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val) ∧
      (∀ (k : ℕ) (_ : k < idx + 1) (hkl : k < n),
        num_of k hkl * (r.den.val : ℤ) ≤ r.num.val * (den_of k hkl : ℤ)) ∧
      (∃ (k : ℕ) (_ : k < idx + 1) (hkl : k < n),
        LrcReducedI128 r (num_of k hkl) (den_of k hkl)) ⦄ := by
  apply lrc_bind_wp (lrc_cmp_rational_i128_spec v cur hv.2.1 hcur_d)
  intro ro ⟨hlt, heq, hgt⟩
  cases ro with
  | Less =>
    have hlt' := hlt.mp rfl
    rw [WP.spec_ok]
    refine ⟨⟨hcur_d, hcur_c⟩, ?_, ?_⟩
    · intro k hk hkl
      by_cases hki : k < idx
      · exact hcur_ge k hki hkl
      · have hk_eq : k = idx := by omega
        subst hk_eq
        exact lrc_cross_ge_trans hv.2.1 hcur_d (le_of_eq hv.2.2.2.symm) (le_of_lt hlt')
    · rcases hcur_att with ⟨k, hk, hkl, hr⟩
      exact ⟨k, by omega, hkl, hr⟩
  | Equal =>
    have heq' := heq.mp rfl
    rw [WP.spec_ok]
    refine ⟨⟨hcur_d, hcur_c⟩, ?_, ?_⟩
    · intro k hk hkl
      by_cases hki : k < idx
      · exact hcur_ge k hki hkl
      · have hk_eq : k = idx := by omega
        subst hk_eq
        exact lrc_cross_ge_trans hv.2.1 hcur_d (le_of_eq hv.2.2.2.symm) (le_of_eq heq')
    · rcases hcur_att with ⟨k, hk, hkl, hr⟩
      exact ⟨k, by omega, hkl, hr⟩
  | Greater =>
    have hgt' := hgt.mp rfl
    rw [WP.spec_ok]
    refine ⟨⟨hv.2.1, hv.2.2.1⟩, ?_, ⟨idx, by omega, hidx, hv⟩⟩
    intro k hk hkl
    by_cases hki : k < idx
    · exact lrc_cross_ge_trans hcur_d hv.2.1 (hcur_ge k hki hkl) (le_of_lt hgt')
    · have hk_eq : k = idx := by omega
      subst hk_eq; exact le_of_eq hv.2.2.2.symm

private theorem lrc_step_era_state_spec
    (init_cap init_eq : ℕ) (eras : List KernelCapitalEraSpec)
    (state : EraAccumState) (idx : ℕ) (hidx : idx < eras.length)
    (hinv : LrcLoopInv init_cap init_eq eras state idx) :
    step_era_state state (eras[idx]'hidx) (decide (idx = 0)) ⦃ res =>
      match res with
      | .Ok s => LrcLoopInv init_cap init_eq eras s (idx + 1)
      | .Err .Overflow => True
      | .Err _ => False ⦄ := by
  set era := eras[idx]'hidx with hera_def
  unfold step_era_state
  apply lrc_bind_wp (lrc_checked_add_u128_spec state.prev_cap era.ending_total_capital)
  intro o ho; cases o with
  | none => rw [WP.spec_ok]; trivial
  | some cap_sum =>
    apply lrc_bind_wp (lrc_checked_add_u128_spec state.prev_eq era.ending_common_equity)
    intro o1 ho1; cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some eq_sum =>
      apply lrc_bind_wp (lrc_checked_mul_u128_spec era.years cap_sum)
      intro o2 ho2; cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some era_cap_years_2 =>
        apply lrc_bind_wp (lrc_checked_mul_u128_spec era.years eq_sum)
        intro o3 ho3; cases o3 with
        | none => rw [WP.spec_ok]; trivial
        | some era_eq_years_2 =>
          apply lrc_bind_wp (lrc_checked_add_u128_spec state.total_years era.years)
          intro o4 ho4; cases o4 with
          | none => rw [WP.spec_ok]; trivial
          | some total_years =>
            apply lrc_bind_wp (lrc_checked_add_u128_spec state.cap_years_2 era_cap_years_2)
            intro o5 ho5; cases o5 with
            | none => rw [WP.spec_ok]; trivial
            | some cap_years_2 =>
              apply lrc_bind_wp (lrc_checked_add_u128_spec state.eq_years_2 era_eq_years_2)
              intro o6 ho6; cases o6 with
              | none => rw [WP.spec_ok]; trivial
              | some eq_years_2 =>
                apply lrc_bind_wp (lrc_compute_era_common_and_retained_spec era)
                intro r hr; cases r with
                | Err e =>
                  rw [WP.spec_ok]
                  cases e <;> exact hr
                | Ok v =>
                  rcases v with ⟨ce, re, td⟩
                  rcases hr with ⟨hce, hre, htd⟩
                  step as ⟨o7, ho7⟩; cases o7 with
                  | none => rw [WP.spec_ok]; trivial
                  | some cum_net =>
                    step as ⟨o8, ho8⟩; cases o8 with
                    | none => rw [WP.spec_ok]; trivial
                    | some cum_common =>
                      step as ⟨o9, ho9⟩; cases o9 with
                      | none => rw [WP.spec_ok]; trivial
                      | some cum_ret =>
                        apply lrc_bind_wp
                          (lrc_checked_add_u128_spec state.cum_cash_distributions td)
                        intro o10 ho10; cases o10 with
                        | none => rw [WP.spec_ok]; trivial
                        | some cum_dist =>
                          apply lrc_bind_wp
                            (lrc_checked_add_u128_spec state.cum_cash_common_dividends
                              era.cash_common_dividends)
                          intro o11 ho11; cases o11 with
                          | none => rw [WP.spec_ok]; trivial
                          | some cum_cdiv =>
                            apply lrc_bind_wp
                              (lrc_checked_add_u128_spec state.cum_stock_dividends_nominal
                                era.stock_dividends_nominal)
                            intro o12 ho12; cases o12 with
                            | none => rw [WP.spec_ok]; trivial
                            | some cum_sdiv =>
                              apply lrc_bind_wp
                                (lrc_reduce_double_signed_spec era.net_earnings era_cap_years_2)
                              intro r1 hr1; cases r1 with
                              | Err e =>
                                rw [WP.spec_ok]; cases e <;> exact hr1
                              | Ok v1 =>
                                apply lrc_bind_wp
                                  (lrc_reduce_double_signed_spec ce era_eq_years_2)
                                intro r2 hr2; cases r2 with
                                | Err e =>
                                  rw [WP.spec_ok]; cases e <;> exact hr2
                                | Ok v2 =>
                                  have hcs_val : cap_sum.val =
                                      lrc_prev_cap init_cap eras idx +
                                        era.ending_total_capital.val := by
                                    rw [ho, hinv.hprev_cap]
                                  have hes_val : eq_sum.val =
                                      lrc_prev_eq init_eq eras idx +
                                        era.ending_common_equity.val := by
                                    rw [ho1, hinv.hprev_eq]
                                  have hecy_val : era_cap_years_2.val =
                                      era.years.val *
                                        (lrc_prev_cap init_cap eras idx +
                                          era.ending_total_capital.val) := by
                                    rw [ho2, hcs_val]
                                  have heey_val : era_eq_years_2.val =
                                      era.years.val *
                                        (lrc_prev_eq init_eq eras idx +
                                          era.ending_common_equity.val) := by
                                    rw [ho3, hes_val]
                                  have hv1 : LrcReducedI128 v1 (2 * era.net_earnings.val)
                                      (era.years.val *
                                        (lrc_prev_cap init_cap eras idx +
                                          era.ending_total_capital.val)) := by
                                    rw [← hecy_val]; exact hr1
                                  have hv2 : LrcReducedI128 v2 (2 * lrc_era_common_earnings era)
                                      (era.years.val *
                                        (lrc_prev_eq init_eq eras idx +
                                          era.ending_common_equity.val)) := by
                                    rw [← heey_val, ← hce]; exact hr2
                                  have htake_eq : eras.take (idx + 1) =
                                      eras.take idx ++ [era] := by
                                    rw [List.take_succ_eq_append_getElem hidx]
                                  have hpc_next : era.ending_total_capital.val =
                                      lrc_prev_cap init_cap eras (idx + 1) := by
                                    rw [lrc_prev_cap_succ init_cap eras idx hidx]
                                  have hpe_next : era.ending_common_equity.val =
                                      lrc_prev_eq init_eq eras (idx + 1) := by
                                    rw [lrc_prev_eq_succ init_eq eras idx hidx]
                                  have hty_next : total_years.val =
                                      lrc_sum_years (eras.take (idx + 1)) := by
                                    rw [htake_eq, lrc_sum_years_append, ho4, hinv.htotal_years]
                                    simp [lrc_sum_years]
                                  have hcy_next : cap_years_2.val =
                                      lrc_sum_cap_years_2 init_cap (eras.take (idx + 1)) := by
                                    rw [htake_eq, lrc_sum_cap_years_2_append, ho5, hinv.hcap_years_2]
                                    simp only [lrc_sum_cap_years_2, Nat.add_zero]
                                    rw [hecy_val]; rfl
                                  have hey_next : eq_years_2.val =
                                      lrc_sum_eq_years_2 init_eq (eras.take (idx + 1)) := by
                                    rw [htake_eq, lrc_sum_eq_years_2_append, ho6, hinv.heq_years_2]
                                    simp only [lrc_sum_eq_years_2, Nat.add_zero]
                                    rw [heey_val]; rfl
                                  have hcn_next : accVal cum_net =
                                      lrc_sum_net_earnings (eras.take (idx + 1)) := by
                                    rw [htake_eq, lrc_sum_net_append, ho7, hinv.hcum_net]
                                    simp [lrc_sum_net_earnings]
                                  have hcc_next : accVal cum_common =
                                      lrc_sum_common_earnings (eras.take (idx + 1)) := by
                                    rw [htake_eq, lrc_sum_common_append, ho8, hinv.hcum_common, hce]
                                    simp [lrc_sum_common_earnings]
                                  have hcr_next : accVal cum_ret =
                                      lrc_sum_retained_earnings (eras.take (idx + 1)) := by
                                    rw [htake_eq, lrc_sum_retained_append, ho9, hinv.hcum_ret, hre]
                                    simp [lrc_sum_retained_earnings]
                                  have hcd_next : cum_dist.val =
                                      lrc_sum_cash_dist (eras.take (idx + 1)) := by
                                    rw [htake_eq, lrc_sum_cash_dist_append, ho10, hinv.hcum_dist, htd]
                                    simp [lrc_sum_cash_dist]
                                  have hccd_next : cum_cdiv.val =
                                      lrc_sum_cash_common_div (eras.take (idx + 1)) := by
                                    rw [htake_eq, lrc_sum_cash_common_div_append, ho11, hinv.hcum_cdiv]
                                    simp [lrc_sum_cash_common_div]
                                  have hcsd_next : cum_sdiv.val =
                                      lrc_sum_stock_div (eras.take (idx + 1)) := by
                                    rw [htake_eq, lrc_sum_stock_div_append, ho12, hinv.hcum_sdiv]
                                    simp [lrc_sum_stock_div]
                                  by_cases hidx0 : idx = 0
                                  · simp only [hidx0, decide_true, ↓reduceIte, WP.spec_ok]
                                    subst hidx0
                                    refine ⟨hpc_next, hpe_next, hty_next, hcy_next, hey_next,
                                      hcn_next, hcc_next, hcr_next, hcd_next, hccd_next, hcsd_next,
                                      ?_⟩
                                    intro _
                                    refine ⟨⟨hidx, hidx, hcs_val, rfl, rfl, hcs_val, rfl, rfl,
                                      hv1, hv1⟩,
                                      ⟨hv1.2.1, hv1.2.2.1⟩, ⟨hv1.2.1, hv1.2.2.1⟩,
                                      ⟨hv2.2.1, hv2.2.2.1⟩, ⟨hv2.2.1, hv2.2.2.1⟩,
                                      ?_, ?_, ⟨0, by omega, hidx, hv1⟩, ⟨0, by omega, hidx, hv1⟩,
                                      ?_, ?_, ⟨0, by omega, hidx, hv2⟩, ⟨0, by omega, hidx, hv2⟩⟩
                                    · intro k hk hkl
                                      have hk0 : k = 0 := by omega
                                      subst hk0; exact le_of_eq hv1.2.2.2
                                    · intro k hk hkl
                                      have hk0 : k = 0 := by omega
                                      subst hk0; exact le_of_eq hv1.2.2.2.symm
                                    · intro k hk hkl
                                      have hk0 : k = 0 := by omega
                                      subst hk0; exact le_of_eq hv2.2.2.2
                                    · intro k hk hkl
                                      have hk0 : k = 0 := by omega
                                      subst hk0; exact le_of_eq hv2.2.2.2.symm
                                  · simp only [hidx0, decide_false, Bool.false_eq_true, ↓reduceIte]
                                    have hidx_pos : 0 < idx := by omega
                                    rcases hinv.hnonempty hidx_pos with
                                      ⟨⟨h0, _, hf_cs, hf_yr, hf_ne, _, _, _, hf_roc, _⟩,
                                       ⟨hmin_roc_d, hmin_roc_c⟩, ⟨hmax_roc_d, hmax_roc_c⟩,
                                       ⟨hmin_roe_d, hmin_roe_c⟩, ⟨hmax_roe_d, hmax_roe_c⟩,
                                       hmin_roc_le, hmax_roc_ge, hmin_roc_att, hmax_roc_att,
                                       hmin_roe_le, hmax_roe_ge, hmin_roe_att, hmax_roe_att⟩
                                    have hmin_cap_wp := lrc_update_min_wp
                                      (fun k hkl => 2 * (eras[k]'hkl).net_earnings.val)
                                      (fun k hkl => (eras[k]'hkl).years.val *
                                        (lrc_prev_cap init_cap eras k +
                                          (eras[k]'hkl).ending_total_capital.val))
                                      v1 state.min_era_roc idx hidx hv1
                                      hmin_roc_d hmin_roc_c hmin_roc_le hmin_roc_att
                                    have hmax_cap_wp := lrc_update_max_wp
                                      (fun k hkl => 2 * (eras[k]'hkl).net_earnings.val)
                                      (fun k hkl => (eras[k]'hkl).years.val *
                                        (lrc_prev_cap init_cap eras k +
                                          (eras[k]'hkl).ending_total_capital.val))
                                      v1 state.max_era_roc idx hidx hv1
                                      hmax_roc_d hmax_roc_c hmax_roc_ge hmax_roc_att
                                    have hmin_eq_wp := lrc_update_min_wp
                                      (fun k hkl => 2 * lrc_era_common_earnings (eras[k]'hkl))
                                      (fun k hkl => (eras[k]'hkl).years.val *
                                        (lrc_prev_eq init_eq eras k +
                                          (eras[k]'hkl).ending_common_equity.val))
                                      v2 state.min_era_roe idx hidx hv2
                                      hmin_roe_d hmin_roe_c hmin_roe_le hmin_roe_att
                                    rw [← bind_assoc]
                                    apply lrc_bind_wp hmin_cap_wp
                                    intro next_min_cap ⟨hnmc_red, hnmc_le, hnmc_att⟩
                                    rw [← bind_assoc]
                                    apply lrc_bind_wp hmax_cap_wp
                                    intro next_max_cap ⟨hnxc_red, hnxc_ge, hnxc_att⟩
                                    rw [← bind_assoc]
                                    apply lrc_bind_wp hmin_eq_wp
                                    intro next_min_eq ⟨hnme_red, hnme_le, hnme_att⟩
                                    apply lrc_bind_wp (lrc_cmp_rational_i128_spec v2 state.max_era_roe
                                      hv2.2.1 hmax_roe_d)
                                    intro ro3 ⟨hlt3, heq3, hgt3⟩
                                    cases ro3 with
                                    | Less =>
                                      have hlt3' := hlt3.mp rfl
                                      rw [WP.spec_ok]
                                      refine ⟨hpc_next, hpe_next, hty_next, hcy_next, hey_next,
                                        hcn_next, hcc_next, hcr_next, hcd_next, hccd_next, hcsd_next,
                                        ?_⟩
                                      intro _
                                      refine ⟨⟨h0, hidx, hf_cs, hf_yr, hf_ne,
                                        hcs_val, rfl, rfl, hf_roc, hv1⟩,
                                        hnmc_red, hnxc_red, hnme_red, ⟨hmax_roe_d, hmax_roe_c⟩,
                                        hnmc_le, hnxc_ge, hnmc_att, hnxc_att,
                                        hnme_le, ?_, hnme_att, ?_⟩
                                      · intro k hk hkl
                                        by_cases hki : k < idx
                                        · exact hmax_roe_ge k hki hkl
                                        · have hk_eq : k = idx := by omega
                                          subst hk_eq
                                          exact lrc_cross_ge_trans hv2.2.1 hmax_roe_d
                                            (le_of_eq hv2.2.2.2.symm) (le_of_lt hlt3')
                                      · rcases hmax_roe_att with ⟨k, hk, hkl, hr⟩
                                        exact ⟨k, by omega, hkl, hr⟩
                                    | Equal =>
                                      have heq3' := heq3.mp rfl
                                      rw [WP.spec_ok]
                                      refine ⟨hpc_next, hpe_next, hty_next, hcy_next, hey_next,
                                        hcn_next, hcc_next, hcr_next, hcd_next, hccd_next, hcsd_next,
                                        ?_⟩
                                      intro _
                                      refine ⟨⟨h0, hidx, hf_cs, hf_yr, hf_ne,
                                        hcs_val, rfl, rfl, hf_roc, hv1⟩,
                                        hnmc_red, hnxc_red, hnme_red, ⟨hmax_roe_d, hmax_roe_c⟩,
                                        hnmc_le, hnxc_ge, hnmc_att, hnxc_att,
                                        hnme_le, ?_, hnme_att, ?_⟩
                                      · intro k hk hkl
                                        by_cases hki : k < idx
                                        · exact hmax_roe_ge k hki hkl
                                        · have hk_eq : k = idx := by omega
                                          subst hk_eq
                                          exact lrc_cross_ge_trans hv2.2.1 hmax_roe_d
                                            (le_of_eq hv2.2.2.2.symm) (le_of_eq heq3')
                                      · rcases hmax_roe_att with ⟨k, hk, hkl, hr⟩
                                        exact ⟨k, by omega, hkl, hr⟩
                                    | Greater =>
                                      have hgt3' := hgt3.mp rfl
                                      rw [WP.spec_ok]
                                      refine ⟨hpc_next, hpe_next, hty_next, hcy_next, hey_next,
                                        hcn_next, hcc_next, hcr_next, hcd_next, hccd_next, hcsd_next,
                                        ?_⟩
                                      intro _
                                      refine ⟨⟨h0, hidx, hf_cs, hf_yr, hf_ne,
                                        hcs_val, rfl, rfl, hf_roc, hv1⟩,
                                        hnmc_red, hnxc_red, hnme_red, ⟨hv2.2.1, hv2.2.2.1⟩,
                                        hnmc_le, hnxc_ge, hnmc_att, hnxc_att,
                                        hnme_le, ?_, hnme_att, ⟨idx, by omega, hidx, hv2⟩⟩
                                      intro k hk hkl
                                      by_cases hki : k < idx
                                      · exact lrc_cross_ge_trans hmax_roe_d hv2.2.1
                                          (hmax_roe_ge k hki hkl) (le_of_lt hgt3')
                                      · have hk_eq : k = idx := by omega
                                        subst hk_eq; exact le_of_eq hv2.2.2.2.symm

private theorem lrc_compute_incremental_return_spec
    (first_cs first_yr : Std.U128) (first_earn : Std.I128)
    (final_cs final_yr : Std.U128) (final_earn : Std.I128)
    (_ : 0 < first_yr.val) (_ : 0 < final_yr.val) :
    compute_incremental_return first_cs first_yr first_earn final_cs final_yr final_earn ⦃ res =>
      match res with
      | .Ok (opt_r, destr) =>
          (final_cs.val ≤ first_cs.val → opt_r = none ∧ destr = false) ∧
          (first_cs.val < final_cs.val →
            ∃ r, opt_r = some r ∧
              LrcReducedI128 r
                (2 * (final_earn.val * (first_yr.val : ℤ) -
                  first_earn.val * (final_yr.val : ℤ)))
                (first_yr.val * final_yr.val * (final_cs.val - first_cs.val)) ∧
              (destr = true ↔
                final_earn.val * (first_yr.val : ℤ) ≤
                  first_earn.val * (final_yr.val : ℤ)))
      | .Err .Overflow => True
      | .Err _ => False ⦄ := by
  unfold compute_incremental_return
  by_cases hle : final_cs ≤ first_cs
  · simp only [hle, ↓reduceIte, WP.spec_ok]
    have hle' : final_cs.val ≤ first_cs.val := by clear * - hle; scalar_tac
    exact ⟨fun _ => ⟨trivial, trivial⟩, fun hlt => (by omega)⟩
  · simp only [hle, ↓reduceIte]
    have hlt' : first_cs.val < final_cs.val := by clear * - hle; scalar_tac
    step as ⟨delta_cs, hdelta⟩
    apply lrc_bind_wp (lrc_checked_mul_u128_spec first_yr final_yr)
    intro o ho; cases o with
    | none => rw [WP.spec_ok]; trivial
    | some years_prod =>
      apply lrc_bind_wp (lrc_checked_mul_u128_spec years_prod delta_cs)
      intro o1 ho1; cases o1 with
      | none => rw [WP.spec_ok]; trivial
      | some den =>
        have hden_eq : den.val = first_yr.val * final_yr.val * (final_cs.val - first_cs.val) := by
          rw [ho1, ho, hdelta]
        step as ⟨final_mag, hfinal_mag⟩
        step as ⟨first_mag, hfirst_mag⟩
        step as ⟨final_term, hfinal_term⟩
        step as ⟨first_term, hfirst_term⟩
        have hft_val : u256Val final_term = final_earn.val.natAbs * first_yr.val := by
          unfold u256Val; rw [hfinal_term, hfinal_mag]
        have hst_val : u256Val first_term = first_earn.val.natAbs * final_yr.val := by
          unfold u256Val; rw [hfirst_term, hfirst_mag]
        have hp0_wp :
            (if final_earn < 0#i128
             then do let u ← u256_zero; ok (u, final_term)
             else do let u ← u256_zero; ok (final_term, u)) ⦃ p =>
              (u256Val p.1 : ℤ) - (u256Val p.2 : ℤ) =
                final_earn.val * (first_yr.val : ℤ) ⦄ := by
          split
          · rename_i hneg
            have hneg' : final_earn.val < 0 := by clear * - hneg; scalar_tac
            apply lrc_bind_wp lrc_u256_zero_spec; intro z hz
            rw [WP.spec_ok]; dsimp only
            rw [hz, hft_val]; push_cast; rw [abs_of_neg hneg']; ring
          · rename_i hnn
            have hnn' : 0 ≤ final_earn.val := by clear * - hnn; scalar_tac
            apply lrc_bind_wp lrc_u256_zero_spec; intro z hz
            rw [WP.spec_ok]; dsimp only
            rw [hz, hft_val]; push_cast; rw [abs_of_nonneg hnn']; ring
        apply lrc_bind_wp hp0_wp
        intro ⟨pos0, neg0⟩ hp0
        dsimp only at hp0
        split
        · rename_i hf_neg
          have hf_neg' : first_earn.val < 0 := by clear * - hf_neg; scalar_tac
          have hst_z : (u256Val first_term : ℤ) = -first_earn.val * (final_yr.val : ℤ) := by
            rw [hst_val]; push_cast; rw [abs_of_neg hf_neg']
          step as ⟨o2, ho2⟩; cases o2 with
          | none => rw [WP.spec_ok]; trivial
          | some next_pos =>
            have hdiff : (u256Val next_pos : ℤ) - (u256Val neg0 : ℤ) =
                final_earn.val * (first_yr.val : ℤ) - first_earn.val * (final_yr.val : ℤ) := by
              rw [ho2]; push_cast; linarith
            step as ⟨ro, hlt, heq, hgt⟩
            have hdestr_wp :
                (match ro with
                 | .Less => ok true
                 | .Equal => ok true
                 | .Greater => ok false) ⦃ destr =>
                  destr = true ↔
                    final_earn.val * (first_yr.val : ℤ) ≤
                      first_earn.val * (final_yr.val : ℤ) ⦄ := by
              cases ro with
              | Less =>
                have hv : u256Val next_pos < u256Val neg0 := hlt.mp rfl
                rw [WP.spec_ok]; exact ⟨fun _ => by linarith, fun _ => rfl⟩
              | Equal =>
                have hv : u256Val next_pos = u256Val neg0 := heq.mp rfl
                rw [WP.spec_ok]; exact ⟨fun _ => by linarith, fun _ => rfl⟩
              | Greater =>
                have hv : u256Val next_pos > u256Val neg0 := hgt.mp rfl
                have hvz : (u256Val neg0 : ℤ) < (u256Val next_pos : ℤ) := by exact_mod_cast hv
                rw [WP.spec_ok]; exact ⟨fun h => (by cases h), fun h => (by linarith)⟩
            apply lrc_bind_wp hdestr_wp; intro destr hdestr
            step as ⟨o3, ho3⟩; cases o3 with
            | none => rw [WP.spec_ok]; trivial
            | some pos2 =>
              step as ⟨o4, ho4⟩; cases o4 with
              | none => rw [WP.spec_ok]; trivial
              | some neg2 =>
                step as ⟨o5, ho5⟩; cases o5 with
                | none => trivial
                | some p =>
                  rcases p with ⟨num, rden⟩
                  rcases ho5 with ⟨hd_pos, hrden_pos, hcop, hcr⟩
                  refine ⟨fun h => (by omega), fun _ => ?_⟩
                  refine ⟨{ num := num, den := rden }, rfl, ?_, hdestr⟩
                  refine ⟨by rw [← hden_eq]; exact hd_pos, hrden_pos, hcop, ?_⟩
                  have h2eq : (u256Val pos2 : ℤ) - (u256Val neg2 : ℤ) =
                      2 * (final_earn.val * (first_yr.val : ℤ) -
                        first_earn.val * (final_yr.val : ℤ)) := by
                    rw [ho3, ho4]; push_cast; linarith
                  rw [← hden_eq, hcr, h2eq]
        · rename_i hf_nn
          have hf_nn' : 0 ≤ first_earn.val := by clear * - hf_nn; scalar_tac
          have hst_z : (u256Val first_term : ℤ) = first_earn.val * (final_yr.val : ℤ) := by
            rw [hst_val]; push_cast; rw [abs_of_nonneg hf_nn']
          step as ⟨o2, ho2⟩; cases o2 with
          | none => rw [WP.spec_ok]; trivial
          | some next_neg =>
            have hdiff : (u256Val pos0 : ℤ) - (u256Val next_neg : ℤ) =
                final_earn.val * (first_yr.val : ℤ) - first_earn.val * (final_yr.val : ℤ) := by
              rw [ho2]; push_cast; linarith
            step as ⟨ro, hlt, heq, hgt⟩
            have hdestr_wp :
                (match ro with
                 | .Less => ok true
                 | .Equal => ok true
                 | .Greater => ok false) ⦃ destr =>
                  destr = true ↔
                    final_earn.val * (first_yr.val : ℤ) ≤
                      first_earn.val * (final_yr.val : ℤ) ⦄ := by
              cases ro with
              | Less =>
                have hv : u256Val pos0 < u256Val next_neg := hlt.mp rfl
                rw [WP.spec_ok]; exact ⟨fun _ => by linarith, fun _ => rfl⟩
              | Equal =>
                have hv : u256Val pos0 = u256Val next_neg := heq.mp rfl
                rw [WP.spec_ok]; exact ⟨fun _ => by linarith, fun _ => rfl⟩
              | Greater =>
                have hv : u256Val pos0 > u256Val next_neg := hgt.mp rfl
                have hvz : (u256Val next_neg : ℤ) < (u256Val pos0 : ℤ) := by exact_mod_cast hv
                rw [WP.spec_ok]; exact ⟨fun h => (by cases h), fun h => (by linarith)⟩
            apply lrc_bind_wp hdestr_wp; intro destr hdestr
            step as ⟨o3, ho3⟩; cases o3 with
            | none => rw [WP.spec_ok]; trivial
            | some pos2 =>
              step as ⟨o4, ho4⟩; cases o4 with
              | none => rw [WP.spec_ok]; trivial
              | some neg2 =>
                step as ⟨o5, ho5⟩; cases o5 with
                | none => trivial
                | some p =>
                  rcases p with ⟨num, rden⟩
                  rcases ho5 with ⟨hd_pos, hrden_pos, hcop, hcr⟩
                  refine ⟨fun h => (by omega), fun _ => ?_⟩
                  refine ⟨{ num := num, den := rden }, rfl, ?_, hdestr⟩
                  refine ⟨by rw [← hden_eq]; exact hd_pos, hrden_pos, hcop, ?_⟩
                  have h2eq : (u256Val pos2 : ℤ) - (u256Val neg2 : ℤ) =
                      2 * (final_earn.val * (first_yr.val : ℤ) -
                        first_earn.val * (final_yr.val : ℤ)) := by
                    rw [ho3, ho4]; push_cast; linarith
                  rw [← hden_eq, hcr, h2eq]

private theorem lrc_eval_loop_done_wp
    (input : KernelLongRangeCapitalInput)
    (eras : Slice KernelCapitalEraSpec)
    (hvalid : lrc_all_eras_valid input eras.val)
    (state : EraAccumState)
    (hinv : LrcLoopInv input.initial_total_capital.val input.initial_common_equity.val
      eras.val state eras.val.length) :
    evaluate_long_range_capital_productivity_loop.body
      input.initial_total_capital input.initial_common_equity eras state (Slice.len eras) ⦃ cf =>
      match cf with
      | cont _ => False
      | done res =>
          match res with
          | .Ok a => LongRangeCapitalAuditSpec input eras a
          | .Err .Overflow => True
          | .Err _ => False ⦄ := by
  unfold evaluate_long_range_capital_productivity_loop.body
  have hnotlt : ¬(Slice.len eras < Slice.len eras) := by
    intro h; have : (Slice.len eras).val < (Slice.len eras).val := by scalar_tac
    omega
  simp only [hnotlt, ↓reduceIte]
  have htake_all : eras.val.take eras.val.length = eras.val := List.take_length
  have hlen_pos : 0 < eras.val.length := hvalid.1
  rcases hinv.hnonempty hlen_pos with
    ⟨⟨h0, hl, hf_cs, hf_yr, hf_ne, hl_cs, hl_yr, hl_ne, hf_roc, hl_roc⟩,
     hmin_roc_red, hmax_roc_red, hmin_roe_red, hmax_roe_red,
     hmin_roc_le, hmax_roc_ge, hmin_roc_att, hmax_roc_att,
     hmin_roe_le, hmax_roe_ge, hmin_roe_att, hmax_roe_att⟩
  step as ⟨o, ho⟩; cases o with
  | none => rw [WP.spec_ok]; trivial
  | some cum_net =>
    step as ⟨o1, ho1⟩; cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some cum_common =>
      step as ⟨o2, ho2⟩; cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some cum_ret =>
        step as ⟨o3, ho3⟩; cases o3 with
        | none => rw [WP.spec_ok]; trivial
        | some net_cap_added =>
          step as ⟨o4, ho4⟩; cases o4 with
          | none => rw [WP.spec_ok]; trivial
          | some net_eq_added =>
            apply lrc_bind_wp (lrc_checked_sub_i128_spec net_eq_added cum_ret)
            intro o5 ho5; cases o5 with
            | none => rw [WP.spec_ok]; trivial
            | some clean_gap =>
              apply lrc_bind_wp (lrc_checked_mul_u128_spec state.total_years 2#u128)
              intro o6 ho6; cases o6 with
              | none => rw [WP.spec_ok]; trivial
              | some two_years =>
                apply lrc_bind_wp (lrc_u256_of_u128_spec state.cap_years_2)
                intro u hu
                step as ⟨o7, ho7⟩; cases o7 with
                | none => rw [WP.spec_ok]; trivial
                | some p =>
                  rcases p with ⟨avg_cap_num, avg_cap_den⟩
                  rcases ho7 with ⟨htw_pos, hac_den, hac_cop, hac_cr⟩
                  apply lrc_bind_wp (lrc_u256_of_u128_spec state.eq_years_2)
                  intro u1 hu1
                  step as ⟨o8, ho8⟩; cases o8 with
                  | none => rw [WP.spec_ok]; trivial
                  | some p1 =>
                    rcases p1 with ⟨avg_eq_num, avg_eq_den⟩
                    rcases ho8 with ⟨_, hae_den, hae_cop, hae_cr⟩
                    apply lrc_bind_wp (lrc_reduce_double_signed_spec cum_net state.cap_years_2)
                    intro r hr; cases r with
                    | Err e => rw [WP.spec_ok]; cases e <;> exact hr
                    | Ok v =>
                      apply lrc_bind_wp
                        (lrc_reduce_double_u128_spec state.cum_cash_distributions state.cap_years_2)
                      intro r1 hr1; cases r1 with
                      | Err e => rw [WP.spec_ok]; cases e <;> exact hr1
                      | Ok v1 =>
                        apply lrc_bind_wp
                          (lrc_reduce_double_signed_spec cum_ret state.cap_years_2)
                        intro r2 hr2; cases r2 with
                        | Err e => rw [WP.spec_ok]; cases e <;> exact hr2
                        | Ok v2 =>
                          apply lrc_bind_wp
                            (lrc_reduce_double_signed_spec cum_common state.eq_years_2)
                          intro r3 hr3; cases r3 with
                          | Err e => rw [WP.spec_ok]; cases e <;> exact hr3
                          | Ok v3 =>
                            apply lrc_bind_wp
                              (lrc_reduce_double_u128_spec state.cum_cash_common_dividends
                                state.eq_years_2)
                            intro r4 hr4; cases r4 with
                            | Err e => rw [WP.spec_ok]; cases e <;> exact hr4
                            | Ok v4 =>
                              apply lrc_bind_wp
                                (lrc_reduce_double_signed_spec cum_ret state.eq_years_2)
                              intro r5 hr5; cases r5 with
                              | Err e => rw [WP.spec_ok]; cases e <;> exact hr5
                              | Ok v5 =>
                                have hfyr_pos : 0 < state.first_era_years.val := by
                                  rw [hf_yr]; exact (hvalid.2.2.2 0 h0).1
                                have hlyr_pos : 0 < state.final_era_years.val := by
                                  rw [hl_yr]; exact (hvalid.2.2.2 (eras.val.length - 1) hl).1
                                apply lrc_bind_wp
                                  (lrc_compute_incremental_return_spec
                                    state.first_era_cap_sum state.first_era_years
                                    state.first_era_net_earnings
                                    state.final_era_cap_sum state.final_era_years
                                    state.final_era_net_earnings hfyr_pos hlyr_pos)
                                intro r6 hr6; cases r6 with
                                | Err e => rw [WP.spec_ok]; cases e <;> exact hr6
                                | Ok v6 =>
                                  rcases v6 with ⟨inc_opt, destr⟩
                                  rcases hr6 with ⟨hinc_le, hinc_gt⟩
                                  have herod_wp :
                                      (if state.final_era_cap_sum > state.first_era_cap_sum
                                       then do
                                         let ro ← cmp_rational_i128 state.final_era_roc
                                           state.first_era_roc
                                         match ro with
                                         | .Less => ok true
                                         | .Equal => ok false
                                         | .Greater => ok false
                                       else ok false) ⦃ erod =>
                                        erod = true ↔
                                          state.first_era_cap_sum.val < state.final_era_cap_sum.val ∧
                                          state.final_era_roc.num.val *
                                            (state.first_era_roc.den.val : ℤ) <
                                          state.first_era_roc.num.val *
                                            (state.final_era_roc.den.val : ℤ) ⦄ := by
                                    split
                                    · rename_i hgt_cs
                                      have hgt_cs' : state.first_era_cap_sum.val <
                                          state.final_era_cap_sum.val := by
                                        clear * - hgt_cs; scalar_tac
                                      apply lrc_bind_wp
                                        (lrc_cmp_rational_i128_spec state.final_era_roc
                                          state.first_era_roc hl_roc.2.1 hf_roc.2.1)
                                      intro ro ⟨hlt, heq, hgt⟩
                                      cases ro with
                                      | Less =>
                                        have hlt' := hlt.mp rfl
                                        rw [WP.spec_ok]
                                        exact ⟨fun _ => ⟨hgt_cs', hlt'⟩, fun _ => rfl⟩
                                      | Equal =>
                                        have heq' := heq.mp rfl
                                        rw [WP.spec_ok]
                                        exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by omega)⟩
                                      | Greater =>
                                        have hgt' := hgt.mp rfl
                                        rw [WP.spec_ok]
                                        exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by omega)⟩
                                    · rename_i hle_cs
                                      have hle_cs' : state.final_era_cap_sum.val ≤
                                          state.first_era_cap_sum.val := by
                                        clear * - hle_cs; scalar_tac
                                      rw [WP.spec_ok]
                                      exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by omega)⟩
                                  apply lrc_bind_wp herod_wp; intro erod herod
                                  rw [WP.spec_ok]
                                  have h2 : (2#u128 : Std.U128).val = 2 := by decide
                                  have hty_all : state.total_years.val = lrc_sum_years eras.val := by
                                    rw [hinv.htotal_years, htake_all]
                                  have hcy_all : state.cap_years_2.val =
                                      lrc_sum_cap_years_2 input.initial_total_capital.val eras.val := by
                                    rw [hinv.hcap_years_2, htake_all]
                                  have hey_all : state.eq_years_2.val =
                                      lrc_sum_eq_years_2 input.initial_common_equity.val eras.val := by
                                    rw [hinv.heq_years_2, htake_all]
                                  have htw_eq : two_years.val = 2 * lrc_sum_years eras.val := by
                                    rw [ho6, h2, hty_all]; ring
                                  have hpc_all : state.prev_cap.val =
                                      lrc_last_cap input.initial_total_capital.val eras.val := by
                                    rw [hinv.hprev_cap]; unfold lrc_prev_cap; rw [htake_all]
                                  have hpe_all : state.prev_eq.val =
                                      lrc_last_eq input.initial_common_equity.val eras.val := by
                                    rw [hinv.hprev_eq]; unfold lrc_prev_eq; rw [htake_all]
                                  have hcn_all : cum_net.val = lrc_sum_net_earnings eras.val := by
                                    rw [ho, hinv.hcum_net, htake_all]
                                  have hcc_all : cum_common.val = lrc_sum_common_earnings eras.val := by
                                    rw [ho1, hinv.hcum_common, htake_all]
                                  have hcr_all : cum_ret.val = lrc_sum_retained_earnings eras.val := by
                                    rw [ho2, hinv.hcum_ret, htake_all]
                                  have hcd_all : state.cum_cash_distributions.val =
                                      lrc_sum_cash_dist eras.val := by
                                    rw [hinv.hcum_dist, htake_all]
                                  have hccd_all : state.cum_cash_common_dividends.val =
                                      lrc_sum_cash_common_div eras.val := by
                                    rw [hinv.hcum_cdiv, htake_all]
                                  have hcsd_all : state.cum_stock_dividends_nominal.val =
                                      lrc_sum_stock_div eras.val := by
                                    rw [hinv.hcum_sdiv, htake_all]
                                  refine
                                    { hvalid := hvalid
                                      hera_count := by simp
                                      htotal_years := hty_all
                                      hinit_cap := rfl
                                      hfinal_cap := hpc_all
                                      hnet_cap_added := ho3
                                      hinit_eq := rfl
                                      hfinal_eq := hpe_all
                                      hnet_eq_added := ho4
                                      hcum_net := hcn_all
                                      hcum_common := hcc_all
                                      hcum_dist := hcd_all
                                      hcum_cdiv := hccd_all
                                      hcum_ret := hcr_all
                                      hcum_sdiv := hcsd_all
                                      hclean_gap := ho5
                                      havg_cap := ?_
                                      havg_eq := ?_
                                      hearned_cap := by rw [← hcy_all]; exact hr
                                      hpaid_cap := by rw [← hcy_all]; exact hr1
                                      hret_cap := by rw [← hcy_all]; exact hr2
                                      hearned_eq := by rw [← hey_all]; exact hr3
                                      hpaid_eq := by rw [← hey_all]; exact hr4
                                      hret_eq := by rw [← hey_all]; exact hr5
                                      hmin_roc_red := hmin_roc_red
                                      hmax_roc_red := hmax_roc_red
                                      hmin_roe_red := hmin_roe_red
                                      hmax_roe_red := hmax_roe_red
                                      hmin_roc_le := fun k hk => hmin_roc_le k hk hk
                                      hmax_roc_ge := fun k hk => hmax_roc_ge k hk hk
                                      hmin_roc_attained := by
                                        rcases hmin_roc_att with ⟨k, hk, _, h⟩; exact ⟨k, hk, h⟩
                                      hmax_roc_attained := by
                                        rcases hmax_roc_att with ⟨k, hk, _, h⟩; exact ⟨k, hk, h⟩
                                      hmin_roe_le := fun k hk => hmin_roe_le k hk hk
                                      hmax_roe_ge := fun k hk => hmax_roe_ge k hk hk
                                      hmin_roe_attained := by
                                        rcases hmin_roe_att with ⟨k, hk, _, h⟩; exact ⟨k, hk, h⟩
                                      hmax_roe_attained := by
                                        rcases hmax_roe_att with ⟨k, hk, _, h⟩; exact ⟨k, hk, h⟩
                                      hfirst_roc := fun _ => hf_roc
                                      hfinal_roc := fun _ => hl_roc
                                      hinc := ?_
                                      heroded := ?_ }
                                  · refine ⟨by rw [← htw_eq]; exact htw_pos, hac_den, hac_cop, ?_⟩
                                    rw [← htw_eq, ← hcy_all, ← hu]; exact hac_cr
                                  · refine ⟨by rw [← htw_eq]; exact htw_pos, hae_den, hae_cop, ?_⟩
                                    rw [← htw_eq, ← hey_all, ← hu1]; exact hae_cr
                                  · intro _ _
                                    dsimp only
                                    rw [← hf_cs, ← hl_cs, ← hf_yr, ← hl_yr, ← hf_ne, ← hl_ne]
                                    exact ⟨hinc_le, hinc_gt⟩
                                  · intro _ _
                                    dsimp only
                                    rw [← hf_cs, ← hl_cs]
                                    exact herod

private theorem lrc_eval_loop_aux
    (input : KernelLongRangeCapitalInput)
    (eras : Slice KernelCapitalEraSpec)
    (hvalid : lrc_all_eras_valid input eras.val) :
    ∀ (rem : ℕ) (state : EraAccumState) (idx : Std.Usize),
      idx.val + rem = eras.val.length →
      LrcLoopInv input.initial_total_capital.val input.initial_common_equity.val
        eras.val state idx.val →
      evaluate_long_range_capital_productivity_loop
        input.initial_total_capital input.initial_common_equity eras state idx ⦃ res =>
        match res with
        | .Ok a => LongRangeCapitalAuditSpec input eras a
        | .Err .Overflow => True
        | .Err _ => False ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro state idx hrem hinv
    unfold evaluate_long_range_capital_productivity_loop
    have hidx_eq : idx = Slice.len eras := by
      have hlen_val : (Slice.len eras).val = eras.val.length := by simp
      clear * - hrem hlen_val; scalar_tac
    subst hidx_eq
    have hinv' : LrcLoopInv input.initial_total_capital.val input.initial_common_equity.val
        eras.val state eras.val.length := by
      simpa using hinv
    obtain ⟨cf, hbody_eq, hcf⟩ :=
      WP.spec_imp_exists (lrc_eval_loop_done_wp input eras hvalid state hinv')
    cases cf with
    | cont _ => exact False.elim hcf
    | done res =>
      rw [lrc_loop_unfold_done hbody_eq, WP.spec_ok]
      exact hcf
  | succ r ih =>
    intro state idx hrem hinv
    unfold evaluate_long_range_capital_productivity_loop
    have hidx_lt : idx.val < eras.val.length := by omega
    have hlt_u : idx < Slice.len eras := by scalar_tac
    have hget_spec : Slice.index_usize eras idx ⦃ era => era = eras.val[idx.val]'hidx_lt ⦄ := by
      step as ⟨era, hera⟩
      exact hera
    obtain ⟨era, hget_eq, hera_eq⟩ := WP.spec_imp_exists hget_spec
    have hfirst_eq : decide (idx = 0#usize) = decide (idx.val = 0) := by
      by_cases h0 : idx.val = 0
      · have h0u : idx = 0#usize := by clear * - h0; scalar_tac
        simp [h0u]
      · have h0u : idx ≠ 0#usize := fun h => h0 (by rw [h]; decide)
        simp [h0, h0u]
    have hstep_wp := lrc_step_era_state_spec
      input.initial_total_capital.val input.initial_common_equity.val
      eras.val state idx.val hidx_lt hinv
    obtain ⟨res_s, hstep_eq, hstep_p⟩ := WP.spec_imp_exists hstep_wp
    rw [← hera_eq, ← hfirst_eq] at hstep_eq
    cases res_s with
    | Err e =>
      have hbody : evaluate_long_range_capital_productivity_loop.body
          input.initial_total_capital input.initial_common_equity eras state idx =
          ok (done (core.result.Result.Err e)) := by
        unfold evaluate_long_range_capital_productivity_loop.body
        simp only [hlt_u, ↓reduceIte, hget_eq, bind_tc_ok, hstep_eq]
      rw [lrc_loop_unfold_done hbody, WP.spec_ok]
      cases e <;> exact hstep_p
    | Ok s =>
      have hadd_spec : (idx + 1#usize) ⦃ idx1 => idx1.val = idx.val + 1 ⦄ := by
        step as ⟨idx1, hidx1⟩; scalar_tac
      obtain ⟨idx1, hadd_eq, hidx1_val⟩ := WP.spec_imp_exists hadd_spec
      have hbody : evaluate_long_range_capital_productivity_loop.body
          input.initial_total_capital input.initial_common_equity eras state idx =
          ok (cont (s, idx1)) := by
        unfold evaluate_long_range_capital_productivity_loop.body
        simp only [hlt_u, ↓reduceIte, hget_eq, bind_tc_ok, hstep_eq, hadd_eq]
      rw [lrc_loop_unfold_cont hbody]
      have hinv1 : LrcLoopInv input.initial_total_capital.val input.initial_common_equity.val
          eras.val s idx1.val := by
        rw [hidx1_val]; exact hstep_p
      exact ih s idx1 (by omega) hinv1

/-- Theorem 1: Full WP specification and strict validation precedence of
    `evaluate_long_range_capital_productivity`, enforcing all seven validation
    checks in order and full era validity even on `Overflow`. -/
theorem evaluate_long_range_capital_productivity_spec
    (input : KernelLongRangeCapitalInput)
    (eras : Slice KernelCapitalEraSpec) :
    evaluate_long_range_capital_productivity input eras
      ⦃ res => LongRangeCapitalPost input eras res ⦄ := by
  unfold evaluate_long_range_capital_productivity
  apply lrc_bind_wp (lrc_validate_eras_spec input eras)
  intro r hr
  cases r with
  | Err e =>
    rw [WP.spec_ok]
    cases e with
    | Overflow => exact False.elim hr
    | _ => exact hr
  | Ok u =>
    cases u
    have hinv0 : LrcLoopInv input.initial_total_capital.val input.initial_common_equity.val
        eras.val
        { prev_cap := input.initial_total_capital,
          prev_eq := input.initial_common_equity,
          total_years := 0#u128,
          cap_years_2 := 0#u128,
          eq_years_2 := 0#u128,
          cum_net_earnings := wide.SignedAcc256.ZERO,
          cum_common_earnings := wide.SignedAcc256.ZERO,
          cum_retained_earnings := wide.SignedAcc256.ZERO,
          cum_cash_distributions := 0#u128,
          cum_cash_common_dividends := 0#u128,
          cum_stock_dividends_nominal := 0#u128,
          first_era_cap_sum := 0#u128,
          first_era_years := 1#u128,
          first_era_net_earnings := 0#i128,
          final_era_cap_sum := 0#u128,
          final_era_years := 1#u128,
          final_era_net_earnings := 0#i128,
          first_era_roc := { num := 0#i128, den := 1#u128 },
          final_era_roc := { num := 0#i128, den := 1#u128 },
          min_era_roc := { num := 0#i128, den := 1#u128 },
          max_era_roc := { num := 0#i128, den := 1#u128 },
          min_era_roe := { num := 0#i128, den := 1#u128 },
          max_era_roe := { num := 0#i128, den := 1#u128 } }
        (0#usize : Std.Usize).val := by
      have h0u : (0#u128 : Std.U128).val = 0 := by decide
      have h0z : (0#usize : Std.Usize).val = 0 := by decide
      rw [h0z]
      refine
        { hprev_cap := rfl
          hprev_eq := rfl
          htotal_years := by simp [lrc_sum_years, h0u]
          hcap_years_2 := by simp [lrc_sum_cap_years_2, h0u]
          heq_years_2 := by simp [lrc_sum_eq_years_2, h0u]
          hcum_net := by simp [lrc_sum_net_earnings, accVal_zero]
          hcum_common := by simp [lrc_sum_common_earnings, accVal_zero]
          hcum_ret := by simp [lrc_sum_retained_earnings, accVal_zero]
          hcum_dist := by simp [lrc_sum_cash_dist, h0u]
          hcum_cdiv := by simp [lrc_sum_cash_common_div, h0u]
          hcum_sdiv := by simp [lrc_sum_stock_div, h0u]
          hnonempty := fun h => by omega }
    have hloop := lrc_eval_loop_aux input eras hr eras.val.length _ 0#usize (by simp) hinv0
    obtain ⟨res, hres_eq, hres_p⟩ := WP.spec_imp_exists hloop
    rw [hres_eq, WP.spec_ok]
    cases res with
    | Ok a => exact hres_p
    | Err e =>
      cases e with
      | Overflow => exact hr
      | _ => exact False.elim hres_p

/-- Theorem 2: Exact capital conservation, clean-surplus equity reconciliation,
    earnings-distribution-retention identities, and cleared-denominator rate
    conservation (`earned = paid + retained`) on both total capital and common equity. -/
theorem long_range_capital_conservation_and_retention_identities
    (input : KernelLongRangeCapitalInput)
    (eras : Slice KernelCapitalEraSpec)
    (a : KernelLongRangeCapitalAudit)
    (hspec : LongRangeCapitalAuditSpec input eras a) :
    (a.final_total_capital.val : ℤ) - (a.initial_total_capital.val : ℤ) =
      a.net_total_capital_added.val ∧
    (a.final_common_equity.val : ℤ) - (a.initial_common_equity.val : ℤ) =
      a.cumulative_retained_earnings.val + a.clean_surplus_equity_gap.val ∧
    a.cumulative_net_earnings.val =
      (a.cumulative_cash_distributions.val : ℤ) + a.cumulative_retained_earnings.val ∧
    a.cumulative_common_earnings.val =
      (a.cumulative_cash_common_dividends.val : ℤ) + a.cumulative_retained_earnings.val ∧
    a.earned_on_avg_capital.num.val *
        ((a.paid_on_avg_capital.den.val : ℤ) * (a.retained_on_avg_capital.den.val : ℤ)) =
      ((a.paid_on_avg_capital.num.val : ℤ) * (a.retained_on_avg_capital.den.val : ℤ) +
        a.retained_on_avg_capital.num.val * (a.paid_on_avg_capital.den.val : ℤ)) *
        (a.earned_on_avg_capital.den.val : ℤ) ∧
    a.earned_on_avg_common_equity.num.val *
        ((a.paid_on_avg_common_equity.den.val : ℤ) *
          (a.retained_on_avg_common_equity.den.val : ℤ)) =
      ((a.paid_on_avg_common_equity.num.val : ℤ) *
          (a.retained_on_avg_common_equity.den.val : ℤ) +
        a.retained_on_avg_common_equity.num.val *
          (a.paid_on_avg_common_equity.den.val : ℤ)) *
        (a.earned_on_avg_common_equity.den.val : ℤ) := by
  have h1 : (a.final_total_capital.val : ℤ) - (a.initial_total_capital.val : ℤ) =
      a.net_total_capital_added.val := by
    rw [hspec.hinit_cap, hspec.hnet_cap_added]
  have h2 : (a.final_common_equity.val : ℤ) - (a.initial_common_equity.val : ℤ) =
      a.cumulative_retained_earnings.val + a.clean_surplus_equity_gap.val := by
    rw [hspec.hinit_eq, hspec.hclean_gap, hspec.hnet_eq_added]; ring
  have h3 : a.cumulative_net_earnings.val =
      (a.cumulative_cash_distributions.val : ℤ) + a.cumulative_retained_earnings.val := by
    rw [hspec.hcum_net, hspec.hcum_dist, hspec.hcum_ret]
    exact lrc_sum_net_eq_dist_plus_ret eras.val
  have h4 : a.cumulative_common_earnings.val =
      (a.cumulative_cash_common_dividends.val : ℤ) + a.cumulative_retained_earnings.val := by
    rw [hspec.hcum_common, hspec.hcum_cdiv, hspec.hcum_ret]
    exact lrc_sum_common_eq_cdiv_plus_ret eras.val
  have h5 : a.earned_on_avg_capital.num.val *
      ((a.paid_on_avg_capital.den.val : ℤ) * (a.retained_on_avg_capital.den.val : ℤ)) =
      ((a.paid_on_avg_capital.num.val : ℤ) * (a.retained_on_avg_capital.den.val : ℤ) +
        a.retained_on_avg_capital.num.val * (a.paid_on_avg_capital.den.val : ℤ)) *
        (a.earned_on_avg_capital.den.val : ℤ) := by
    rcases hspec.hearned_cap with ⟨hcy_pos, _, _, hcr_e⟩
    rcases hspec.hpaid_cap with ⟨_, _, _, hcr_p⟩
    rcases hspec.hret_cap with ⟨_, _, _, hcr_r⟩
    have hcr_pz : (a.paid_on_avg_capital.num.val : ℤ) *
        (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val : ℤ) =
        (2 * (a.cumulative_cash_distributions.val : ℤ)) * (a.paid_on_avg_capital.den.val : ℤ) := by
      exact_mod_cast hcr_p
    have hcy_ne : (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val : ℤ) ≠ 0 := by
      omega
    apply mul_right_cancel₀ hcy_ne
    have hcomb :
        (a.earned_on_avg_capital.num.val *
          ((a.paid_on_avg_capital.den.val : ℤ) * (a.retained_on_avg_capital.den.val : ℤ))) *
          (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val : ℤ) =
        (a.earned_on_avg_capital.num.val *
          (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val : ℤ)) *
          ((a.paid_on_avg_capital.den.val : ℤ) * (a.retained_on_avg_capital.den.val : ℤ)) := by
      ring
    have hcomb2 :
        (((a.paid_on_avg_capital.num.val : ℤ) * (a.retained_on_avg_capital.den.val : ℤ) +
          a.retained_on_avg_capital.num.val * (a.paid_on_avg_capital.den.val : ℤ)) *
          (a.earned_on_avg_capital.den.val : ℤ)) *
          (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val : ℤ) =
        ((a.paid_on_avg_capital.num.val : ℤ) *
            (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val : ℤ)) *
            ((a.retained_on_avg_capital.den.val : ℤ) * (a.earned_on_avg_capital.den.val : ℤ)) +
        (a.retained_on_avg_capital.num.val *
            (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val : ℤ)) *
            ((a.paid_on_avg_capital.den.val : ℤ) * (a.earned_on_avg_capital.den.val : ℤ)) := by
      ring
    rw [hcomb, hcomb2, hcr_e, hcr_pz, hcr_r, h3]
    ring
  have h6 : a.earned_on_avg_common_equity.num.val *
      ((a.paid_on_avg_common_equity.den.val : ℤ) *
        (a.retained_on_avg_common_equity.den.val : ℤ)) =
      ((a.paid_on_avg_common_equity.num.val : ℤ) *
          (a.retained_on_avg_common_equity.den.val : ℤ) +
        a.retained_on_avg_common_equity.num.val *
          (a.paid_on_avg_common_equity.den.val : ℤ)) *
        (a.earned_on_avg_common_equity.den.val : ℤ) := by
    rcases hspec.hearned_eq with ⟨hey_pos, _, _, hcr_e⟩
    rcases hspec.hpaid_eq with ⟨_, _, _, hcr_p⟩
    rcases hspec.hret_eq with ⟨_, _, _, hcr_r⟩
    have hcr_pz : (a.paid_on_avg_common_equity.num.val : ℤ) *
        (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val : ℤ) =
        (2 * (a.cumulative_cash_common_dividends.val : ℤ)) *
          (a.paid_on_avg_common_equity.den.val : ℤ) := by
      exact_mod_cast hcr_p
    have hey_ne : (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val : ℤ) ≠ 0 := by
      omega
    apply mul_right_cancel₀ hey_ne
    have hcomb :
        (a.earned_on_avg_common_equity.num.val *
          ((a.paid_on_avg_common_equity.den.val : ℤ) *
            (a.retained_on_avg_common_equity.den.val : ℤ))) *
          (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val : ℤ) =
        (a.earned_on_avg_common_equity.num.val *
          (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val : ℤ)) *
          ((a.paid_on_avg_common_equity.den.val : ℤ) *
            (a.retained_on_avg_common_equity.den.val : ℤ)) := by
      ring
    have hcomb2 :
        (((a.paid_on_avg_common_equity.num.val : ℤ) *
            (a.retained_on_avg_common_equity.den.val : ℤ) +
          a.retained_on_avg_common_equity.num.val *
            (a.paid_on_avg_common_equity.den.val : ℤ)) *
          (a.earned_on_avg_common_equity.den.val : ℤ)) *
          (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val : ℤ) =
        ((a.paid_on_avg_common_equity.num.val : ℤ) *
            (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val : ℤ)) *
            ((a.retained_on_avg_common_equity.den.val : ℤ) *
              (a.earned_on_avg_common_equity.den.val : ℤ)) +
        (a.retained_on_avg_common_equity.num.val *
            (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val : ℤ)) *
            ((a.paid_on_avg_common_equity.den.val : ℤ) *
              (a.earned_on_avg_common_equity.den.val : ℤ)) := by
      ring
    rw [hcomb, hcomb2, hcr_e, hcr_pz, hcr_r, h4]
    ring
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem lrc_sum_cap_weighted_le
    (init_cap : ℕ) (eras : List KernelCapitalEraSpec) (p : ℤ) (q : ℤ)
    (h : ∀ (k : ℕ) (hk : k < eras.length),
      p * (((eras[k]'hk).years.val *
        (lrc_prev_cap init_cap eras k + (eras[k]'hk).ending_total_capital.val) : ℕ) : ℤ) ≤
      (2 * (eras[k]'hk).net_earnings.val) * q) :
    p * (lrc_sum_cap_years_2 init_cap eras : ℤ) ≤
      (2 * lrc_sum_net_earnings eras) * q := by
  induction eras generalizing init_cap with
  | nil => simp [lrc_sum_cap_years_2, lrc_sum_net_earnings]
  | cons e rest ih =>
    have h0 := h 0 (by simp)
    simp only [lrc_prev_cap_zero, List.getElem_cons_zero] at h0
    have hrest : ∀ (k : ℕ) (hk : k < rest.length),
        p * (((rest[k]'hk).years.val *
          (lrc_prev_cap e.ending_total_capital.val rest k +
            (rest[k]'hk).ending_total_capital.val) : ℕ) : ℤ) ≤
        (2 * (rest[k]'hk).net_earnings.val) * q := by
      intro k hk
      have hk' := h (k + 1) (by simp; omega)
      have hpc : lrc_prev_cap init_cap (e :: rest) (k + 1) =
          lrc_prev_cap e.ending_total_capital.val rest k := by
        unfold lrc_prev_cap; rfl
      simpa [hpc] using hk'
    have hih := ih e.ending_total_capital.val hrest
    simp only [lrc_sum_cap_years_2, lrc_sum_net_earnings]
    push_cast at h0 hih ⊢
    have hlhs :
        p * ((e.years.val : ℤ) * ((init_cap : ℤ) + (e.ending_total_capital.val : ℤ)) +
          (lrc_sum_cap_years_2 e.ending_total_capital.val rest : ℤ)) =
        p * ((e.years.val : ℤ) * ((init_cap : ℤ) + (e.ending_total_capital.val : ℤ))) +
        p * (lrc_sum_cap_years_2 e.ending_total_capital.val rest : ℤ) := by ring
    have hrhs :
        2 * (e.net_earnings.val + lrc_sum_net_earnings rest) * q =
        (2 * e.net_earnings.val) * q + (2 * lrc_sum_net_earnings rest) * q := by ring
    rw [hlhs, hrhs]
    linarith

private theorem lrc_sum_cap_weighted_ge
    (init_cap : ℕ) (eras : List KernelCapitalEraSpec) (p : ℤ) (q : ℤ)
    (h : ∀ (k : ℕ) (hk : k < eras.length),
      (2 * (eras[k]'hk).net_earnings.val) * q ≤
      p * (((eras[k]'hk).years.val *
        (lrc_prev_cap init_cap eras k + (eras[k]'hk).ending_total_capital.val) : ℕ) : ℤ)) :
    (2 * lrc_sum_net_earnings eras) * q ≤
      p * (lrc_sum_cap_years_2 init_cap eras : ℤ) := by
  induction eras generalizing init_cap with
  | nil => simp [lrc_sum_cap_years_2, lrc_sum_net_earnings]
  | cons e rest ih =>
    have h0 := h 0 (by simp)
    simp only [lrc_prev_cap_zero, List.getElem_cons_zero] at h0
    have hrest : ∀ (k : ℕ) (hk : k < rest.length),
        (2 * (rest[k]'hk).net_earnings.val) * q ≤
        p * (((rest[k]'hk).years.val *
          (lrc_prev_cap e.ending_total_capital.val rest k +
            (rest[k]'hk).ending_total_capital.val) : ℕ) : ℤ) := by
      intro k hk
      have hk' := h (k + 1) (by simp; omega)
      have hpc : lrc_prev_cap init_cap (e :: rest) (k + 1) =
          lrc_prev_cap e.ending_total_capital.val rest k := by
        unfold lrc_prev_cap; rfl
      simpa [hpc] using hk'
    have hih := ih e.ending_total_capital.val hrest
    simp only [lrc_sum_cap_years_2, lrc_sum_net_earnings]
    push_cast at h0 hih ⊢
    have hlhs :
        p * ((e.years.val : ℤ) * ((init_cap : ℤ) + (e.ending_total_capital.val : ℤ)) +
          (lrc_sum_cap_years_2 e.ending_total_capital.val rest : ℤ)) =
        p * ((e.years.val : ℤ) * ((init_cap : ℤ) + (e.ending_total_capital.val : ℤ))) +
        p * (lrc_sum_cap_years_2 e.ending_total_capital.val rest : ℤ) := by ring
    have hrhs :
        2 * (e.net_earnings.val + lrc_sum_net_earnings rest) * q =
        (2 * e.net_earnings.val) * q + (2 * lrc_sum_net_earnings rest) * q := by ring
    rw [hlhs, hrhs]
    linarith

private theorem lrc_sum_eq_weighted_le
    (init_eq : ℕ) (eras : List KernelCapitalEraSpec) (p : ℤ) (q : ℤ)
    (h : ∀ (k : ℕ) (hk : k < eras.length),
      p * (((eras[k]'hk).years.val *
        (lrc_prev_eq init_eq eras k + (eras[k]'hk).ending_common_equity.val) : ℕ) : ℤ) ≤
      (2 * lrc_era_common_earnings (eras[k]'hk)) * q) :
    p * (lrc_sum_eq_years_2 init_eq eras : ℤ) ≤
      (2 * lrc_sum_common_earnings eras) * q := by
  induction eras generalizing init_eq with
  | nil => simp [lrc_sum_eq_years_2, lrc_sum_common_earnings]
  | cons e rest ih =>
    have h0 := h 0 (by simp)
    simp only [lrc_prev_eq_zero, List.getElem_cons_zero] at h0
    have hrest : ∀ (k : ℕ) (hk : k < rest.length),
        p * (((rest[k]'hk).years.val *
          (lrc_prev_eq e.ending_common_equity.val rest k +
            (rest[k]'hk).ending_common_equity.val) : ℕ) : ℤ) ≤
        (2 * lrc_era_common_earnings (rest[k]'hk)) * q := by
      intro k hk
      have hk' := h (k + 1) (by simp; omega)
      have hpe : lrc_prev_eq init_eq (e :: rest) (k + 1) =
          lrc_prev_eq e.ending_common_equity.val rest k := by
        unfold lrc_prev_eq; rfl
      simpa [hpe] using hk'
    have hih := ih e.ending_common_equity.val hrest
    simp only [lrc_sum_eq_years_2, lrc_sum_common_earnings]
    push_cast at h0 hih ⊢
    have hlhs :
        p * ((e.years.val : ℤ) * ((init_eq : ℤ) + (e.ending_common_equity.val : ℤ)) +
          (lrc_sum_eq_years_2 e.ending_common_equity.val rest : ℤ)) =
        p * ((e.years.val : ℤ) * ((init_eq : ℤ) + (e.ending_common_equity.val : ℤ))) +
        p * (lrc_sum_eq_years_2 e.ending_common_equity.val rest : ℤ) := by ring
    have hrhs :
        2 * (lrc_era_common_earnings e + lrc_sum_common_earnings rest) * q =
        (2 * lrc_era_common_earnings e) * q + (2 * lrc_sum_common_earnings rest) * q := by ring
    rw [hlhs, hrhs]
    linarith

private theorem lrc_sum_eq_weighted_ge
    (init_eq : ℕ) (eras : List KernelCapitalEraSpec) (p : ℤ) (q : ℤ)
    (h : ∀ (k : ℕ) (hk : k < eras.length),
      (2 * lrc_era_common_earnings (eras[k]'hk)) * q ≤
      p * (((eras[k]'hk).years.val *
        (lrc_prev_eq init_eq eras k + (eras[k]'hk).ending_common_equity.val) : ℕ) : ℤ)) :
    (2 * lrc_sum_common_earnings eras) * q ≤
      p * (lrc_sum_eq_years_2 init_eq eras : ℤ) := by
  induction eras generalizing init_eq with
  | nil => simp [lrc_sum_eq_years_2, lrc_sum_common_earnings]
  | cons e rest ih =>
    have h0 := h 0 (by simp)
    simp only [lrc_prev_eq_zero, List.getElem_cons_zero] at h0
    have hrest : ∀ (k : ℕ) (hk : k < rest.length),
        (2 * lrc_era_common_earnings (rest[k]'hk)) * q ≤
        p * (((rest[k]'hk).years.val *
          (lrc_prev_eq e.ending_common_equity.val rest k +
            (rest[k]'hk).ending_common_equity.val) : ℕ) : ℤ) := by
      intro k hk
      have hk' := h (k + 1) (by simp; omega)
      have hpe : lrc_prev_eq init_eq (e :: rest) (k + 1) =
          lrc_prev_eq e.ending_common_equity.val rest k := by
        unfold lrc_prev_eq; rfl
      simpa [hpe] using hk'
    have hih := ih e.ending_common_equity.val hrest
    simp only [lrc_sum_eq_years_2, lrc_sum_common_earnings]
    push_cast at h0 hih ⊢
    have hlhs :
        p * ((e.years.val : ℤ) * ((init_eq : ℤ) + (e.ending_common_equity.val : ℤ)) +
          (lrc_sum_eq_years_2 e.ending_common_equity.val rest : ℤ)) =
        p * ((e.years.val : ℤ) * ((init_eq : ℤ) + (e.ending_common_equity.val : ℤ))) +
        p * (lrc_sum_eq_years_2 e.ending_common_equity.val rest : ℤ) := by ring
    have hrhs :
        2 * (lrc_era_common_earnings e + lrc_sum_common_earnings rest) * q =
        (2 * lrc_era_common_earnings e) * q + (2 * lrc_sum_common_earnings rest) * q := by ring
    rw [hlhs, hrhs]
    linarith

/-- Theorem 3: Weighted mediant bracket law: the long-range return on average total
    capital lies inside `[min_era_return_on_capital, max_era_return_on_capital]`, and
    the long-range return on average common equity lies inside `[min_era_roe, max_era_roe]`. -/
theorem long_range_capital_weighted_mediant_bracket_law
    (input : KernelLongRangeCapitalInput)
    (eras : Slice KernelCapitalEraSpec)
    (a : KernelLongRangeCapitalAudit)
    (hspec : LongRangeCapitalAuditSpec input eras a) :
    a.min_era_return_on_capital.num.val * (a.earned_on_avg_capital.den.val : ℤ) ≤
      a.earned_on_avg_capital.num.val * (a.min_era_return_on_capital.den.val : ℤ) ∧
    a.earned_on_avg_capital.num.val * (a.max_era_return_on_capital.den.val : ℤ) ≤
      a.max_era_return_on_capital.num.val * (a.earned_on_avg_capital.den.val : ℤ) ∧
    a.min_era_roe.num.val * (a.earned_on_avg_common_equity.den.val : ℤ) ≤
      a.earned_on_avg_common_equity.num.val * (a.min_era_roe.den.val : ℤ) ∧
    a.earned_on_avg_common_equity.num.val * (a.max_era_roe.den.val : ℤ) ≤
      a.max_era_roe.num.val * (a.earned_on_avg_common_equity.den.val : ℤ) := by
  rcases hspec.hearned_cap with ⟨hcy_pos, hec_den, _, hcr_ec⟩
  rcases hspec.hearned_eq with ⟨hey_pos, hee_den, _, hcr_ee⟩
  rw [hspec.hcum_net] at hcr_ec
  rw [hspec.hcum_common] at hcr_ee
  have hmin_c := lrc_sum_cap_weighted_le input.initial_total_capital.val eras.val
    a.min_era_return_on_capital.num.val (a.min_era_return_on_capital.den.val : ℤ)
    hspec.hmin_roc_le
  have hmax_c := lrc_sum_cap_weighted_ge input.initial_total_capital.val eras.val
    a.max_era_return_on_capital.num.val (a.max_era_return_on_capital.den.val : ℤ)
    hspec.hmax_roc_ge
  have hmin_e := lrc_sum_eq_weighted_le input.initial_common_equity.val eras.val
    a.min_era_roe.num.val (a.min_era_roe.den.val : ℤ)
    hspec.hmin_roe_le
  have hmax_e := lrc_sum_eq_weighted_ge input.initial_common_equity.val eras.val
    a.max_era_roe.num.val (a.max_era_roe.den.val : ℤ)
    hspec.hmax_roe_ge
  have hcyz : (0 : ℤ) < (lrc_sum_cap_years_2 input.initial_total_capital.val eras.val : ℤ) := by
    omega
  have heyz : (0 : ℤ) < (lrc_sum_eq_years_2 input.initial_common_equity.val eras.val : ℤ) := by
    omega
  have hecdz : (0 : ℤ) < (a.earned_on_avg_capital.den.val : ℤ) := by omega
  have heedz : (0 : ℤ) < (a.earned_on_avg_common_equity.den.val : ℤ) := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Theorem 4: United States Steel productivity-erosion law (Ch. 45, pp. 607-613):
    whenever final-era average total capital exceeds first-era average total capital,
    `incremental_return_on_added_capital = some r` satisfies the exact capital-weighted
    decomposition of `final_era_return_on_capital` into `first_era_return_on_capital`
    and `r`, and `capital_productivity_eroded = true ↔ r < first_era_return_on_capital`. -/
theorem long_range_capital_us_steel_productivity_erosion_law
    (input : KernelLongRangeCapitalInput)
    (eras : Slice KernelCapitalEraSpec)
    (a : KernelLongRangeCapitalAudit)
    (hspec : LongRangeCapitalAuditSpec input eras a)
    (h0 : 0 < eras.val.length)
    (hl : eras.val.length - 1 < eras.val.length)
    (hexp : input.initial_total_capital.val + (eras.val[0]'h0).ending_total_capital.val <
      lrc_prev_cap input.initial_total_capital.val eras.val (eras.val.length - 1) +
        (eras.val[eras.val.length - 1]'hl).ending_total_capital.val) :
    ∃ r, a.incremental_return_on_added_capital = some r ∧
      let first_cs := input.initial_total_capital.val + (eras.val[0]'h0).ending_total_capital.val
      let final_cs :=
        lrc_prev_cap input.initial_total_capital.val eras.val (eras.val.length - 1) +
          (eras.val[eras.val.length - 1]'hl).ending_total_capital.val
      (final_cs : ℤ) *
          (a.final_era_return_on_capital.num.val *
            (a.first_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) =
        (first_cs : ℤ) *
          (a.first_era_return_on_capital.num.val *
            (a.final_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) +
        ((final_cs - first_cs : ℕ) : ℤ) *
          (r.num.val *
            (a.first_era_return_on_capital.den.val : ℤ) *
            (a.final_era_return_on_capital.den.val : ℤ)) ∧
      (a.capital_productivity_eroded = true ↔
        r.num.val * (a.first_era_return_on_capital.den.val : ℤ) <
          a.first_era_return_on_capital.num.val * (r.den.val : ℤ)) := by
  set e0 := eras.val[0]'h0
  set eL := eras.val[eras.val.length - 1]'hl
  set first_cs := input.initial_total_capital.val + e0.ending_total_capital.val
  set final_cs :=
    lrc_prev_cap input.initial_total_capital.val eras.val (eras.val.length - 1) +
      eL.ending_total_capital.val
  obtain ⟨r, hr_eq, hr_red, _⟩ := (hspec.hinc h0 hl).2 hexp
  rcases hspec.hfirst_roc h0 with ⟨hf_d_pos, hf_den_pos, _, hf_cr⟩
  rcases hspec.hfinal_roc hl with ⟨hl_d_pos, hl_den_pos, _, hl_cr⟩
  rcases hr_red with ⟨hr_d_pos, hr_den_pos, _, hr_cr⟩
  have hy0_pos : 0 < e0.years.val := (hspec.hvalid.2.2.2 0 h0).1
  have hyL_pos : 0 < eL.years.val := (hspec.hvalid.2.2.2 (eras.val.length - 1) hl).1
  have hdelta_pos : 0 < final_cs - first_cs := by omega
  have hdecomp :
      (final_cs : ℤ) *
        (a.final_era_return_on_capital.num.val *
          (a.first_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) =
      (first_cs : ℤ) *
        (a.first_era_return_on_capital.num.val *
          (a.final_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) +
      ((final_cs - first_cs : ℕ) : ℤ) *
        (r.num.val *
          (a.first_era_return_on_capital.den.val : ℤ) *
          (a.final_era_return_on_capital.den.val : ℤ)) := by
    have hmul_ne : ((e0.years.val : ℤ) * (eL.years.val : ℤ)) ≠ 0 := by
      have h1 : (0 : ℤ) < (e0.years.val : ℤ) := by omega
      have h2 : (0 : ℤ) < (eL.years.val : ℤ) := by omega
      nlinarith
    apply mul_right_cancel₀ hmul_ne
    have hf_cr' : a.first_era_return_on_capital.num.val *
        ((e0.years.val : ℤ) * (first_cs : ℤ)) =
        2 * e0.net_earnings.val * (a.first_era_return_on_capital.den.val : ℤ) := by
      push_cast at hf_cr; exact hf_cr
    have hl_cr' : a.final_era_return_on_capital.num.val *
        ((eL.years.val : ℤ) * (final_cs : ℤ)) =
        2 * eL.net_earnings.val * (a.final_era_return_on_capital.den.val : ℤ) := by
      push_cast at hl_cr; exact hl_cr
    have hr_cr' : r.num.val *
        ((e0.years.val : ℤ) * (eL.years.val : ℤ) * ((final_cs - first_cs : ℕ) : ℤ)) =
        2 * (eL.net_earnings.val * (e0.years.val : ℤ) -
          e0.net_earnings.val * (eL.years.val : ℤ)) * (r.den.val : ℤ) := by
      push_cast at hr_cr; exact hr_cr
    calc
      ((final_cs : ℤ) *
          (a.final_era_return_on_capital.num.val *
            (a.first_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ))) *
        ((e0.years.val : ℤ) * (eL.years.val : ℤ))
        = (a.final_era_return_on_capital.num.val * ((eL.years.val : ℤ) * (final_cs : ℤ))) *
          ((e0.years.val : ℤ) * (a.first_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) := by
          ring
      _ = (2 * eL.net_earnings.val * (a.final_era_return_on_capital.den.val : ℤ)) *
          ((e0.years.val : ℤ) * (a.first_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) := by
          rw [hl_cr']
      _ = (2 * e0.net_earnings.val * (a.first_era_return_on_capital.den.val : ℤ)) *
            ((eL.years.val : ℤ) * (a.final_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) +
          (2 * (eL.net_earnings.val * (e0.years.val : ℤ) -
            e0.net_earnings.val * (eL.years.val : ℤ)) * (r.den.val : ℤ)) *
            ((a.first_era_return_on_capital.den.val : ℤ) *
              (a.final_era_return_on_capital.den.val : ℤ)) := by
          ring
      _ = (a.first_era_return_on_capital.num.val * ((e0.years.val : ℤ) * (first_cs : ℤ))) *
            ((eL.years.val : ℤ) * (a.final_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) +
          (r.num.val *
            ((e0.years.val : ℤ) * (eL.years.val : ℤ) * ((final_cs - first_cs : ℕ) : ℤ))) *
            ((a.first_era_return_on_capital.den.val : ℤ) *
              (a.final_era_return_on_capital.den.val : ℤ)) := by
          rw [← hf_cr', ← hr_cr']
      _ = ((first_cs : ℤ) *
            (a.first_era_return_on_capital.num.val *
              (a.final_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) +
          ((final_cs - first_cs : ℕ) : ℤ) *
            (r.num.val *
              (a.first_era_return_on_capital.den.val : ℤ) *
              (a.final_era_return_on_capital.den.val : ℤ))) *
          ((e0.years.val : ℤ) * (eL.years.val : ℤ)) := by
          ring
  refine ⟨r, hr_eq, hdecomp, ?_⟩
  have herod_eq := hspec.heroded h0 hl
  dsimp only at herod_eq
  rw [herod_eq]
  have hsub_z : (final_cs : ℤ) = (first_cs : ℤ) + ((final_cs - first_cs : ℕ) : ℤ) := by omega
  have hdiff_id :
      (final_cs : ℤ) * (r.den.val : ℤ) *
        (a.final_era_return_on_capital.num.val * (a.first_era_return_on_capital.den.val : ℤ) -
          a.first_era_return_on_capital.num.val * (a.final_era_return_on_capital.den.val : ℤ)) =
      ((final_cs - first_cs : ℕ) : ℤ) * (a.final_era_return_on_capital.den.val : ℤ) *
        (r.num.val * (a.first_era_return_on_capital.den.val : ℤ) -
          a.first_era_return_on_capital.num.val * (r.den.val : ℤ)) := by
    have hmul_sub :
        (final_cs : ℤ) *
          (a.first_era_return_on_capital.num.val *
            (a.final_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) =
        (first_cs : ℤ) *
          (a.first_era_return_on_capital.num.val *
            (a.final_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) +
        ((final_cs - first_cs : ℕ) : ℤ) *
          (a.first_era_return_on_capital.num.val *
            (a.final_era_return_on_capital.den.val : ℤ) * (r.den.val : ℤ)) := by
      rw [hsub_z]; ring
    linarith
  have hpos_lhs : (0 : ℤ) < (final_cs : ℤ) * (r.den.val : ℤ) :=
    mul_pos (by omega) (by omega)
  have hpos_rhs : (0 : ℤ) < ((final_cs - first_cs : ℕ) : ℤ) *
      (a.final_era_return_on_capital.den.val : ℤ) :=
    mul_pos (by omega) (by omega)
  constructor
  · rintro ⟨_, hlt⟩
    clear * - hdiff_id hpos_lhs hpos_rhs hlt
    nlinarith
  · intro hlt
    exact ⟨hexp, by clear * - hdiff_id hpos_lhs hpos_rhs hlt; nlinarith⟩

/-- Theorem 5: Reinvestment-destruction trap law: when average capital expands,
    `reinvestment_earnings_destructive = true ↔ incremental_return_on_added_capital ≤ 0`,
    and whenever first-era return on capital is strictly positive, destructive
    reinvestment implies capital productivity erosion. -/
theorem long_range_capital_reinvestment_destruction_trap_law
    (input : KernelLongRangeCapitalInput)
    (eras : Slice KernelCapitalEraSpec)
    (a : KernelLongRangeCapitalAudit)
    (hspec : LongRangeCapitalAuditSpec input eras a)
    (h0 : 0 < eras.val.length)
    (hl : eras.val.length - 1 < eras.val.length)
    (hexp : input.initial_total_capital.val + (eras.val[0]'h0).ending_total_capital.val <
      lrc_prev_cap input.initial_total_capital.val eras.val (eras.val.length - 1) +
        (eras.val[eras.val.length - 1]'hl).ending_total_capital.val) :
    ∃ r, a.incremental_return_on_added_capital = some r ∧
      (a.reinvestment_earnings_destructive = true ↔ r.num.val ≤ 0) ∧
      (0 < a.first_era_return_on_capital.num.val →
        a.reinvestment_earnings_destructive = true →
        a.capital_productivity_eroded = true) := by
  obtain ⟨r, hr_eq, hr_red, hdestr⟩ := (hspec.hinc h0 hl).2 hexp
  obtain ⟨r', hr_eq', _, herod_iff⟩ :=
    long_range_capital_us_steel_productivity_erosion_law input eras a hspec h0 hl hexp
  have hr_same : r' = r := Option.some.inj (hr_eq'.symm.trans hr_eq)
  rw [hr_same] at herod_iff
  rcases hr_red with ⟨hden_pos, hrden_pos, _, hcr⟩
  have hiff : a.reinvestment_earnings_destructive = true ↔ r.num.val ≤ 0 := by
    rw [hdestr]
    have hdz : (0 : ℤ) < (((eras.val[0]'h0).years.val *
        (eras.val[eras.val.length - 1]'hl).years.val *
        ((lrc_prev_cap input.initial_total_capital.val eras.val (eras.val.length - 1) +
          (eras.val[eras.val.length - 1]'hl).ending_total_capital.val) -
          (input.initial_total_capital.val + (eras.val[0]'h0).ending_total_capital.val)) : ℕ) : ℤ) := by
      omega
    have hrdz : (0 : ℤ) < (r.den.val : ℤ) := by omega
    constructor
    · intro hle; clear * - hcr hdz hrdz hle; nlinarith
    · intro hle; clear * - hcr hdz hrdz hle; nlinarith
  refine ⟨r, hr_eq, hiff, ?_⟩
  intro hpos_first hdestr_t
  have hr_le : r.num.val ≤ 0 := hiff.mp hdestr_t
  have hf_den : (0 : ℤ) < (a.first_era_return_on_capital.den.val : ℤ) := by
    have := (hspec.hfirst_roc h0).2.1; omega
  have hr_den : (0 : ℤ) < (r.den.val : ℤ) := by omega
  apply herod_iff.mpr
  clear * - hpos_first hr_le hf_den hr_den; nlinarith

/-- Two era records agree on all economic quantities except nominal stock dividends. -/
def LrcSameExceptStockDiv (e1 e2 : KernelCapitalEraSpec) : Prop :=
  e1.years = e2.years ∧
  e1.ending_total_capital = e2.ending_total_capital ∧
  e1.ending_common_equity = e2.ending_common_equity ∧
  e1.net_earnings = e2.net_earnings ∧
  e1.bond_interest = e2.bond_interest ∧
  e1.preferred_dividends = e2.preferred_dividends ∧
  e1.cash_common_dividends = e2.cash_common_dividends

private theorem lrc_lists_same_sums
    (init_cap init_eq : ℕ) (xs ys : List KernelCapitalEraSpec)
    (hlen : xs.length = ys.length)
    (heq : ∀ (k : ℕ) (hx : k < xs.length) (hy : k < ys.length),
      LrcSameExceptStockDiv (xs[k]'hx) (ys[k]'hy)) :
    lrc_last_cap init_cap xs = lrc_last_cap init_cap ys ∧
    lrc_last_eq init_eq xs = lrc_last_eq init_eq ys ∧
    lrc_sum_years xs = lrc_sum_years ys ∧
    lrc_sum_cap_years_2 init_cap xs = lrc_sum_cap_years_2 init_cap ys ∧
    lrc_sum_eq_years_2 init_eq xs = lrc_sum_eq_years_2 init_eq ys ∧
    lrc_sum_net_earnings xs = lrc_sum_net_earnings ys ∧
    lrc_sum_common_earnings xs = lrc_sum_common_earnings ys ∧
    lrc_sum_retained_earnings xs = lrc_sum_retained_earnings ys ∧
    lrc_sum_cash_dist xs = lrc_sum_cash_dist ys ∧
    lrc_sum_cash_common_div xs = lrc_sum_cash_common_div ys := by
  induction xs generalizing init_cap init_eq ys with
  | nil =>
    cases ys with
    | nil => simp [lrc_last_cap, lrc_last_eq, lrc_sum_years, lrc_sum_cap_years_2,
        lrc_sum_eq_years_2, lrc_sum_net_earnings, lrc_sum_common_earnings,
        lrc_sum_retained_earnings, lrc_sum_cash_dist, lrc_sum_cash_common_div]
    | cons _ _ => simp at hlen
  | cons x xr ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yr =>
      have h0 := heq 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      rcases h0 with ⟨hy, hc, he, hn, hb, hp, hcd⟩
      have htail : ∀ (k : ℕ) (hx : k < xr.length) (hy' : k < yr.length),
          LrcSameExceptStockDiv (xr[k]'hx) (yr[k]'hy') := by
        intro k hx hy'
        exact heq (k + 1) (by simp; omega) (by simp; omega)
      rcases ih x.ending_total_capital.val x.ending_common_equity.val yr (by simp at hlen; omega)
        htail with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [lrc_last_cap, ← hc]; exact h1
      · simp only [lrc_last_eq, ← he]; exact h2
      · simp only [lrc_sum_years, hy, h3]
      · simp only [lrc_sum_cap_years_2, hy, ← hc, h4]
      · simp only [lrc_sum_eq_years_2, hy, ← he, h5]
      · simp only [lrc_sum_net_earnings, hn, h6]
      · simp only [lrc_sum_common_earnings, lrc_era_common_earnings, hn, hb, hp, h7]
      · simp only [lrc_sum_retained_earnings, lrc_era_retained_earnings,
          lrc_era_common_earnings, hn, hb, hp, hcd, h8]
      · simp only [lrc_sum_cash_dist, lrc_era_cash_dist, hb, hp, hcd, h9]
      · simp only [lrc_sum_cash_common_div, hcd, h10]

private theorem lrc_prev_cap_eq_of_same
    (init_cap : ℕ) (xs ys : List KernelCapitalEraSpec)
    (hlen : xs.length = ys.length)
    (heq : ∀ (k : ℕ) (hx : k < xs.length) (hy : k < ys.length),
      LrcSameExceptStockDiv (xs[k]'hx) (ys[k]'hy))
    (k : ℕ) :
    lrc_prev_cap init_cap xs k = lrc_prev_cap init_cap ys k := by
  unfold lrc_prev_cap
  have htlen : (xs.take k).length = (ys.take k).length := by simp [hlen]
  have hteq : ∀ (j : ℕ) (hx : j < (xs.take k).length) (hy : j < (ys.take k).length),
      LrcSameExceptStockDiv ((xs.take k)[j]'hx) ((ys.take k)[j]'hy) := by
    intro j hx hy
    simp only [List.getElem_take]
    exact heq j (by simp at hx; omega) (by simp at hy; omega)
  exact (lrc_lists_same_sums init_cap 0 (xs.take k) (ys.take k) htlen hteq).1

private theorem lrc_prev_eq_eq_of_same
    (init_eq : ℕ) (xs ys : List KernelCapitalEraSpec)
    (hlen : xs.length = ys.length)
    (heq : ∀ (k : ℕ) (hx : k < xs.length) (hy : k < ys.length),
      LrcSameExceptStockDiv (xs[k]'hx) (ys[k]'hy))
    (k : ℕ) :
    lrc_prev_eq init_eq xs k = lrc_prev_eq init_eq ys k := by
  unfold lrc_prev_eq
  have htlen : (xs.take k).length = (ys.take k).length := by simp [hlen]
  have hteq : ∀ (j : ℕ) (hx : j < (xs.take k).length) (hy : j < (ys.take k).length),
      LrcSameExceptStockDiv ((xs.take k)[j]'hx) ((ys.take k)[j]'hy) := by
    intro j hx hy
    simp only [List.getElem_take]
    exact heq j (by simp at hx; omega) (by simp at hy; omega)
  exact (lrc_lists_same_sums 0 init_eq (xs.take k) (ys.take k) htlen hteq).2.1

/-- Theorem 6: Stock-dividend non-distribution invariance (Ch. 45, Corn Products Refining
    and Sears Roebuck): altering `stock_dividends_nominal` in any era leaves every
    capital, earnings, cash-distribution, retention, return, min/max, incremental-return,
    erosion, and destruction output identically equal. -/
theorem long_range_capital_stock_dividend_non_distribution_invariance
    (input : KernelLongRangeCapitalInput)
    (eras1 eras2 : Slice KernelCapitalEraSpec)
    (a1 a2 : KernelLongRangeCapitalAudit)
    (hspec1 : LongRangeCapitalAuditSpec input eras1 a1)
    (hspec2 : LongRangeCapitalAuditSpec input eras2 a2)
    (hlen : eras1.val.length = eras2.val.length)
    (hsame : ∀ (k : ℕ) (h1 : k < eras1.val.length) (h2 : k < eras2.val.length),
      LrcSameExceptStockDiv (eras1.val[k]'h1) (eras2.val[k]'h2)) :
    a1.total_years = a2.total_years ∧
    a1.final_total_capital = a2.final_total_capital ∧
    a1.net_total_capital_added = a2.net_total_capital_added ∧
    a1.final_common_equity = a2.final_common_equity ∧
    a1.net_common_equity_added = a2.net_common_equity_added ∧
    a1.cumulative_net_earnings = a2.cumulative_net_earnings ∧
    a1.cumulative_common_earnings = a2.cumulative_common_earnings ∧
    a1.cumulative_cash_distributions = a2.cumulative_cash_distributions ∧
    a1.cumulative_cash_common_dividends = a2.cumulative_cash_common_dividends ∧
    a1.cumulative_retained_earnings = a2.cumulative_retained_earnings ∧
    a1.clean_surplus_equity_gap = a2.clean_surplus_equity_gap ∧
    a1.weighted_avg_total_capital = a2.weighted_avg_total_capital ∧
    a1.weighted_avg_common_equity = a2.weighted_avg_common_equity ∧
    a1.earned_on_avg_capital = a2.earned_on_avg_capital ∧
    a1.paid_on_avg_capital = a2.paid_on_avg_capital ∧
    a1.retained_on_avg_capital = a2.retained_on_avg_capital ∧
    a1.earned_on_avg_common_equity = a2.earned_on_avg_common_equity ∧
    a1.paid_on_avg_common_equity = a2.paid_on_avg_common_equity ∧
    a1.retained_on_avg_common_equity = a2.retained_on_avg_common_equity ∧
    a1.min_era_return_on_capital = a2.min_era_return_on_capital ∧
    a1.max_era_return_on_capital = a2.max_era_return_on_capital ∧
    a1.min_era_roe = a2.min_era_roe ∧
    a1.max_era_roe = a2.max_era_roe ∧
    a1.first_era_return_on_capital = a2.first_era_return_on_capital ∧
    a1.final_era_return_on_capital = a2.final_era_return_on_capital ∧
    a1.incremental_return_on_added_capital = a2.incremental_return_on_added_capital ∧
    a1.capital_productivity_eroded = a2.capital_productivity_eroded ∧
    a1.reinvestment_earnings_destructive = a2.reinvestment_earnings_destructive := by
  rcases lrc_lists_same_sums input.initial_total_capital.val input.initial_common_equity.val
    eras1.val eras2.val hlen hsame with
    ⟨hlc, hle, hsy, hscy, hsey, hsne, hsce, hsre, hscd, hsccd⟩
  have hty : a1.total_years = a2.total_years := by
    have : a1.total_years.val = a2.total_years.val := by
      rw [hspec1.htotal_years, hspec2.htotal_years, hsy]
    clear * - this; scalar_tac
  have hfc : a1.final_total_capital = a2.final_total_capital := by
    have : a1.final_total_capital.val = a2.final_total_capital.val := by
      rw [hspec1.hfinal_cap, hspec2.hfinal_cap, hlc]
    clear * - this; scalar_tac
  have hnca : a1.net_total_capital_added = a2.net_total_capital_added := by
    have : a1.net_total_capital_added.val = a2.net_total_capital_added.val := by
      rw [hspec1.hnet_cap_added, hspec2.hnet_cap_added, hfc]
    clear * - this; scalar_tac
  have hfe : a1.final_common_equity = a2.final_common_equity := by
    have : a1.final_common_equity.val = a2.final_common_equity.val := by
      rw [hspec1.hfinal_eq, hspec2.hfinal_eq, hle]
    clear * - this; scalar_tac
  have hnea : a1.net_common_equity_added = a2.net_common_equity_added := by
    have : a1.net_common_equity_added.val = a2.net_common_equity_added.val := by
      rw [hspec1.hnet_eq_added, hspec2.hnet_eq_added, hfe]
    clear * - this; scalar_tac
  have hcn : a1.cumulative_net_earnings = a2.cumulative_net_earnings := by
    have : a1.cumulative_net_earnings.val = a2.cumulative_net_earnings.val := by
      rw [hspec1.hcum_net, hspec2.hcum_net, hsne]
    clear * - this; scalar_tac
  have hcc : a1.cumulative_common_earnings = a2.cumulative_common_earnings := by
    have : a1.cumulative_common_earnings.val = a2.cumulative_common_earnings.val := by
      rw [hspec1.hcum_common, hspec2.hcum_common, hsce]
    clear * - this; scalar_tac
  have hcd : a1.cumulative_cash_distributions = a2.cumulative_cash_distributions := by
    have : a1.cumulative_cash_distributions.val = a2.cumulative_cash_distributions.val := by
      rw [hspec1.hcum_dist, hspec2.hcum_dist, hscd]
    clear * - this; scalar_tac
  have hccd : a1.cumulative_cash_common_dividends = a2.cumulative_cash_common_dividends := by
    have : a1.cumulative_cash_common_dividends.val = a2.cumulative_cash_common_dividends.val := by
      rw [hspec1.hcum_cdiv, hspec2.hcum_cdiv, hsccd]
    clear * - this; scalar_tac
  have hcr : a1.cumulative_retained_earnings = a2.cumulative_retained_earnings := by
    have : a1.cumulative_retained_earnings.val = a2.cumulative_retained_earnings.val := by
      rw [hspec1.hcum_ret, hspec2.hcum_ret, hsre]
    clear * - this; scalar_tac
  have hgap : a1.clean_surplus_equity_gap = a2.clean_surplus_equity_gap := by
    have : a1.clean_surplus_equity_gap.val = a2.clean_surplus_equity_gap.val := by
      rw [hspec1.hclean_gap, hspec2.hclean_gap, hnea, hcr]
    clear * - this; scalar_tac
  have havgc : a1.weighted_avg_total_capital = a2.weighted_avg_total_capital := by
    have h1 := hspec1.havg_cap
    rw [hscy, hsy] at h1
    exact lrc_reduced_u128_unique h1 hspec2.havg_cap
  have havge : a1.weighted_avg_common_equity = a2.weighted_avg_common_equity := by
    have h1 := hspec1.havg_eq
    rw [hsey, hsy] at h1
    exact lrc_reduced_u128_unique h1 hspec2.havg_eq
  have hec : a1.earned_on_avg_capital = a2.earned_on_avg_capital := by
    have h1 := hspec1.hearned_cap
    rw [hcn, hscy] at h1
    exact lrc_reduced_i128_unique h1 hspec2.hearned_cap
  have hpc : a1.paid_on_avg_capital = a2.paid_on_avg_capital := by
    have h1 := hspec1.hpaid_cap
    rw [hcd, hscy] at h1
    exact lrc_reduced_u128_unique h1 hspec2.hpaid_cap
  have hrc : a1.retained_on_avg_capital = a2.retained_on_avg_capital := by
    have h1 := hspec1.hret_cap
    rw [hcr, hscy] at h1
    exact lrc_reduced_i128_unique h1 hspec2.hret_cap
  have hee : a1.earned_on_avg_common_equity = a2.earned_on_avg_common_equity := by
    have h1 := hspec1.hearned_eq
    rw [hcc, hsey] at h1
    exact lrc_reduced_i128_unique h1 hspec2.hearned_eq
  have hpe : a1.paid_on_avg_common_equity = a2.paid_on_avg_common_equity := by
    have h1 := hspec1.hpaid_eq
    rw [hccd, hsey] at h1
    exact lrc_reduced_u128_unique h1 hspec2.hpaid_eq
  have hre : a1.retained_on_avg_common_equity = a2.retained_on_avg_common_equity := by
    have h1 := hspec1.hret_eq
    rw [hcr, hsey] at h1
    exact lrc_reduced_i128_unique h1 hspec2.hret_eq
  have hmin_roc : a1.min_era_return_on_capital = a2.min_era_return_on_capital := by
    rcases hspec1.hmin_roc_attained with ⟨k1, hk1, hr1⟩
    rcases hspec2.hmin_roc_attained with ⟨k2, hk2, hr2⟩
    have hk1' : k1 < eras2.val.length := by omega
    have hk2' : k2 < eras1.val.length := by omega
    have hs1 := hsame k1 hk1 hk1'
    have hs2 := hsame k2 hk2' hk2
    have hpc1 := lrc_prev_cap_eq_of_same input.initial_total_capital.val eras1.val eras2.val hlen hsame k1
    have hpc2 := lrc_prev_cap_eq_of_same input.initial_total_capital.val eras1.val eras2.val hlen hsame k2
    have hle12 : a1.min_era_return_on_capital.num.val * (a2.min_era_return_on_capital.den.val : ℤ) ≤
        a2.min_era_return_on_capital.num.val * (a1.min_era_return_on_capital.den.val : ℤ) := by
      have h1_at_k2 := hspec1.hmin_roc_le k2 hk2'
      rw [hs2.1, hs2.2.1, hs2.2.2.2.1, hpc2] at h1_at_k2
      exact lrc_rat_le_of_cross (by have := hspec1.hmin_roc_red.1; omega)
        (by have := hr2.2.1; omega) hr2.1 h1_at_k2 hr2.2.2.2
    have hle21 : a2.min_era_return_on_capital.num.val * (a1.min_era_return_on_capital.den.val : ℤ) ≤
        a1.min_era_return_on_capital.num.val * (a2.min_era_return_on_capital.den.val : ℤ) := by
      have h2_at_k1 := hspec2.hmin_roc_le k1 hk1'
      rw [← hs1.1, ← hs1.2.1, ← hs1.2.2.2.1, ← hpc1] at h2_at_k1
      exact lrc_rat_le_of_cross (by have := hspec2.hmin_roc_red.1; omega)
        (by have := hr1.2.1; omega) hr1.1 h2_at_k1 hr1.2.2.2
    have heq_cross : a1.min_era_return_on_capital.num.val *
        (a2.min_era_return_on_capital.den.val : ℤ) =
        a2.min_era_return_on_capital.num.val * (a1.min_era_return_on_capital.den.val : ℤ) := by
      omega
    exact lrc_reduced_i128_unique
      ⟨hspec2.hmin_roc_red.1, hspec1.hmin_roc_red.1, hspec1.hmin_roc_red.2, heq_cross⟩
      ⟨hspec2.hmin_roc_red.1, hspec2.hmin_roc_red.1, hspec2.hmin_roc_red.2, rfl⟩
  have hmax_roc : a1.max_era_return_on_capital = a2.max_era_return_on_capital := by
    rcases hspec1.hmax_roc_attained with ⟨k1, hk1, hr1⟩
    rcases hspec2.hmax_roc_attained with ⟨k2, hk2, hr2⟩
    have hk1' : k1 < eras2.val.length := by omega
    have hk2' : k2 < eras1.val.length := by omega
    have hs1 := hsame k1 hk1 hk1'
    have hs2 := hsame k2 hk2' hk2
    have hpc1 := lrc_prev_cap_eq_of_same input.initial_total_capital.val eras1.val eras2.val hlen hsame k1
    have hpc2 := lrc_prev_cap_eq_of_same input.initial_total_capital.val eras1.val eras2.val hlen hsame k2
    have hge12 : a2.max_era_return_on_capital.num.val * (a1.max_era_return_on_capital.den.val : ℤ) ≤
        a1.max_era_return_on_capital.num.val * (a2.max_era_return_on_capital.den.val : ℤ) := by
      have h1_at_k2 := hspec1.hmax_roc_ge k2 hk2'
      rw [hs2.1, hs2.2.1, hs2.2.2.2.1, hpc2] at h1_at_k2
      exact lrc_rat_ge_of_cross (by have := hspec1.hmax_roc_red.1; omega)
        (by have := hr2.2.1; omega) hr2.1 h1_at_k2 hr2.2.2.2
    have hge21 : a1.max_era_return_on_capital.num.val * (a2.max_era_return_on_capital.den.val : ℤ) ≤
        a2.max_era_return_on_capital.num.val * (a1.max_era_return_on_capital.den.val : ℤ) := by
      have h2_at_k1 := hspec2.hmax_roc_ge k1 hk1'
      rw [← hs1.1, ← hs1.2.1, ← hs1.2.2.2.1, ← hpc1] at h2_at_k1
      exact lrc_rat_ge_of_cross (by have := hspec2.hmax_roc_red.1; omega)
        (by have := hr1.2.1; omega) hr1.1 h2_at_k1 hr1.2.2.2
    have heq_cross : a1.max_era_return_on_capital.num.val *
        (a2.max_era_return_on_capital.den.val : ℤ) =
        a2.max_era_return_on_capital.num.val * (a1.max_era_return_on_capital.den.val : ℤ) := by
      omega
    exact lrc_reduced_i128_unique
      ⟨hspec2.hmax_roc_red.1, hspec1.hmax_roc_red.1, hspec1.hmax_roc_red.2, heq_cross⟩
      ⟨hspec2.hmax_roc_red.1, hspec2.hmax_roc_red.1, hspec2.hmax_roc_red.2, rfl⟩
  have hmin_roe : a1.min_era_roe = a2.min_era_roe := by
    rcases hspec1.hmin_roe_attained with ⟨k1, hk1, hr1⟩
    rcases hspec2.hmin_roe_attained with ⟨k2, hk2, hr2⟩
    have hk1' : k1 < eras2.val.length := by omega
    have hk2' : k2 < eras1.val.length := by omega
    have hs1 := hsame k1 hk1 hk1'
    have hs2 := hsame k2 hk2' hk2
    have hpe1 := lrc_prev_eq_eq_of_same input.initial_common_equity.val eras1.val eras2.val hlen hsame k1
    have hpe2 := lrc_prev_eq_eq_of_same input.initial_common_equity.val eras1.val eras2.val hlen hsame k2
    have hce1 : lrc_era_common_earnings (eras1.val[k1]'hk1) =
        lrc_era_common_earnings (eras2.val[k1]'hk1') := by
      rcases hs1 with ⟨_, _, _, hne, hbi, hpd, _⟩
      unfold lrc_era_common_earnings; rw [hne, hbi, hpd]
    have hce2 : lrc_era_common_earnings (eras1.val[k2]'hk2') =
        lrc_era_common_earnings (eras2.val[k2]'hk2) := by
      rcases hs2 with ⟨_, _, _, hne, hbi, hpd, _⟩
      unfold lrc_era_common_earnings; rw [hne, hbi, hpd]
    have hle12 : a1.min_era_roe.num.val * (a2.min_era_roe.den.val : ℤ) ≤
        a2.min_era_roe.num.val * (a1.min_era_roe.den.val : ℤ) := by
      have h1_at_k2 := hspec1.hmin_roe_le k2 hk2'
      rw [hs2.1, hs2.2.2.1, hce2, hpe2] at h1_at_k2
      exact lrc_rat_le_of_cross (by have := hspec1.hmin_roe_red.1; omega)
        (by have := hr2.2.1; omega) hr2.1 h1_at_k2 hr2.2.2.2
    have hle21 : a2.min_era_roe.num.val * (a1.min_era_roe.den.val : ℤ) ≤
        a1.min_era_roe.num.val * (a2.min_era_roe.den.val : ℤ) := by
      have h2_at_k1 := hspec2.hmin_roe_le k1 hk1'
      rw [← hs1.1, ← hs1.2.2.1, ← hce1, ← hpe1] at h2_at_k1
      exact lrc_rat_le_of_cross (by have := hspec2.hmin_roe_red.1; omega)
        (by have := hr1.2.1; omega) hr1.1 h2_at_k1 hr1.2.2.2
    have heq_cross : a1.min_era_roe.num.val * (a2.min_era_roe.den.val : ℤ) =
        a2.min_era_roe.num.val * (a1.min_era_roe.den.val : ℤ) := by omega
    exact lrc_reduced_i128_unique
      ⟨hspec2.hmin_roe_red.1, hspec1.hmin_roe_red.1, hspec1.hmin_roe_red.2, heq_cross⟩
      ⟨hspec2.hmin_roe_red.1, hspec2.hmin_roe_red.1, hspec2.hmin_roe_red.2, rfl⟩
  have hmax_roe : a1.max_era_roe = a2.max_era_roe := by
    rcases hspec1.hmax_roe_attained with ⟨k1, hk1, hr1⟩
    rcases hspec2.hmax_roe_attained with ⟨k2, hk2, hr2⟩
    have hk1' : k1 < eras2.val.length := by omega
    have hk2' : k2 < eras1.val.length := by omega
    have hs1 := hsame k1 hk1 hk1'
    have hs2 := hsame k2 hk2' hk2
    have hpe1 := lrc_prev_eq_eq_of_same input.initial_common_equity.val eras1.val eras2.val hlen hsame k1
    have hpe2 := lrc_prev_eq_eq_of_same input.initial_common_equity.val eras1.val eras2.val hlen hsame k2
    have hce1 : lrc_era_common_earnings (eras1.val[k1]'hk1) =
        lrc_era_common_earnings (eras2.val[k1]'hk1') := by
      rcases hs1 with ⟨_, _, _, hne, hbi, hpd, _⟩
      unfold lrc_era_common_earnings; rw [hne, hbi, hpd]
    have hce2 : lrc_era_common_earnings (eras1.val[k2]'hk2') =
        lrc_era_common_earnings (eras2.val[k2]'hk2) := by
      rcases hs2 with ⟨_, _, _, hne, hbi, hpd, _⟩
      unfold lrc_era_common_earnings; rw [hne, hbi, hpd]
    have hge12 : a2.max_era_roe.num.val * (a1.max_era_roe.den.val : ℤ) ≤
        a1.max_era_roe.num.val * (a2.max_era_roe.den.val : ℤ) := by
      have h1_at_k2 := hspec1.hmax_roe_ge k2 hk2'
      rw [hs2.1, hs2.2.2.1, hce2, hpe2] at h1_at_k2
      exact lrc_rat_ge_of_cross (by have := hspec1.hmax_roe_red.1; omega)
        (by have := hr2.2.1; omega) hr2.1 h1_at_k2 hr2.2.2.2
    have hge21 : a1.max_era_roe.num.val * (a2.max_era_roe.den.val : ℤ) ≤
        a2.max_era_roe.num.val * (a1.max_era_roe.den.val : ℤ) := by
      have h2_at_k1 := hspec2.hmax_roe_ge k1 hk1'
      rw [← hs1.1, ← hs1.2.2.1, ← hce1, ← hpe1] at h2_at_k1
      exact lrc_rat_ge_of_cross (by have := hspec2.hmax_roe_red.1; omega)
        (by have := hr1.2.1; omega) hr1.1 h2_at_k1 hr1.2.2.2
    have heq_cross : a1.max_era_roe.num.val * (a2.max_era_roe.den.val : ℤ) =
        a2.max_era_roe.num.val * (a1.max_era_roe.den.val : ℤ) := by omega
    exact lrc_reduced_i128_unique
      ⟨hspec2.hmax_roe_red.1, hspec1.hmax_roe_red.1, hspec1.hmax_roe_red.2, heq_cross⟩
      ⟨hspec2.hmax_roe_red.1, hspec2.hmax_roe_red.1, hspec2.hmax_roe_red.2, rfl⟩
  have h01 : 0 < eras1.val.length := hspec1.hvalid.1
  have h02 : 0 < eras2.val.length := hspec2.hvalid.1
  have hl1 : eras1.val.length - 1 < eras1.val.length := by omega
  have hl2 : eras2.val.length - 1 < eras2.val.length := by omega
  have hs0 := hsame 0 h01 h02
  have hsL : LrcSameExceptStockDiv
      (eras1.val[eras1.val.length - 1]'hl1) (eras2.val[eras2.val.length - 1]'hl2) := by
    have := hsame (eras1.val.length - 1) hl1 (by omega)
    simpa [hlen] using this
  have hpcL : lrc_prev_cap input.initial_total_capital.val eras1.val (eras1.val.length - 1) =
      lrc_prev_cap input.initial_total_capital.val eras2.val (eras2.val.length - 1) := by
    rw [← hlen]
    exact lrc_prev_cap_eq_of_same input.initial_total_capital.val eras1.val eras2.val
      hlen hsame (eras1.val.length - 1)
  have hfirst : a1.first_era_return_on_capital = a2.first_era_return_on_capital := by
    have h1 := hspec1.hfirst_roc h01
    rw [hs0.1, hs0.2.1, hs0.2.2.2.1] at h1
    exact lrc_reduced_i128_unique h1 (hspec2.hfirst_roc h02)
  have hfinal : a1.final_era_return_on_capital = a2.final_era_return_on_capital := by
    have h1 := hspec1.hfinal_roc hl1
    rw [hsL.1, hsL.2.1, hsL.2.2.2.1, hpcL] at h1
    exact lrc_reduced_i128_unique h1 (hspec2.hfinal_roc hl2)
  have hcs0 : input.initial_total_capital.val + (eras1.val[0]'h01).ending_total_capital.val =
      input.initial_total_capital.val + (eras2.val[0]'h02).ending_total_capital.val := by
    rw [hs0.2.1]
  have hcsL : lrc_prev_cap input.initial_total_capital.val eras1.val (eras1.val.length - 1) +
        (eras1.val[eras1.val.length - 1]'hl1).ending_total_capital.val =
      lrc_prev_cap input.initial_total_capital.val eras2.val (eras2.val.length - 1) +
        (eras2.val[eras2.val.length - 1]'hl2).ending_total_capital.val := by
    rw [hpcL, hsL.2.1]
  have hinc_and_destr :
      a1.incremental_return_on_added_capital = a2.incremental_return_on_added_capital ∧
      a1.reinvestment_earnings_destructive = a2.reinvestment_earnings_destructive := by
    by_cases hgt : input.initial_total_capital.val + (eras1.val[0]'h01).ending_total_capital.val <
        lrc_prev_cap input.initial_total_capital.val eras1.val (eras1.val.length - 1) +
          (eras1.val[eras1.val.length - 1]'hl1).ending_total_capital.val
    · have hgt2 : input.initial_total_capital.val + (eras2.val[0]'h02).ending_total_capital.val <
          lrc_prev_cap input.initial_total_capital.val eras2.val (eras2.val.length - 1) +
            (eras2.val[eras2.val.length - 1]'hl2).ending_total_capital.val := by
        rw [← hcs0, ← hcsL]; exact hgt
      obtain ⟨r1, hr1_eq, hr1_red, hd1⟩ := (hspec1.hinc h01 hl1).2 hgt
      obtain ⟨r2, hr2_eq, hr2_red, hd2⟩ := (hspec2.hinc h02 hl2).2 hgt2
      have hr1_eq_2 : r1 = r2 := by
        rw [hs0.1, hsL.1, hs0.2.2.2.1, hsL.2.2.2.1, hcs0, hcsL] at hr1_red
        exact lrc_reduced_i128_unique hr1_red hr2_red
      have hdestr_eq : a1.reinvestment_earnings_destructive =
          a2.reinvestment_earnings_destructive := by
        apply Bool.eq_iff_iff.mpr
        rw [hd1, hd2, hs0.1, hsL.1, hs0.2.2.2.1, hsL.2.2.2.1]
      exact ⟨by rw [hr1_eq, hr2_eq, hr1_eq_2], hdestr_eq⟩
    · have hle1 : lrc_prev_cap input.initial_total_capital.val eras1.val (eras1.val.length - 1) +
          (eras1.val[eras1.val.length - 1]'hl1).ending_total_capital.val ≤
          input.initial_total_capital.val + (eras1.val[0]'h01).ending_total_capital.val := by
        omega
      have hle2 : lrc_prev_cap input.initial_total_capital.val eras2.val (eras2.val.length - 1) +
          (eras2.val[eras2.val.length - 1]'hl2).ending_total_capital.val ≤
          input.initial_total_capital.val + (eras2.val[0]'h02).ending_total_capital.val := by
        rw [← hcs0, ← hcsL]; exact hle1
      rcases (hspec1.hinc h01 hl1).1 hle1 with ⟨hn1, hd1⟩
      rcases (hspec2.hinc h02 hl2).1 hle2 with ⟨hn2, hd2⟩
      exact ⟨by rw [hn1, hn2], by rw [hd1, hd2]⟩
  have herod : a1.capital_productivity_eroded = a2.capital_productivity_eroded := by
    apply Bool.eq_iff_iff.mpr
    have he1 := hspec1.heroded h01 hl1
    have he2 := hspec2.heroded h02 hl2
    dsimp only at he1 he2
    rw [he1, he2, hcs0, hcsL, hfirst, hfinal]
  exact ⟨hty, hfc, hnca, hfe, hnea, hcn, hcc, hcd, hccd, hcr, hgap, havgc, havge,
    hec, hpc, hrc, hee, hpe, hre, hmin_roc, hmax_roc, hmin_roe, hmax_roe,
    hfirst, hfinal, hinc_and_destr.1, herod, hinc_and_destr.2⟩

/-- Theorem 7: Single-era collapse identity: when there is exactly one era,
    all five return-on-capital outputs collapse to the same reduced rational,
    all three return-on-equity outputs collapse to the same reduced rational,
    and incremental return / erosion / destruction are inactive. -/
theorem long_range_capital_single_era_collapse_identity
    (input : KernelLongRangeCapitalInput)
    (eras : Slice KernelCapitalEraSpec)
    (a : KernelLongRangeCapitalAudit)
    (hspec : LongRangeCapitalAuditSpec input eras a)
    (hlen1 : eras.val.length = 1) :
    a.min_era_return_on_capital = a.first_era_return_on_capital ∧
    a.first_era_return_on_capital = a.final_era_return_on_capital ∧
    a.final_era_return_on_capital = a.earned_on_avg_capital ∧
    a.earned_on_avg_capital = a.max_era_return_on_capital ∧
    a.min_era_roe = a.earned_on_avg_common_equity ∧
    a.earned_on_avg_common_equity = a.max_era_roe ∧
    a.incremental_return_on_added_capital = none ∧
    a.capital_productivity_eroded = false ∧
    a.reinvestment_earnings_destructive = false := by
  have h0 : 0 < eras.val.length := by omega
  have hl : eras.val.length - 1 < eras.val.length := by omega
  cases hlist : eras.val with
  | nil => simp [hlist] at hlen1
  | cons e rest =>
    have hrest : rest = [] := by
      have : rest.length = 0 := by rw [hlist] at hlen1; simpa using hlen1
      exact List.eq_nil_of_length_eq_zero this
    subst hrest
    have hfirst_e : LrcReducedI128 a.first_era_return_on_capital
        (2 * e.net_earnings.val)
        (e.years.val * (input.initial_total_capital.val + e.ending_total_capital.val)) := by
      have h := hspec.hfirst_roc h0
      simpa [hlist] using h
    have hfinal_e : LrcReducedI128 a.final_era_return_on_capital
        (2 * e.net_earnings.val)
        (e.years.val * (input.initial_total_capital.val + e.ending_total_capital.val)) := by
      have h := hspec.hfinal_roc hl
      simpa [hlist, lrc_prev_cap_zero] using h
    have hearned_e : LrcReducedI128 a.earned_on_avg_capital
        (2 * e.net_earnings.val)
        (e.years.val * (input.initial_total_capital.val + e.ending_total_capital.val)) := by
      have h := hspec.hearned_cap
      rw [hspec.hcum_net, hlist] at h
      simpa [lrc_sum_net_earnings, lrc_sum_cap_years_2] using h
    have hmin_roc_e : LrcReducedI128 a.min_era_return_on_capital
        (2 * e.net_earnings.val)
        (e.years.val * (input.initial_total_capital.val + e.ending_total_capital.val)) := by
      rcases hspec.hmin_roc_attained with ⟨k, hk, h⟩
      have hk0 : k = 0 := by omega
      subst hk0; simpa [hlist, lrc_prev_cap_zero] using h
    have hmax_roc_e : LrcReducedI128 a.max_era_return_on_capital
        (2 * e.net_earnings.val)
        (e.years.val * (input.initial_total_capital.val + e.ending_total_capital.val)) := by
      rcases hspec.hmax_roc_attained with ⟨k, hk, h⟩
      have hk0 : k = 0 := by omega
      subst hk0; simpa [hlist, lrc_prev_cap_zero] using h
    have hearned_roe_e : LrcReducedI128 a.earned_on_avg_common_equity
        (2 * lrc_era_common_earnings e)
        (e.years.val * (input.initial_common_equity.val + e.ending_common_equity.val)) := by
      have h := hspec.hearned_eq
      rw [hspec.hcum_common, hlist] at h
      simpa [lrc_sum_common_earnings, lrc_sum_eq_years_2] using h
    have hmin_roe_e : LrcReducedI128 a.min_era_roe
        (2 * lrc_era_common_earnings e)
        (e.years.val * (input.initial_common_equity.val + e.ending_common_equity.val)) := by
      rcases hspec.hmin_roe_attained with ⟨k, hk, h⟩
      have hk0 : k = 0 := by omega
      subst hk0; simpa [hlist, lrc_prev_eq_zero] using h
    have hmax_roe_e : LrcReducedI128 a.max_era_roe
        (2 * lrc_era_common_earnings e)
        (e.years.val * (input.initial_common_equity.val + e.ending_common_equity.val)) := by
      rcases hspec.hmax_roe_attained with ⟨k, hk, h⟩
      have hk0 : k = 0 := by omega
      subst hk0; simpa [hlist, lrc_prev_eq_zero] using h
    have hcs_eq : lrc_prev_cap input.initial_total_capital.val eras.val (eras.val.length - 1) +
        (eras.val[eras.val.length - 1]'hl).ending_total_capital.val =
        input.initial_total_capital.val + (eras.val[0]'h0).ending_total_capital.val := by
      simp [hlist, lrc_prev_cap_zero]
    rcases (hspec.hinc h0 hl).1 (le_of_eq hcs_eq) with ⟨hinc_none, hdestr_false⟩
    have herod_false : a.capital_productivity_eroded = false := by
      cases hb : a.capital_productivity_eroded with
      | false => rfl
      | true =>
        have ⟨hlt, _⟩ := (hspec.heroded h0 hl).mp hb
        omega
    exact ⟨lrc_reduced_i128_unique hmin_roc_e hfirst_e,
      lrc_reduced_i128_unique hfirst_e hfinal_e,
      lrc_reduced_i128_unique hfinal_e hearned_e,
      lrc_reduced_i128_unique hearned_e hmax_roc_e,
      lrc_reduced_i128_unique hmin_roe_e hearned_roe_e,
      lrc_reduced_i128_unique hearned_roe_e hmax_roe_e,
      hinc_none, herod_false, hdestr_false⟩

/-- Theorem 8: Comparative statics / monotonicity in cumulative earnings and cash common
    dividends: with capital bases fixed, higher cumulative net earnings (same distributions)
    raise common earnings, retained earnings, and all earned/retained return rates while
    leaving paid rates unchanged; higher cumulative cash common dividends (same net earnings,
    bond interest, and preferred dividends) raise paid rates on capital and common equity
    while reducing retained earnings and retained return rates. -/
theorem long_range_capital_earnings_and_cash_dividend_monotonicity
    (input : KernelLongRangeCapitalInput)
    (eras1 eras2 : Slice KernelCapitalEraSpec)
    (a1 a2 : KernelLongRangeCapitalAudit)
    (hspec1 : LongRangeCapitalAuditSpec input eras1 a1)
    (hspec2 : LongRangeCapitalAuditSpec input eras2 a2)
    (hcap_eq : lrc_sum_cap_years_2 input.initial_total_capital.val eras1.val =
      lrc_sum_cap_years_2 input.initial_total_capital.val eras2.val)
    (heq_eq : lrc_sum_eq_years_2 input.initial_common_equity.val eras1.val =
      lrc_sum_eq_years_2 input.initial_common_equity.val eras2.val) :
    ((a1.cumulative_cash_distributions = a2.cumulative_cash_distributions ∧
      a1.cumulative_cash_common_dividends = a2.cumulative_cash_common_dividends ∧
      a1.cumulative_net_earnings.val ≤ a2.cumulative_net_earnings.val) →
      a1.cumulative_common_earnings.val ≤ a2.cumulative_common_earnings.val ∧
      a1.cumulative_retained_earnings.val ≤ a2.cumulative_retained_earnings.val ∧
      a1.earned_on_avg_capital.num.val * (a2.earned_on_avg_capital.den.val : ℤ) ≤
        a2.earned_on_avg_capital.num.val * (a1.earned_on_avg_capital.den.val : ℤ) ∧
      a1.retained_on_avg_capital.num.val * (a2.retained_on_avg_capital.den.val : ℤ) ≤
        a2.retained_on_avg_capital.num.val * (a1.retained_on_avg_capital.den.val : ℤ) ∧
      a1.earned_on_avg_common_equity.num.val * (a2.earned_on_avg_common_equity.den.val : ℤ) ≤
        a2.earned_on_avg_common_equity.num.val * (a1.earned_on_avg_common_equity.den.val : ℤ) ∧
      a1.retained_on_avg_common_equity.num.val * (a2.retained_on_avg_common_equity.den.val : ℤ) ≤
        a2.retained_on_avg_common_equity.num.val * (a1.retained_on_avg_common_equity.den.val : ℤ) ∧
      a1.paid_on_avg_capital = a2.paid_on_avg_capital ∧
      a1.paid_on_avg_common_equity = a2.paid_on_avg_common_equity) ∧
    ((a1.cumulative_net_earnings = a2.cumulative_net_earnings ∧
      a1.cumulative_common_earnings = a2.cumulative_common_earnings ∧
      a1.cumulative_cash_common_dividends.val ≤ a2.cumulative_cash_common_dividends.val) →
      a2.cumulative_retained_earnings.val ≤ a1.cumulative_retained_earnings.val ∧
      a1.cumulative_cash_distributions.val ≤ a2.cumulative_cash_distributions.val ∧
      a1.paid_on_avg_capital.num.val * a2.paid_on_avg_capital.den.val ≤
        a2.paid_on_avg_capital.num.val * a1.paid_on_avg_capital.den.val ∧
      a1.paid_on_avg_common_equity.num.val * a2.paid_on_avg_common_equity.den.val ≤
        a2.paid_on_avg_common_equity.num.val * a1.paid_on_avg_common_equity.den.val ∧
      a2.retained_on_avg_capital.num.val * (a1.retained_on_avg_capital.den.val : ℤ) ≤
        a1.retained_on_avg_capital.num.val * (a2.retained_on_avg_capital.den.val : ℤ) ∧
      a2.retained_on_avg_common_equity.num.val * (a1.retained_on_avg_common_equity.den.val : ℤ) ≤
        a1.retained_on_avg_common_equity.num.val * (a2.retained_on_avg_common_equity.den.val : ℤ)) := by
  have hcons1 := long_range_capital_conservation_and_retention_identities input eras1 a1 hspec1
  have hcons2 := long_range_capital_conservation_and_retention_identities input eras2 a2 hspec2
  rcases hspec1.hearned_cap with ⟨hcy_pos, hec1_d, _, hec1_cr⟩
  rcases hspec2.hearned_cap with ⟨_, hec2_d, _, hec2_cr⟩
  rcases hspec1.hret_cap with ⟨_, hrc1_d, _, hrc1_cr⟩
  rcases hspec2.hret_cap with ⟨_, hrc2_d, _, hrc2_cr⟩
  rcases hspec1.hearned_eq with ⟨hey_pos, hee1_d, _, hee1_cr⟩
  rcases hspec2.hearned_eq with ⟨_, hee2_d, _, hee2_cr⟩
  rcases hspec1.hret_eq with ⟨_, hre1_d, _, hre1_cr⟩
  rcases hspec2.hret_eq with ⟨_, hre2_d, _, hre2_cr⟩
  rw [← hcap_eq] at hec2_cr hrc2_cr
  rw [← heq_eq] at hee2_cr hre2_cr
  have hcyz : (0 : ℤ) < (lrc_sum_cap_years_2 input.initial_total_capital.val eras1.val : ℤ) := by
    omega
  have heyz : (0 : ℤ) < (lrc_sum_eq_years_2 input.initial_common_equity.val eras1.val : ℤ) := by
    omega
  constructor
  · rintro ⟨hdist_eq, hcdiv_eq, hnet_le⟩
    have hret_le : a1.cumulative_retained_earnings.val ≤ a2.cumulative_retained_earnings.val := by
      have := hcons1.2.2.1
      have := hcons2.2.2.1
      rw [hdist_eq] at *
      omega
    have hcom_le : a1.cumulative_common_earnings.val ≤ a2.cumulative_common_earnings.val := by
      have := hcons1.2.2.2.1
      have := hcons2.2.2.2.1
      rw [hcdiv_eq] at *
      omega
    have hpaid_c_eq : a1.paid_on_avg_capital = a2.paid_on_avg_capital := by
      have h1 := hspec1.hpaid_cap
      rw [hdist_eq, hcap_eq] at h1
      exact lrc_reduced_u128_unique h1 hspec2.hpaid_cap
    have hpaid_e_eq : a1.paid_on_avg_common_equity = a2.paid_on_avg_common_equity := by
      have h1 := hspec1.hpaid_eq
      rw [hcdiv_eq, heq_eq] at h1
      exact lrc_reduced_u128_unique h1 hspec2.hpaid_eq
    have hd_ec1 : (0 : ℤ) < (a1.earned_on_avg_capital.den.val : ℤ) := by omega
    have hd_ec2 : (0 : ℤ) < (a2.earned_on_avg_capital.den.val : ℤ) := by omega
    have hd_rc1 : (0 : ℤ) < (a1.retained_on_avg_capital.den.val : ℤ) := by omega
    have hd_rc2 : (0 : ℤ) < (a2.retained_on_avg_capital.den.val : ℤ) := by omega
    have hd_ee1 : (0 : ℤ) < (a1.earned_on_avg_common_equity.den.val : ℤ) := by omega
    have hd_ee2 : (0 : ℤ) < (a2.earned_on_avg_common_equity.den.val : ℤ) := by omega
    have hd_re1 : (0 : ℤ) < (a1.retained_on_avg_common_equity.den.val : ℤ) := by omega
    have hd_re2 : (0 : ℤ) < (a2.retained_on_avg_common_equity.den.val : ℤ) := by omega
    refine ⟨hcom_le, hret_le, ?_, ?_, ?_, ?_, hpaid_c_eq, hpaid_e_eq⟩
    · exact lrc_rat_mono_of_num_le hd_ec1 hd_ec2 hcy_pos hec1_cr hec2_cr (by omega)
    · exact lrc_rat_mono_of_num_le hd_rc1 hd_rc2 hcy_pos hrc1_cr hrc2_cr (by omega)
    · exact lrc_rat_mono_of_num_le hd_ee1 hd_ee2 hey_pos hee1_cr hee2_cr (by omega)
    · exact lrc_rat_mono_of_num_le hd_re1 hd_re2 hey_pos hre1_cr hre2_cr (by omega)
  · rintro ⟨hnet_eq, hcom_eq, hcdiv_le⟩
    have hret_ge : a2.cumulative_retained_earnings.val ≤ a1.cumulative_retained_earnings.val := by
      have := hcons1.2.2.2.1
      have := hcons2.2.2.2.1
      rw [hcom_eq] at *
      omega
    have hdist_le : a1.cumulative_cash_distributions.val ≤ a2.cumulative_cash_distributions.val := by
      have := hcons1.2.2.1
      have := hcons2.2.2.1
      rw [hnet_eq] at *
      omega
    rcases hspec1.hpaid_cap with ⟨_, hpc1_d, _, hpc1_cr⟩
    rcases hspec2.hpaid_cap with ⟨_, hpc2_d, _, hpc2_cr⟩
    rcases hspec1.hpaid_eq with ⟨_, hpe1_d, _, hpe1_cr⟩
    rcases hspec2.hpaid_eq with ⟨_, hpe2_d, _, hpe2_cr⟩
    rw [← hcap_eq] at hpc2_cr
    rw [← heq_eq] at hpe2_cr
    have hd_rc1 : (0 : ℤ) < (a1.retained_on_avg_capital.den.val : ℤ) := by omega
    have hd_rc2 : (0 : ℤ) < (a2.retained_on_avg_capital.den.val : ℤ) := by omega
    have hd_re1 : (0 : ℤ) < (a1.retained_on_avg_common_equity.den.val : ℤ) := by omega
    have hd_re2 : (0 : ℤ) < (a2.retained_on_avg_common_equity.den.val : ℤ) := by omega
    refine ⟨hret_ge, hdist_le, ?_, ?_, ?_, ?_⟩
    · have hmul : (a1.paid_on_avg_capital.num.val * a2.paid_on_avg_capital.den.val) *
          lrc_sum_cap_years_2 input.initial_total_capital.val eras1.val ≤
          (a2.paid_on_avg_capital.num.val * a1.paid_on_avg_capital.den.val) *
          lrc_sum_cap_years_2 input.initial_total_capital.val eras1.val := by
        have h1 : (a1.paid_on_avg_capital.num.val * a2.paid_on_avg_capital.den.val) *
            lrc_sum_cap_years_2 input.initial_total_capital.val eras1.val =
            (2 * a1.cumulative_cash_distributions.val) *
              (a1.paid_on_avg_capital.den.val * a2.paid_on_avg_capital.den.val) := by
          calc (a1.paid_on_avg_capital.num.val * a2.paid_on_avg_capital.den.val) *
              lrc_sum_cap_years_2 input.initial_total_capital.val eras1.val
            = (a1.paid_on_avg_capital.num.val *
                lrc_sum_cap_years_2 input.initial_total_capital.val eras1.val) *
              a2.paid_on_avg_capital.den.val := by ring
            _ = (2 * a1.cumulative_cash_distributions.val * a1.paid_on_avg_capital.den.val) *
              a2.paid_on_avg_capital.den.val := by rw [hpc1_cr]
            _ = _ := by ring
        have h2 : (a2.paid_on_avg_capital.num.val * a1.paid_on_avg_capital.den.val) *
            lrc_sum_cap_years_2 input.initial_total_capital.val eras1.val =
            (2 * a2.cumulative_cash_distributions.val) *
              (a1.paid_on_avg_capital.den.val * a2.paid_on_avg_capital.den.val) := by
          calc (a2.paid_on_avg_capital.num.val * a1.paid_on_avg_capital.den.val) *
              lrc_sum_cap_years_2 input.initial_total_capital.val eras1.val
            = (a2.paid_on_avg_capital.num.val *
                lrc_sum_cap_years_2 input.initial_total_capital.val eras1.val) *
              a1.paid_on_avg_capital.den.val := by ring
            _ = (2 * a2.cumulative_cash_distributions.val * a2.paid_on_avg_capital.den.val) *
              a1.paid_on_avg_capital.den.val := by rw [hpc2_cr]
            _ = _ := by ring
        rw [h1, h2]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdist_le)
      exact Nat.le_of_mul_le_mul_right hmul hcy_pos
    · have hmul : (a1.paid_on_avg_common_equity.num.val * a2.paid_on_avg_common_equity.den.val) *
          lrc_sum_eq_years_2 input.initial_common_equity.val eras1.val ≤
          (a2.paid_on_avg_common_equity.num.val * a1.paid_on_avg_common_equity.den.val) *
          lrc_sum_eq_years_2 input.initial_common_equity.val eras1.val := by
        have h1 : (a1.paid_on_avg_common_equity.num.val * a2.paid_on_avg_common_equity.den.val) *
            lrc_sum_eq_years_2 input.initial_common_equity.val eras1.val =
            (2 * a1.cumulative_cash_common_dividends.val) *
              (a1.paid_on_avg_common_equity.den.val * a2.paid_on_avg_common_equity.den.val) := by
          calc (a1.paid_on_avg_common_equity.num.val * a2.paid_on_avg_common_equity.den.val) *
              lrc_sum_eq_years_2 input.initial_common_equity.val eras1.val
            = (a1.paid_on_avg_common_equity.num.val *
                lrc_sum_eq_years_2 input.initial_common_equity.val eras1.val) *
              a2.paid_on_avg_common_equity.den.val := by ring
            _ = (2 * a1.cumulative_cash_common_dividends.val * a1.paid_on_avg_common_equity.den.val) *
              a2.paid_on_avg_common_equity.den.val := by rw [hpe1_cr]
            _ = _ := by ring
        have h2 : (a2.paid_on_avg_common_equity.num.val * a1.paid_on_avg_common_equity.den.val) *
            lrc_sum_eq_years_2 input.initial_common_equity.val eras1.val =
            (2 * a2.cumulative_cash_common_dividends.val) *
              (a1.paid_on_avg_common_equity.den.val * a2.paid_on_avg_common_equity.den.val) := by
          calc (a2.paid_on_avg_common_equity.num.val * a1.paid_on_avg_common_equity.den.val) *
              lrc_sum_eq_years_2 input.initial_common_equity.val eras1.val
            = (a2.paid_on_avg_common_equity.num.val *
                lrc_sum_eq_years_2 input.initial_common_equity.val eras1.val) *
              a1.paid_on_avg_common_equity.den.val := by ring
            _ = (2 * a2.cumulative_cash_common_dividends.val * a2.paid_on_avg_common_equity.den.val) *
              a1.paid_on_avg_common_equity.den.val := by rw [hpe2_cr]
            _ = _ := by ring
        rw [h1, h2]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcdiv_le)
      exact Nat.le_of_mul_le_mul_right hmul hey_pos
    · exact lrc_rat_mono_of_num_le hd_rc2 hd_rc1 hcy_pos hrc2_cr hrc1_cr (by omega)
    · exact lrc_rat_mono_of_num_le hd_re2 hd_re1 hey_pos hre2_cr hre1_cr (by omega)

end SecurityAnalysis
