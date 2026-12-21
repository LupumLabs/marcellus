/-
  Machine-checked proofs of Ch. 8 & Ch. 15 multi-year bond coverage,
  average/min/max mediant bounds, pro-forma debt-growth dominance,
  margin-of-safety algebraic identity, and operating-deficit detection
  (Graham and Dodd, Security Analysis, Ch. 8, pp. 117-122; Ch. 15, pp. 180-191).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.Waterfall
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.bond_coverage
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.waterfall
open SecurityAnalysis.Generated.wide

namespace SecurityAnalysis

private theorem bind_wp_bc {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem u128_checked_add_wp_bc (x y : Std.U128) :
    lift (U128.checked_add x y) ⦃ o =>
      match o with
      | some z => z.val = x.val + y.val
      | none => True ⦄ := by
  have h := U128.checked_add_bv_spec x y
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_add x y with
  | none => trivial
  | some z => rw [hm] at h; exact h.2.1

private theorem usize_checked_add_wp_bc (x y : Std.Usize) :
    lift (Usize.checked_add x y) ⦃ o =>
      match o with
      | some z => z.val = x.val + y.val
      | none => True ⦄ := by
  have h := Usize.checked_add_bv_spec x y
  simp only [lift, WP.spec_ok]
  cases hm : Usize.checked_add x y with
  | none => trivial
  | some z => rw [hm] at h; exact h.2.1

/-- Pure specification of `KernelMarginOfSafety` for `(earnings, charges)`. -/
def MarginOfSafetyMatches (earnings : Std.I128) (charges : Std.U128) :
    KernelMarginOfSafety → Prop
  | .PositiveEarnings r =>
      0 < earnings.val ∧ 0 < r.den.val ∧
      ratVal r = ((earnings.val : ℚ) - (charges.val : ℚ)) / (earnings.val : ℚ)
  | .NonPositiveEarnings e c =>
      earnings.val ≤ 0 ∧ e = earnings ∧ c = charges

/-- Structural validity invariant of a `KernelCoverageOutcome`:
    every `NonNegativeEarnings` carries a strictly positive charge denominator. -/
def ValidCoverageOutcome : KernelCoverageOutcome → Prop
  | .NoPriorCharges _ => True
  | .NonNegativeEarnings _ c => 0 < c.val
  | .OperatingDeficit _ c _ => 0 < c.val

private theorem validCoverage_of_matches {e : Std.I128} {c : Std.U128} {o : KernelCoverageOutcome}
    (h : CoverageMatches e c o) : ValidCoverageOutcome o := by
  cases o with
  | NoPriorCharges _ => trivial
  | NonNegativeEarnings _ _ => rcases h with ⟨hc, _, _, rfl⟩; exact hc
  | OperatingDeficit _ _ _ => rcases h with ⟨hc, _, _, rfl, _⟩; exact hc

private theorem coverageMatches_unique {e : Std.I128} {c : Std.U128} {o1 o2 : KernelCoverageOutcome}
    (h1 : CoverageMatches e c o1) (h2 : CoverageMatches e c o2) : o1 = o2 := by
  cases o1 with
  | NoPriorCharges e1 =>
    cases o2 with
    | NoPriorCharges e2 => rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, rfl⟩; rfl
    | NonNegativeEarnings _ _ => rcases h1 with ⟨hc0, _⟩; rcases h2 with ⟨hcpos, _⟩; omega
    | OperatingDeficit _ _ _ => rcases h1 with ⟨hc0, _⟩; rcases h2 with ⟨hcpos, _⟩; omega
  | NonNegativeEarnings e1 c1 =>
    cases o2 with
    | NoPriorCharges _ => rcases h1 with ⟨hcpos, _⟩; rcases h2 with ⟨hc0, _⟩; omega
    | NonNegativeEarnings e2 c2 =>
      rcases h1 with ⟨_, _, he1, rfl⟩; rcases h2 with ⟨_, _, he2, rfl⟩
      have he : e1 = e2 := UScalar.eq_of_val_eq (by omega)
      subst he; rfl
    | OperatingDeficit _ _ _ => rcases h1 with ⟨_, hge, _⟩; rcases h2 with ⟨_, hlt, _⟩; omega
  | OperatingDeficit e1 c1 s1 =>
    cases o2 with
    | NoPriorCharges _ => rcases h1 with ⟨hcpos, _⟩; rcases h2 with ⟨hc0, _⟩; omega
    | NonNegativeEarnings _ _ => rcases h1 with ⟨_, hlt, _⟩; rcases h2 with ⟨_, hge, _⟩; omega
    | OperatingDeficit e2 c2 s2 =>
      rcases h1 with ⟨_, _, rfl, rfl, hs1⟩; rcases h2 with ⟨_, _, rfl, rfl, hs2⟩
      have hs : s1 = s2 := UScalar.eq_of_val_eq (by omega)
      subst hs; rfl

/-- Qualitative rank of a `KernelCoverageOutcome` in Graham and Dodd's total
    ordering: `OperatingDeficit (0) < NoPriorCharges(<0) (1) < NonNegativeEarnings (2) < NoPriorCharges(≥0) (3)`. -/
def coverageRankNat : KernelCoverageOutcome → Nat
  | .OperatingDeficit _ _ _ => 0
  | .NoPriorCharges e => if e.val < 0 then 1 else 3
  | .NonNegativeEarnings _ _ => 2

/-- Strict weak order predicate on valid outcomes (strict total order on ratio
    equivalence classes) matching `coverage_outcome_lt`. -/
def coverageLt (a b : KernelCoverageOutcome) : Prop :=
  coverageRankNat a < coverageRankNat b ∨
  (coverageRankNat a = coverageRankNat b ∧
    match a, b with
    | .NoPriorCharges ea, .NoPriorCharges eb => ea.val < eb.val
    | .NonNegativeEarnings ea ca, .NonNegativeEarnings eb cb =>
        ea.val * cb.val < eb.val * ca.val
    | .OperatingDeficit _ _ sa, .OperatingDeficit _ _ sb => sb.val < sa.val
    | _, _ => False)

/-- Non-strict coverage preorder induced by `coverageLt`. -/
def coverageLe (a b : KernelCoverageOutcome) : Prop := ¬ coverageLt b a

private theorem coverageLt_irrefl (a : KernelCoverageOutcome) : ¬ coverageLt a a := by
  intro h
  rcases h with hlt | ⟨_, hm⟩
  · omega
  · cases a <;> dsimp only at hm <;> omega

private theorem coverageLe_refl (a : KernelCoverageOutcome) : coverageLe a a :=
  coverageLt_irrefl a

private theorem coverageLt_asymm {a b : KernelCoverageOutcome}
    (h : coverageLt a b) : ¬ coverageLt b a := by
  intro h2
  rcases h with hlt1 | ⟨heq1, hm1⟩ <;> rcases h2 with hlt2 | ⟨heq2, hm2⟩
  · omega
  · omega
  · omega
  · cases a <;> cases b <;> dsimp only at hm1 hm2 <;> try contradiction
    all_goals omega

private theorem coverageLe_of_lt {a b : KernelCoverageOutcome}
    (h : coverageLt a b) : coverageLe a b :=
  coverageLt_asymm h

private theorem coverageLe_trans {a b c : KernelCoverageOutcome}
    (ha : ValidCoverageOutcome a) (hb : ValidCoverageOutcome b) (hc : ValidCoverageOutcome c)
    (hab : coverageLe a b) (hbc : coverageLe b c) : coverageLe a c := by
  intro hca
  have hrab : coverageRankNat a ≤ coverageRankNat b := by
    by_contra hgt; exact hab (Or.inl (by omega))
  have hrbc : coverageRankNat b ≤ coverageRankNat c := by
    by_contra hgt; exact hbc (Or.inl (by omega))
  rcases hca with hrca | ⟨heqca, hmca⟩
  · omega
  · have hr_ab : coverageRankNat a = coverageRankNat b := by omega
    have hr_bc : coverageRankNat b = coverageRankNat c := by omega
    cases a with
    | NoPriorCharges ea =>
      cases c with
      | NoPriorCharges ec =>
        cases b with
        | NoPriorCharges eb =>
          have h1 : ea.val ≤ eb.val := by
            by_contra hlt; exact hab (Or.inr ⟨hr_ab.symm, by omega⟩)
          have h2 : eb.val ≤ ec.val := by
            by_contra hlt; exact hbc (Or.inr ⟨hr_bc.symm, by omega⟩)
          dsimp only at hmca; omega
        | NonNegativeEarnings _ _ =>
          simp only [coverageRankNat] at hr_ab; split_ifs at hr_ab <;> omega
        | OperatingDeficit _ _ _ =>
          simp only [coverageRankNat] at hr_ab; split_ifs at hr_ab
      | NonNegativeEarnings _ _ => simp at hmca
      | OperatingDeficit _ _ _ => simp at hmca
    | NonNegativeEarnings ea ca =>
      cases c with
      | NonNegativeEarnings ec cc =>
        cases b with
        | NonNegativeEarnings eb cb =>
          have hca_pos : 0 < ca.val := ha
          have hcb_pos : 0 < cb.val := hb
          have hcc_pos : 0 < cc.val := hc
          have h1 : ea.val * cb.val ≤ eb.val * ca.val := by
            by_contra hlt; exact hab (Or.inr ⟨hr_ab.symm, by omega⟩)
          have h2 : eb.val * cc.val ≤ ec.val * cb.val := by
            by_contra hlt; exact hbc (Or.inr ⟨hr_bc.symm, by omega⟩)
          dsimp only at hmca
          have h1' : ea.val * cb.val * cc.val ≤ eb.val * ca.val * cc.val :=
            Nat.mul_le_mul_right cc.val h1
          have h2' : eb.val * cc.val * ca.val ≤ ec.val * cb.val * ca.val :=
            Nat.mul_le_mul_right ca.val h2
          have hmul : ea.val * cc.val * cb.val ≤ ec.val * ca.val * cb.val := by
            calc
              ea.val * cc.val * cb.val = ea.val * cb.val * cc.val := by ring
              _ ≤ eb.val * ca.val * cc.val := h1'
              _ = eb.val * cc.val * ca.val := by ring
              _ ≤ ec.val * cb.val * ca.val := h2'
              _ = ec.val * ca.val * cb.val := by ring
          have hlt' : ec.val * ca.val * cb.val < ea.val * cc.val * cb.val :=
            Nat.mul_lt_mul_of_pos_right hmca hcb_pos
          omega
        | NoPriorCharges _ =>
          simp only [coverageRankNat] at hr_ab; split_ifs at hr_ab <;> omega
        | OperatingDeficit _ _ _ =>
          simp only [coverageRankNat] at hr_ab; omega
      | NoPriorCharges _ => simp at hmca
      | OperatingDeficit _ _ _ => simp at hmca
    | OperatingDeficit ea ca sa =>
      cases c with
      | OperatingDeficit ec cc sc =>
        cases b with
        | OperatingDeficit eb cb sb =>
          have h1 : sb.val ≤ sa.val := by
            by_contra hlt; exact hab (Or.inr ⟨hr_ab.symm, by omega⟩)
          have h2 : sc.val ≤ sb.val := by
            by_contra hlt; exact hbc (Or.inr ⟨hr_bc.symm, by omega⟩)
          dsimp only at hmca; omega
        | NoPriorCharges _ =>
          simp only [coverageRankNat] at hr_ab; split_ifs at hr_ab
        | NonNegativeEarnings _ _ =>
          simp only [coverageRankNat] at hr_ab; omega
      | NoPriorCharges _ => simp at hmca
      | NonNegativeEarnings _ _ => simp at hmca

/-- Exact mathematical sum of period earnings across a list of coverage periods. -/
def periodEarningsSum : List KernelCoveragePeriod → Int
  | [] => 0
  | p :: ps => p.earnings_before_charges.val + periodEarningsSum ps

/-- Exact mathematical sum of period historical fixed charges. -/
def periodChargesSum : List KernelCoveragePeriod → Nat
  | [] => 0
  | p :: ps => p.fixed_charges.val + periodChargesSum ps

/-- Exact count of periods with strictly negative earnings before charges. -/
def deficitCount : List KernelCoveragePeriod → Nat
  | [] => 0
  | p :: ps => (if p.earnings_before_charges.val < 0 then 1 else 0) + deficitCount ps

private theorem periodEarningsSum_take_succ (l : List KernelCoveragePeriod) (k : Nat) (hk : k < l.length) :
    periodEarningsSum (l.take (k + 1)) =
      periodEarningsSum (l.take k) + l[k].earnings_before_charges.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [periodEarningsSum]
  | cons x xs ih => simp [periodEarningsSum, ih]; omega

private theorem periodChargesSum_take_succ (l : List KernelCoveragePeriod) (k : Nat) (hk : k < l.length) :
    periodChargesSum (l.take (k + 1)) =
      periodChargesSum (l.take k) + l[k].fixed_charges.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [periodChargesSum]
  | cons x xs ih => simp [periodChargesSum, ih]; omega

private theorem deficitCount_take_succ (l : List KernelCoveragePeriod) (k : Nat) (hk : k < l.length) :
    deficitCount (l.take (k + 1)) =
      deficitCount (l.take k) + (if l[k].earnings_before_charges.val < 0 then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [deficitCount]
  | cons x xs ih => simp [deficitCount, ih]; omega

private theorem deficitCount_eq_zero_iff (l : List KernelCoveragePeriod) :
    deficitCount l = 0 ↔ ∀ (k : Nat) (hk : k < l.length), 0 ≤ (l[k]'hk).earnings_before_charges.val := by
  induction l with
  | nil =>
    simp [deficitCount]
  | cons p ps ih =>
    simp only [deficitCount, List.length_cons]
    constructor
    · intro h0 k hk
      have hp0 : (if p.earnings_before_charges.val < 0 then 1 else 0) = 0 := by omega
      have hps0 : deficitCount ps = 0 := by omega
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        by_contra hneg
        have : p.earnings_before_charges.val < 0 := by omega
        simp [this] at hp0
      | succ k' =>
        simp only [List.getElem_cons_succ]
        exact (ih.mp hps0) k' (by omega)
    · intro hall
      have hp_ge : 0 ≤ p.earnings_before_charges.val := hall 0 (by omega)
      have hp_not_lt : ¬ p.earnings_before_charges.val < 0 := by omega
      have hps0 : deficitCount ps = 0 := ih.mpr (fun k' hk' => hall (k' + 1) (by omega))
      simp [hp_not_lt, hps0]

/-- **Margin of Safety Specification (Ch. 8 & Ch. 15)**:
    Whenever `compute_margin_of_safety earnings charges` returns `.Ok m`,
    `m` matches `MarginOfSafetyMatches earnings charges m` (in particular,
    for positive earnings `ratVal r = (earnings - charges) / earnings` in `ℚ`). -/
@[step]
theorem compute_margin_of_safety_spec (earnings : Std.I128) (charges : Std.U128) :
    compute_margin_of_safety earnings charges ⦃ res =>
      match res with
      | .Ok m => MarginOfSafetyMatches earnings charges m
      | .Err _ => True ⦄ := by
  unfold compute_margin_of_safety
  by_cases hle0 : earnings <= 0#i128
  · rw [if_pos hle0]
    simp only [WP.spec_ok, MarginOfSafetyMatches]
    have hle_val : earnings.val ≤ 0 := by
      have : earnings.val ≤ (0#i128 : Std.I128).val := by simpa [IScalar.le_equiv] using hle0
      have h0 : (0#i128 : Std.I128).val = 0 := by scalar_tac
      omega
    exact ⟨hle_val, trivial, trivial⟩
  · rw [if_neg hle0]
    have he_pos : 0 < earnings.val := by
      by_contra h
      apply hle0
      have h0 : (0#i128 : Std.I128).val = 0 := by scalar_tac
      simpa [IScalar.le_equiv, h0] using (show earnings.val ≤ 0 by omega)
    apply bind_wp_bc (non_negative_i128_to_u128_spec earnings)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some e_u =>
      rcases ho with ⟨heu_eq, _⟩
      have heu_pos : 0 < e_u.val := by omega
      apply bind_wp_bc (gcd_u128_spec e_u charges)
      intro g hg
      have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ heu_pos
      apply bind_wp_bc (U128.div_spec (x := e_u) (y := g) (by omega))
      intro e_red he_red
      apply bind_wp_bc (U128.div_spec (x := charges) (y := g) (by omega))
      intro c_red hc_red
      have he_mul : e_red.val * g.val = e_u.val := by
        rw [he_red, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hc_mul : c_red.val * g.val = charges.val := by
        rw [hc_red, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have hered_pos : 0 < e_red.val := by
        by_contra h0; have hz : e_red.val = 0 := by omega
        rw [hz, zero_mul] at he_mul; omega
      apply bind_wp_bc (checked_sub_u128_to_i128_spec e_red c_red)
      intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some numerator =>
        have hnum_eq : numerator.val = (e_red.val : Int) - (c_red.val : Int) := ho1
        apply bind_wp_bc (reduce_rational_i128_spec numerator e_red)
        intro r hr
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok ratio =>
          simp only [WP.spec_ok, MarginOfSafetyMatches]
          rcases hr with ⟨_, hden_pos, _, _, hrat⟩
          refine ⟨he_pos, hden_pos, ?_⟩
          rw [hrat]
          have he_q : (earnings.val : ℚ) = (e_u.val : ℚ) := by exact_mod_cast heu_eq.symm
          have hnum_q : (numerator.val : ℚ) = (e_red.val : ℚ) - (c_red.val : ℚ) := by
            exact_mod_cast hnum_eq
          have he_red_q : (e_red.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have heu_q : (e_u.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [he_q, hnum_q, div_eq_div_iff he_red_q heu_q]
          have h1 : (e_u.val : ℚ) = (e_red.val : ℚ) * (g.val : ℚ) := by exact_mod_cast he_mul.symm
          have h2 : (charges.val : ℚ) = (c_red.val : ℚ) * (g.val : ℚ) := by exact_mod_cast hc_mul.symm
          rw [h1, h2]; ring

private theorem coverage_rank_spec :
    (c : KernelCoverageOutcome) →
    coverage_rank c ⦃ r => r.val = coverageRankNat c ⦄
  | .NoPriorCharges e => by
    unfold coverage_rank
    dsimp only
    by_cases hlt : e < 0#i128
    · rw [if_pos hlt]; simp only [WP.spec_ok, coverageRankNat]
      have he : e.val < 0 := by
        have h0 : (0#i128 : Std.I128).val = 0 := by scalar_tac
        simpa [IScalar.lt_equiv, h0] using hlt
      simp only [he, ↓reduceIte]; scalar_tac
    · rw [if_neg hlt]; simp only [WP.spec_ok, coverageRankNat]
      have he : ¬ e.val < 0 := by
        intro hneg; apply hlt
        have h0 : (0#i128 : Std.I128).val = 0 := by scalar_tac
        simpa [IScalar.lt_equiv, h0] using hneg
      simp only [he, ↓reduceIte]; scalar_tac
  | .NonNegativeEarnings _ _ => by
    unfold coverage_rank
    simp only [WP.spec_ok, coverageRankNat]; scalar_tac
  | .OperatingDeficit _ _ _ => by
    unfold coverage_rank
    simp only [WP.spec_ok, coverageRankNat]; scalar_tac

/-- **Coverage Outcome Ordering Specification**:
    `coverage_outcome_lt a b` returns `true` iff `coverageLt a b` holds. -/
@[step]
theorem coverage_outcome_lt_spec (a b : KernelCoverageOutcome) :
    coverage_outcome_lt a b ⦃ res => res = true ↔ coverageLt a b ⦄ := by
  unfold coverage_outcome_lt
  apply bind_wp_bc (coverage_rank_spec a)
  intro ra hra
  apply bind_wp_bc (coverage_rank_spec b)
  intro rb hrb
  by_cases hne : ra != rb
  · rw [if_pos hne]; simp only [WP.spec_ok]
    have hne_val : ra.val ≠ rb.val := by
      intro heq
      have : ra = rb := UScalar.eq_of_val_eq heq
      simp [this] at hne
    unfold coverageLt
    rw [← hra, ← hrb]
    constructor
    · intro hlt
      exact Or.inl (by simpa [UScalar.lt_equiv] using hlt)
    · intro h
      rcases h with hlt | ⟨heq, _⟩
      · simpa [UScalar.lt_equiv] using hlt
      · exact False.elim (hne_val heq)
  · rw [if_neg hne]
    have heq_val : ra.val = rb.val := by simpa [bne_iff_ne] using hne
    have hr_eq : coverageRankNat a = coverageRankNat b := by rw [← hra, ← hrb, heq_val]
    cases a with
    | NoPriorCharges ea =>
      cases b with
      | NoPriorCharges eb =>
        simp only [WP.spec_ok, coverageLt, hr_eq, lt_self_iff_false, false_or, true_and]
        simp [IScalar.lt_equiv]
      | NonNegativeEarnings _ _ =>
        simp only [WP.spec_ok, coverageLt, hr_eq, lt_self_iff_false, false_or, true_and, Bool.false_eq_true]
      | OperatingDeficit _ _ _ =>
        simp only [WP.spec_ok, coverageLt, hr_eq, lt_self_iff_false, false_or, true_and, Bool.false_eq_true]
    | NonNegativeEarnings ea ca =>
      cases b with
      | NoPriorCharges _ =>
        simp only [WP.spec_ok, coverageLt, hr_eq, lt_self_iff_false, false_or, true_and, Bool.false_eq_true]
      | NonNegativeEarnings eb cb =>
        apply bind_wp_bc (cmp_u128_ratio_spec ea ca eb cb)
        intro ro ⟨hless, heq, hgt⟩
        cases ro with
        | Less =>
          simp only [WP.spec_ok, coverageLt, hr_eq, lt_self_iff_false, false_or, true_and, true_iff]
          exact hless.mp rfl
        | Equal =>
          simp only [WP.spec_ok, coverageLt, hr_eq, lt_self_iff_false, false_or, true_and,
            Bool.false_eq_true, false_iff]
          have := heq.mp rfl; omega
        | Greater =>
          simp only [WP.spec_ok, coverageLt, hr_eq, lt_self_iff_false, false_or, true_and,
            Bool.false_eq_true, false_iff]
          have := hgt.mp rfl; omega
      | OperatingDeficit _ _ _ =>
        simp only [WP.spec_ok, coverageLt, hr_eq, lt_self_iff_false, false_or, true_and, Bool.false_eq_true]
    | OperatingDeficit ea ca sa =>
      cases b with
      | NoPriorCharges _ =>
        simp only [WP.spec_ok, coverageLt, hr_eq, lt_self_iff_false, false_or, true_and, Bool.false_eq_true]
      | NonNegativeEarnings _ _ =>
        simp only [WP.spec_ok, coverageLt, hr_eq, lt_self_iff_false, false_or, true_and, Bool.false_eq_true]
      | OperatingDeficit eb cb sb =>
        simp only [WP.spec_ok, coverageLt, hr_eq, lt_self_iff_false, false_or, true_and]
        simp [GT.gt, UScalar.lt_equiv]

private structure CoverageLoopInv (periods : List KernelCoveragePeriod)
    (current_fixed_charges : Std.U128) (state : CoverageLoopState) (idx : Nat) : Prop where
  idx_le : idx ≤ periods.length
  earnings_eq : accVal state.earnings_acc = periodEarningsSum (periods.take idx)
  hist_charges_eq : state.total_historical_charges.val = periodChargesSum (periods.take idx)
  pf_charges_eq : state.total_pro_forma_charges.val = idx * current_fixed_charges.val
  deficit_eq : state.deficit_period_count.val = deficitCount (periods.take idx)
  min_e_idx_lt : state.min_earnings_period_index.val < periods.length
  min_e_attained :
    state.min_earnings =
      (periods[state.min_earnings_period_index.val]'min_e_idx_lt).earnings_before_charges
  min_e_le : ∀ (j : Nat) (hj : j < idx),
    state.min_earnings.val ≤ (periods[j]'(by omega)).earnings_before_charges.val
  min_cov_idx_lt : state.min_cov_index.val < periods.length
  min_cov_attained :
    CoverageMatches
      (periods[state.min_cov_index.val]'min_cov_idx_lt).earnings_before_charges
      (periods[state.min_cov_index.val]'min_cov_idx_lt).fixed_charges
      state.min_cov
  min_cov_le : ∀ (j : Nat) (hj : j < idx) (c : KernelCoverageOutcome),
    CoverageMatches
      (periods[j]'(by omega)).earnings_before_charges
      (periods[j]'(by omega)).fixed_charges c →
    coverageLe state.min_cov c
  max_cov_idx_lt : state.max_cov_index.val < periods.length
  max_cov_attained :
    CoverageMatches
      (periods[state.max_cov_index.val]'max_cov_idx_lt).earnings_before_charges
      (periods[state.max_cov_index.val]'max_cov_idx_lt).fixed_charges
      state.max_cov
  max_cov_ge : ∀ (j : Nat) (hj : j < idx) (c : KernelCoverageOutcome),
    CoverageMatches
      (periods[j]'(by omega)).earnings_before_charges
      (periods[j]'(by omega)).fixed_charges c →
    coverageLe c state.max_cov

private theorem step_coverage_tail_spec
    (periods : List KernelCoveragePeriod)
    (current_fixed_charges : Std.U128)
    (state : CoverageLoopState) (idx : Std.Usize)
    (hinv : CoverageLoopInv periods current_fixed_charges state idx.val)
    (hlt : idx.val < periods.length)
    (earnings_acc : SignedAcc256)
    (total_historical_charges total_pro_forma_charges : Std.U128)
    (next_deficit : Std.Usize)
    (cov : KernelCoverageOutcome)
    (he_acc : accVal earnings_acc = periodEarningsSum (periods.take (idx.val + 1)))
    (hhc : total_historical_charges.val = periodChargesSum (periods.take (idx.val + 1)))
    (hpfc : total_pro_forma_charges.val = (idx.val + 1) * current_fixed_charges.val)
    (hdef : next_deficit.val = deficitCount (periods.take (idx.val + 1)))
    (hcov : CoverageMatches (periods[idx.val]'hlt).earnings_before_charges
      (periods[idx.val]'hlt).fixed_charges cov) :
    (do
      let period := periods[idx.val]'hlt
      let (min_earnings, min_earnings_period_index) ←
        if period.earnings_before_charges < state.min_earnings
        then ok (period.earnings_before_charges, idx)
        else ok (state.min_earnings, state.min_earnings_period_index)
      let b ← coverage_outcome_lt cov state.min_cov
      let (min_cov, min_cov_index) ←
        if b then ok (cov, idx) else ok (state.min_cov, state.min_cov_index)
      let b1 ← coverage_outcome_lt state.max_cov cov
      if b1 then
        ok (core.result.Result.Ok
          ({ earnings_acc := earnings_acc,
             total_historical_charges := total_historical_charges,
             total_pro_forma_charges := total_pro_forma_charges,
             deficit_period_count := next_deficit,
             min_earnings := min_earnings,
             min_earnings_period_index := min_earnings_period_index,
             min_cov := min_cov,
             min_cov_index := min_cov_index,
             max_cov := cov,
             max_cov_index := idx : CoverageLoopState }) :
            core.result.Result CoverageLoopState BondCoverageKernelError)
      else
        ok (core.result.Result.Ok
          ({ state with
             earnings_acc := earnings_acc,
             total_historical_charges := total_historical_charges,
             total_pro_forma_charges := total_pro_forma_charges,
             deficit_period_count := next_deficit,
             min_earnings := min_earnings,
             min_earnings_period_index := min_earnings_period_index,
             min_cov := min_cov,
             min_cov_index := min_cov_index : CoverageLoopState }) :
            core.result.Result CoverageLoopState BondCoverageKernelError)) ⦃ res =>
      match res with
      | .Ok next_state =>
          CoverageLoopInv periods current_fixed_charges next_state (idx.val + 1)
      | .Err _ => True ⦄ := by
  dsimp only
  set period := periods[idx.val]'hlt
  have hme_step :
      (if period.earnings_before_charges < state.min_earnings
       then ok (period.earnings_before_charges, idx)
       else ok (state.min_earnings, state.min_earnings_period_index)) ⦃ p =>
        ∃ (hidx : p.2.val < periods.length),
          p.1 = (periods[p.2.val]'hidx).earnings_before_charges ∧
          ∀ (j : Nat) (hj : j < idx.val + 1),
            p.1.val ≤ (periods[j]'(by omega)).earnings_before_charges.val ⦄ := by
    by_cases hlt_e : period.earnings_before_charges < state.min_earnings
    · rw [if_pos hlt_e]; simp only [WP.spec_ok]
      have hlt_v : period.earnings_before_charges.val < state.min_earnings.val := by
        simpa [IScalar.lt_equiv] using hlt_e
      refine ⟨hlt, rfl, fun j hj => ?_⟩
      by_cases hje : j = idx.val
      · subst hje; exact le_refl _
      · have hj' : j < idx.val := by omega
        have := hinv.min_e_le j hj'
        omega
    · rw [if_neg hlt_e]; simp only [WP.spec_ok]
      have hge_v : state.min_earnings.val ≤ period.earnings_before_charges.val := by
        by_contra hgt
        exact hlt_e (by simpa [IScalar.lt_equiv] using
          (show period.earnings_before_charges.val < state.min_earnings.val by omega))
      refine ⟨hinv.min_e_idx_lt, hinv.min_e_attained, fun j hj => ?_⟩
      by_cases hje : j = idx.val
      · subst hje; exact hge_v
      · exact hinv.min_e_le j (by omega)
  apply bind_wp_bc hme_step
  intro p ⟨hmin_e_idx_lt, hmin_e_att, hmin_e_le⟩
  rcases p with ⟨min_earnings, min_earnings_period_index⟩
  dsimp only at hmin_e_idx_lt hmin_e_att hmin_e_le
  apply bind_wp_bc (coverage_outcome_lt_spec cov state.min_cov)
  intro b hb
  have hmc_step :
      (if b then ok (cov, idx) else ok (state.min_cov, state.min_cov_index)) ⦃ q =>
        ∃ (hidx : q.2.val < periods.length),
          CoverageMatches
            (periods[q.2.val]'hidx).earnings_before_charges
            (periods[q.2.val]'hidx).fixed_charges q.1 ∧
          ∀ (j : Nat) (hj : j < idx.val + 1) (c : KernelCoverageOutcome),
            CoverageMatches
              (periods[j]'(by omega)).earnings_before_charges
              (periods[j]'(by omega)).fixed_charges c →
            coverageLe q.1 c ⦄ := by
    cases b with
    | true =>
      simp only [↓reduceIte, WP.spec_ok]
      have hlt_cov : coverageLt cov state.min_cov := hb.mp rfl
      refine ⟨hlt, hcov, fun j hj c hc => ?_⟩
      by_cases hje : j = idx.val
      · subst hje
        rw [coverageMatches_unique hcov hc]; exact coverageLe_refl _
      · exact coverageLe_trans
          (validCoverage_of_matches hcov)
          (validCoverage_of_matches hinv.min_cov_attained)
          (validCoverage_of_matches hc)
          (coverageLe_of_lt hlt_cov)
          (hinv.min_cov_le j (by omega) c hc)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have hle_cov : coverageLe state.min_cov cov := by
        intro hlt_c; exact Bool.noConfusion (hb.mpr hlt_c)
      refine ⟨hinv.min_cov_idx_lt, hinv.min_cov_attained, fun j hj c hc => ?_⟩
      by_cases hje : j = idx.val
      · subst hje
        rw [← coverageMatches_unique hcov hc]; exact hle_cov
      · exact hinv.min_cov_le j (by omega) c hc
  apply bind_wp_bc hmc_step
  intro q ⟨hmin_c_idx_lt, hmin_c_att, hmin_c_le⟩
  rcases q with ⟨min_cov, min_cov_index⟩
  dsimp only at hmin_c_idx_lt hmin_c_att hmin_c_le
  apply bind_wp_bc (coverage_outcome_lt_spec state.max_cov cov)
  intro b1 hb1
  cases b1 with
  | true =>
    simp only [↓reduceIte, WP.spec_ok]
    have hlt_max : coverageLt state.max_cov cov := hb1.mp rfl
    refine
      { idx_le := by omega
        earnings_eq := he_acc
        hist_charges_eq := hhc
        pf_charges_eq := hpfc
        deficit_eq := hdef
        min_e_idx_lt := hmin_e_idx_lt
        min_e_attained := hmin_e_att
        min_e_le := hmin_e_le
        min_cov_idx_lt := hmin_c_idx_lt
        min_cov_attained := hmin_c_att
        min_cov_le := hmin_c_le
        max_cov_idx_lt := hlt
        max_cov_attained := hcov
        max_cov_ge := fun j hj c hc => ?_ }
    by_cases hje : j = idx.val
    · subst hje
      rw [coverageMatches_unique hcov hc]; exact coverageLe_refl _
    · exact coverageLe_trans
        (validCoverage_of_matches hc)
        (validCoverage_of_matches hinv.max_cov_attained)
        (validCoverage_of_matches hcov)
        (hinv.max_cov_ge j (by omega) c hc)
        (coverageLe_of_lt hlt_max)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have hge_max : coverageLe cov state.max_cov := by
      intro hlt_m; exact Bool.noConfusion (hb1.mpr hlt_m)
    refine
      { idx_le := by omega
        earnings_eq := he_acc
        hist_charges_eq := hhc
        pf_charges_eq := hpfc
        deficit_eq := hdef
        min_e_idx_lt := hmin_e_idx_lt
        min_e_attained := hmin_e_att
        min_e_le := hmin_e_le
        min_cov_idx_lt := hmin_c_idx_lt
        min_cov_attained := hmin_c_att
        min_cov_le := hmin_c_le
        max_cov_idx_lt := hinv.max_cov_idx_lt
        max_cov_attained := hinv.max_cov_attained
        max_cov_ge := fun j hj c hc => ?_ }
    by_cases hje : j = idx.val
    · subst hje
      rw [← coverageMatches_unique hcov hc]; exact hge_max
    · exact hinv.max_cov_ge j (by omega) c hc

private theorem step_coverage_state_spec
    (periods : List KernelCoveragePeriod)
    (current_fixed_charges : Std.U128)
    (state : CoverageLoopState) (idx : Std.Usize)
    (hinv : CoverageLoopInv periods current_fixed_charges state idx.val)
    (hlt : idx.val < periods.length) :
    step_coverage_state state (periods[idx.val]'hlt) idx current_fixed_charges ⦃ res =>
      match res with
      | .Ok next_state =>
          CoverageLoopInv periods current_fixed_charges next_state (idx.val + 1)
      | .Err _ => True ⦄ := by
  unfold step_coverage_state
  set period := periods[idx.val]'hlt
  apply bind_wp_bc (acc_add_i128_spec state.earnings_acc period.earnings_before_charges)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some earnings_acc =>
    have he_acc : accVal earnings_acc = periodEarningsSum (periods.take (idx.val + 1)) := by
      rw [ho, hinv.earnings_eq, periodEarningsSum_take_succ periods idx.val hlt]
    apply bind_wp_bc (u128_checked_add_wp_bc state.total_historical_charges period.fixed_charges)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some total_historical_charges =>
      have hhc : total_historical_charges.val = periodChargesSum (periods.take (idx.val + 1)) := by
        rw [ho1, hinv.hist_charges_eq, periodChargesSum_take_succ periods idx.val hlt]
      apply bind_wp_bc (u128_checked_add_wp_bc state.total_pro_forma_charges current_fixed_charges)
      intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some total_pro_forma_charges =>
        have hpfc : total_pro_forma_charges.val = (idx.val + 1) * current_fixed_charges.val := by
          rw [ho2, hinv.pf_charges_eq, Nat.add_mul, one_mul]
        apply bind_wp_bc (classify_coverage_spec period.earnings_before_charges period.fixed_charges)
        intro r hr
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok cov =>
          by_cases hneg : period.earnings_before_charges < 0#i128
          · simp only [period, hneg, ↓reduceIte]
            have hneg_v : period.earnings_before_charges.val < 0 := by
              have h0 : (0#i128 : Std.I128).val = 0 := by scalar_tac
              simpa [IScalar.lt_equiv, h0] using hneg
            apply bind_wp_bc (usize_checked_add_wp_bc state.deficit_period_count 1#usize)
            intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some next =>
              have hdef : next.val = deficitCount (periods.take (idx.val + 1)) := by
                have h1 : (1#usize : Std.Usize).val = 1 := by scalar_tac
                rw [ho3, h1, hinv.deficit_eq, deficitCount_take_succ periods idx.val hlt]
                have hlt' : (periods[idx.val]'hlt).earnings_before_charges.val < 0 := hneg_v
                simp [hlt']
              exact step_coverage_tail_spec periods current_fixed_charges state idx hinv hlt
                earnings_acc total_historical_charges total_pro_forma_charges next cov
                he_acc hhc hpfc hdef hr
          · simp only [period, hneg, ↓reduceIte]
            have hnn_v : ¬ period.earnings_before_charges.val < 0 := by
              intro hn; apply hneg
              have h0 : (0#i128 : Std.I128).val = 0 := by scalar_tac
              simpa [IScalar.lt_equiv, h0] using hn
            have hdef : state.deficit_period_count.val = deficitCount (periods.take (idx.val + 1)) := by
              rw [hinv.deficit_eq, deficitCount_take_succ periods idx.val hlt]
              have hnn' : ¬ (periods[idx.val]'hlt).earnings_before_charges.val < 0 := hnn_v
              simp [hnn']
            exact step_coverage_tail_spec periods current_fixed_charges state idx hinv hlt
              earnings_acc total_historical_charges total_pro_forma_charges state.deficit_period_count cov
              he_acc hhc hpfc hdef hr

private theorem accumulate_coverage_periods_loop_spec :
    ∀ (rem : Nat) (periods : Slice KernelCoveragePeriod)
      (current_fixed_charges : Std.U128)
      (state : CoverageLoopState) (idx : Std.Usize),
      rem = periods.val.length - idx.val →
      CoverageLoopInv periods.val current_fixed_charges state idx.val →
      accumulate_coverage_periods_loop periods current_fixed_charges state idx ⦃ res =>
        match res with
        | .Ok final_state =>
            CoverageLoopInv periods.val current_fixed_charges final_state periods.val.length
        | .Err _ => True ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro periods current_fixed_charges state idx hrem hinv
    have hidx_eq : idx.val = periods.val.length := by have := hinv.idx_le; omega
    unfold accumulate_coverage_periods_loop
    rw [loop]
    have hbody :
        accumulate_coverage_periods_loop.body periods current_fixed_charges state idx ⦃ cf =>
          cf = done (core.result.Result.Ok state) ⦄ := by
      unfold accumulate_coverage_periods_loop.body
      have hnotlt : ¬ (idx < Slice.len periods) := by
        intro hlt
        have : idx.val < periods.val.length := by simpa [UScalar.lt_equiv, Slice.len] using hlt
        omega
      rw [if_neg hnotlt]; simp only [WP.spec_ok]
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    dsimp only
    rw [hcf_eq, hcf_prop]
    simp only [WP.spec_ok]
    simpa [hidx_eq] using hinv
  | succ rem' ih =>
    intro periods current_fixed_charges state idx hrem hinv
    have hlt : idx.val < periods.val.length := by have := hinv.idx_le; omega
    unfold accumulate_coverage_periods_loop
    rw [loop]
    have hbody :
        accumulate_coverage_periods_loop.body periods current_fixed_charges state idx ⦃ cf =>
          match cf with
          | cont (next_state, next_idx) =>
              next_idx.val = idx.val + 1 ∧
              CoverageLoopInv periods.val current_fixed_charges next_state next_idx.val
          | done res =>
              match res with
              | .Ok final_state =>
                  CoverageLoopInv periods.val current_fixed_charges final_state periods.val.length
              | .Err _ => True ⦄ := by
      unfold accumulate_coverage_periods_loop.body
      have hlt_u : idx < Slice.len periods := by
        simpa [UScalar.lt_equiv, Slice.len] using hlt
      rw [if_pos hlt_u]
      apply bind_wp_bc (Slice.index_usize_spec periods idx hlt)
      intro kcp hkcp
      have hkcp_eq : kcp = periods.val[idx.val]'hlt := by
        simpa [List.getElem?_eq_getElem hlt] using hkcp
      rw [hkcp_eq]
      apply bind_wp_bc (step_coverage_state_spec periods.val current_fixed_charges state idx hinv hlt)
      intro r hr
      cases r with
      | Err _ => simp only [WP.spec_ok]
      | Ok next_state =>
        have hadd_bound : idx.val + (1#usize : Std.Usize).val ≤ Usize.max := by
          have : periods.val.length ≤ Usize.max := by scalar_tac
          scalar_tac
        apply bind_wp_bc (Usize.add_spec (x := idx) (y := 1#usize) hadd_bound)
        intro idx1 hidx1
        simp only [WP.spec_ok]
        have h1 : (1#usize : Std.Usize).val = 1 := by scalar_tac
        have hidx1_val : idx1.val = idx.val + 1 := by omega
        exact ⟨hidx1_val, by simpa [hidx1_val] using hr⟩
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    dsimp only
    rw [hcf_eq]
    cases cf with
    | done res =>
      dsimp only
      simp only [WP.spec_ok]
      exact hcf_prop
    | cont pair =>
      dsimp only
      rcases pair with ⟨next_state, next_idx⟩
      rcases hcf_prop with ⟨hidx_next, hinv_next⟩
      exact ih periods current_fixed_charges next_state next_idx (by omega) hinv_next

/-- Complete postcondition for a successful `evaluate_multi_year_coverage`. -/
structure MultiYearCoveragePost (periods : List KernelCoveragePeriod)
    (current_fixed_charges : Std.U128) (a : KernelMultiYearCoverageAudit) : Prop where
  nonempty : 0 < periods.length
  count_eq : a.period_count.val = periods.length
  total_earnings_eq : a.total_earnings.val = periodEarningsSum periods
  total_hist_charges_eq : a.total_historical_charges.val = periodChargesSum periods
  current_charges_eq : a.current_fixed_charges = current_fixed_charges
  total_pf_charges_eq : a.total_pro_forma_charges.val = periods.length * current_fixed_charges.val
  deficit_count_eq : a.deficit_period_count.val = deficitCount periods
  min_e_idx_lt : a.min_earnings_period_index.val < periods.length
  min_e_attained :
    a.min_earnings =
      (periods[a.min_earnings_period_index.val]'min_e_idx_lt).earnings_before_charges
  min_e_le : ∀ (j : Nat) (hj : j < periods.length),
    a.min_earnings.val ≤ (periods[j]'hj).earnings_before_charges.val
  hist_avg_matches :
    CoverageMatches a.total_earnings a.total_historical_charges a.historical_average_coverage
  hist_min_idx_lt : a.historical_min_year_index.val < periods.length
  hist_min_attained :
    CoverageMatches
      (periods[a.historical_min_year_index.val]'hist_min_idx_lt).earnings_before_charges
      (periods[a.historical_min_year_index.val]'hist_min_idx_lt).fixed_charges
      a.historical_min_year_coverage
  hist_min_le : ∀ (j : Nat) (hj : j < periods.length) (c : KernelCoverageOutcome),
    CoverageMatches (periods[j]'hj).earnings_before_charges (periods[j]'hj).fixed_charges c →
    coverageLe a.historical_min_year_coverage c
  hist_max_idx_lt : a.historical_max_year_index.val < periods.length
  hist_max_attained :
    CoverageMatches
      (periods[a.historical_max_year_index.val]'hist_max_idx_lt).earnings_before_charges
      (periods[a.historical_max_year_index.val]'hist_max_idx_lt).fixed_charges
      a.historical_max_year_coverage
  hist_max_ge : ∀ (j : Nat) (hj : j < periods.length) (c : KernelCoverageOutcome),
    CoverageMatches (periods[j]'hj).earnings_before_charges (periods[j]'hj).fixed_charges c →
    coverageLe c a.historical_max_year_coverage
  pf_avg_matches :
    CoverageMatches a.total_earnings a.total_pro_forma_charges a.pro_forma_average_coverage
  pf_min_matches :
    CoverageMatches a.min_earnings current_fixed_charges a.pro_forma_min_year_coverage
  hist_mos_matches :
    MarginOfSafetyMatches a.total_earnings a.total_historical_charges a.historical_margin_of_safety
  pf_mos_matches :
    MarginOfSafetyMatches a.total_earnings a.total_pro_forma_charges a.pro_forma_margin_of_safety

/-- **Multi-Year Bond Coverage Audit Specification (Ch. 8 & Ch. 15)**:
    Whenever `evaluate_multi_year_coverage periods current_fixed_charges`
    returns `.Ok a`, all totals, extremes, historical/pro-forma coverage
    outcomes, and margins of safety satisfy `MultiYearCoveragePost`.
    (`.Err _` outcomes are unconstrained.) -/
@[step]
theorem evaluate_multi_year_coverage_spec
    (periods : Slice KernelCoveragePeriod) (current_fixed_charges : Std.U128) :
    evaluate_multi_year_coverage periods current_fixed_charges ⦃ res =>
      match res with
      | .Ok a => MultiYearCoveragePost periods.val current_fixed_charges a
      | .Err _ => True ⦄ := by
  unfold evaluate_multi_year_coverage
  apply bind_wp_bc (core.slice.Slice.is_empty_spec periods)
  intro b hb
  cases b with
  | true =>
    simp only [↓reduceIte, WP.spec_ok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : 0 < periods.val.length := by
      have : periods.val.length ≠ 0 := by
        intro h0
        have := hb.mpr h0
        exact Bool.noConfusion this
      omega
    by_cases htoo : Slice.len periods > MAX_COVERAGE_PERIODS
    · rw [if_pos htoo]; simp only [WP.spec_ok]
    · rw [if_neg htoo]
      have h0_lt : (0#usize : Std.Usize).val < periods.val.length := by
        have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
        omega
      apply bind_wp_bc (Slice.index_usize_spec periods 0#usize h0_lt)
      intro first hfirst
      have hfirst_eq : first = periods.val[0]'hne := by
        have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
        simpa [h0, List.getElem?_eq_getElem hne] using hfirst
      apply bind_wp_bc (classify_coverage_spec first.earnings_before_charges first.fixed_charges)
      intro r hr
      cases r with
      | Err _ => simp only [WP.spec_ok]
      | Ok first_cov =>
        have hfc_0 : CoverageMatches
            (periods.val[0]'hne).earnings_before_charges
            (periods.val[0]'hne).fixed_charges first_cov := by
          simpa [hfirst_eq] using hr
        have hinit : CoverageLoopInv periods.val current_fixed_charges
            { earnings_acc := SignedAcc256.ZERO,
              total_historical_charges := 0#u128,
              total_pro_forma_charges := 0#u128,
              deficit_period_count := 0#usize,
              min_earnings := first.earnings_before_charges,
              min_earnings_period_index := 0#usize,
              min_cov := first_cov,
              min_cov_index := 0#usize,
              max_cov := first_cov,
              max_cov_index := 0#usize } (0#usize : Std.Usize).val := by
          have h0u : (0#usize : Std.Usize).val = 0 := by scalar_tac
          have h0128 : (0#u128 : Std.U128).val = 0 := by scalar_tac
          refine
            { idx_le := by omega
              earnings_eq := by simp [h0u, accVal_zero, periodEarningsSum]
              hist_charges_eq := by simp [h0u, h0128, periodChargesSum]
              pf_charges_eq := by simp [h0u, h0128]
              deficit_eq := by simp [h0u, deficitCount]
              min_e_idx_lt := h0_lt
              min_e_attained := by simp [h0u, hfirst_eq]
              min_e_le := fun j hj => by omega
              min_cov_idx_lt := h0_lt
              min_cov_attained := by simpa [h0u] using hfc_0
              min_cov_le := fun j hj => by omega
              max_cov_idx_lt := h0_lt
              max_cov_attained := by simpa [h0u] using hfc_0
              max_cov_ge := fun j hj => by omega }
        unfold accumulate_coverage_periods
        apply bind_wp_bc (accumulate_coverage_periods_loop_spec
          (periods.val.length - (0#usize : Std.Usize).val)
          periods current_fixed_charges _ 0#usize rfl hinit)
        intro r1 hr1
        cases r1 with
        | Err _ => simp only [WP.spec_ok]
        | Ok state =>
          apply bind_wp_bc (acc_to_i128_spec state.earnings_acc)
          intro o ho
          cases o with
          | none => simp only [WP.spec_ok]
          | some total_earnings =>
            have hte : total_earnings.val = periodEarningsSum periods.val := by
              have h1 := hr1.earnings_eq
              rw [List.take_length] at h1
              omega
            have hhc : state.total_historical_charges.val = periodChargesSum periods.val := by
              have h1 := hr1.hist_charges_eq
              rw [List.take_length] at h1
              exact h1
            have hdef : state.deficit_period_count.val = deficitCount periods.val := by
              have h1 := hr1.deficit_eq
              rw [List.take_length] at h1
              exact h1
            apply bind_wp_bc (classify_coverage_spec total_earnings state.total_historical_charges)
            intro r2 hr2
            cases r2 with
            | Err _ => simp only [WP.spec_ok]
            | Ok historical_average_coverage =>
              apply bind_wp_bc (classify_coverage_spec total_earnings state.total_pro_forma_charges)
              intro r3 hr3
              cases r3 with
              | Err _ => simp only [WP.spec_ok]
              | Ok pro_forma_average_coverage =>
                apply bind_wp_bc (classify_coverage_spec state.min_earnings current_fixed_charges)
                intro r4 hr4
                cases r4 with
                | Err _ => simp only [WP.spec_ok]
                | Ok pro_forma_min_year_coverage =>
                  apply bind_wp_bc (compute_margin_of_safety_spec total_earnings state.total_historical_charges)
                  intro r5 hr5
                  cases r5 with
                  | Err _ => simp only [WP.spec_ok]
                  | Ok historical_margin_of_safety =>
                    apply bind_wp_bc (compute_margin_of_safety_spec total_earnings state.total_pro_forma_charges)
                    intro r6 hr6
                    cases r6 with
                    | Err _ => simp only [WP.spec_ok]
                    | Ok pro_forma_margin_of_safety =>
                      simp only [WP.spec_ok]
                      exact
                        { nonempty := hne
                          count_eq := by simp [Slice.len]
                          total_earnings_eq := hte
                          total_hist_charges_eq := hhc
                          current_charges_eq := rfl
                          total_pf_charges_eq := hr1.pf_charges_eq
                          deficit_count_eq := hdef
                          min_e_idx_lt := hr1.min_e_idx_lt
                          min_e_attained := hr1.min_e_attained
                          min_e_le := hr1.min_e_le
                          hist_avg_matches := hr2
                          hist_min_idx_lt := hr1.min_cov_idx_lt
                          hist_min_attained := hr1.min_cov_attained
                          hist_min_le := hr1.min_cov_le
                          hist_max_idx_lt := hr1.max_cov_idx_lt
                          hist_max_attained := hr1.max_cov_attained
                          hist_max_ge := hr1.max_cov_ge
                          pf_avg_matches := hr3
                          pf_min_matches := hr4
                          hist_mos_matches := hr5
                          pf_mos_matches := hr6 }

private theorem periodEarningsSum_nonneg (l : List KernelCoveragePeriod)
    (hnn : ∀ (k : Nat) (hk : k < l.length), 0 ≤ (l[k]'hk).earnings_before_charges.val) :
    0 ≤ periodEarningsSum l := by
  induction l with
  | nil => simp [periodEarningsSum]
  | cons p ps ih =>
    simp only [periodEarningsSum]
    have h0 := hnn 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ht := ih (fun k hk => hnn (k + 1) (by simp; omega))
    omega

private theorem periodChargesSum_pos (l : List KernelCoveragePeriod)
    (hne : 0 < l.length)
    (hpos : ∀ (k : Nat) (hk : k < l.length), 0 < (l[k]'hk).fixed_charges.val) :
    0 < periodChargesSum l := by
  cases l with
  | nil => simp at hne
  | cons p ps =>
    simp only [periodChargesSum]
    have h0 := hpos 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    omega

private theorem periodChargesSum_le_const (l : List KernelCoveragePeriod) (C : Nat)
    (hle : ∀ (k : Nat) (hk : k < l.length), (l[k]'hk).fixed_charges.val ≤ C) :
    periodChargesSum l ≤ l.length * C := by
  induction l with
  | nil => simp [periodChargesSum]
  | cons p ps ih =>
    simp only [periodChargesSum, List.length_cons, Nat.add_mul, one_mul]
    have h0 := hle 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ht := ih (fun k hk => hle (k + 1) (by simp; omega))
    omega

private theorem mediant_lower_bound (l : List KernelCoveragePeriod) (num den : Int)
    (hbound : ∀ (k : Nat) (hk : k < l.length),
      num * ((l[k]'hk).fixed_charges.val : Int) ≤
        (l[k]'hk).earnings_before_charges.val * den) :
    num * (periodChargesSum l : Int) ≤ periodEarningsSum l * den := by
  induction l with
  | nil => simp [periodChargesSum, periodEarningsSum]
  | cons p ps ih =>
    simp only [periodChargesSum, periodEarningsSum, Nat.cast_add, mul_add, add_mul]
    have h0 := hbound 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ht := ih (fun k hk => hbound (k + 1) (by simp; omega))
    linarith

private theorem mediant_upper_bound (l : List KernelCoveragePeriod) (num den : Int)
    (hbound : ∀ (k : Nat) (hk : k < l.length),
      (l[k]'hk).earnings_before_charges.val * den ≤
        num * ((l[k]'hk).fixed_charges.val : Int)) :
    periodEarningsSum l * den ≤ num * (periodChargesSum l : Int) := by
  induction l with
  | nil => simp [periodChargesSum, periodEarningsSum]
  | cons p ps ih =>
    simp only [periodChargesSum, periodEarningsSum, Nat.cast_add, mul_add, add_mul]
    have h0 := hbound 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ht := ih (fun k hk => hbound (k + 1) (by simp; omega))
    linarith

/-- **Mediant Inequality for Multi-Year Bond Coverage (Ch. 8 & Ch. 15)**:
    When every historical period has non-negative earnings and strictly positive
    fixed charges, any `.Ok` multi-year audit satisfies
    `historical_min_year_coverage ≤ historical_average_coverage ≤ historical_max_year_coverage`
    in exact rational arithmetic `ℚ`. -/
theorem coverage_min_le_average_le_max
    (periods : Slice KernelCoveragePeriod) (current_fixed_charges : Std.U128)
    (hnn : ∀ (k : Nat) (hk : k < periods.val.length),
      0 ≤ (periods.val[k]'hk).earnings_before_charges.val)
    (hpos : ∀ (k : Nat) (hk : k < periods.val.length),
      0 < (periods.val[k]'hk).fixed_charges.val) :
    evaluate_multi_year_coverage periods current_fixed_charges ⦃ res =>
      match res with
      | .Ok a =>
        match a.historical_min_year_coverage, a.historical_average_coverage, a.historical_max_year_coverage with
        | .NonNegativeEarnings emin cmin, .NonNegativeEarnings eavg cavg, .NonNegativeEarnings emax cmax =>
          0 < cmin.val ∧ 0 < cavg.val ∧ 0 < cmax.val ∧
          (emin.val : ℚ) / (cmin.val : ℚ) ≤ (eavg.val : ℚ) / (cavg.val : ℚ) ∧
          (eavg.val : ℚ) / (cavg.val : ℚ) ≤ (emax.val : ℚ) / (cmax.val : ℚ)
        | _, _, _ => False
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok a =>
    dsimp only at hres ⊢
    have htot_e_nn : 0 ≤ a.total_earnings.val := by
      rw [hres.total_earnings_eq]; exact periodEarningsSum_nonneg periods.val hnn
    have htot_c_pos : 0 < a.total_historical_charges.val := by
      rw [hres.total_hist_charges_eq]; exact periodChargesSum_pos periods.val hres.nonempty hpos
    have hmin_e_nn := hnn a.historical_min_year_index.val hres.hist_min_idx_lt
    have hmin_c_pos := hpos a.historical_min_year_index.val hres.hist_min_idx_lt
    have hmax_e_nn := hnn a.historical_max_year_index.val hres.hist_max_idx_lt
    have hmax_c_pos := hpos a.historical_max_year_index.val hres.hist_max_idx_lt
    have hmin_m := hres.hist_min_attained
    have havg_m := hres.hist_avg_matches
    have hmax_m := hres.hist_max_attained
    cases hmin_eq : a.historical_min_year_coverage with
    | NoPriorCharges _ => rw [hmin_eq] at hmin_m; simp only [CoverageMatches] at hmin_m; omega
    | OperatingDeficit _ _ _ => rw [hmin_eq] at hmin_m; simp only [CoverageMatches] at hmin_m; omega
    | NonNegativeEarnings emin cmin =>
      cases havg_eq : a.historical_average_coverage with
      | NoPriorCharges _ => rw [havg_eq] at havg_m; simp only [CoverageMatches] at havg_m; omega
      | OperatingDeficit _ _ _ => rw [havg_eq] at havg_m; simp only [CoverageMatches] at havg_m; omega
      | NonNegativeEarnings eavg cavg =>
        cases hmax_eq : a.historical_max_year_coverage with
        | NoPriorCharges _ => rw [hmax_eq] at hmax_m; simp only [CoverageMatches] at hmax_m; omega
        | OperatingDeficit _ _ _ => rw [hmax_eq] at hmax_m; simp only [CoverageMatches] at hmax_m; omega
        | NonNegativeEarnings emax cmax =>
          rw [hmin_eq] at hmin_m; rw [havg_eq] at havg_m; rw [hmax_eq] at hmax_m
          rcases hmin_m with ⟨hcmin_pos, _, hemin_eq, hcmin_eq⟩
          rcases havg_m with ⟨hcavg_pos, _, heavg_eq, hcavg_eq⟩
          rcases hmax_m with ⟨hcmax_pos, _, hemax_eq, hcmax_eq⟩
          rw [← hcmin_eq] at hcmin_pos
          rw [← hcavg_eq] at hcavg_pos
          rw [← hcmax_eq] at hcmax_pos
          have hlower_each : ∀ (k : Nat) (hk : k < periods.val.length),
              (emin.val : Int) * ((periods.val[k]'hk).fixed_charges.val : Int) ≤
                (periods.val[k]'hk).earnings_before_charges.val * (cmin.val : Int) := by
            intro k hk
            have hek_nn := hnn k hk
            have hck_pos := hpos k hk
            let ek : Std.U128 := ⟨BitVec.ofNat 128 (periods.val[k]'hk).earnings_before_charges.val.toNat⟩
            have hek_val : (ek.val : Int) = (periods.val[k]'hk).earnings_before_charges.val := by
              have : ek.val = (periods.val[k]'hk).earnings_before_charges.val.toNat := by
                simp only [UScalar.val]
                exact Nat.mod_eq_of_lt (by scalar_tac)
              omega
            have hck_m : CoverageMatches
                (periods.val[k]'hk).earnings_before_charges
                (periods.val[k]'hk).fixed_charges
                (.NonNegativeEarnings ek (periods.val[k]'hk).fixed_charges) :=
              ⟨hck_pos, hek_nn, hek_val, rfl⟩
            have hle_c := hres.hist_min_le k hk _ hck_m
            rw [hmin_eq] at hle_c
            have hnat : emin.val * (periods.val[k]'hk).fixed_charges.val ≤ ek.val * cmin.val := by
              by_contra hlt
              exact hle_c (Or.inr ⟨rfl, by omega⟩)
            have hint : (emin.val : Int) * ((periods.val[k]'hk).fixed_charges.val : Int) ≤
                (ek.val : Int) * (cmin.val : Int) := by exact_mod_cast hnat
            rwa [hek_val] at hint
          have hupper_each : ∀ (k : Nat) (hk : k < periods.val.length),
              (periods.val[k]'hk).earnings_before_charges.val * (cmax.val : Int) ≤
                (emax.val : Int) * ((periods.val[k]'hk).fixed_charges.val : Int) := by
            intro k hk
            have hek_nn := hnn k hk
            have hck_pos := hpos k hk
            let ek : Std.U128 := ⟨BitVec.ofNat 128 (periods.val[k]'hk).earnings_before_charges.val.toNat⟩
            have hek_val : (ek.val : Int) = (periods.val[k]'hk).earnings_before_charges.val := by
              have : ek.val = (periods.val[k]'hk).earnings_before_charges.val.toNat := by
                simp only [UScalar.val]
                exact Nat.mod_eq_of_lt (by scalar_tac)
              omega
            have hck_m : CoverageMatches
                (periods.val[k]'hk).earnings_before_charges
                (periods.val[k]'hk).fixed_charges
                (.NonNegativeEarnings ek (periods.val[k]'hk).fixed_charges) :=
              ⟨hck_pos, hek_nn, hek_val, rfl⟩
            have hge_c := hres.hist_max_ge k hk _ hck_m
            rw [hmax_eq] at hge_c
            have hnat : ek.val * cmax.val ≤ emax.val * (periods.val[k]'hk).fixed_charges.val := by
              by_contra hlt
              exact hge_c (Or.inr ⟨rfl, by omega⟩)
            have hint : (ek.val : Int) * (cmax.val : Int) ≤
                (emax.val : Int) * ((periods.val[k]'hk).fixed_charges.val : Int) := by exact_mod_cast hnat
            rwa [hek_val] at hint
          have hlow_sum := mediant_lower_bound periods.val (emin.val : Int) (cmin.val : Int) hlower_each
          have hup_sum := mediant_upper_bound periods.val (emax.val : Int) (cmax.val : Int) hupper_each
          rw [← hres.total_hist_charges_eq, ← hcavg_eq, ← hres.total_earnings_eq, ← heavg_eq] at hlow_sum hup_sum
          have hcmin_q : (0 : ℚ) < (cmin.val : ℚ) := Nat.cast_pos.mpr hcmin_pos
          have hcavg_q : (0 : ℚ) < (cavg.val : ℚ) := Nat.cast_pos.mpr hcavg_pos
          have hcmax_q : (0 : ℚ) < (cmax.val : ℚ) := Nat.cast_pos.mpr hcmax_pos
          refine ⟨hcmin_pos, hcavg_pos, hcmax_pos, ?_, ?_⟩
          · rw [div_le_div_iff₀ hcmin_q hcavg_q]
            exact_mod_cast hlow_sum
          · rw [div_le_div_iff₀ hcavg_q hcmax_q]
            exact_mod_cast hup_sum

/-- **Graham & Dodd's Pro-Forma Debt-Growth Dominance Theorem (Ch. 15, pp. 183-185)**:
    When every historical period has non-negative earnings and positive fixed
    charges no greater than `current_fixed_charges` (debt has grown or stayed
    flat), applying current fixed charges across the test period never
    overstates historical coverage:
    - `pro_forma_average_coverage ≤ historical_average_coverage`, and
    - `pro_forma_min_year_coverage ≤ historical_min_year_coverage`. -/
theorem coverage_pro_forma_debt_growth_dominance
    (periods : Slice KernelCoveragePeriod) (current_fixed_charges : Std.U128)
    (hnn : ∀ (k : Nat) (hk : k < periods.val.length),
      0 ≤ (periods.val[k]'hk).earnings_before_charges.val)
    (hpos : ∀ (k : Nat) (hk : k < periods.val.length),
      0 < (periods.val[k]'hk).fixed_charges.val)
    (hgrow : ∀ (k : Nat) (hk : k < periods.val.length),
      (periods.val[k]'hk).fixed_charges.val ≤ current_fixed_charges.val) :
    evaluate_multi_year_coverage periods current_fixed_charges ⦃ res =>
      match res with
      | .Ok a =>
        match a.pro_forma_average_coverage, a.historical_average_coverage,
              a.pro_forma_min_year_coverage, a.historical_min_year_coverage with
        | .NonNegativeEarnings epfa cpfa, .NonNegativeEarnings eha cha,
          .NonNegativeEarnings epfm cpfm, .NonNegativeEarnings ehm chm =>
          0 < cpfa.val ∧ 0 < cha.val ∧ 0 < cpfm.val ∧ 0 < chm.val ∧
          (epfa.val : ℚ) / (cpfa.val : ℚ) ≤ (eha.val : ℚ) / (cha.val : ℚ) ∧
          (epfm.val : ℚ) / (cpfm.val : ℚ) ≤ (ehm.val : ℚ) / (chm.val : ℚ)
        | _, _, _, _ => False
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok a =>
    dsimp only at hres ⊢
    have hcur_pos : 0 < current_fixed_charges.val := by
      have h0 := hpos 0 hres.nonempty
      have hg0 := hgrow 0 hres.nonempty
      omega
    have htot_e_nn : 0 ≤ a.total_earnings.val := by
      rw [hres.total_earnings_eq]; exact periodEarningsSum_nonneg periods.val hnn
    have htot_hc_pos : 0 < a.total_historical_charges.val := by
      rw [hres.total_hist_charges_eq]; exact periodChargesSum_pos periods.val hres.nonempty hpos
    have htot_pfc_pos : 0 < a.total_pro_forma_charges.val := by
      rw [hres.total_pf_charges_eq]; exact Nat.mul_pos hres.nonempty hcur_pos
    have hhc_le_pfc : a.total_historical_charges.val ≤ a.total_pro_forma_charges.val := by
      rw [hres.total_hist_charges_eq, hres.total_pf_charges_eq]
      exact periodChargesSum_le_const periods.val current_fixed_charges.val hgrow
    have hmine_nn : 0 ≤ a.min_earnings.val := by
      rw [hres.min_e_attained]; exact hnn a.min_earnings_period_index.val hres.min_e_idx_lt
    have hhm_e_nn := hnn a.historical_min_year_index.val hres.hist_min_idx_lt
    have hhm_c_pos := hpos a.historical_min_year_index.val hres.hist_min_idx_lt
    have hhm_c_le := hgrow a.historical_min_year_index.val hres.hist_min_idx_lt
    have hpfa_m := hres.pf_avg_matches
    have hha_m := hres.hist_avg_matches
    have hpfm_m := hres.pf_min_matches
    have hhm_m := hres.hist_min_attained
    cases hpfa_eq : a.pro_forma_average_coverage with
    | NoPriorCharges _ => rw [hpfa_eq] at hpfa_m; simp only [CoverageMatches] at hpfa_m; omega
    | OperatingDeficit _ _ _ => rw [hpfa_eq] at hpfa_m; simp only [CoverageMatches] at hpfa_m; omega
    | NonNegativeEarnings epfa cpfa =>
      cases hha_eq : a.historical_average_coverage with
      | NoPriorCharges _ => rw [hha_eq] at hha_m; simp only [CoverageMatches] at hha_m; omega
      | OperatingDeficit _ _ _ => rw [hha_eq] at hha_m; simp only [CoverageMatches] at hha_m; omega
      | NonNegativeEarnings eha cha =>
        cases hpfm_eq : a.pro_forma_min_year_coverage with
        | NoPriorCharges _ => rw [hpfm_eq] at hpfm_m; simp only [CoverageMatches] at hpfm_m; omega
        | OperatingDeficit _ _ _ => rw [hpfm_eq] at hpfm_m; simp only [CoverageMatches] at hpfm_m; omega
        | NonNegativeEarnings epfm cpfm =>
          cases hhm_eq : a.historical_min_year_coverage with
          | NoPriorCharges _ => rw [hhm_eq] at hhm_m; simp only [CoverageMatches] at hhm_m; omega
          | OperatingDeficit _ _ _ => rw [hhm_eq] at hhm_m; simp only [CoverageMatches] at hhm_m; omega
          | NonNegativeEarnings ehm chm =>
            rw [hpfa_eq] at hpfa_m; rw [hha_eq] at hha_m
            rw [hpfm_eq] at hpfm_m; rw [hhm_eq] at hhm_m
            rcases hpfa_m with ⟨hcpfa_pos, _, hepfa_eq, hcpfa_eq⟩
            rcases hha_m with ⟨hcha_pos, _, heha_eq, hcha_eq⟩
            rcases hpfm_m with ⟨hcpfm_pos, _, hepfm_eq, hcpfm_eq⟩
            rcases hhm_m with ⟨hchm_pos, _, hehm_eq, hchm_eq⟩
            rw [← hcpfa_eq] at hcpfa_pos
            rw [← hcha_eq] at hcha_pos
            rw [← hcpfm_eq] at hcpfm_pos
            rw [← hchm_eq] at hchm_pos
            have hcpfa_q : (0 : ℚ) < (cpfa.val : ℚ) := Nat.cast_pos.mpr hcpfa_pos
            have hcha_q : (0 : ℚ) < (cha.val : ℚ) := Nat.cast_pos.mpr hcha_pos
            have hcpfm_q : (0 : ℚ) < (cpfm.val : ℚ) := Nat.cast_pos.mpr hcpfm_pos
            have hchm_q : (0 : ℚ) < (chm.val : ℚ) := Nat.cast_pos.mpr hchm_pos
            refine ⟨hcpfa_pos, hcha_pos, hcpfm_pos, hchm_pos, ?_, ?_⟩
            · rw [div_le_div_iff₀ hcpfa_q hcha_q]
              have he_same : epfa.val = eha.val := by omega
              have hc_le : cha.val ≤ cpfa.val := by rw [hcha_eq, hcpfa_eq]; exact hhc_le_pfc
              have hnat : epfa.val * cha.val ≤ eha.val * cpfa.val := by
                rw [he_same]; exact Nat.mul_le_mul_left _ hc_le
              exact_mod_cast hnat
            · rw [div_le_div_iff₀ hcpfm_q hchm_q]
              have he_le : epfm.val ≤ ehm.val := by
                have := hres.min_e_le a.historical_min_year_index.val hres.hist_min_idx_lt
                omega
              have hc_le : chm.val ≤ cpfm.val := by
                rw [hchm_eq, hcpfm_eq]; exact hhm_c_le
              have hnat : epfm.val * chm.val ≤ ehm.val * cpfm.val :=
                Nat.mul_le_mul he_le hc_le
              exact_mod_cast hnat

/-- **Margin of Safety Algebraic Identity (Ch. 8 & Ch. 15)**:
    Whenever an `.Ok` multi-year coverage audit has strictly positive
    `total_earnings` and strictly positive `total_historical_charges`:
    1. `historical_margin_of_safety` is `PositiveEarnings mos` and
       `historical_average_coverage` is `NonNegativeEarnings e c`;
    2. `ratVal mos + c / e = 1` in `ℚ` (equivalently `MoS = 1 - 1 / coverage`);
    3. `0 < ratVal mos ↔ c < e` (positive margin of safety iff coverage exceeds 1x). -/
theorem coverage_margin_of_safety_identity
    (periods : Slice KernelCoveragePeriod) (current_fixed_charges : Std.U128) :
    evaluate_multi_year_coverage periods current_fixed_charges ⦃ res =>
      match res with
      | .Ok a =>
        0 < a.total_earnings.val → 0 < a.total_historical_charges.val →
        match a.historical_margin_of_safety, a.historical_average_coverage with
        | .PositiveEarnings mos, .NonNegativeEarnings e c =>
          0 < mos.den.val ∧ 0 < e.val ∧ 0 < c.val ∧
          ratVal mos + (c.val : ℚ) / (e.val : ℚ) = 1 ∧
          (0 < ratVal mos ↔ c.val < e.val)
        | _, _ => False
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok a =>
    dsimp only at hres ⊢
    intro he_pos hc_pos
    have hmos := hres.hist_mos_matches
    have havg := hres.hist_avg_matches
    cases hmos_eq : a.historical_margin_of_safety with
    | NonPositiveEarnings _ _ => rw [hmos_eq] at hmos; simp only [MarginOfSafetyMatches] at hmos; omega
    | PositiveEarnings mos =>
      cases havg_eq : a.historical_average_coverage with
      | NoPriorCharges _ => rw [havg_eq] at havg; simp only [CoverageMatches] at havg; omega
      | OperatingDeficit _ _ _ => rw [havg_eq] at havg; simp only [CoverageMatches] at havg; omega
      | NonNegativeEarnings e c =>
        rw [hmos_eq] at hmos; rw [havg_eq] at havg
        rcases hmos with ⟨_, hden_pos, hrat⟩
        rcases havg with ⟨hc_p, _, he_eq, hc_eq⟩
        rw [← hc_eq] at hc_p
        have he_u_pos : 0 < e.val := by omega
        have he_q : (a.total_earnings.val : ℚ) = (e.val : ℚ) := by exact_mod_cast he_eq.symm
        have hc_q : (a.total_historical_charges.val : ℚ) = (c.val : ℚ) := by
          rw [hc_eq]
        have he_q_pos : (0 : ℚ) < (e.val : ℚ) := Nat.cast_pos.mpr he_u_pos
        have he_q_ne : (e.val : ℚ) ≠ 0 := ne_of_gt he_q_pos
        rw [he_q, hc_q] at hrat
        refine ⟨hden_pos, he_u_pos, hc_p, ?_, ?_⟩
        · rw [hrat, ← add_div, sub_add_cancel, div_self he_q_ne]
        · rw [hrat, lt_div_iff₀ he_q_pos, zero_mul, sub_pos]
          exact_mod_cast Iff.rfl

/-- **Operating-Deficit Period Detection**:
    In any `.Ok` multi-year coverage audit, `deficit_period_count = 0` iff
    every historical period has non-negative earnings before charges. -/
theorem coverage_deficit_period_detection
    (periods : Slice KernelCoveragePeriod) (current_fixed_charges : Std.U128) :
    evaluate_multi_year_coverage periods current_fixed_charges ⦃ res =>
      match res with
      | .Ok a =>
        a.deficit_period_count.val = 0 ↔
          ∀ (k : Nat) (hk : k < periods.val.length),
            0 ≤ (periods.val[k]'hk).earnings_before_charges.val
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok a =>
    dsimp only at hres ⊢
    rw [hres.deficit_count_eq]
    exact deficitCount_eq_zero_iff periods.val

end SecurityAnalysis
