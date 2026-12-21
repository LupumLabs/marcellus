import SecurityAnalysis.Wide

namespace SecurityAnalysis

open Aeneas Aeneas.Std Result ControlFlow
open Generated Generated.waterfall

/-- Exact predicate linking `(earnings, cumulative_charges)` to a
    `KernelCoverageOutcome`. -/
def CoverageMatches (earnings : Std.I128) (cum : Std.U128) :
    KernelCoverageOutcome → Prop
  | .NoPriorCharges e => cum.val = 0 ∧ e = earnings
  | .NonNegativeEarnings e c =>
      0 < cum.val ∧ 0 ≤ earnings.val ∧ (e.val : Int) = earnings.val ∧ c = cum
  | .OperatingDeficit e c s =>
      0 < cum.val ∧ earnings.val < 0 ∧ e = earnings ∧ c = cum ∧
      (s.val : Int) = (cum.val : Int) - earnings.val

/-- Exact mathematical sum of a list of senior-tier periodic charges. -/
def chargesSum : List Std.U128 → Nat
  | [] => 0
  | c :: cs => c.val + chargesSum cs

private theorem chargesSum_take_succ (l : List Std.U128) (k : Nat) (hk : k < l.length) :
    chargesSum (l.take (k + 1)) = chargesSum (l.take k) + l[k].val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [chargesSum]
  | cons x xs ih => simp [chargesSum, ih]; omega

/-- `classify_coverage` is sound and separates non-negative ratios from
    qualitative operating deficits (Graham and Dodd, Ch. 37, pp. 480-481). -/
@[step]
theorem classify_coverage_spec (earnings : Std.I128) (cum : Std.U128) :
    classify_coverage earnings cum ⦃ res =>
      match res with
      | .Ok outcome => CoverageMatches earnings cum outcome
      | .Err _ => True ⦄ := by
  unfold classify_coverage
  by_cases hc0 : cum = 0#u128
  · simp only [hc0, ↓reduceIte, WP.spec_ok, CoverageMatches]
    exact ⟨by scalar_tac, trivial⟩
  · simp only [hc0, ↓reduceIte]
    have hc_pos : 0 < cum.val := by by_contra h; apply hc0; scalar_tac
    step as ⟨opt_nn, hnn⟩
    cases opt_nn with
    | some nn =>
      simp only [WP.spec_ok, CoverageMatches]
      exact ⟨hc_pos, hnn.2, hnn.1, trivial⟩
    | none =>
      step as ⟨opt_mag, hmag⟩
      cases opt_mag with
      | none => simp only [WP.spec_ok]
      | some loss =>
        step as ⟨opt_sf, hsf⟩
        cases opt_sf with
        | none => simp only [WP.spec_ok]
        | some sf =>
          simp only [WP.spec_ok, CoverageMatches]
          have hsf_val : sf.val = cum.val + loss.val := by scalar_tac
          exact ⟨hc_pos, hmag.1, trivial, trivial, by omega⟩

private structure WaterfallInv (earnings : Std.I128) (charges : List Std.U128)
    (evals : List KernelTierEvaluation) (cum : Std.U128) (idx : Nat) : Prop where
  len_eq : evals.length = idx
  idx_le : idx ≤ charges.length
  cum_eq : cum.val = chargesSum (charges.take idx)
  periodic_eq : ∀ (k : Nat) (hk : k < evals.length),
    evals[k].periodic_charge = charges[k]'(by omega)
  cum_prefix : ∀ (k : Nat) (hk : k < evals.length),
    evals[k].cumulative_charges.val = chargesSum (charges.take (k + 1))
  cum_ge : ∀ (k : Nat) (hk : k < evals.length), evals[k].cumulative_charges.val ≤ cum.val
  cum_mono : ∀ (i j : Nat) (hi : i < evals.length) (hj : j < evals.length),
    i ≤ j → evals[i].cumulative_charges.val ≤ evals[j].cumulative_charges.val
  residual : ∀ (k : Nat) (hk : k < evals.length),
    evals[k].residual_after_tier.val = earnings.val - (evals[k].cumulative_charges.val : Int)
  coverage : ∀ (k : Nat) (hk : k < evals.length),
    CoverageMatches earnings evals[k].cumulative_charges evals[k].coverage

private def WaterfallPost (earnings : Std.I128) (charges : List Std.U128)
    (res : core.result.Result KernelWaterfall WaterfallKernelError) : Prop :=
  match res with
  | .Ok wf =>
    ∃ (hlen : wf.tiers.val.length = charges.length),
      wf.earnings_before_charges = earnings ∧
      wf.total_prior_charges.val = chargesSum charges ∧
      wf.balance_for_common.val = earnings.val - (wf.total_prior_charges.val : Int) ∧
      CoverageMatches earnings wf.total_prior_charges wf.overall_coverage ∧
      (∀ (k : Nat) (hk : k < wf.tiers.val.length),
        wf.tiers.val[k].periodic_charge = charges[k]'(by omega) ∧
        wf.tiers.val[k].cumulative_charges.val = chargesSum (charges.take (k + 1)) ∧
        wf.tiers.val[k].residual_after_tier.val =
          earnings.val - (wf.tiers.val[k].cumulative_charges.val : Int) ∧
        CoverageMatches earnings wf.tiers.val[k].cumulative_charges wf.tiers.val[k].coverage) ∧
      (∀ (i j : Nat) (hi : i < wf.tiers.val.length) (hj : j < wf.tiers.val.length),
        i ≤ j → wf.tiers.val[i].cumulative_charges.val ≤ wf.tiers.val[j].cumulative_charges.val)
  | .Err _ => True

private theorem evaluate_waterfall_loop_aux :
    ∀ (fuel : Nat) (earnings : Std.I128) (tier_charges : Slice Std.U128)
      (evals : alloc.vec.Vec KernelTierEvaluation) (cum : Std.U128) (idx : Std.Usize),
    tier_charges.val.length - idx.val ≤ fuel →
    WaterfallInv earnings tier_charges.val evals.val cum idx.val →
    evaluate_waterfall_loop earnings tier_charges evals cum idx ⦃ res =>
      WaterfallPost earnings tier_charges.val res ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro earnings tier_charges evals cum idx hfuel hinv
    unfold evaluate_waterfall_loop
    rw [loop]
    dsimp only
    have hge : ¬(idx < Slice.len tier_charges) := by
      have hlen : (Slice.len tier_charges).val = tier_charges.val.length := by scalar_tac
      have hidx_le := hinv.idx_le
      scalar_tac
    have hidx_eq : idx.val = tier_charges.val.length := by
      have := hinv.idx_le; omega
    have hbody_spec :
        evaluate_waterfall_loop.body earnings tier_charges evals cum idx ⦃ cf =>
          match cf with
          | done res => WaterfallPost earnings tier_charges.val res
          | cont _ => False ⦄ := by
      unfold evaluate_waterfall_loop.body
      simp only [hge, ↓reduceIte]
      step as ⟨opt_bal, hbal⟩
      cases opt_bal with
      | none => simp only [WP.spec_ok, WaterfallPost]
      | some bal =>
        step as ⟨rc, hrc⟩
        cases rc with
        | Err e =>
          step as ⟨cf, hcf⟩
          rw [hcf]; dsimp only
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            WaterfallPost]
        | Ok cov =>
          step as ⟨cf, hcf⟩
          rw [hcf]; dsimp only
          simp only [WP.spec_ok, WaterfallPost]
          have htot_eq : cum.val = chargesSum tier_charges.val := by
            rw [hinv.cum_eq, hidx_eq, List.take_length]
          refine ⟨by rw [hinv.len_eq, hidx_eq], trivial, htot_eq, hbal, hrc, ?_, hinv.cum_mono⟩
          intro k hk
          exact ⟨hinv.periodic_eq k hk, hinv.cum_prefix k hk, hinv.residual k hk, hinv.coverage k hk⟩
    obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
    rw [hcf_eq]
    cases cf with
    | cont _ => exact False.elim hcf_post
    | done res => simpa using hcf_post
  | succ n ih =>
    intro earnings tier_charges evals cum idx hfuel hinv
    unfold evaluate_waterfall_loop
    rw [loop]
    dsimp only
    by_cases hlt : idx < Slice.len tier_charges
    · have hidx_lt : idx.val < tier_charges.val.length := by
        have hlen : (Slice.len tier_charges).val = tier_charges.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          evaluate_waterfall_loop.body earnings tier_charges evals cum idx ⦃ cf =>
            match cf with
            | done res => WaterfallPost earnings tier_charges.val res
            | cont (evals1, next_cum, idx1) =>
                idx1.val = idx.val + 1 ∧
                WaterfallInv earnings tier_charges.val evals1.val next_cum idx1.val ⦄ := by
        unfold evaluate_waterfall_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨charge, hcharge⟩
        step as ⟨opt_cum, hcum⟩
        cases opt_cum with
        | none => simp only [WP.spec_ok, WaterfallPost]
        | some next_cum =>
          have hnc_val : next_cum.val = cum.val + charge.val := by scalar_tac
          step as ⟨opt_res, hres⟩
          cases opt_res with
          | none => simp only [WP.spec_ok, WaterfallPost]
          | some res_tier =>
            step as ⟨rc, hrc⟩
            cases rc with
            | Err e =>
              step as ⟨cf, hcf⟩
              rw [hcf]; dsimp only
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                WaterfallPost]
            | Ok cov =>
              step as ⟨cf, hcf⟩
              rw [hcf]; dsimp only
              have hpush_bound : evals.val.length < Usize.max := by
                have : tier_charges.val.length ≤ Usize.max := by scalar_tac
                have := hinv.len_eq
                omega
              step as ⟨evals1, hevals1⟩
              step as ⟨idx1, hidx1⟩
              refine ⟨by omega, ?_⟩
              have hev_list : evals1.val = evals.val ++
                  [{ periodic_charge := charge, cumulative_charges := next_cum,
                     residual_after_tier := res_tier, coverage := cov }] := by
                simpa using hevals1
              refine {
                len_eq := by rw [hev_list, List.length_append, hinv.len_eq]; simp; omega
                idx_le := by omega
                cum_eq := by
                  rw [hidx1, chargesSum_take_succ tier_charges.val idx.val hidx_lt, hnc_val,
                    hinv.cum_eq, hcharge]
                periodic_eq := by
                  intro k hk
                  simp only [hev_list] at hk ⊢
                  by_cases hkl : k < evals.val.length
                  · rw [List.getElem_append_left hkl]
                    exact hinv.periodic_eq k hkl
                  · have hkeq : k = evals.val.length := by
                      simp only [List.length_append, List.length_singleton] at hk; omega
                    subst hkeq
                    simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                      List.getElem_singleton]
                    simpa [hinv.len_eq] using hcharge
                cum_prefix := by
                  intro k hk
                  simp only [hev_list] at hk ⊢
                  by_cases hkl : k < evals.val.length
                  · rw [List.getElem_append_left hkl]
                    exact hinv.cum_prefix k hkl
                  · have hkeq : k = evals.val.length := by
                      simp only [List.length_append, List.length_singleton] at hk; omega
                    subst hkeq
                    simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                      List.getElem_singleton]
                    rw [hinv.len_eq, chargesSum_take_succ tier_charges.val idx.val hidx_lt,
                      hnc_val, hinv.cum_eq, hcharge]
                cum_ge := by
                  intro k hk
                  simp only [hev_list] at hk ⊢
                  by_cases hkl : k < evals.val.length
                  · rw [List.getElem_append_left hkl]
                    have := hinv.cum_ge k hkl
                    omega
                  · have hkeq : k = evals.val.length := by
                      simp only [List.length_append, List.length_singleton] at hk; omega
                    subst hkeq
                    simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                      List.getElem_singleton]
                    exact le_refl _
                cum_mono := by
                  intro i j hi hj hij
                  simp only [hev_list] at hi hj ⊢
                  by_cases hjl : j < evals.val.length
                  · have hil : i < evals.val.length := by omega
                    rw [List.getElem_append_left hil, List.getElem_append_left hjl]
                    exact hinv.cum_mono i j hil hjl hij
                  · have hjeq : j = evals.val.length := by
                      simp only [List.length_append, List.length_singleton] at hj; omega
                    subst hjeq
                    simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                      List.getElem_singleton]
                    by_cases hil : i < evals.val.length
                    · rw [List.getElem_append_left hil]
                      have := hinv.cum_ge i hil
                      omega
                    · have hieq : i = evals.val.length := by
                        simp only [List.length_append, List.length_singleton] at hi; omega
                      subst hieq
                      simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                        List.getElem_singleton]
                      exact le_refl _
                residual := by
                  intro k hk
                  simp only [hev_list] at hk ⊢
                  by_cases hkl : k < evals.val.length
                  · rw [List.getElem_append_left hkl]
                    exact hinv.residual k hkl
                  · have hkeq : k = evals.val.length := by
                      simp only [List.length_append, List.length_singleton] at hk; omega
                    subst hkeq
                    simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                      List.getElem_singleton]
                    exact hres
                coverage := by
                  intro k hk
                  simp only [hev_list] at hk ⊢
                  by_cases hkl : k < evals.val.length
                  · rw [List.getElem_append_left hkl]
                    exact hinv.coverage k hkl
                  · have hkeq : k = evals.val.length := by
                      simp only [List.length_append, List.length_singleton] at hk; omega
                    subst hkeq
                    simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                      List.getElem_singleton]
                    exact hrc
              }
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done res => simpa using hcf_post
      | cont st =>
        rcases st with ⟨evals1, next_cum, idx1⟩
        rcases hcf_post with ⟨hidx1_eq, hinv1⟩
        exact ih earnings tier_charges evals1 next_cum idx1 (by omega) hinv1
    · have hidx_eq : idx.val = tier_charges.val.length := by
        have hlen : (Slice.len tier_charges).val = tier_charges.val.length := by scalar_tac
        have hle := hinv.idx_le
        have hge : tier_charges.val.length ≤ idx.val := by scalar_tac
        omega
      have hbody_spec :
          evaluate_waterfall_loop.body earnings tier_charges evals cum idx ⦃ cf =>
            match cf with
            | done res => WaterfallPost earnings tier_charges.val res
            | cont _ => False ⦄ := by
        unfold evaluate_waterfall_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨opt_bal, hbal⟩
        cases opt_bal with
        | none => simp only [WP.spec_ok, WaterfallPost]
        | some bal =>
          step as ⟨rc, hrc⟩
          cases rc with
          | Err e =>
            step as ⟨cf, hcf⟩
            rw [hcf]; dsimp only
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              WaterfallPost]
          | Ok cov =>
            step as ⟨cf, hcf⟩
            rw [hcf]; dsimp only
            simp only [WP.spec_ok, WaterfallPost]
            have htot_eq : cum.val = chargesSum tier_charges.val := by
              rw [hinv.cum_eq, hidx_eq, List.take_length]
            refine ⟨by rw [hinv.len_eq, hidx_eq], trivial, htot_eq, hbal, hrc, ?_, hinv.cum_mono⟩
            intro k hk
            exact ⟨hinv.periodic_eq k hk, hinv.cum_prefix k hk, hinv.residual k hk, hinv.coverage k hk⟩
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | cont _ => exact False.elim hcf_post
      | done res => simpa using hcf_post

/-- Exact specification of successful (`Ok`) outcomes of `evaluate_waterfall`.
    Error (`Err`) outcomes (tier-limit or integer-overflow rejections) are
    unconstrained. -/
@[step]
theorem evaluate_waterfall_spec (earnings : Std.I128) (tier_charges : Slice Std.U128) :
    evaluate_waterfall earnings tier_charges ⦃ res =>
      WaterfallPost earnings tier_charges.val res ⦄ := by
  unfold evaluate_waterfall
  by_cases hgt : Slice.len tier_charges > MAX_SENIOR_CLAIM_TIERS
  · simp only [hgt, ↓reduceIte, WP.spec_ok, WaterfallPost]
  · simp only [hgt, ↓reduceIte]
    apply evaluate_waterfall_loop_aux tier_charges.val.length earnings tier_charges
      (alloc.vec.Vec.new KernelTierEvaluation) 0#u128 0#usize (by scalar_tac)
    refine {
      len_eq := by simp
      idx_le := by scalar_tac
      cum_eq := by simp [chargesSum]
      periodic_eq := by intro k hk; simp at hk
      cum_prefix := by intro k hk; simp at hk
      cum_ge := by intro k hk; simp at hk
      cum_mono := by intro i j hi; simp at hi
      residual := by intro k hk; simp at hk
      coverage := by intro k hk; simp at hk
    }

/-- Exact input-charge binding, prefix-sum accumulation, and residual
    conservation across every seniority tier. -/
theorem waterfall_conservation (earnings : Std.I128) (tier_charges : Slice Std.U128)
    (wf : KernelWaterfall)
    (h : evaluate_waterfall earnings tier_charges = ok (.Ok wf)) :
    ∃ (hlen : wf.tiers.val.length = tier_charges.val.length),
      wf.total_prior_charges.val = chargesSum tier_charges.val ∧
      wf.balance_for_common.val = earnings.val - (wf.total_prior_charges.val : Int) ∧
      ∀ (k : Nat) (hk : k < wf.tiers.val.length),
        wf.tiers.val[k].periodic_charge = tier_charges.val[k]'(by omega) ∧
        wf.tiers.val[k].cumulative_charges.val = chargesSum (tier_charges.val.take (k + 1)) ∧
        wf.tiers.val[k].residual_after_tier.val =
          earnings.val - (wf.tiers.val[k].cumulative_charges.val : Int) := by
  have hs := evaluate_waterfall_spec earnings tier_charges
  rw [h, WP.spec_ok] at hs
  rcases hs with ⟨hlen, _, htot, hbal, _, htiers, _⟩
  refine ⟨hlen, htot, hbal, fun k hk => ?_⟩
  rcases htiers k hk with ⟨hp, hc, hr, _⟩
  exact ⟨hp, hc, hr⟩

/-- Impossibility of Graham and Dodd's prior-deductions inversion (Ch. 15,
    pp. 192-196): for any non-negative earnings and any tiers `i ≤ j` with
    positive cumulative charges at tier `i`, overall-basis coverage at junior
    tier `j` never exceeds overall-basis coverage at senior tier `i`. -/
theorem waterfall_overall_coverage_monotone (earnings : Std.I128) (tier_charges : Slice Std.U128)
    (wf : KernelWaterfall)
    (h : evaluate_waterfall earnings tier_charges = ok (.Ok wf))
    (he : 0 ≤ earnings.val)
    (i j : Nat) (hi : i < wf.tiers.val.length) (hj : j < wf.tiers.val.length) (hij : i ≤ j)
    (hci_pos : 0 < wf.tiers.val[i].cumulative_charges.val) :
    ∃ (ei ci ej cj : Std.U128),
      wf.tiers.val[i].coverage = .NonNegativeEarnings ei ci ∧
      wf.tiers.val[j].coverage = .NonNegativeEarnings ej cj ∧
      0 < ci.val ∧ 0 < cj.val ∧
      ej.val * ci.val ≤ ei.val * cj.val := by
  have hs := evaluate_waterfall_spec earnings tier_charges
  rw [h, WP.spec_ok] at hs
  rcases hs with ⟨_, _, _, _, _, htiers, hmono⟩
  have hcov_i := (htiers i hi).2.2.2
  have hcov_j := (htiers j hj).2.2.2
  have hci_le_cj : wf.tiers.val[i].cumulative_charges.val ≤ wf.tiers.val[j].cumulative_charges.val :=
    hmono i j hi hj hij
  have hcj_pos : 0 < wf.tiers.val[j].cumulative_charges.val := by omega
  cases hci_eq : wf.tiers.val[i].coverage with
  | NoPriorCharges _ =>
    rw [hci_eq] at hcov_i; exact absurd hcov_i.1 (by omega)
  | OperatingDeficit _ _ _ =>
    rw [hci_eq] at hcov_i; exact absurd hcov_i.2.1 (by omega)
  | NonNegativeEarnings ei ci =>
    rw [hci_eq] at hcov_i
    rcases hcov_i with ⟨_, _, hei_val, hci_eq_val⟩
    cases hcj_eq : wf.tiers.val[j].coverage with
    | NoPriorCharges _ =>
      rw [hcj_eq] at hcov_j; exact absurd hcov_j.1 (by omega)
    | OperatingDeficit _ _ _ =>
      rw [hcj_eq] at hcov_j; exact absurd hcov_j.2.1 (by omega)
    | NonNegativeEarnings ej cj =>
      rw [hcj_eq] at hcov_j
      rcases hcov_j with ⟨_, _, hej_val, hcj_eq_val⟩
      refine ⟨ei, ci, ej, cj, rfl, rfl, by rw [hci_eq_val]; exact hci_pos,
        by rw [hcj_eq_val]; exact hcj_pos, ?_⟩
      have he_eq : ej.val = ei.val := by omega
      rw [he_eq, hci_eq_val, hcj_eq_val]
      exact Nat.mul_le_mul_left ei.val hci_le_cj

/-- Qualitative deficit separation (Graham and Dodd, Ch. 37, pp. 480-481):
    when earnings are strictly negative and a tier has positive cumulative
    charges, coverage is strictly `OperatingDeficit` with exact positive
    shortfall `cumulative_charges - earnings`, never an ordinal ratio. -/
theorem waterfall_deficit_qualitative (earnings : Std.I128) (tier_charges : Slice Std.U128)
    (wf : KernelWaterfall)
    (h : evaluate_waterfall earnings tier_charges = ok (.Ok wf))
    (he : earnings.val < 0)
    (k : Nat) (hk : k < wf.tiers.val.length)
    (hck_pos : 0 < wf.tiers.val[k].cumulative_charges.val) :
    ∃ s : Std.U128,
      wf.tiers.val[k].coverage = .OperatingDeficit earnings wf.tiers.val[k].cumulative_charges s ∧
      (s.val : Int) = (wf.tiers.val[k].cumulative_charges.val : Int) - earnings.val ∧
      0 < s.val := by
  have hs := evaluate_waterfall_spec earnings tier_charges
  rw [h, WP.spec_ok] at hs
  rcases hs with ⟨_, _, _, _, _, htiers, _⟩
  have hcov := (htiers k hk).2.2.2
  cases hck : wf.tiers.val[k].coverage with
  | NoPriorCharges _ =>
    rw [hck] at hcov; exact absurd hcov.1 (by omega)
  | NonNegativeEarnings _ _ =>
    rw [hck] at hcov; exact absurd hcov.2.1 (by omega)
  | OperatingDeficit e c s =>
    rw [hck] at hcov
    rcases hcov with ⟨_, _, he_eq, hc_eq, hs_eq⟩
    subst he_eq; subst hc_eq
    exact ⟨s, rfl, hs_eq, by omega⟩

end SecurityAnalysis
