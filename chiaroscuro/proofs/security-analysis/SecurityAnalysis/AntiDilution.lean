import SecurityAnalysis.Wide

namespace SecurityAnalysis

open Aeneas Aeneas.Std Result
open Generated Generated.antidilution

/-- `reduce_rational_u128` preserves exact rational value, strictly positive
    denominator, and lowest-terms coprimality. -/
@[step]
theorem reduce_rational_u128_spec (num den : Std.U128) :
    reduce_rational_u128 num den ⦃ res =>
      match res with
      | .Ok r =>
        0 < den.val ∧ 0 < r.den.val ∧
        r.num.val * den.val = num.val * r.den.val ∧
        Nat.Coprime r.num.val r.den.val
      | .Err _ => den.val = 0 ⦄ := by
  unfold reduce_rational_u128
  split_ifs with hd hn
  · simp only [WP.spec_ok]; scalar_tac
  · simp only [WP.spec_ok]
    have hd_pos : 0 < den.val := by
      by_contra h; apply hd; scalar_tac
    have hn0 : num.val = 0 := by scalar_tac
    refine ⟨hd_pos, by norm_num, ?_, ?_⟩
    · simp [hn0]
    · simp
  · have hd_pos : 0 < den.val := by
      by_contra h; apply hd; scalar_tac
    have hn_pos : 0 < num.val := by
      by_contra h; apply hn; scalar_tac
    step as ⟨g, hg⟩
    have hg_pos : 0 < g.val := by
      rw [hg]; exact Nat.gcd_pos_of_pos_right _ hd_pos
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have hdiv_n : g.val ∣ num.val := by rw [hg]; exact Nat.gcd_dvd_left _ _
    have hdiv_d : g.val ∣ den.val := by rw [hg]; exact Nat.gcd_dvd_right _ _
    have hi_mul : i.val * g.val = num.val := by rw [hi]; exact Nat.div_mul_cancel hdiv_n
    have hi1_mul : i1.val * g.val = den.val := by rw [hi1]; exact Nat.div_mul_cancel hdiv_d
    have hi1_pos : 0 < i1.val := by
      by_contra h
      have h0 : i1.val = 0 := by omega
      rw [h0, zero_mul] at hi1_mul
      omega
    refine ⟨hd_pos, hi1_pos, ?_, ?_⟩
    · have : i.val * den.val * g.val = num.val * i1.val * g.val := by
        calc
          i.val * den.val * g.val = (i.val * g.val) * den.val := by ring
          _ = num.val * (i1.val * g.val) := by rw [hi_mul, hi1_mul]
          _ = num.val * i1.val * g.val := by ring
      exact Nat.eq_of_mul_eq_mul_right hg_pos this
    · rw [hi, hi1, hg]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hd_pos)

/-- Exact rational law of `stock_split_adjust`:
    `C' = C * O / (O + N)` with strictly positive numerator and denominator
    and lowest-terms coprimality. -/
@[step]
theorem stock_split_adjust_spec (c : RationalU128) (existing_shares added_shares : Std.U128) :
    stock_split_adjust c existing_shares added_shares ⦃ res =>
      match res with
      | .Ok out =>
        0 < c.den.val ∧ 0 < c.num.val ∧ 0 < existing_shares.val ∧
        0 < out.den.val ∧ 0 < out.num.val ∧
        out.num.val * c.den.val * (existing_shares.val + added_shares.val) =
          c.num.val * existing_shares.val * out.den.val ∧
        Nat.Coprime out.num.val out.den.val
      | .Err _ => True ⦄ := by
  unfold stock_split_adjust
  by_cases hcd : c.den = 0#u128
  · simp [hcd]
  by_cases hcn : c.num = 0#u128
  · simp [hcd, hcn]
  by_cases hex : existing_shares = 0#u128
  · simp [hcd, hcn, hex]
  simp only [hcd, hcn, hex, ↓reduceIte]
  have hcd_pos : 0 < c.den.val := by by_contra h; apply hcd; scalar_tac
  have hcn_pos : 0 < c.num.val := by by_contra h; apply hcn; scalar_tac
  have hex_pos : 0 < existing_shares.val := by by_contra h; apply hex; scalar_tac
  step as ⟨r, hr⟩
  cases r with
  | Err e =>
    omega
  | Ok c_red =>
    rcases hr with ⟨_, hcr_den_pos, hcr_eq, hcr_cop⟩
    have hcr_num_pos : 0 < c_red.num.val := by
      by_contra h
      have h0 : c_red.num.val = 0 := by omega
      rw [h0, zero_mul] at hcr_eq
      have : 0 < c.num.val * c_red.den.val := Nat.mul_pos hcn_pos hcr_den_pos
      omega
    step as ⟨cf, hcf⟩
    rw [hcf]
    dsimp only
    by_cases hadd0 : added_shares = 0#u128
    · simp only [hadd0, ↓reduceIte, WP.spec_ok]
      have h0 : (0#u128).val = 0 := by scalar_tac
      refine ⟨hcd_pos, hcn_pos, hex_pos, hcr_den_pos, hcr_num_pos, ?_, hcr_cop⟩
      rw [h0, Nat.add_zero]
      calc
        c_red.num.val * c.den.val * existing_shares.val =
            (c_red.num.val * c.den.val) * existing_shares.val := rfl
        _ = (c.num.val * c_red.den.val) * existing_shares.val := by rw [hcr_eq]
        _ = c.num.val * existing_shares.val * c_red.den.val := by ring
    · simp only [hadd0, ↓reduceIte]
      step as ⟨g_sh, hg_sh⟩
      have hg_sh_pos : 0 < g_sh.val := by
        rw [hg_sh]; exact Nat.gcd_pos_of_pos_left _ hex_pos
      step as ⟨o_red, ho_red⟩
      step as ⟨n_red, hn_red⟩
      have ho_mul : o_red.val * g_sh.val = existing_shares.val := by
        rw [ho_red, hg_sh]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hn_mul : n_red.val * g_sh.val = added_shares.val := by
        rw [hn_red, hg_sh]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have ho_pos : 0 < o_red.val := by
        by_contra h
        have h0 : o_red.val = 0 := by omega
        rw [h0, zero_mul] at ho_mul
        omega
      step as ⟨opt_tot, htot⟩
      cases opt_tot with
      | none => simp only [WP.spec_ok]
      | some total_red =>
        have htot_val : total_red.val = o_red.val + n_red.val := by scalar_tac
        have htot_pos : 0 < total_red.val := by omega
        step as ⟨g1, hg1⟩
        step as ⟨g2, hg2⟩
        have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_left _ hcr_num_pos
        have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_left _ ho_pos
        step as ⟨nl, hnl⟩
        step as ⟨nr, hnr⟩
        step as ⟨dl, hdl⟩
        step as ⟨dr, hdr⟩
        have hnl_mul : nl.val * g1.val = c_red.num.val := by
          rw [hnl, hg1]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
        have hdr_mul : dr.val * g1.val = total_red.val := by
          rw [hdr, hg1]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
        have hnr_mul : nr.val * g2.val = o_red.val := by
          rw [hnr, hg2]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
        have hdl_mul : dl.val * g2.val = c_red.den.val := by
          rw [hdl, hg2]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
        have hnl_pos : 0 < nl.val := by
          by_contra h; have h0 : nl.val = 0 := by omega
          rw [h0, zero_mul] at hnl_mul; omega
        have hnr_pos : 0 < nr.val := by
          by_contra h; have h0 : nr.val = 0 := by omega
          rw [h0, zero_mul] at hnr_mul; omega
        have hdl_pos : 0 < dl.val := by
          by_contra h; have h0 : dl.val = 0 := by omega
          rw [h0, zero_mul] at hdl_mul; omega
        have hdr_pos : 0 < dr.val := by
          by_contra h; have h0 : dr.val = 0 := by omega
          rw [h0, zero_mul] at hdr_mul; omega
        step as ⟨opt_num, hnum⟩
        cases opt_num with
        | none => simp only [WP.spec_ok]
        | some num =>
          have hnum_val : num.val = nl.val * nr.val := by scalar_tac
          have hnum_pos : 0 < num.val := by rw [hnum_val]; exact Nat.mul_pos hnl_pos hnr_pos
          step as ⟨opt_den, hden⟩
          cases opt_den with
          | none => simp only [WP.spec_ok]
          | some den =>
            have hden_val : den.val = dl.val * dr.val := by scalar_tac
            have hden_pos : 0 < den.val := by rw [hden_val]; exact Nat.mul_pos hdl_pos hdr_pos
            step as ⟨r_out, hr_out⟩
            cases r_out with
            | Err _ => omega
            | Ok out =>
              rcases hr_out with ⟨_, hout_den_pos, hout_eq, hout_cop⟩
              have hout_num_pos : 0 < out.num.val := by
                by_contra h; have h0 : out.num.val = 0 := by omega
                rw [h0, zero_mul] at hout_eq
                have : 0 < num.val * out.den.val := Nat.mul_pos hnum_pos hout_den_pos
                omega
              refine ⟨hcd_pos, hcn_pos, hex_pos, hout_den_pos, hout_num_pos, ?_, hout_cop⟩
              have htot_sh : existing_shares.val + added_shares.val = total_red.val * g_sh.val := by
                rw [htot_val, Nat.add_mul, ho_mul, hn_mul]
              have hcross :
                  out.num.val * c.den.val * (existing_shares.val + added_shares.val) *
                    (c_red.den.val) =
                  c.num.val * existing_shares.val * out.den.val * (c_red.den.val) := by
                have hmain :
                    out.num.val * c_red.den.val * total_red.val =
                    c_red.num.val * o_red.val * out.den.val := by
                  calc
                    out.num.val * c_red.den.val * total_red.val
                        = out.num.val * (dl.val * g2.val) * (dr.val * g1.val) := by
                            rw [hdl_mul, hdr_mul]
                    _ = (out.num.val * (dl.val * dr.val)) * (g1.val * g2.val) := by ring
                    _ = (out.num.val * den.val) * (g1.val * g2.val) := by rw [hden_val]
                    _ = (num.val * out.den.val) * (g1.val * g2.val) := by rw [hout_eq]
                    _ = ((nl.val * nr.val) * out.den.val) * (g1.val * g2.val) := by rw [hnum_val]
                    _ = (nl.val * g1.val) * (nr.val * g2.val) * out.den.val := by ring
                    _ = c_red.num.val * o_red.val * out.den.val := by rw [hnl_mul, hnr_mul]
                calc
                  out.num.val * c.den.val * (existing_shares.val + added_shares.val) * c_red.den.val
                      = (out.num.val * c_red.den.val * total_red.val) * (c.den.val * g_sh.val) := by
                          rw [htot_sh]; ring
                  _ = (c_red.num.val * o_red.val * out.den.val) * (c.den.val * g_sh.val) := by
                        rw [hmain]
                  _ = (c_red.num.val * c.den.val) * (o_red.val * g_sh.val) * out.den.val := by
                        ring
                  _ = (c.num.val * c_red.den.val) * existing_shares.val * out.den.val := by
                        rw [hcr_eq, ho_mul]
                  _ = c.num.val * existing_shares.val * out.den.val * c_red.den.val := by ring
              exact Nat.eq_of_mul_eq_mul_right hcr_den_pos hcross

/-- Economic claim invariance under stock splits and stock dividends:
    converting par value `F` at adjusted price `C'` gives post-conversion
    share ratio `(F / C') / (O + N) = (F / C) / O` identically. -/
theorem stock_split_claim_invariance (c c' : RationalU128)
    (existing_shares added_shares par : Std.U128)
    (h : stock_split_adjust c existing_shares added_shares = ok (.Ok c')) :
    (par.val * c'.den.val) * (c.num.val * existing_shares.val) =
      (par.val * c.den.val) * (c'.num.val * (existing_shares.val + added_shares.val)) := by
  have hs := stock_split_adjust_spec c existing_shares added_shares
  rw [h, WP.spec_ok] at hs
  rcases hs with ⟨_, _, _, _, _, heq, _⟩
  calc
    (par.val * c'.den.val) * (c.num.val * existing_shares.val)
        = par.val * (c.num.val * existing_shares.val * c'.den.val) := by ring
    _ = par.val * (c'.num.val * c.den.val * (existing_shares.val + added_shares.val)) := by
          rw [← heq]
    _ = (par.val * c.den.val) * (c'.num.val * (existing_shares.val + added_shares.val)) := by
          ring

/-- Sequential stock-dividend composition (Graham and Dodd, Ch. 24, p. 314,
    Central States Electric): two successive stock dividends `(O, N1)` then
    `(O + N1, N2)` produce the exact same rational conversion price as a single
    adjustment `(O, N1 + N2)`. -/
theorem stock_split_composition (c c1 c2 c_direct : RationalU128)
    (o n1 n2 o_mid n_tot : Std.U128)
    (ho_mid : o_mid.val = o.val + n1.val)
    (hn_tot : n_tot.val = n1.val + n2.val)
    (h1 : stock_split_adjust c o n1 = ok (.Ok c1))
    (h2 : stock_split_adjust c1 o_mid n2 = ok (.Ok c2))
    (hd : stock_split_adjust c o n_tot = ok (.Ok c_direct)) :
    c2.num.val * c_direct.den.val = c_direct.num.val * c2.den.val := by
  have hs1 := stock_split_adjust_spec c o n1
  rw [h1, WP.spec_ok] at hs1
  rcases hs1 with ⟨hcd_pos, _, _, hc1d_pos, hc1n_pos, heq1, _⟩
  have hs2 := stock_split_adjust_spec c1 o_mid n2
  rw [h2, WP.spec_ok] at hs2
  rcases hs2 with ⟨_, _, _, _, _, heq2, _⟩
  have hsd := stock_split_adjust_spec c o n_tot
  rw [hd, WP.spec_ok] at hsd
  rcases hsd with ⟨_, _, ho_pos, _, _, heqd, _⟩
  have htot_pos : 0 < o.val + n1.val + n2.val := by omega
  have hfactor_pos : 0 < c.den.val * c1.num.val * (o.val + n1.val + n2.val) :=
    Nat.mul_pos (Nat.mul_pos hcd_pos hc1n_pos) htot_pos
  have hmul :
      c2.num.val * c_direct.den.val * (c.den.val * c1.num.val * (o.val + n1.val + n2.val)) =
      c_direct.num.val * c2.den.val * (c.den.val * c1.num.val * (o.val + n1.val + n2.val)) := by
    have heq2' : c2.num.val * c1.den.val * (o.val + n1.val + n2.val) =
        c1.num.val * (o.val + n1.val) * c2.den.val := by
      simpa [ho_mid] using heq2
    have heqd' : c_direct.num.val * c.den.val * (o.val + n1.val + n2.val) =
        c.num.val * o.val * c_direct.den.val := by
      have : o.val + n_tot.val = o.val + n1.val + n2.val := by omega
      simpa [this] using heqd
    have hmul_den :
        c2.num.val * c_direct.den.val * (c.den.val * c1.num.val * (o.val + n1.val + n2.val)) *
          c1.den.val =
        c_direct.num.val * c2.den.val * (c.den.val * c1.num.val * (o.val + n1.val + n2.val)) *
          c1.den.val := by
      calc
        c2.num.val * c_direct.den.val * (c.den.val * c1.num.val * (o.val + n1.val + n2.val)) *
            c1.den.val
            = (c2.num.val * c1.den.val * (o.val + n1.val + n2.val)) *
                (c_direct.den.val * c.den.val * c1.num.val) := by ring
        _ = (c1.num.val * (o.val + n1.val) * c2.den.val) *
              (c_direct.den.val * c.den.val * c1.num.val) := by rw [heq2']
        _ = (c1.num.val * c.den.val * (o.val + n1.val)) *
              (c1.num.val * c2.den.val * c_direct.den.val) := by ring
        _ = (c.num.val * o.val * c1.den.val) *
              (c1.num.val * c2.den.val * c_direct.den.val) := by rw [heq1]
        _ = (c.num.val * o.val * c_direct.den.val) * (c1.num.val * c2.den.val * c1.den.val) := by
              ring
        _ = (c_direct.num.val * c.den.val * (o.val + n1.val + n2.val)) *
              (c1.num.val * c2.den.val * c1.den.val) := by rw [← heqd']
        _ = c_direct.num.val * c2.den.val *
              (c.den.val * c1.num.val * (o.val + n1.val + n2.val)) * c1.den.val := by ring
    exact Nat.eq_of_mul_eq_mul_right hc1d_pos hmul_den
  exact Nat.eq_of_mul_eq_mul_right hfactor_pos hmul

/-- Exact rational specification of successful (`Ok`) outcomes of
    `adjust_conversion_price` for both `WeightedAverage` and `FullRatchet`.
    Error (`Err`) outcomes are unconstrained. -/
@[step]
theorem adjust_conversion_price_spec (clause : AntiDilutionClause)
    (c : RationalU128) (o n : Std.U128) (p : RationalU128) :
    adjust_conversion_price clause c o n p ⦃ res =>
      match res with
      | .Ok out =>
        0 < c.den.val ∧ 0 < p.den.val ∧ 0 < c.num.val ∧ 0 < o.val ∧ 0 < out.den.val ∧
        (if n.val = 0 ∨ c.num.val * p.den.val ≤ p.num.val * c.den.val then
          out.num.val * c.den.val = c.num.val * out.den.val
        else
          match clause with
          | .FullRatchet =>
            out.num.val * p.den.val = p.num.val * out.den.val
          | .WeightedAverage =>
            out.num.val * (c.den.val * p.den.val * (o.val + n.val)) =
              (c.num.val * p.den.val * o.val + p.num.val * c.den.val * n.val) * out.den.val)
      | .Err _ => True ⦄ := by
  unfold adjust_conversion_price
  by_cases hcd : c.den = 0#u128
  · simp [hcd]
  by_cases hpd : p.den = 0#u128
  · simp [hcd, hpd]
  by_cases hcn : c.num = 0#u128
  · simp [hcd, hpd, hcn]
  by_cases hex : o = 0#u128
  · simp [hcd, hpd, hcn, hex]
  simp only [hcd, hpd, hcn, hex, ↓reduceIte]
  have hcd_pos : 0 < c.den.val := by by_contra h; apply hcd; scalar_tac
  have hpd_pos : 0 < p.den.val := by by_contra h; apply hpd; scalar_tac
  have hcn_pos : 0 < c.num.val := by by_contra h; apply hcn; scalar_tac
  have ho_pos : 0 < o.val := by by_contra h; apply hex; scalar_tac
  step as ⟨rc, hrc⟩
  cases rc with
  | Err _ => omega
  | Ok c_red =>
    rcases hrc with ⟨_, hcrd_pos, hcr_eq, _⟩
    have hcrn_pos : 0 < c_red.num.val := by
      by_contra h; have h0 : c_red.num.val = 0 := by omega
      rw [h0, zero_mul] at hcr_eq
      have : 0 < c.num.val * c_red.den.val := Nat.mul_pos hcn_pos hcrd_pos
      omega
    step as ⟨cf, hcf⟩
    rw [hcf]
    dsimp only
    step as ⟨rp, hrp⟩
    cases rp with
    | Err _ => omega
    | Ok p_red =>
      rcases hrp with ⟨_, hprd_pos, hpr_eq, _⟩
      step as ⟨cf1, hcf1⟩
      rw [hcf1]
      dsimp only
      by_cases hn0 : n = 0#u128
      · simp only [hn0, ↓reduceIte, WP.spec_ok]
        have hnv : n.val = 0 := by scalar_tac
        refine ⟨hcd_pos, hpd_pos, hcn_pos, ho_pos, hcrd_pos, ?_⟩
        simp [hcr_eq]
      · simp only [hn0, ↓reduceIte]
        have hn_pos : 0 < n.val := by by_contra h; apply hn0; scalar_tac
        step as ⟨ord, hlt, heq, hgt⟩
        -- Relate `p_red < c_red` to `p < c` by exact cross-multiplication.
        have hlt_orig : ord = .Less ↔ p.num.val * c.den.val < c.num.val * p.den.val := by
          rw [hlt]
          constructor
          · intro h
            have hmul :
                p.num.val * c.den.val * (p_red.den.val * c_red.den.val) <
                c.num.val * p.den.val * (p_red.den.val * c_red.den.val) := by
              calc
                p.num.val * c.den.val * (p_red.den.val * c_red.den.val)
                    = (p.num.val * p_red.den.val) * (c.den.val * c_red.den.val) := by ring
                _ = (p_red.num.val * p.den.val) * (c.den.val * c_red.den.val) := by rw [← hpr_eq]
                _ = (p_red.num.val * c_red.den.val) * (p.den.val * c.den.val) := by ring
                _ < (c_red.num.val * p_red.den.val) * (p.den.val * c.den.val) :=
                      Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hpd_pos hcd_pos)
                _ = (c_red.num.val * c.den.val) * (p_red.den.val * p.den.val) := by ring
                _ = (c.num.val * c_red.den.val) * (p_red.den.val * p.den.val) := by rw [hcr_eq]
                _ = c.num.val * p.den.val * (p_red.den.val * c_red.den.val) := by ring
            exact Nat.lt_of_mul_lt_mul_right hmul
          · intro h
            have hmul :
                p_red.num.val * c_red.den.val * (p.den.val * c.den.val) <
                c_red.num.val * p_red.den.val * (p.den.val * c.den.val) := by
              calc
                p_red.num.val * c_red.den.val * (p.den.val * c.den.val)
                    = (p_red.num.val * p.den.val) * (c_red.den.val * c.den.val) := by ring
                _ = (p.num.val * p_red.den.val) * (c_red.den.val * c.den.val) := by rw [hpr_eq]
                _ = (p.num.val * c.den.val) * (p_red.den.val * c_red.den.val) := by ring
                _ < (c.num.val * p.den.val) * (p_red.den.val * c_red.den.val) :=
                      Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hprd_pos hcrd_pos)
                _ = (c.num.val * c_red.den.val) * (p.den.val * p_red.den.val) := by ring
                _ = (c_red.num.val * c.den.val) * (p.den.val * p_red.den.val) := by rw [← hcr_eq]
                _ = c_red.num.val * p_red.den.val * (p.den.val * c.den.val) := by ring
            exact Nat.lt_of_mul_lt_mul_right hmul
        cases ord with
        | Equal =>
          simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          have hge : c.num.val * p.den.val ≤ p.num.val * c.den.val := by
            by_contra hlt_contra
            have := hlt_orig.mpr (by omega)
            cases this
          refine ⟨hcd_pos, hpd_pos, hcn_pos, ho_pos, hcrd_pos, ?_⟩
          simp [hge, hcr_eq]
        | Greater =>
          simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          have hge : c.num.val * p.den.val ≤ p.num.val * c.den.val := by
            by_contra hlt_contra
            have := hlt_orig.mpr (by omega)
            cases this
          refine ⟨hcd_pos, hpd_pos, hcn_pos, ho_pos, hcrd_pos, ?_⟩
          simp [hge, hcr_eq]
        | Less =>
          simp only [bind_tc_ok, ↓reduceIte]
          have hp_lt_c : p.num.val * c.den.val < c.num.val * p.den.val := hlt_orig.mp rfl
          have hnot_cond : ¬(n.val = 0 ∨ c.num.val * p.den.val ≤ p.num.val * c.den.val) := by
            omega
          cases hcl : clause with
          | FullRatchet =>
            simp only [WP.spec_ok]
            refine ⟨hcd_pos, hpd_pos, hcn_pos, ho_pos, hprd_pos, ?_⟩
            simp [hnot_cond, hpr_eq]
          | WeightedAverage =>
            split_ifs with hpr0
            · step as ⟨r_sp, hr_sp⟩
              cases r_sp with
              | Err _ => trivial
              | Ok out =>
                rcases hr_sp with ⟨_, _, _, hout_den_pos, _, hsp_eq, _⟩
                have hp0 : p.num.val = 0 := by
                  have hpr_v : p_red.num.val = 0 := by scalar_tac
                  rw [hpr_v, zero_mul] at hpr_eq
                  have : p.num.val = 0 ∨ p_red.den.val = 0 := Nat.mul_eq_zero.mp hpr_eq.symm
                  omega
                refine ⟨hcd_pos, hpd_pos, hcn_pos, ho_pos, hout_den_pos, ?_⟩
                simp only [hp0, zero_mul, Nat.add_zero]
                have hmul_cr :
                    out.num.val * (c.den.val * p.den.val * (o.val + n.val)) * c_red.den.val =
                    (c.num.val * p.den.val * o.val) * out.den.val * c_red.den.val := by
                  calc
                    out.num.val * (c.den.val * p.den.val * (o.val + n.val)) * c_red.den.val
                        = (out.num.val * c_red.den.val * (o.val + n.val)) *
                            (c.den.val * p.den.val) := by ring
                    _ = (c_red.num.val * o.val * out.den.val) * (c.den.val * p.den.val) := by
                          rw [hsp_eq]
                    _ = (c_red.num.val * c.den.val) * (p.den.val * o.val * out.den.val) := by
                          ring
                    _ = (c.num.val * c_red.den.val) * (p.den.val * o.val * out.den.val) := by
                          rw [hcr_eq]
                    _ = (c.num.val * p.den.val * o.val) * out.den.val * c_red.den.val := by ring
                exact Nat.eq_of_mul_eq_mul_right hcrd_pos hmul_cr
            · step as ⟨g_sh, hg_sh⟩
              have hg_sh_pos : 0 < g_sh.val := by
                rw [hg_sh]; exact Nat.gcd_pos_of_pos_left _ ho_pos
              step as ⟨o_red, ho_red⟩
              step as ⟨n_red, hn_red⟩
              have ho_mul : o_red.val * g_sh.val = o.val := by
                rw [ho_red, hg_sh]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
              have hn_mul : n_red.val * g_sh.val = n.val := by
                rw [hn_red, hg_sh]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
              step as ⟨opt_tot, htot⟩
              cases opt_tot with
              | none => trivial
              | some total_shares =>
                have htot_val : total_shares.val = o_red.val + n_red.val := by scalar_tac
                step as ⟨g_den, hg_den⟩
                have hg_den_pos : 0 < g_den.val := by
                  rw [hg_den]; exact Nat.gcd_pos_of_pos_left _ hcrd_pos
                step as ⟨p_scale, hp_scale⟩
                step as ⟨c_scale, hc_scale⟩
                have hps_mul : p_scale.val * g_den.val = p_red.den.val := by
                  rw [hp_scale, hg_den]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
                have hcs_mul : c_scale.val * g_den.val = c_red.den.val := by
                  rw [hc_scale, hg_den]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
                step as ⟨o1, ho1⟩
                cases o1 with
                | none => trivial
                | some c_term_a =>
                  have hcta : c_term_a.val = c_red.num.val * p_scale.val := by scalar_tac
                  step as ⟨o2, ho2⟩
                  cases o2 with
                  | none => trivial
                  | some c_term =>
                    have hct : c_term.val = c_term_a.val * o_red.val := by scalar_tac
                    step as ⟨o3, ho3⟩
                    cases o3 with
                    | none => trivial
                    | some p_term_a =>
                      have hpta : p_term_a.val = p_red.num.val * c_scale.val := by scalar_tac
                      step as ⟨o4, ho4⟩
                      cases o4 with
                      | none => trivial
                      | some p_term =>
                        have hpt : p_term.val = p_term_a.val * n_red.val := by scalar_tac
                        step as ⟨o5, ho5⟩
                        cases o5 with
                        | none => trivial
                        | some num =>
                          have hnum : num.val = c_term.val + p_term.val := by scalar_tac
                          step as ⟨o6, ho6⟩
                          cases o6 with
                          | none => trivial
                          | some den_lcm =>
                            have hdlcm : den_lcm.val = c_red.den.val * p_scale.val := by
                              scalar_tac
                            step as ⟨o7, ho7⟩
                            cases o7 with
                            | none => trivial
                            | some den =>
                              have hden : den.val = den_lcm.val * total_shares.val := by
                                scalar_tac
                              step as ⟨r_out, hr_out⟩
                              cases r_out with
                              | Err _ => trivial
                              | Ok out =>
                                rcases hr_out with ⟨_, hout_den_pos, hout_eq, _⟩
                                refine ⟨hcd_pos, hpd_pos, hcn_pos, ho_pos, hout_den_pos, ?_⟩
                                have hfactor_pos :
                                    0 < c_red.den.val * p_red.den.val :=
                                  Nat.mul_pos hcrd_pos hprd_pos
                                have htot_sh :
                                    o.val + n.val = total_shares.val * g_sh.val := by
                                  rw [htot_val, Nat.add_mul, ho_mul, hn_mul]
                                have hden_scaled :
                                    den.val * g_den.val * g_sh.val =
                                      c_red.den.val * p_red.den.val * (o.val + n.val) := by
                                  calc
                                    den.val * g_den.val * g_sh.val
                                        = (c_red.den.val * (p_scale.val * g_den.val)) *
                                            (total_shares.val * g_sh.val) := by
                                              rw [hden, hdlcm]; ring
                                    _ = c_red.den.val * p_red.den.val * (o.val + n.val) := by
                                          rw [hps_mul, ← htot_sh]
                                have hnum_scaled :
                                    num.val * g_den.val * g_sh.val =
                                      c_red.num.val * p_red.den.val * o.val +
                                      p_red.num.val * c_red.den.val * n.val := by
                                  calc
                                    num.val * g_den.val * g_sh.val
                                        = c_red.num.val * (p_scale.val * g_den.val) *
                                            (o_red.val * g_sh.val) +
                                          p_red.num.val * (c_scale.val * g_den.val) *
                                            (n_red.val * g_sh.val) := by
                                              rw [hnum, hct, hcta, hpt, hpta]; ring
                                    _ = c_red.num.val * p_red.den.val * o.val +
                                        p_red.num.val * c_red.den.val * n.val := by
                                          rw [hps_mul, hcs_mul, ho_mul, hn_mul]
                                have hbig :
                                    out.num.val * (c.den.val * p.den.val * (o.val + n.val)) *
                                      (c_red.den.val * p_red.den.val) =
                                    (c.num.val * p.den.val * o.val +
                                      p.num.val * c.den.val * n.val) * out.den.val *
                                      (c_red.den.val * p_red.den.val) := by
                                  calc
                                    out.num.val * (c.den.val * p.den.val * (o.val + n.val)) *
                                        (c_red.den.val * p_red.den.val)
                                        = out.num.val *
                                            (c_red.den.val * p_red.den.val * (o.val + n.val)) *
                                            (c.den.val * p.den.val) := by ring
                                    _ = (out.num.val * den.val) *
                                          (g_den.val * g_sh.val * (c.den.val * p.den.val)) := by
                                            rw [← hden_scaled]; ring
                                    _ = (num.val * out.den.val) *
                                          (g_den.val * g_sh.val * (c.den.val * p.den.val)) := by
                                            rw [hout_eq]
                                    _ = (num.val * g_den.val * g_sh.val) *
                                          (c.den.val * p.den.val * out.den.val) := by ring
                                    _ = (c_red.num.val * p_red.den.val * o.val +
                                          p_red.num.val * c_red.den.val * n.val) *
                                          (c.den.val * p.den.val * out.den.val) := by
                                            rw [hnum_scaled]
                                    _ = (c_red.num.val * c.den.val) *
                                          (p_red.den.val * p.den.val * o.val * out.den.val) +
                                        (p_red.num.val * p.den.val) *
                                          (c_red.den.val * c.den.val * n.val * out.den.val) := by
                                            ring
                                    _ = (c.num.val * c_red.den.val) *
                                          (p_red.den.val * p.den.val * o.val * out.den.val) +
                                        (p.num.val * p_red.den.val) *
                                          (c_red.den.val * c.den.val * n.val * out.den.val) := by
                                            rw [hcr_eq, hpr_eq]
                                    _ = (c.num.val * p.den.val * o.val +
                                          p.num.val * c.den.val * n.val) * out.den.val *
                                          (c_red.den.val * p_red.den.val) := by ring
                                exact Nat.eq_of_mul_eq_mul_right hfactor_pos hbig

/-- Weighted-average anti-dilution bounds: whenever `P ≤ C`, `P ≤ C'_wa ≤ C`. -/
theorem weighted_average_bounds (c p out : RationalU128) (o n : Std.U128)
    (h : adjust_conversion_price .WeightedAverage c o n p = ok (.Ok out))
    (hp_le_c : p.num.val * c.den.val ≤ c.num.val * p.den.val) :
    p.num.val * out.den.val ≤ out.num.val * p.den.val ∧
    out.num.val * c.den.val ≤ c.num.val * out.den.val := by
  have hs := adjust_conversion_price_spec .WeightedAverage c o n p
  rw [h, WP.spec_ok] at hs
  rcases hs with ⟨hcd_pos, hpd_pos, _, ho_pos, _, hcond⟩
  split_ifs at hcond with hno
  · constructor
    · have hmul :
          p.num.val * out.den.val * c.den.val ≤ out.num.val * p.den.val * c.den.val := by
        calc
          p.num.val * out.den.val * c.den.val
              = (p.num.val * c.den.val) * out.den.val := by ring
          _ ≤ (c.num.val * p.den.val) * out.den.val := Nat.mul_le_mul_right _ hp_le_c
          _ = (c.num.val * out.den.val) * p.den.val := by ring
          _ = (out.num.val * c.den.val) * p.den.val := by rw [← hcond]
          _ = out.num.val * p.den.val * c.den.val := by ring
      exact Nat.le_of_mul_le_mul_right hmul hcd_pos
    · omega
  · have hpos : 0 < c.den.val * (o.val + n.val) := Nat.mul_pos hcd_pos (by omega)
    have hpos2 : 0 < p.den.val * (o.val + n.val) := Nat.mul_pos hpd_pos (by omega)
    constructor
    · have hmul :
          p.num.val * out.den.val * (c.den.val * (o.val + n.val)) ≤
          out.num.val * p.den.val * (c.den.val * (o.val + n.val)) := by
        have hstep : p.num.val * c.den.val * o.val ≤ c.num.val * p.den.val * o.val :=
          Nat.mul_le_mul_right _ hp_le_c
        calc
          p.num.val * out.den.val * (c.den.val * (o.val + n.val))
              = (p.num.val * c.den.val * o.val + p.num.val * c.den.val * n.val) * out.den.val := by
                  ring
          _ ≤ (c.num.val * p.den.val * o.val + p.num.val * c.den.val * n.val) * out.den.val :=
                Nat.mul_le_mul_right _ (Nat.add_le_add_right hstep _)
          _ = out.num.val * (c.den.val * p.den.val * (o.val + n.val)) := hcond.symm
          _ = out.num.val * p.den.val * (c.den.val * (o.val + n.val)) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos
    · have hmul :
          out.num.val * c.den.val * (p.den.val * (o.val + n.val)) ≤
          c.num.val * out.den.val * (p.den.val * (o.val + n.val)) := by
        have hstep : p.num.val * c.den.val * n.val ≤ c.num.val * p.den.val * n.val :=
          Nat.mul_le_mul_right _ hp_le_c
        calc
          out.num.val * c.den.val * (p.den.val * (o.val + n.val))
              = out.num.val * (c.den.val * p.den.val * (o.val + n.val)) := by ring
          _ = (c.num.val * p.den.val * o.val + p.num.val * c.den.val * n.val) * out.den.val := hcond
          _ ≤ (c.num.val * p.den.val * o.val + c.num.val * p.den.val * n.val) * out.den.val :=
                Nat.mul_le_mul_right _ (Nat.add_le_add_left hstep _)
          _ = c.num.val * out.den.val * (p.den.val * (o.val + n.val)) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos2

/-- Full-ratchet dominance (Graham and Dodd, Ch. 24, p. 314):
    for any issuance, full-ratchet conversion price never exceeds weighted-average
    conversion price, which in turn never exceeds the original conversion price. -/
theorem full_ratchet_dominates_weighted_average (c p out_fr out_wa : RationalU128)
    (o n : Std.U128)
    (h_fr : adjust_conversion_price .FullRatchet c o n p = ok (.Ok out_fr))
    (h_wa : adjust_conversion_price .WeightedAverage c o n p = ok (.Ok out_wa)) :
    out_fr.num.val * out_wa.den.val ≤ out_wa.num.val * out_fr.den.val ∧
    out_wa.num.val * c.den.val ≤ c.num.val * out_wa.den.val := by
  have hs_fr := adjust_conversion_price_spec .FullRatchet c o n p
  rw [h_fr, WP.spec_ok] at hs_fr
  rcases hs_fr with ⟨hcd_pos, hpd_pos, _, _, _, hfr_eq⟩
  have hs_wa := adjust_conversion_price_spec .WeightedAverage c o n p
  rw [h_wa, WP.spec_ok] at hs_wa
  rcases hs_wa with ⟨_, _, _, _, _, hwa_eq⟩
  split_ifs at hfr_eq hwa_eq with hno
  · constructor
    · have hmul :
          out_fr.num.val * out_wa.den.val * c.den.val =
          out_wa.num.val * out_fr.den.val * c.den.val := by
        calc
          out_fr.num.val * out_wa.den.val * c.den.val
              = (out_fr.num.val * c.den.val) * out_wa.den.val := by ring
          _ = (c.num.val * out_fr.den.val) * out_wa.den.val := by rw [hfr_eq]
          _ = (c.num.val * out_wa.den.val) * out_fr.den.val := by ring
          _ = (out_wa.num.val * c.den.val) * out_fr.den.val := by rw [← hwa_eq]
          _ = out_wa.num.val * out_fr.den.val * c.den.val := by ring
      have heq := Nat.eq_of_mul_eq_mul_right hcd_pos hmul
      omega
    · omega
  · have hp_le_c : p.num.val * c.den.val ≤ c.num.val * p.den.val := by omega
    have ⟨hp_le_wa, hwa_le_c⟩ := weighted_average_bounds c p out_wa o n h_wa hp_le_c
    refine ⟨?_, hwa_le_c⟩
    have hmul :
        out_fr.num.val * out_wa.den.val * p.den.val ≤
        out_wa.num.val * out_fr.den.val * p.den.val := by
      calc
        out_fr.num.val * out_wa.den.val * p.den.val
            = (out_fr.num.val * p.den.val) * out_wa.den.val := by ring
        _ = (p.num.val * out_fr.den.val) * out_wa.den.val := by rw [hfr_eq]
        _ = (p.num.val * out_wa.den.val) * out_fr.den.val := by ring
        _ ≤ (out_wa.num.val * p.den.val) * out_fr.den.val := Nat.mul_le_mul_right _ hp_le_wa
        _ = out_wa.num.val * out_fr.den.val * p.den.val := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpd_pos

end SecurityAnalysis
