import Navier.Stokes3Analytic.BaseTail

/-! Transfer through a finite support gap.

`Q_N = highPart L N`, `P_N = lowPart`, `y_c = A_σ(Q_c e)`, `e = u - v`. The reference vanishes
above `N_v`, so for `|kappa l| > N` the cross terms see only `Q_(N - N_v) e`:
`B(v, P_(N - N_v) e)_l = B(P_(N - N_v) e, v)_l = 0` (`B_eq_zero_of_low`). With `p = P_(N/2) e`,
`h = Q_(N/2) e`, `B(p, p)_l = 0` and `B(e, e)_l = B(h, p)_l + B(e, h)_l`. The product estimate
bounds the high source by `η + S H_σ(Q_(N - N_v) e) + H y_(N - N_v) + R H_σ(h) + y_(N/2) H_σ(p)`,
`H_σ(p) ≤ (N/2) r_(1/2)` (`H_lowPart_le`), and both first moments split at `N`:
`H_σ(Q_c e) ≤ N (y_c - y_N) + H_σ(Q_N e)` for `c ≤ N` (`H_highPart_le`). The high moment
`(S + R) H_σ(Q_N e)` is absorbed by `-ν Q_σ(Q_N e)` for `N ≥ (S + R)/(2 ν)` (`absorb_le`), and the
terms `-(S + R) N y_N` cancel its gain, so the child keeps the bare rate:
`D⁺ y_N ≤ -ν N² y_N + (S N + H) y_(N - N_v) + N (R + r_(1/2)/2) y_(N/2) + η_N` (`child_tail`;
`child_tail_on`, the frequently form on a cell with parent bounds as functions of time). -/

namespace Navier.Stokes3Analytic.ChildTail

open Set Filter Topology Bilinear Energy EnergyIdentity Mild Local Gluing TailBarrier TubeEnergy
  BaseTail

/-! ### Support and additivity of `B` -/

/-- Frequencies add: `a = 0` above `A` and `b = 0` above `C` give `B(a, b)_l = 0` for
`|kappa l| > A + C`. -/
theorem B_eq_zero_of_low {L : Lengths} {a b : Coeff} {A C : ℝ} {l : Mode}
    (ha : ∀ m, A < ‖kappa L m‖ → a m = 0) (hb : ∀ m, C < ‖kappa L m‖ → b m = 0)
    (hl : A + C < ‖kappa L l‖) : B L a b l = 0 := by
  have zero : ∀ m, term L a b l m = 0 := fun m => by
    by_cases hm : C < ‖kappa L m‖
    · exact term_eq_zero_of (hb m hm)
    · refine term_zero_input (ha (l - m) ?_)
      have split := kappa_add L (l - m) m
      rw [sub_add_cancel] at split
      have tri : ‖kappa L l‖ ≤ ‖kappa L (l - m)‖ + ‖kappa L m‖ := by
        rw [split]; exact norm_add_le _ _
      linarith [not_lt.mp hm]
  simp [B, convolve, zero, leray]

theorem lowPart_vanish {L : Lengths} {c : ℝ} {w : Coeff} :
    ∀ m, c < ‖kappa L m‖ → lowPart L c w m = 0 := fun m hm => by
  simp [lowPart, not_le.mpr hm]

theorem term_add_right (L : Lengths) (a b b' : Coeff) (l m : Mode) :
    term L a (b + b') l m = term L a b l m + term L a b' l m := by
  simp only [term, Pi.add_apply, smul_add]

theorem leray_add (L : Lengths) (l : Mode) (v w : EuclideanSpace ℂ (Fin 3)) :
    leray L l (v + w) = leray L l v + leray L l w := by
  have h := leray_sub L l (v + w) w
  rw [add_sub_cancel_right] at h
  rw [h]; abel

/-- Additivity of `B` in its first argument at one mode, under absolute summability. -/
theorem B_add_left {L : Lengths} {a a' b : Coeff} {l : Mode}
    (s : Summable fun m => ‖term L a b l m‖) (s' : Summable fun m => ‖term L a' b l m‖) :
    B L (a + a') b l = B L a b l + B L a' b l := by
  rw [B, B, B, convolve, convolve, convolve, ← leray_add,
    ← Summable.tsum_add s.of_norm s'.of_norm]
  exact congrArg (leray L l) (tsum_congr fun m => term_add_left L a a' b l m)

/-- Additivity of `B` in its second argument at one mode, under absolute summability. -/
theorem B_add_right {L : Lengths} {a b b' : Coeff} {l : Mode}
    (s : Summable fun m => ‖term L a b l m‖) (s' : Summable fun m => ‖term L a b' l m‖) :
    B L a (b + b') l = B L a b l + B L a b' l := by
  rw [B, B, B, convolve, convolve, convolve, ← leray_add,
    ← Summable.tsum_add s.of_norm s'.of_norm]
  exact congrArg (leray L l) (tsum_congr fun m => term_add_right L a b b' l m)

/-! ### First moments split at a cutoff -/

/-- For `c ≤ N`: `H_σ(Q_c w) ≤ N (A_σ(Q_c w) - A_σ(Q_N w)) + H_σ(Q_N w)`. -/
theorem H_highPart_le {σ ρ c N : ℝ} {L : Lengths} {w : Coeff} (lt : σ < ρ) (fw : InX ρ L w)
    (cN : c ≤ N) :
    H σ L (highPart L c w) ≤
      N * (normRho σ L (highPart L c w) - normRho σ L (highPart L N w)) +
        H σ L (highPart L N w) := by
  have hc := (Spectrum.inH_of_lt lt (inX_highPart (N := c) fw)).1
  have hN := (Spectrum.inH_of_lt lt (inX_highPart (N := N) fw)).1
  have xc := (Spectrum.inX_of_le lt.le (inX_highPart (N := c) fw)).1
  have xN := (Spectrum.inX_of_le lt.le (inX_highPart (N := N) fw)).1
  have d : Summable fun l => N * (weight σ L l * ‖highPart L c w l‖ -
      weight σ L l * ‖highPart L N w l‖) := (Summable.sub xc xN).mul_left N
  rw [H, H, normRho, normRho, ← Summable.tsum_sub xc xN, ← tsum_mul_left,
    ← Summable.tsum_add d hN]
  refine Summable.tsum_le_tsum (fun l => ?_) hc (Summable.add d hN)
  have w0 := (weight_pos σ L l).le
  by_cases lc : ‖kappa L l‖ ≤ c
  · simp [highPart, lc, lc.trans cN]
  · by_cases lN : ‖kappa L l‖ ≤ N
    · simp only [highPart, lc, lN, if_true, if_false, norm_zero, mul_zero, sub_zero, add_zero]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lN w0) (norm_nonneg (w l))
      linarith
    · simp only [highPart, lc, lN, if_false, sub_self, mul_zero, zero_add, le_refl]

/-- `H_σ(P_c w) ≤ c A_σ(P_c w)`. -/
theorem H_lowPart_le {σ ρ c : ℝ} {L : Lengths} {w : Coeff} (lt : σ < ρ) (fw : InX ρ L w) :
    H σ L (lowPart L c w) ≤ c * normRho σ L (lowPart L c w) := by
  have hc := (Spectrum.inH_of_lt lt (inX_lowPart (N := c) fw)).1
  have xc := (Spectrum.inX_of_le lt.le (inX_lowPart (N := c) fw)).1
  rw [H, normRho, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun l => ?_) hc (xc.mul_left c)
  by_cases lc : ‖kappa L l‖ ≤ c
  · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lc (weight_pos σ L l).le)
      (norm_nonneg (lowPart L c w l))
    linarith
  · simp [lowPart, lc]

theorem H_nonneg (σ : ℝ) (L : Lengths) (z : Coeff) : 0 ≤ H σ L z :=
  tsum_nonneg fun m => mul_nonneg (mul_nonneg (weight_pos σ L m).le (norm_nonneg _)) (norm_nonneg _)

/-! ### The child source at one time -/

/-- The child source at one time. For `e, v ∈ X_ρ`, `0 ≤ σ < ρ`, `v = 0` above `N_v ≥ 0`,
`n = -d - (B(e, e) + B(e, v) + B(v, e))` with `e^(σ q) |n|` summable, `A_σ(v) ≤ S`,
`H_σ(v) ≤ H`, `A_σ(e) ≤ R`, `A_σ(P_(N/2) e) ≤ r`, `A_σ(Q_N d) ≤ η` and `N ≥ (S + R)/(2 ν)`:
`∑_l e^(σ q) (-ν q² |Q_N e| + |Q_N n|) ≤ -ν N² y_N + (S N + H) y_(N - N_v) + N (R + r/2) y_(N/2) + η`. -/
theorem child_source_le {nu σ ρ S Hb R r η N Nv : ℝ} {L : Lengths} {ex ev n d : Coeff}
    (viscous : 0 < nu) (nonneg : 0 ≤ σ) (lt : σ < ρ) (fx : InX ρ L ex) (fv : InX ρ L ev)
    (support : ∀ m, Nv < ‖kappa L m‖ → ev m = 0) (gap : 0 ≤ Nv)
    (hn : n = -d - (B L ex ex + B L ex ev + B L ev ex))
    (sn : Summable fun l => weight σ L l * ‖n l‖)
    (hS : normRho σ L ev ≤ S) (hH : H σ L ev ≤ Hb) (hR : normRho σ L ex ≤ R)
    (hr : normRho σ L (lowPart L (N / 2) ex) ≤ r) (hη : normRho σ L (highPart L N d) ≤ η)
    (cut : (S + R) / (2 * nu) ≤ N) :
    ∑' l, (weight σ L l * ‖highPart L N ex l‖ * (-(nu * ‖kappa L l‖ ^ 2)) +
        weight σ L l * ‖highPart L N n l‖) ≤
      -(nu * N ^ 2) * normRho σ L (highPart L N ex) +
        (S * N + Hb) * normRho σ L (highPart L (N - Nv) ex) +
        N * (R + r / 2) * normRho σ L (highPart L (N / 2) ex) + η := by
  have S0 : 0 ≤ S := (normRho_nonneg σ L ev).trans hS
  have R0 : 0 ≤ R := (normRho_nonneg σ L ex).trans hR
  have SR0 : 0 ≤ S + R := add_nonneg S0 R0
  have N0 : 0 ≤ N := (div_nonneg SR0 (by linarith)).trans cut
  have fxσ := (Spectrum.inX_of_le lt.le fx).1
  have fvσ := (Spectrum.inX_of_le lt.le fv).1
  have hEx := (Spectrum.inH_of_lt lt fx).1
  have hEv := (Spectrum.inH_of_lt lt fv).1
  set h1 := highPart L (N - Nv) ex with h1_def
  set p1 := lowPart L (N - Nv) ex with p1_def
  set h2 := highPart L (N / 2) ex with h2_def
  set p2 := lowPart L (N / 2) ex with p2_def
  have X1 : InX σ L h1 := (Spectrum.inX_of_le lt.le (inX_highPart fx)).1
  have Xp1 : InX σ L p1 := (Spectrum.inX_of_le lt.le (inX_lowPart fx)).1
  have X2 : InX σ L h2 := (Spectrum.inX_of_le lt.le (inX_highPart fx)).1
  have Xp2 : InX σ L p2 := (Spectrum.inX_of_le lt.le (inX_lowPart fx)).1
  have H1 : InH σ L h1 := (Spectrum.inH_of_lt lt (inX_highPart fx)).1
  have Hp1 : InH σ L p1 := (Spectrum.inH_of_lt lt (inX_lowPart fx)).1
  have H2 : InH σ L h2 := (Spectrum.inH_of_lt lt (inX_highPart fx)).1
  have Hp2 : InH σ L p2 := (Spectrum.inH_of_lt lt (inX_lowPart fx)).1
  -- the decomposition at one high mode
  have e1 : p1 + h1 = ex := lowPart_add_highPart L (N - Nv) ex
  have e2 : p2 + h2 = ex := lowPart_add_highPart L (N / 2) ex
  have high : ∀ l, N < ‖kappa L l‖ →
      B L ev ex l = B L ev h1 l ∧ B L ex ev l = B L h1 ev l ∧
        B L ex ex l = B L h2 p2 l + B L ex h2 l := by
    intro l hl
    have g1 : Nv + (N - Nv) < ‖kappa L l‖ := by linarith
    have g2 : N / 2 + N / 2 < ‖kappa L l‖ := by linarith
    refine ⟨?_, ?_, ?_⟩
    · calc B L ev ex l = B L ev (p1 + h1) l := by rw [e1]
        _ = B L ev p1 l + B L ev h1 l :=
          B_add_right ((bilinear_estimate nonneg fvσ Hp1).1 l)
            ((bilinear_estimate nonneg fvσ H1).1 l)
        _ = B L ev h1 l := by
          rw [B_eq_zero_of_low support lowPart_vanish g1, zero_add]
    · calc B L ex ev l = B L (p1 + h1) ev l := by rw [e1]
        _ = B L p1 ev l + B L h1 ev l :=
          B_add_left ((bilinear_estimate nonneg Xp1 hEv).1 l)
            ((bilinear_estimate nonneg X1 hEv).1 l)
        _ = B L h1 ev l := by
          rw [B_eq_zero_of_low lowPart_vanish support (by linarith), zero_add]
    · have inner : B L ex p2 l = B L h2 p2 l := by
        calc B L ex p2 l = B L (p2 + h2) p2 l := by rw [e2]
          _ = B L p2 p2 l + B L h2 p2 l :=
            B_add_left ((bilinear_estimate nonneg Xp2 Hp2).1 l)
              ((bilinear_estimate nonneg X2 Hp2).1 l)
          _ = B L h2 p2 l := by
            rw [B_eq_zero_of_low lowPart_vanish lowPart_vanish g2, zero_add]
      calc B L ex ex l = B L ex (p2 + h2) l := by rw [e2]
        _ = B L ex p2 l + B L ex h2 l :=
          B_add_right ((bilinear_estimate nonneg fxσ Hp2).1 l)
            ((bilinear_estimate nonneg fxσ H2).1 l)
        _ = _ := by rw [inner]
  -- the four products
  obtain ⟨-, fA, bA⟩ := bilinear_estimate nonneg fxσ H2
  obtain ⟨-, fB, bB⟩ := bilinear_estimate nonneg X2 Hp2
  obtain ⟨-, fC, bC⟩ := bilinear_estimate nonneg X1 hEv
  obtain ⟨-, fD, bD⟩ := bilinear_estimate nonneg fvσ H1
  obtain ⟨-, fee, -⟩ := bilinear_estimate nonneg fxσ hEx
  obtain ⟨-, fev, -⟩ := bilinear_estimate nonneg fxσ hEv
  obtain ⟨-, fve, -⟩ := bilinear_estimate nonneg fvσ hEx
  have sB : Summable fun l => weight σ L l * ‖B L ex ex l‖ + weight σ L l * ‖B L ex ev l‖ +
      weight σ L l * ‖B L ev ex l‖ := Summable.add (Summable.add fee fev) fve
  have pointD : ∀ l, ‖highPart L N d l‖ ≤ ‖n l‖ + ‖B L ex ex l‖ + ‖B L ex ev l‖ +
      ‖B L ev ex l‖ := fun l => by
    have hd : d = -n - (B L ex ex + B L ex ev + B L ev ex) := by rw [hn]; abel
    refine (norm_highPart_le L N d l).trans ?_
    rw [hd]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
    have t1 := norm_sub_le (-n l) (B L ex ex l + B L ex ev l + B L ev ex l)
    have t2 := norm_add_le (B L ex ex l + B L ex ev l) (B L ev ex l)
    have t3 := norm_add_le (B L ex ex l) (B L ex ev l)
    rw [norm_neg] at t1
    linarith
  have sD : Summable fun l => weight σ L l * ‖highPart L N d l‖ :=
    (sn.add sB).of_nonneg_of_le (fun l => by have := weight_pos σ L l; positivity) fun l => by
      have := mul_le_mul_of_nonneg_left (pointD l) (weight_pos σ L l).le
      linarith
  have sQn : Summable fun l => weight σ L l * ‖highPart L N n l‖ :=
    sn.of_nonneg_of_le (fun l => by have := weight_pos σ L l; positivity) fun l =>
      mul_le_mul_of_nonneg_left (norm_highPart_le L N n l) (weight_pos σ L l).le
  have sP : Summable fun l => weight σ L l * ‖B L ex h2 l‖ + weight σ L l * ‖B L h2 p2 l‖ +
      weight σ L l * ‖B L h1 ev l‖ + weight σ L l * ‖B L ev h1 l‖ :=
    Summable.add (Summable.add (Summable.add fA fB) fC) fD
  have pointQ : ∀ l, ‖highPart L N n l‖ ≤ ‖highPart L N d l‖ + (‖B L ex h2 l‖ +
      ‖B L h2 p2 l‖ + ‖B L h1 ev l‖ + ‖B L ev h1 l‖) := fun l => by
    by_cases low : ‖kappa L l‖ ≤ N
    · simp only [highPart, low, if_true, norm_zero]; positivity
    · obtain ⟨c1, c2, c3⟩ := high l (lt_of_not_ge low)
      rw [highPart_high low, highPart_high low, hn]
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
      rw [c1, c2, c3]
      have t1 := norm_sub_le (-d l) (B L h2 p2 l + B L ex h2 l + B L h1 ev l + B L ev h1 l)
      have t2 := norm_add_le (B L h2 p2 l + B L ex h2 l + B L h1 ev l) (B L ev h1 l)
      have t3 := norm_add_le (B L h2 p2 l + B L ex h2 l) (B L h1 ev l)
      have t4 := norm_add_le (B L h2 p2 l) (B L ex h2 l)
      rw [norm_neg] at t1
      linarith
  have N_le : ∑' l, weight σ L l * ‖highPart L N n l‖ ≤ normRho σ L (highPart L N d) +
      (normRho σ L (B L ex h2) + normRho σ L (B L h2 p2) + normRho σ L (B L h1 ev) +
        normRho σ L (B L ev h1)) := by
    have le := Summable.tsum_le_tsum (fun l => by
      have := mul_le_mul_of_nonneg_left (pointQ l) (weight_pos σ L l).le
      show weight σ L l * ‖highPart L N n l‖ ≤ weight σ L l * ‖highPart L N d l‖ +
        (weight σ L l * ‖B L ex h2 l‖ + weight σ L l * ‖B L h2 p2 l‖ +
          weight σ L l * ‖B L h1 ev l‖ + weight σ L l * ‖B L ev h1 l‖)
      linarith) sQn (sD.add sP)
    rw [Summable.tsum_add sD sP, Summable.tsum_add (Summable.add (Summable.add fA fB) fC) fD,
      Summable.tsum_add (Summable.add fA fB) fC, Summable.tsum_add fA fB] at le
    exact le
  -- bookkeeping
  set yN := normRho σ L (highPart L N ex) with yN_def
  set y1 := normRho σ L h1 with y1_def
  set y2 := normRho σ L h2 with y2_def
  set Qh := ∑' l, weight σ L l * ‖kappa L l‖ ^ 2 * ‖highPart L N ex l‖ with Qh_def
  set Hh := H σ L (highPart L N ex) with Hh_def
  have absorb : -nu * Qh + (S + R) * Hh ≤ (-(nu * N ^ 2) + (S + R) * N) * yN :=
    absorb_le viscous lt fx SR0 cut
  have s2 := summable_sq_of_lt lt (inX_highPart (N := N) fx)
  have g_eq : ∑' l, (weight σ L l * ‖highPart L N ex l‖ * (-(nu * ‖kappa L l‖ ^ 2)) +
      weight σ L l * ‖highPart L N n l‖) = -nu * Qh + ∑' l, weight σ L l * ‖highPart L N n l‖ := by
    rw [Qh_def, ← tsum_mul_left, ← Summable.tsum_add (s2.mul_left _) sQn]
    exact tsum_congr fun l => by ring
  rw [g_eq]
  have y1_0 : 0 ≤ y1 := normRho_nonneg σ L h1
  have y2_0 : 0 ≤ y2 := normRho_nonneg σ L h2
  have M1 : H σ L h1 ≤ N * (y1 - yN) + Hh := H_highPart_le lt fx (by linarith)
  have M2 : H σ L h2 ≤ N * (y2 - yN) + Hh := H_highPart_le lt fx (by linarith)
  have Mp : H σ L p2 ≤ N / 2 * r :=
    (H_lowPart_le lt fx).trans (mul_le_mul_of_nonneg_left hr (by linarith))
  have mA : normRho σ L (B L ex h2) ≤ R * (N * (y2 - yN) + Hh) :=
    bA.trans ((mul_le_mul_of_nonneg_right hR (H_nonneg σ L h2)).trans
      (mul_le_mul_of_nonneg_left M2 R0))
  have mB : normRho σ L (B L h2 p2) ≤ y2 * (N / 2 * r) :=
    bB.trans (mul_le_mul_of_nonneg_left Mp y2_0)
  have mC : normRho σ L (B L h1 ev) ≤ y1 * Hb := bC.trans (mul_le_mul_of_nonneg_left hH y1_0)
  have mD : normRho σ L (B L ev h1) ≤ S * (N * (y1 - yN) + Hh) :=
    bD.trans ((mul_le_mul_of_nonneg_right hS (H_nonneg σ L h1)).trans
      (mul_le_mul_of_nonneg_left M1 S0))
  linarith

/-! ### Lemma B -/

/-- The support-gap child tail in upper Dini form. On a cell, at a time
`x ∈ [a, b)`, with the reference supported in `|kappa| ≤ N_v`, `0 ≤ N_v`, the bounds
`A_σ(v x) ≤ S`, `H_σ(v x) ≤ H`, `A_σ(e x) ≤ R`, `A_σ(P_(N/2) e x) ≤ r`, `A_σ(Q_N r_v x) ≤ η`,
`N ≥ (S + R)/(2 ν)` and the solution at a radius `ρ > σ ≥ 0`: `limsup_(z → x⁺) slope y_N x z ≤
-ν N² y_N x + (S N + H) y_(N - N_v) x + N (R + r/2) y_(N/2) x + η`. -/
theorem child_tail {nu ρ σ M T a b S Hb R r η N Nv x : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v dv : ℝ → Coeff} (viscous : 0 < nu) (nonneg : 0 ≤ σ) (lt : σ < ρ)
    (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T u)
    (ref : Reference L s0 T v) (support : ∀ l ∈ s0, ‖kappa L l‖ ≤ Nv) (gap : 0 ≤ Nv)
    (cell : Cell s0 T v dv a b) (hx : x ∈ Ico a b)
    (hS : normRho σ L (v x) ≤ S) (hH : H σ L (v x) ≤ Hb)
    (hR : normRho σ L (u x - v x) ≤ R)
    (hr : normRho σ L (lowPart L (N / 2) (u x - v x)) ≤ r)
    (hη : normRho σ L (highPart L N (strongDefect nu L g0 (dv x) (v x))) ≤ η)
    (cut : (S + R) / (2 * nu) ≤ N) :
    ∀ q, -(nu * N ^ 2) * normRho σ L (highPart L N (u x - v x)) +
        (S * N + Hb) * normRho σ L (highPart L (N - Nv) (u x - v x)) +
        N * (R + r / 2) * normRho σ L (highPart L (N / 2) (u x - v x)) + η < q →
      ∀ᶠ z in 𝓝[>] x, slope (fun τ => normRho σ L (highPart L N (u τ - v τ))) x z < q := by
  intro q above
  obtain ⟨hn, sn, fe⟩ := drive_at nonneg lt gfinite sol ref cell (Ico_subset_Icc_self hx)
  have vanish : ∀ m, Nv < ‖kappa L m‖ → v x m = 0 := fun m hm =>
    ref.finite x m fun hs => absurd (support m hs) (not_le.mpr hm)
  have source := child_source_le viscous nonneg lt fe (FiniteSupport.inX (ref.finite x)) vanish
    gap hn sn hS hH hR hr hη cut
  exact tail_slope viscous nonneg lt gfinite sol ref cell hx q (source.trans_lt above)

/-- Lemma B on a cell in the frequently form: under the bounds of `child_tail` at every
`x ∈ [a, b)`, with `r`, `η` and parent bounds `F₁ ≥ y_(N - N_v)`, `F₂ ≥ y_(N/2)` functions of
time, the right Dini slope of `y_N` stays below
`-ν N² y_N + (S N + H) F₁ + N (R + r/2) F₂ + η`. -/
theorem child_tail_on {nu ρ σ M T a b S Hb R N Nv : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v dv : ℝ → Coeff} {r η F₁ F₂ : ℝ → ℝ} (viscous : 0 < nu)
    (nonneg : 0 ≤ σ) (lt : σ < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (ref : Reference L s0 T v)
    (support : ∀ l ∈ s0, ‖kappa L l‖ ≤ Nv) (gap : 0 ≤ Nv) (cell : Cell s0 T v dv a b)
    (hS : ∀ x ∈ Ico a b, normRho σ L (v x) ≤ S) (hH : ∀ x ∈ Ico a b, H σ L (v x) ≤ Hb)
    (hR : ∀ x ∈ Ico a b, normRho σ L (u x - v x) ≤ R)
    (hr : ∀ x ∈ Ico a b, normRho σ L (lowPart L (N / 2) (u x - v x)) ≤ r x)
    (hη : ∀ x ∈ Ico a b, normRho σ L (highPart L N (strongDefect nu L g0 (dv x) (v x))) ≤ η x)
    (hF₁ : ∀ x ∈ Ico a b, normRho σ L (highPart L (N - Nv) (u x - v x)) ≤ F₁ x)
    (hF₂ : ∀ x ∈ Ico a b, normRho σ L (highPart L (N / 2) (u x - v x)) ≤ F₂ x)
    (cut : (S + R) / (2 * nu) ≤ N) :
    ∀ x ∈ Ico a b, ∀ q, -(nu * N ^ 2) * normRho σ L (highPart L N (u x - v x)) +
        (S * N + Hb) * F₁ x + N * (R + r x / 2) * F₂ x + η x < q →
      ∃ᶠ z in 𝓝[>] x, slope (fun τ => normRho σ L (highPart L N (u τ - v τ))) x z < q := by
  intro x hx q above
  have S0 : 0 ≤ S := (normRho_nonneg σ L _).trans (hS x hx)
  have R0 : 0 ≤ R := (normRho_nonneg σ L _).trans (hR x hx)
  have H0 : 0 ≤ Hb := (H_nonneg σ L _).trans (hH x hx)
  have r0 : 0 ≤ r x := (normRho_nonneg σ L _).trans (hr x hx)
  have N0 : 0 ≤ N := (div_nonneg (add_nonneg S0 R0) (by linarith)).trans cut
  have m1 := mul_le_mul_of_nonneg_left (hF₁ x hx) (by positivity : 0 ≤ S * N + Hb)
  have m2 := mul_le_mul_of_nonneg_left (hF₂ x hx) (by positivity : 0 ≤ N * (R + r x / 2))
  exact (child_tail viscous nonneg lt gfinite sol ref support gap cell hx (hS x hx) (hH x hx)
    (hR x hx) (hr x hx) (hη x hx) cut q (by linarith)).frequently

end Navier.Stokes3Analytic.ChildTail

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.ChildTail.B_eq_zero_of_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.B_eq_zero_of_low

/-- info: 'Navier.Stokes3Analytic.ChildTail.lowPart_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.lowPart_vanish

/-- info: 'Navier.Stokes3Analytic.ChildTail.term_add_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.term_add_right

/-- info: 'Navier.Stokes3Analytic.ChildTail.leray_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.leray_add

/-- info: 'Navier.Stokes3Analytic.ChildTail.B_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.B_add_left

/-- info: 'Navier.Stokes3Analytic.ChildTail.B_add_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.B_add_right

/-- info: 'Navier.Stokes3Analytic.ChildTail.H_highPart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.H_highPart_le

/-- info: 'Navier.Stokes3Analytic.ChildTail.H_lowPart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.H_lowPart_le

/-- info: 'Navier.Stokes3Analytic.ChildTail.H_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.H_nonneg

/-- info: 'Navier.Stokes3Analytic.ChildTail.child_source_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.child_source_le

/-- info: 'Navier.Stokes3Analytic.ChildTail.child_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.child_tail

/-- info: 'Navier.Stokes3Analytic.ChildTail.child_tail_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ChildTail.child_tail_on
