import Navier.Stokes3Analytic.TubeEnergy
import Navier.Stokes3Analytic.TailBarrier

/-! The diffusion-absorbed base tail.

`Q_L` is `Energy.highPart L L`, `P_L` is `lowPart`, `q = |kappa l|`. Along a solution `u` with
constant forcing and a finite reference `v` on a cell, `e = u - v` has per mode
`e' = -ν q² e + n`, `n = -r_v - B(e, e) - B(e, v) - B(v, e)`. One mode gives
`‖e z‖ ≤ e^(-ν q² (z - x)) ‖e x‖ + ∫_x^z ‖n‖` (`mode_mild_le`); the weighted sum of these over
`q > L`, divided by `z - x`, converges as `z → x⁺` to `-ν Q_h + ∑_(q > L) e^(σ q) ‖n‖` by
dominated convergence, where `Q_h = ∑_(q > L) e^(σ q) q² ‖e‖` is finite because the solution
lives at a radius `ρ > σ`. At the time `x`, `A_σ(B(a, b)) ≤ A_σ(a) H_σ(b)` bounds the source by
`η + (S + R) H_σ(e) + H A_σ(e)`, and `H_σ(e) ≤ L p + H_h` with `p = A_σ(P_L e)`. For `q > L ≥
(S + R)/(2 ν)`, `-ν q² + (S + R) q ≤ -ν L² + (S + R) L`, so the high first moment is absorbed into
the diffusion, and regrouping with `p + y = A_σ(e) ≤ R` before replacing `p` by `x_L` gives the
upper Dini bound `D⁺ y ≤ -λ_L y + (S L + H) x_L + L R² + η_L`, `λ_L = ν L² - S L - H`
(`base_tail`, pointwise in time; `base_tail_on`, the frequently form on a cell). -/

namespace Navier.Stokes3Analytic.BaseTail

open Set Filter Topology MeasureTheory Bilinear Energy EnergyIdentity Mild Local Gluing
  TailBarrier TubeEnergy

/-! ### One mode -/

/-- One damped mode: `X' = -a X + N` on `(x, z)`, `0 ≤ a`, gives
`‖X z‖ ≤ e^(-a (z - x)) ‖X x‖ + ∫_x^z ‖N‖`. -/
theorem mode_mild_le {a x z : ℝ} {X N : ℝ → EuclideanSpace ℂ (Fin 3)} (rate : 0 ≤ a)
    (hxz : x ≤ z) (cX : ContinuousOn X (Icc x z)) (cN : ContinuousOn N (Icc x z))
    (deriv : ∀ r ∈ Ioo x z, HasDerivAt X (((-a : ℝ) : ℂ) • X r + N r) r) :
    ‖X z‖ ≤ Real.exp (-(a * (z - x))) * ‖X x‖ + ∫ τ in x..z, ‖N τ‖ := by
  set c : ℝ → ℂ := fun τ => ((Real.exp (a * τ) : ℝ) : ℂ) with c_def
  have hc : ∀ τ, HasDerivAt c (((a * Real.exp (a * τ) : ℝ) : ℂ)) τ := fun τ => by
    have := ((hasDerivAt_id τ).const_mul a).exp
    simp only [id, mul_one] at this
    have := this.ofReal_comp
    simpa [c_def, mul_comm] using this
  have cc : Continuous c := Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))
  have cφ : ContinuousOn (fun τ => c τ • X τ) (Icc x z) := cc.continuousOn.smul cX
  have cI : ContinuousOn (fun τ => c τ • N τ) (Icc x z) := cc.continuousOn.smul cN
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxz cφ
    (f' := fun τ => c τ • N τ) (fun r hr => ((hc r).smul (deriv r hr)).congr_deriv (by
      simp only [smul_add, smul_smul, c_def]
      rw [add_right_comm, ← add_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      have : Real.exp (a * r) * -a + a * Real.exp (a * r) = 0 := by ring
      rw [this, Complex.ofReal_zero, zero_smul, zero_add]))
    (cI.intervalIntegrable_of_Icc hxz)
  have nI : ∀ τ, ‖c τ • N τ‖ = Real.exp (a * τ) * ‖N τ‖ := fun τ => by
    rw [norm_smul, c_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have iN : IntervalIntegrable (fun τ => ‖N τ‖) volume x z :=
    cN.norm.intervalIntegrable_of_Icc hxz
  have bound : ‖∫ τ in x..z, c τ • N τ‖ ≤ Real.exp (a * z) * ∫ τ in x..z, ‖N τ‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hxz).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxz (cI.norm.intervalIntegrable_of_Icc hxz)
      (iN.const_mul _) fun τ hτ => ?_
    rw [nI]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hτ.2]))
      (norm_nonneg _)
  have eq : c z • X z = c x • X x + ∫ τ in x..z, c τ • N τ := by rw [ftc]; abel
  have nz : ‖c z • X z‖ = Real.exp (a * z) * ‖X z‖ := by
    rw [norm_smul, c_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have nx : ‖c x • X x‖ = Real.exp (a * x) * ‖X x‖ := by
    rw [norm_smul, c_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have tri : Real.exp (a * z) * ‖X z‖ ≤
      Real.exp (a * x) * ‖X x‖ + Real.exp (a * z) * ∫ τ in x..z, ‖N τ‖ := by
    rw [← nz, ← nx, eq]
    exact (norm_add_le _ _).trans (add_le_add_right bound _)
  have pos := Real.exp_pos (a * z)
  have split : Real.exp (a * x) = Real.exp (a * z) * Real.exp (-(a * (z - x))) := by
    rw [← Real.exp_add]; ring_nf
  rw [split] at tri
  have := (mul_le_mul_iff_of_pos_left pos).mp (by linarith :
    Real.exp (a * z) * ‖X z‖ ≤ Real.exp (a * z) *
      (Real.exp (-(a * (z - x))) * ‖X x‖ + ∫ τ in x..z, ‖N τ‖))
  exact this

/-! ### Weighted majorants -/

/-- The weighted second moment at a smaller radius: `∑ e^(σ q) q² |z| < ∞` for `z ∈ X_ρ`,
`σ < ρ`. -/
theorem summable_sq_of_lt {σ ρ : ℝ} {L : Lengths} {z : Coeff} (lt : σ < ρ) (finite : InX ρ L z) :
    Summable fun l => weight σ L l * ‖kappa L l‖ ^ 2 * ‖z l‖ := by
  have gain := sub_pos.mpr lt
  set K := (Nat.factorial 2 : ℝ) / ((ρ - σ) / 2) ^ 2 with K_def
  refine (finite.mul_left K).of_nonneg_of_le (fun l => by
    have := weight_pos σ L l; positivity) fun l => ?_
  have split : weight ρ L l = weight σ L l * Real.exp ((ρ - σ) * ‖kappa L l‖) := by
    rw [weight, weight, ← Real.exp_add]; ring_nf
  have key := Spectrum.pow_mul_exp_le gain (norm_nonneg (kappa L l)) 2
  have small : Real.exp (-((ρ - σ) / 2 * ‖kappa L l‖)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := norm_nonneg (kappa L l); nlinarith)
  have K0 : 0 ≤ K := by positivity
  have q2 : ‖kappa L l‖ ^ 2 ≤ K * Real.exp ((ρ - σ) * ‖kappa L l‖) := by
    have e := Real.exp_pos ((ρ - σ) * ‖kappa L l‖)
    have inv : Real.exp (-((ρ - σ) * ‖kappa L l‖)) * Real.exp ((ρ - σ) * ‖kappa L l‖) = 1 := by
      rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right (key.trans (mul_le_of_le_one_right K0 small)) e.le
    rw [mul_assoc, inv, mul_one] at this
    exact this
  rw [split]
  have w0 := (weight_pos σ L l).le
  have n0 := norm_nonneg (z l)
  calc weight σ L l * ‖kappa L l‖ ^ 2 * ‖z l‖
      ≤ weight σ L l * (K * Real.exp ((ρ - σ) * ‖kappa L l‖)) * ‖z l‖ := by gcongr
    _ = K * (weight σ L l * Real.exp ((ρ - σ) * ‖kappa L l‖) * ‖z l‖) := by ring

/-- The weighted convection majorant: with `A_ρ(u τ) ≤ M` on a set `S` and `0 ≤ σ < ρ`,
`e^(σ q) |B(u, u)_l| ≤ D l` on `S` with `D` summable. -/
theorem weighted_convection {σ ρ M : ℝ} {L : Lengths} {S : Set ℝ} {u : ℝ → Coeff}
    (nonneg : 0 ≤ σ) (lt : σ < ρ) (finite : ∀ τ ∈ S, InX ρ L (u τ))
    (bound : ∀ τ ∈ S, normRho ρ L (u τ) ≤ M) :
    ∃ D : Mode → ℝ, Summable D ∧ ∀ τ ∈ S, ∀ l,
      weight σ L l * ‖B L (u τ) (u τ) l‖ ≤ D l := by
  set ρ' := (σ + ρ) / 2 with ρ'_def
  have l1 : σ < ρ' := by linarith
  have l2 : ρ' < ρ := by linarith
  set C := M * (M / (Real.exp 1 * (ρ - ρ'))) with C_def
  refine ⟨fun l => C * Real.exp (-((ρ' - σ) * ‖kappa L l‖)),
    (Spectrum.summable_exp_neg (sub_pos.mpr l1) L).mul_left C, fun τ hτ l => ?_⟩
  have M0 : 0 ≤ M := (normRho_nonneg ρ L _).trans (bound τ hτ)
  obtain ⟨fX, leX⟩ := Spectrum.inX_of_le (σ := ρ') l2.le (finite τ hτ)
  obtain ⟨fH, leH⟩ := Spectrum.inH_of_lt (σ := ρ') l2 (finite τ hτ)
  obtain ⟨-, fB, bB⟩ := bilinear_estimate (by linarith : 0 ≤ ρ') fX fH
  have H0 : 0 ≤ H ρ' L (u τ) := tsum_nonneg fun m =>
    mul_nonneg (mul_nonneg (weight_pos ρ' L m).le (norm_nonneg _)) (norm_nonneg _)
  have product : normRho ρ' L (u τ) * H ρ' L (u τ) ≤ C :=
    mul_le_mul (leX.trans (bound τ hτ))
      (leH.trans (div_le_div_of_nonneg_right (bound τ hτ) (by
        have : 0 < ρ - ρ' := by linarith
        positivity))) H0 M0
  have coeff := (Spectrum.norm_le_exp fB l).trans
    (mul_le_mul_of_nonneg_right (bB.trans product) (Real.exp_pos _).le)
  have ew : weight σ L l * Real.exp (-(ρ' * ‖kappa L l‖)) =
      Real.exp (-((ρ' - σ) * ‖kappa L l‖)) := by
    rw [weight, ← Real.exp_add]; ring_nf
  calc weight σ L l * ‖B L (u τ) (u τ) l‖
      ≤ weight σ L l * (C * Real.exp (-(ρ' * ‖kappa L l‖))) :=
        mul_le_mul_of_nonneg_left coeff (weight_pos σ L l).le
    _ = C * (weight σ L l * Real.exp (-(ρ' * ‖kappa L l‖))) := by ring
    _ = _ := by rw [ew]

/-- The weighted source majorant on a cell: `e^(σ q) |n_l| ≤ D l` on `[a, b]`, `D` summable. -/
theorem drive_majorant {nu ρ σ M T a b : ℝ} {L : Lengths} {s0 : Finset Mode} {u0 g0 : Coeff}
    {u v dv : ℝ → Coeff} (nonneg : 0 ≤ σ) (lt : σ < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (ref : Reference L s0 T v)
    (cell : Cell s0 T v dv a b) :
    ∃ D : Mode → ℝ, Summable D ∧ ∀ τ ∈ Icc a b, ∀ l,
      weight σ L l * ‖drive nu L g0 (dv τ) (v τ) (u τ) l‖ ≤ D l := by
  obtain ⟨Mu, adm⟩ := Error.exists_admissible (nonneg.trans lt.le) sol.1
    fun r hr => (sol.2 r hr).2.2.1
  obtain ⟨DB, hDB, hDBb⟩ := weighted_convection nonneg lt (fun τ hτ => sol.1.inX hτ)
    adm.bound_a
  obtain ⟨K, K0, hK⟩ := cell.bound ref
  have gσ : Summable fun l => weight σ L l * ‖g0 l‖ := (Spectrum.inX_of_le lt.le gfinite).1
  set Dv : Mode → ℝ := fun l =>
    if l ∈ s0 then weight σ L l * (|nu| * (‖kappa L l‖ ^ 2 * K) + K) else 0 with Dv_def
  have sDv : Summable Dv := summable_of_ne_finset_zero (s := s0) fun l hl => by simp [Dv, hl]
  refine ⟨fun l => weight σ L l * ‖g0 l‖ + Dv l + DB l, (gσ.add sDv).add hDB,
    fun τ hτ l => ?_⟩
  have h0 := cell.sub hτ
  have w0 := (weight_pos σ L l).le
  have split : ‖drive nu L g0 (dv τ) (v τ) (u τ) l‖ ≤
      ‖g0 l‖ + |nu| * (‖kappa L l‖ ^ 2 * ‖v τ l‖) + ‖B L (u τ) (u τ) l‖ + ‖dv τ l‖ := by
    simp only [drive, Pi.sub_apply]
    have t1 := norm_sub_le (g0 l - viscous nu L (v τ) l - B L (u τ) (u τ) l) (dv τ l)
    have t2 := norm_sub_le (g0 l - viscous nu L (v τ) l) (B L (u τ) (u τ) l)
    have t3 := norm_sub_le (g0 l) (viscous nu L (v τ) l)
    rw [norm_viscous] at t3
    linarith
  have weighted := mul_le_mul_of_nonneg_left split w0
  have hB := hDBb τ h0 l
  by_cases hl : l ∈ s0
  · have Dvl : Dv l = weight σ L l * (|nu| * (‖kappa L l‖ ^ 2 * K) + K) := by simp [Dv, hl]
    beta_reduce
    rw [Dvl]
    obtain ⟨v1, d1⟩ := hK τ hτ l
    have kv : |nu| * (‖kappa L l‖ ^ 2 * ‖v τ l‖) ≤ |nu| * (‖kappa L l‖ ^ 2 * K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v1 (sq_nonneg _)) (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left (add_le_add kv d1) w0
    linarith
  · have Dvl : Dv l = 0 := by simp [Dv, hl]
    beta_reduce
    rw [Dvl, add_zero]
    rw [ref.finite τ l hl, cell.finite τ l hl, norm_zero, mul_zero, mul_zero, add_zero,
      add_zero] at weighted
    linarith

/-- The source of the error splits as `n = -r_v - (B(e, e) + B(e, v) + B(v, e))`. -/
theorem drive_eq {nu ρ : ℝ} {L : Lengths} {g0 dv z w : Coeff} (radius : 0 ≤ ρ)
    (sw : Solenoidal L w) (sz : Solenoidal L z) (fw : InX ρ L w) (fz : InX ρ L z) :
    drive nu L g0 dv z w = -strongDefect nu L g0 dv z -
      (B L (w - z) (w - z) + B L (w - z) z + B L z (w - z)) := by
  have key := Error.B_error radius sw sz fw fz
  calc drive nu L g0 dv z w = (B L z z - B L w w) - strongDefect nu L g0 dv z := by
        simp only [drive, strongDefect, EnergyIdentity.residual]; abel
    _ = _ := by rw [key]; abel

/-! ### The source at one time -/

/-- Absorption into the diffusion: for `L ≥ K/(2 ν)`, `K ≥ 0`, the high second and first moments
satisfy `-ν Q_h + K H_h ≤ (-ν L² + K L) A_σ(Q_L e)`. -/
theorem absorb_le {nu σ ρ K Lc : ℝ} {L : Lengths} {ex : Coeff} (viscous : 0 < nu) (lt : σ < ρ)
    (fx : InX ρ L ex) (K0 : 0 ≤ K) (cut : K / (2 * nu) ≤ Lc) :
    -nu * (∑' l, weight σ L l * ‖kappa L l‖ ^ 2 * ‖highPart L Lc ex l‖) +
        K * ∑' l, weight σ L l * ‖kappa L l‖ * ‖highPart L Lc ex l‖ ≤
      (-(nu * Lc ^ 2) + K * Lc) * normRho σ L (highPart L Lc ex) := by
  have fQ := inX_highPart (N := Lc) fx
  have s2 := summable_sq_of_lt lt fQ
  have s1 : Summable fun l => weight σ L l * ‖kappa L l‖ * ‖highPart L Lc ex l‖ :=
    (Spectrum.inH_of_lt lt fQ).1
  have s0 : Summable fun l => weight σ L l * ‖highPart L Lc ex l‖ :=
    (Spectrum.inX_of_le lt.le fQ).1
  have L0 : 0 ≤ Lc := (div_nonneg K0 (by linarith)).trans cut
  have cutm : K ≤ 2 * nu * Lc := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * nu)).mp cut
    linarith
  have absorb : ∑' l, (weight σ L l * ‖highPart L Lc ex l‖ * (-(nu * ‖kappa L l‖ ^ 2)) +
      K * (weight σ L l * ‖kappa L l‖ * ‖highPart L Lc ex l‖)) ≤
      ∑' l, (-(nu * Lc ^ 2) + K * Lc) * (weight σ L l * ‖highPart L Lc ex l‖) := by
    refine Summable.tsum_le_tsum (fun l => ?_) ((s2.mul_left (-nu)).congr (fun l => by ring)
      |>.add (s1.mul_left K)) (s0.mul_left _)
    by_cases low : ‖kappa L l‖ ≤ Lc
    · simp only [highPart, low, if_true, norm_zero, mul_zero, zero_mul, add_zero, le_refl]
    · have q := lt_of_not_ge low
      have m0 : 0 ≤ weight σ L l * ‖highPart L Lc ex l‖ := by
        have := weight_pos σ L l; positivity
      have poly : -(nu * ‖kappa L l‖ ^ 2) + K * ‖kappa L l‖ ≤ -(nu * Lc ^ 2) + K * Lc := by
        have h1 : 0 ≤ ‖kappa L l‖ - Lc := by linarith
        have h3 : 0 ≤ nu * (‖kappa L l‖ - Lc) := mul_nonneg viscous.le h1
        have h2 : 0 ≤ nu * (‖kappa L l‖ + Lc) - K := by nlinarith
        nlinarith [mul_nonneg h1 h2]
      have := mul_le_mul_of_nonneg_left poly m0
      nlinarith
  have abs_eq : ∑' l, (weight σ L l * ‖highPart L Lc ex l‖ * (-(nu * ‖kappa L l‖ ^ 2)) +
      K * (weight σ L l * ‖kappa L l‖ * ‖highPart L Lc ex l‖)) =
      -nu * (∑' l, weight σ L l * ‖kappa L l‖ ^ 2 * ‖highPart L Lc ex l‖) +
        K * ∑' l, weight σ L l * ‖kappa L l‖ * ‖highPart L Lc ex l‖ := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (s2.mul_left _) (s1.mul_left _)]
    exact tsum_congr fun l => by ring
  have absy : ∑' l, (-(nu * Lc ^ 2) + K * Lc) * (weight σ L l * ‖highPart L Lc ex l‖) =
      (-(nu * Lc ^ 2) + K * Lc) * normRho σ L (highPart L Lc ex) := by rw [tsum_mul_left]; rfl
  rw [abs_eq, absy] at absorb
  exact absorb


/-- The absorbed source at one time. For `e ∈ X_ρ`, `v ∈ X_ρ`, `0 ≤ σ < ρ`,
`n = -d - (B(e, e) + B(e, v) + B(v, e))` with `e^(σ q) |n|` summable, `A_σ(v) ≤ S`,
`H_σ(v) ≤ H`, `A_σ(e) ≤ R`, `A_σ(P_L e) ≤ x`, `A_σ(Q_L d) ≤ η` and `L ≥ (S + R)/(2 ν)`:
`∑_l e^(σ q) (-ν q² |Q_L e| + |Q_L n|) ≤ -(ν L² - S L - H) A_σ(Q_L e) + (S L + H) x + L R² + η`. -/
theorem source_le {nu σ ρ S Hb R X η Lc : ℝ} {L : Lengths} {ex ev n d : Coeff}
    (viscous : 0 < nu) (nonneg : 0 ≤ σ) (lt : σ < ρ) (fx : InX ρ L ex) (fv : InX ρ L ev)
    (hn : n = -d - (B L ex ex + B L ex ev + B L ev ex))
    (sn : Summable fun l => weight σ L l * ‖n l‖)
    (hS : normRho σ L ev ≤ S) (hH : H σ L ev ≤ Hb) (hR : normRho σ L ex ≤ R)
    (hX : normRho σ L (lowPart L Lc ex) ≤ X) (hη : normRho σ L (highPart L Lc d) ≤ η)
    (cut : (S + R) / (2 * nu) ≤ Lc) :
    ∑' l, (weight σ L l * ‖highPart L Lc ex l‖ * (-(nu * ‖kappa L l‖ ^ 2)) +
        weight σ L l * ‖highPart L Lc n l‖) ≤
      -(nu * Lc ^ 2 - S * Lc - Hb) * normRho σ L (highPart L Lc ex) +
        (S * Lc + Hb) * X + Lc * R ^ 2 + η := by
  have fxσ := (Spectrum.inX_of_le lt.le fx).1
  have fvσ := (Spectrum.inX_of_le lt.le fv).1
  have hEx := (Spectrum.inH_of_lt lt fx).1
  have hEv := (Spectrum.inH_of_lt lt fv).1
  obtain ⟨-, fee0, bee⟩ := bilinear_estimate nonneg fxσ hEx
  obtain ⟨-, fev0, bev⟩ := bilinear_estimate nonneg fxσ hEv
  obtain ⟨-, fve0, bve⟩ := bilinear_estimate nonneg fvσ hEx
  have fee : Summable fun l => weight σ L l * ‖B L ex ex l‖ := fee0
  have fev : Summable fun l => weight σ L l * ‖B L ex ev l‖ := fev0
  have fve : Summable fun l => weight σ L l * ‖B L ev ex l‖ := fve0
  have fQ := inX_highPart (N := Lc) fx
  have s2 := summable_sq_of_lt lt fQ
  have s1 : Summable fun l => weight σ L l * ‖kappa L l‖ * ‖highPart L Lc ex l‖ :=
    (Spectrum.inH_of_lt lt fQ).1
  have sP : Summable fun l => weight σ L l * ‖lowPart L Lc ex l‖ := inX_lowPart fxσ
  have sB : Summable fun l => weight σ L l * ‖B L ex ex l‖ + weight σ L l * ‖B L ex ev l‖ +
      weight σ L l * ‖B L ev ex l‖ := (fee.add fev).add fve
  have pointQ : ∀ l, ‖highPart L Lc n l‖ ≤ ‖highPart L Lc d l‖ + ‖B L ex ex l‖ +
      ‖B L ex ev l‖ + ‖B L ev ex l‖ := fun l => by
    by_cases low : ‖kappa L l‖ ≤ Lc
    · simp only [highPart, low, if_true, norm_zero]; positivity
    · rw [highPart_high low, highPart_high low, hn]
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
      have t1 := norm_sub_le (-d l) (B L ex ex l + B L ex ev l + B L ev ex l)
      have t2 := norm_add_le (B L ex ex l + B L ex ev l) (B L ev ex l)
      have t3 := norm_add_le (B L ex ex l) (B L ex ev l)
      rw [norm_neg] at t1
      linarith
  have pointD : ∀ l, ‖highPart L Lc d l‖ ≤ ‖n l‖ + ‖B L ex ex l‖ + ‖B L ex ev l‖ +
      ‖B L ev ex l‖ := fun l => by
    have hd : d = -n - (B L ex ex + B L ex ev + B L ev ex) := by rw [hn]; abel
    refine (norm_highPart_le L Lc d l).trans ?_
    rw [hd]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
    have t1 := norm_sub_le (-n l) (B L ex ex l + B L ex ev l + B L ev ex l)
    have t2 := norm_add_le (B L ex ex l + B L ex ev l) (B L ev ex l)
    have t3 := norm_add_le (B L ex ex l) (B L ex ev l)
    rw [norm_neg] at t1
    linarith
  have sD : Summable fun l => weight σ L l * ‖highPart L Lc d l‖ :=
    (sn.add sB).of_nonneg_of_le (fun l => by have := weight_pos σ L l; positivity) fun l => by
      have := mul_le_mul_of_nonneg_left (pointD l) (weight_pos σ L l).le
      linarith
  have sQn : Summable fun l => weight σ L l * ‖highPart L Lc n l‖ :=
    sn.of_nonneg_of_le (fun l => by have := weight_pos σ L l; positivity) fun l =>
      mul_le_mul_of_nonneg_left (norm_highPart_le L Lc n l) (weight_pos σ L l).le
  -- the source
  have N_le : ∑' l, weight σ L l * ‖highPart L Lc n l‖ ≤ normRho σ L (highPart L Lc d) +
      (normRho σ L (B L ex ex) + normRho σ L (B L ex ev) + normRho σ L (B L ev ex)) := by
    have le := Summable.tsum_le_tsum (fun l => by
      have := mul_le_mul_of_nonneg_left (pointQ l) (weight_pos σ L l).le
      show weight σ L l * ‖highPart L Lc n l‖ ≤ weight σ L l * ‖highPart L Lc d l‖ +
        (weight σ L l * ‖B L ex ex l‖ + weight σ L l * ‖B L ex ev l‖ +
          weight σ L l * ‖B L ev ex l‖)
      linarith) sQn (sD.add sB)
    rw [Summable.tsum_add sD sB, Summable.tsum_add (fee.add fev) fve,
      Summable.tsum_add fee fev] at le
    exact le
  -- the first moment of `e`
  have H_le : H σ L ex ≤ Lc * normRho σ L (lowPart L Lc ex) +
      ∑' l, weight σ L l * ‖kappa L l‖ * ‖highPart L Lc ex l‖ := by
    rw [H, normRho, ← tsum_mul_left, ← Summable.tsum_add (sP.mul_left Lc) s1]
    refine Summable.tsum_le_tsum (fun l => ?_) hEx ((sP.mul_left Lc).add s1)
    have w0 := (weight_pos σ L l).le
    by_cases low : ‖kappa L l‖ ≤ Lc
    · rw [lowPart_low low]
      simp only [highPart, low, if_true, norm_zero, mul_zero, add_zero]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low w0) (norm_nonneg (ex l))
      linarith
    · rw [highPart_high low]
      simp only [lowPart, low, if_false, norm_zero, mul_zero, zero_add]
      exact le_rfl
  -- absorption into the diffusion
  have SR0 : 0 ≤ S + R := add_nonneg ((normRho_nonneg σ L ev).trans hS)
    ((normRho_nonneg σ L ex).trans hR)
  have absorb := absorb_le viscous lt fx SR0 cut
  -- bookkeeping
  set y := normRho σ L (highPart L Lc ex) with y_def
  set p := normRho σ L (lowPart L Lc ex) with p_def
  set Qh := ∑' l, weight σ L l * ‖kappa L l‖ ^ 2 * ‖highPart L Lc ex l‖ with Qh_def
  set Hh := ∑' l, weight σ L l * ‖kappa L l‖ * ‖highPart L Lc ex l‖ with Hh_def
  have g_eq : ∑' l, (weight σ L l * ‖highPart L Lc ex l‖ * (-(nu * ‖kappa L l‖ ^ 2)) +
      weight σ L l * ‖highPart L Lc n l‖) = -nu * Qh + ∑' l, weight σ L l * ‖highPart L Lc n l‖ := by
    rw [Qh_def, ← tsum_mul_left, ← Summable.tsum_add (s2.mul_left _) sQn]
    exact tsum_congr fun l => by ring
  rw [g_eq]
  have split : normRho σ L ex = p + y := normRho_split fxσ
  have A0 := normRho_nonneg σ L ex
  have Av0 := normRho_nonneg σ L ev
  have p0 := normRho_nonneg σ L (lowPart L Lc ex)
  have y0 := normRho_nonneg σ L (highPart L Lc ex)
  have He0 : 0 ≤ H σ L ex := tsum_nonneg fun m =>
    mul_nonneg (mul_nonneg (weight_pos σ L m).le (norm_nonneg _)) (norm_nonneg _)
  have Hv0 : 0 ≤ H σ L ev := tsum_nonneg fun m =>
    mul_nonneg (mul_nonneg (weight_pos σ L m).le (norm_nonneg _)) (norm_nonneg _)
  have S0 : 0 ≤ S := Av0.trans hS
  have R0 : 0 ≤ R := A0.trans hR
  have H0 : 0 ≤ Hb := Hv0.trans hH
  have L0 : 0 ≤ Lc := by
    have : 0 ≤ (S + R) / (2 * nu) := div_nonneg (by linarith) (by linarith)
    linarith
  have m1 : normRho σ L ex * H σ L ex ≤ R * H σ L ex := mul_le_mul_of_nonneg_right hR He0
  have m2 : normRho σ L ex * H σ L ev ≤ normRho σ L ex * Hb := mul_le_mul_of_nonneg_left hH A0
  have m3 : normRho σ L ev * H σ L ex ≤ S * H σ L ex := mul_le_mul_of_nonneg_right hS He0
  have m4 : (S + R) * H σ L ex ≤ (S + R) * (Lc * p + Hh) :=
    mul_le_mul_of_nonneg_left H_le (by linarith)
  have m5 : (S * Lc + Hb) * p ≤ (S * Lc + Hb) * X :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have m6 : R * Lc * (p + y) ≤ R * Lc * R := by
    rw [← split]; exact mul_le_mul_of_nonneg_left hR (by positivity)
  nlinarith

/-! ### The slope of a tail -/

/-- The slope of a tail at a time of a cell: for any cutoff `N`, with `n` the source of
`e = u - v`, `limsup_(z → x⁺) slope y x z ≤ ∑_l e^(σ q) (-ν q² |Q_N e x| + |Q_N n x|)`, in the
eventual form, `y = A_σ(Q_N e)`. -/
theorem tail_slope {nu ρ σ M T a b Lc x : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v dv : ℝ → Coeff} (viscous : 0 < nu) (nonneg : 0 ≤ σ) (lt : σ < ρ)
    (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T u)
    (ref : Reference L s0 T v) (cell : Cell s0 T v dv a b) (hx : x ∈ Ico a b) :
    ∀ q, ∑' l, (weight σ L l * ‖highPart L Lc (u x - v x) l‖ * (-(nu * ‖kappa L l‖ ^ 2)) +
        weight σ L l * ‖highPart L Lc (drive nu L g0 (dv x) (v x) (u x)) l‖) < q →
      ∀ᶠ z in 𝓝[>] x, slope (fun τ => normRho σ L (highPart L Lc (u τ - v τ))) x z < q := by
  intro q above
  have radius : 0 < ρ := nonneg.trans_lt lt
  obtain ⟨deriv, cdrive, -⟩ := moving_regular radius gfinite sol ref cell
  obtain ⟨Dn, hDn, hDnb⟩ := drive_majorant nonneg lt gfinite sol ref cell
  have hxb : x < b := hx.2
  have hxI : x ∈ Icc a b := ⟨hx.1, hxb.le⟩
  have x0 := cell.sub hxI
  have fe : ∀ τ ∈ Icc a b, InX ρ L (u τ - v τ) := fun τ hτ =>
    (sol.1.inX (cell.sub hτ)).sub (FiniteSupport.inX (ref.finite τ))
  have ce : ∀ l, ContinuousOn (fun τ => u τ l - v τ l) (Icc a b) := fun l =>
    ((PathIn.continuousOn_coeff sol.1 l).mono cell.sub).sub ((ref.continuous l).mono cell.sub)
  have cQn : ∀ l, ContinuousOn (fun τ => weight σ L l *
      ‖highPart L Lc (drive nu L g0 (dv τ) (v τ) (u τ)) l‖) (Icc a b) := fun l => by
    by_cases low : ‖kappa L l‖ ≤ Lc
    · simp only [highPart, low, if_true, norm_zero, mul_zero]
      exact continuousOn_const
    · simp only [highPart, low, if_false]
      exact continuousOn_const.mul (cdrive l).norm
  have bQn : ∀ l, ∀ τ ∈ Icc a b, weight σ L l *
      ‖highPart L Lc (drive nu L g0 (dv τ) (v τ) (u τ)) l‖ ≤ Dn l := fun l τ hτ =>
    (mul_le_mul_of_nonneg_left (norm_highPart_le L Lc _ l) (weight_pos σ L l).le).trans
      (hDnb τ hτ l)
  -- one mode on the tail
  have mode : ∀ z ∈ Ioc x b, ∀ l, weight σ L l * ‖highPart L Lc (u z - v z) l‖ ≤
      weight σ L l * ‖highPart L Lc (u x - v x) l‖ *
        Real.exp (-(nu * ‖kappa L l‖ ^ 2 * (z - x))) +
      ∫ τ in x..z, weight σ L l * ‖highPart L Lc (drive nu L g0 (dv τ) (v τ) (u τ)) l‖ := by
    intro z hz l
    have sub : Icc x z ⊆ Icc a b := Icc_subset_Icc hx.1 hz.2
    by_cases low : ‖kappa L l‖ ≤ Lc
    · simp [highPart, low]
    · simp only [highPart, low, if_false]
      have one := mode_mild_le (a := nu * ‖kappa L l‖ ^ 2) (X := fun τ => u τ l - v τ l)
        (N := fun τ => drive nu L g0 (dv τ) (v τ) (u τ) l) (by positivity) hz.1.le
        ((ce l).mono sub) ((cdrive l).mono sub)
        fun r hr => deriv l r ⟨hx.1.trans_lt hr.1, hr.2.trans_le hz.2⟩
      have := mul_le_mul_of_nonneg_left one (weight_pos σ L l).le
      rw [intervalIntegral.integral_const_mul]
      simp only [Pi.sub_apply]
      linarith
  -- the difference quotients
  set F : ℝ → Mode → ℝ := fun z l => weight σ L l * ‖highPart L Lc (u x - v x) l‖ *
      slope (fun z => Real.exp (-(nu * ‖kappa L l‖ ^ 2 * (z - x)))) x z +
    slope (fun z => ∫ τ in x..z, weight σ L l *
      ‖highPart L Lc (drive nu L g0 (dv τ) (v τ) (u τ)) l‖) x z with F_def
  set G : Mode → ℝ := fun l => nu * (weight σ L l * ‖kappa L l‖ ^ 2 * ‖(u x - v x) l‖) + Dn l
    with G_def
  have hG : Summable G := ((summable_sq_of_lt lt (fe x hxI)).mul_left nu).add hDn
  have dominated : ∀ z ∈ Ioc x b, ∀ l, ‖F z l‖ ≤ G l := by
    intro z hz l
    have h := sub_pos.mpr hz.1
    have c0 : 0 ≤ nu * ‖kappa L l‖ ^ 2 := by positivity
    have e1 : Real.exp (-(nu * ‖kappa L l‖ ^ 2 * (z - x))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have e2 := Real.add_one_le_exp (-(nu * ‖kappa L l‖ ^ 2 * (z - x)))
    have sl1 : |slope (fun z => Real.exp (-(nu * ‖kappa L l‖ ^ 2 * (z - x)))) x z| ≤
        nu * ‖kappa L l‖ ^ 2 := by
      rw [slope_def_field, sub_self, mul_zero, neg_zero, Real.exp_zero, abs_div,
        abs_of_pos h, div_le_iff₀ h, abs_of_nonpos (by linarith)]
      linarith
    have sl2 : |slope (fun z => ∫ τ in x..z, weight σ L l *
        ‖highPart L Lc (drive nu L g0 (dv τ) (v τ) (u τ)) l‖) x z| ≤ Dn l := by
      rw [slope_def_field, intervalIntegral.integral_same, sub_zero, abs_div, abs_of_pos h,
        div_le_iff₀ h]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := z)
        (C := Dn l) (f := fun τ => weight σ L l *
          ‖highPart L Lc (drive nu L g0 (dv τ) (v τ) (u τ)) l‖) fun τ hτ => by
        rw [uIoc_of_le hz.1.le] at hτ
        rw [Real.norm_eq_abs, abs_of_nonneg (by have := weight_pos σ L l; positivity)]
        exact bQn l τ ⟨hx.1.trans hτ.1.le, hτ.2.trans hz.2⟩
      rwa [Real.norm_eq_abs, abs_of_pos h] at this
    have m0 : 0 ≤ weight σ L l * ‖highPart L Lc (u x - v x) l‖ := by
      have := weight_pos σ L l; positivity
    have mq : weight σ L l * ‖highPart L Lc (u x - v x) l‖ ≤
        weight σ L l * ‖(u x - v x) l‖ :=
      mul_le_mul_of_nonneg_left (norm_highPart_le L Lc _ l) (weight_pos σ L l).le
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg m0]
    have t1 := mul_le_mul mq sl1 (abs_nonneg _) (by have := weight_pos σ L l; positivity)
    have ring_eq : nu * (weight σ L l * ‖kappa L l‖ ^ 2 * ‖(u x - v x) l‖) =
        weight σ L l * ‖(u x - v x) l‖ * (nu * ‖kappa L l‖ ^ 2) := by ring
    show _ ≤ nu * (weight σ L l * ‖kappa L l‖ ^ 2 * ‖(u x - v x) l‖) + Dn l
    linarith
  -- the slope is below the sum of the difference quotients
  have below : ∀ z ∈ Ioc x b, slope (fun τ => normRho σ L (highPart L Lc (u τ - v τ))) x z ≤
      ∑' l, F z l := by
    intro z hz
    have h := sub_pos.mpr hz.1
    have sF : Summable (F z) := Summable.of_norm_bounded hG (dominated z hz)
    have sz : Summable fun l => weight σ L l * ‖highPart L Lc (u z - v z) l‖ :=
      (Spectrum.inX_of_le lt.le (inX_highPart (fe z ⟨hx.1.trans hz.1.le, hz.2⟩))).1
    have sx : Summable fun l => weight σ L l * ‖highPart L Lc (u x - v x) l‖ :=
      (Spectrum.inX_of_le lt.le (inX_highPart (fe x hxI))).1
    have each : ∀ l, weight σ L l * ‖highPart L Lc (u z - v z) l‖ -
        weight σ L l * ‖highPart L Lc (u x - v x) l‖ ≤ (z - x) * F z l := fun l => by
      have m := mode z hz l
      have eq : (z - x) * F z l = weight σ L l * ‖highPart L Lc (u x - v x) l‖ *
          (Real.exp (-(nu * ‖kappa L l‖ ^ 2 * (z - x))) - 1) +
          ∫ τ in x..z, weight σ L l * ‖highPart L Lc (drive nu L g0 (dv τ) (v τ) (u τ)) l‖ := by
        simp only [F_def, slope_def_field, sub_self, mul_zero, neg_zero, Real.exp_zero,
          intervalIntegral.integral_same, sub_zero]
        field_simp
      rw [eq]
      linarith
    have total := Summable.tsum_le_tsum each (sz.sub sx) (sF.mul_left (z - x))
    rw [Summable.tsum_sub sz sx, tsum_mul_left] at total
    rw [slope_def_field, div_le_iff₀ h]
    simp only [normRho]
    linarith
  -- the limit of each difference quotient
  have limit : ∀ l, Tendsto (fun z => F z l) (𝓝[>] x)
      (𝓝 (weight σ L l * ‖highPart L Lc (u x - v x) l‖ * (-(nu * ‖kappa L l‖ ^ 2)) +
        weight σ L l * ‖highPart L Lc (drive nu L g0 (dv x) (v x) (u x)) l‖)) := by
    intro l
    have notin : x ∉ Ioi x := lt_irrefl x
    have dexp : HasDerivAt (fun z => Real.exp (-(nu * ‖kappa L l‖ ^ 2 * (z - x))))
        (-(nu * ‖kappa L l‖ ^ 2)) x := by
      have := (((hasDerivAt_id x).sub_const x).const_mul (nu * ‖kappa L l‖ ^ 2)).neg.exp
      simpa using this
    have t1 := (hasDerivWithinAt_iff_tendsto_slope' notin).mp dexp.hasDerivWithinAt
    have sub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
    have Gc := (cQn l).mono sub
    have filter_eq : 𝓝[Icc x b] x = 𝓝[≥] x := nhdsWithin_Icc_eq_nhdsGE hxb
    have measurable : StronglyMeasurableAtFilter (fun τ => weight σ L l *
        ‖highPart L Lc (drive nu L g0 (dv τ) (v τ) (u τ)) l‖) (𝓝[>] x) := by
      refine StronglyMeasurableAtFilter.filter_mono ?_ (nhdsWithin_mono _ Ioi_subset_Ici_self)
      rw [← filter_eq]
      exact Gc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    have within : ContinuousWithinAt (fun τ => weight σ L l *
        ‖highPart L Lc (drive nu L g0 (dv τ) (v τ) (u τ)) l‖) (Ioi x) x := by
      have := Gc x ⟨le_rfl, hxb.le⟩
      unfold ContinuousWithinAt at this ⊢
      rw [filter_eq] at this
      exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have dint := (intervalIntegral.integral_hasDerivWithinAt_right (a := x) (b := x)
      (s := Ici x) (t := Ioi x) IntervalIntegrable.refl measurable within).mono
        Ioi_subset_Ici_self
    have t2 := (hasDerivWithinAt_iff_tendsto_slope' notin).mp dint
    exact (t1.const_mul _).add t2
  have converge := tendsto_tsum_of_dominated_convergence hG limit
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT hxb) fun z hz => dominated z hz)
  filter_upwards [converge.eventually (Iio_mem_nhds above), Ioc_mem_nhdsGT hxb] with z hz hzI
  exact (below z hzI).trans_lt hz

/-- The source at a time of a cell: `n = -r_v - (B(e, e) + B(e, v) + B(v, e))`, `e^(σ q) |n|`
summable, `e ∈ X_ρ`. -/
theorem drive_at {nu ρ σ M T a b x : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v dv : ℝ → Coeff} (nonneg : 0 ≤ σ) (lt : σ < ρ)
    (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T u)
    (ref : Reference L s0 T v) (cell : Cell s0 T v dv a b) (hx : x ∈ Icc a b) :
    drive nu L g0 (dv x) (v x) (u x) = -strongDefect nu L g0 (dv x) (v x) -
        (B L (u x - v x) (u x - v x) + B L (u x - v x) (v x) + B L (v x) (u x - v x)) ∧
      (Summable fun l => weight σ L l * ‖drive nu L g0 (dv x) (v x) (u x) l‖) ∧
      InX ρ L (u x - v x) := by
  have radius : 0 < ρ := nonneg.trans_lt lt
  obtain ⟨Dn, hDn, hDnb⟩ := drive_majorant nonneg lt gfinite sol ref cell
  have x0 := cell.sub hx
  exact ⟨drive_eq radius.le (sol.2 x x0).2.2.1 (ref.solenoidal x x0) (sol.1.inX x0)
      (FiniteSupport.inX (ref.finite x)),
    hDn.of_nonneg_of_le (fun l => by have := weight_pos σ L l; positivity) (hDnb x hx),
    (sol.1.inX x0).sub (FiniteSupport.inX (ref.finite x))⟩

/-! ### Lemma A -/

/-- The diffusion-absorbed base tail in upper Dini form. On a cell, at a time
`x ∈ [a, b)` with `A_σ(v x) ≤ S`, `H_σ(v x) ≤ H`, `A_σ(e x) ≤ R`, `A_σ(P_L e x) ≤ x_L`,
`A_σ(Q_L r_v x) ≤ η_L`, `L ≥ (S + R)/(2 ν)` and the solution at a radius `ρ > σ ≥ 0`, the tail
`y = A_σ(Q_L (u - v))` has `limsup_(z → x⁺) slope y x z ≤ -λ_L y x + (S L + H) x_L + L R² + η_L`,
`λ_L = ν L² - S L - H`. -/
theorem base_tail {nu ρ σ M T a b S Hb R X η Lc x : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v dv : ℝ → Coeff} (viscous : 0 < nu) (nonneg : 0 ≤ σ) (lt : σ < ρ)
    (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T u)
    (ref : Reference L s0 T v) (cell : Cell s0 T v dv a b) (hx : x ∈ Ico a b)
    (hS : normRho σ L (v x) ≤ S) (hH : H σ L (v x) ≤ Hb)
    (hR : normRho σ L (u x - v x) ≤ R)
    (hX : normRho σ L (lowPart L Lc (u x - v x)) ≤ X)
    (hη : normRho σ L (highPart L Lc (strongDefect nu L g0 (dv x) (v x))) ≤ η)
    (cut : (S + R) / (2 * nu) ≤ Lc) :
    ∀ q, -(nu * Lc ^ 2 - S * Lc - Hb) * normRho σ L (highPart L Lc (u x - v x)) +
        (S * Lc + Hb) * X + Lc * R ^ 2 + η < q →
      ∀ᶠ z in 𝓝[>] x, slope (fun τ => normRho σ L (highPart L Lc (u τ - v τ))) x z < q := by
  intro q above
  obtain ⟨hn, sn, fe⟩ := drive_at nonneg lt gfinite sol ref cell (Ico_subset_Icc_self hx)
  have source := source_le viscous nonneg lt fe (FiniteSupport.inX (ref.finite x)) hn sn
    hS hH hR hX hη cut
  exact tail_slope viscous nonneg lt gfinite sol ref cell hx q (source.trans_lt above)

/-- Lemma A on a cell in the frequently form of `Trap` and `Global`: under the bounds of
`base_tail` at every `x ∈ [a, b)`, with `x_L` and `η_L` functions of time, the right Dini slope
of `y = A_σ(Q_L (u - v))` stays below `-λ_L y + (S L + H) x_L + L R² + η_L`. -/
theorem base_tail_on {nu ρ σ M T a b S Hb R Lc : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v dv : ℝ → Coeff} {X η : ℝ → ℝ} (viscous : 0 < nu) (nonneg : 0 ≤ σ)
    (lt : σ < ρ) (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T u)
    (ref : Reference L s0 T v) (cell : Cell s0 T v dv a b)
    (hS : ∀ x ∈ Ico a b, normRho σ L (v x) ≤ S) (hH : ∀ x ∈ Ico a b, H σ L (v x) ≤ Hb)
    (hR : ∀ x ∈ Ico a b, normRho σ L (u x - v x) ≤ R)
    (hX : ∀ x ∈ Ico a b, normRho σ L (lowPart L Lc (u x - v x)) ≤ X x)
    (hη : ∀ x ∈ Ico a b, normRho σ L (highPart L Lc (strongDefect nu L g0 (dv x) (v x))) ≤ η x)
    (cut : (S + R) / (2 * nu) ≤ Lc) :
    ∀ x ∈ Ico a b, ∀ q, -(nu * Lc ^ 2 - S * Lc - Hb) *
        normRho σ L (highPart L Lc (u x - v x)) + (S * Lc + Hb) * X x + Lc * R ^ 2 + η x < q →
      ∃ᶠ z in 𝓝[>] x, slope (fun τ => normRho σ L (highPart L Lc (u τ - v τ))) x z < q :=
  fun x hx q above => (base_tail viscous nonneg lt gfinite sol ref cell hx (hS x hx) (hH x hx)
    (hR x hx) (hX x hx) (hη x hx) cut q above).frequently

end Navier.Stokes3Analytic.BaseTail

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BaseTail.mode_mild_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BaseTail.mode_mild_le

/-- info: 'Navier.Stokes3Analytic.BaseTail.summable_sq_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BaseTail.summable_sq_of_lt

/-- info: 'Navier.Stokes3Analytic.BaseTail.weighted_convection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BaseTail.weighted_convection

/-- info: 'Navier.Stokes3Analytic.BaseTail.drive_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BaseTail.drive_majorant

/-- info: 'Navier.Stokes3Analytic.BaseTail.drive_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BaseTail.drive_eq

/-- info: 'Navier.Stokes3Analytic.BaseTail.absorb_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BaseTail.absorb_le

/-- info: 'Navier.Stokes3Analytic.BaseTail.source_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BaseTail.source_le

/-- info: 'Navier.Stokes3Analytic.BaseTail.tail_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BaseTail.tail_slope

/-- info: 'Navier.Stokes3Analytic.BaseTail.drive_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BaseTail.drive_at

/-- info: 'Navier.Stokes3Analytic.BaseTail.base_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BaseTail.base_tail

/-- info: 'Navier.Stokes3Analytic.BaseTail.base_tail_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BaseTail.base_tail_on
