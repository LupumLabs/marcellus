import Navier.Stokes3Analytic.EnergyIdentity

/-! The output-frequency heat estimate and the analytic tail barrier of Theorem G.

`Q_N` is `Energy.highPart L N`, the modes with `|kappa l| > N`. For solenoidal `a` the
derivative of `B(a, b)` sits on the output frequency, so `e^(-ν q² s) q ≤ tailKernel ν N s` for
`q > N` bounds the heat-damped high part of `B(a, b)` by the norms of `a` and `b`
(`piece_bound_on`, the multiplier form of `Mild.multiplier_bound` on a subinterval). The
kernel is the smoothing bound `(2 e ν s)^(-1/2)` up to `s₀ = 1 / (2 ν N²)` and `N e^(-ν N² s)`
after, where `q ↦ q e^(-ν q² s)` decreases on `q ≥ N`; its integral over `[0, ∞)` is
`2 / (√e ν N) ≤ J = 5 / (4 ν N)`. Along a solution with constant forcing, `w = u - z` for a
finite solenoidal centre `z` satisfies the Duhamel identity with source
`-r_z - B(w, w) - B(w, z) - B(z, w)`, `r_z = ν A z + B(z, z) - g` (`coeff_perturbation`); the
constant residual integrates exactly against the heat multiplier, so its high part costs at most
`∑_(q > N) e^(σ q) |r_z l| / (ν q²)`. Hence `tail_estimate`:
`A_σ(Q_N w t) ≤ A_σ(Q_N S(t - a) w a) + E + J (2 S R + R²)` while `A_σ(w) ≤ R` on `(a, t)`.
`tail_barrier` is the first-contact argument: with `A_σ(P_N w) ≤ x` on `[a, T]` and the gate
`x + d + E + J (2 S R + R²) < R`, `A_σ(w) < R` holds on all of `[a, T]`. The low part is
controlled by energy through the finite Cauchy-Schwarz `A_σ(P_N w) ≤ C_N √E(w)`,
`C_N² = ∑_(l ∈ Λ, 0 < |kappa l| ≤ N) e^(2 σ |kappa l|)` (`normRho_lowPart_le`). -/

namespace Navier.Stokes3Analytic.TailBarrier

open Set Filter Topology MeasureTheory Bilinear Mild Local Gluing Energy EnergyIdentity Lattice

/-! ### The tail kernel -/

/-- Majorant of `sup_(q ≥ N) q e^(-ν q² s)`: `(2 e ν s)^(-1/2)` up to `s₀ = 1 / (2 ν N²)`, then
`N e^(-ν N² s)`. -/
noncomputable def tailKernel (nu N s : ℝ) : ℝ :=
  if s ≤ 1 / (2 * nu * N ^ 2) then (2 * Real.exp 1 * nu * s) ^ (-1/2 : ℝ)
  else N * Real.exp (-(nu * N ^ 2 * s))

/-- The tail gain `J = 5 / (4 ν N)`. -/
noncomputable def tailJ (nu N : ℝ) : ℝ := 5 / (4 * nu * N)

theorem tailKernel_nonneg {nu N s : ℝ} (viscous : 0 < nu) (cutoff : 0 ≤ N) (time : 0 ≤ s) :
    0 ≤ tailKernel nu N s := by
  unfold tailKernel
  split_ifs
  · exact Real.rpow_nonneg (by positivity) _
  · positivity

/-- `q e^(-ν q² s) ≤ tailKernel ν N s` for `q ≥ N > 0`, `s > 0`: smoothing before `s₀`, and
after `s₀` the profile decreases on `q ≥ N` since `2 ν N² s ≥ 1`. -/
theorem mul_exp_le_tailKernel {nu N s q : ℝ} (viscous : 0 < nu) (cutoff : 0 < N) (time : 0 < s)
    (above : N ≤ q) : q * Real.exp (-(nu * q ^ 2 * s)) ≤ tailKernel nu N s := by
  unfold tailKernel
  split_ifs with early
  · exact smoothing viscous time q
  · have late : 1 ≤ 2 * nu * N ^ 2 * s := by
      rw [not_le, div_lt_iff₀ (by positivity)] at early
      linarith
    have gap : 0 ≤ q - N := sub_nonneg.mpr above
    have grow : 0 ≤ N * (nu * s) * (q + N) - 1 := by
      have : N * (nu * s) * (2 * N) ≤ N * (nu * s) * (q + N) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have tangent := Real.add_one_le_exp (nu * s * (q ^ 2 - N ^ 2))
    have linear : q ≤ N * (nu * s * (q ^ 2 - N ^ 2) + 1) := by nlinarith [mul_nonneg gap grow]
    have key : q ≤ N * Real.exp (nu * s * (q ^ 2 - N ^ 2)) :=
      linear.trans (mul_le_mul_of_nonneg_left tangent cutoff.le)
    calc q * Real.exp (-(nu * q ^ 2 * s))
        ≤ N * Real.exp (nu * s * (q ^ 2 - N ^ 2)) * Real.exp (-(nu * q ^ 2 * s)) :=
          mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
      _ = N * Real.exp (-(nu * N ^ 2 * s)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- G3, the time integral: `∫_0^h tailKernel ν N ≤ 2 / (√e ν N) ≤ J` for every `h ≥ 0`. -/
theorem integral_tailKernel {nu N h : ℝ} (viscous : 0 < nu) (cutoff : 0 < N) (length : 0 ≤ h) :
    IntervalIntegrable (tailKernel nu N) volume 0 h ∧
      ∫ s in (0 : ℝ)..h, tailKernel nu N s ≤ tailJ nu N := by
  set s₀ := 1 / (2 * nu * N ^ 2) with s₀_def
  have s₀_pos : 0 < s₀ := by positivity
  have e_low : (64 : ℝ) / 25 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have half : nu * N ^ 2 * s₀ = 1 / 2 := by rw [s₀_def]; field_simp
  have early : ∀ h', 0 ≤ h' → h' ≤ s₀ → IntervalIntegrable (tailKernel nu N) volume 0 h' ∧
      ∫ s in (0 : ℝ)..h', tailKernel nu N s ≤ 5 / (8 * nu * N) := by
    intro h' h0 h1
    have eq : EqOn (fun s => (2 * Real.exp 1 * nu * s) ^ (-1/2 : ℝ)) (tailKernel nu N)
        (uIoc 0 h') := by
      intro s hs
      rw [uIoc_of_le h0] at hs
      exact (if_pos (hs.2.trans h1)).symm
    refine ⟨(intervalIntegrable_kernel_zero viscous h0).congr eq, ?_⟩
    rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => eq hs),
      integral_kernel_zero viscous h0, Real.sqrt_le_left (by positivity),
      div_le_iff₀ (by positivity)]
    have cross : h' * (2 * nu * N ^ 2) ≤ 1 := by
      rw [s₀_def, le_div_iff₀ (by positivity)] at h1
      exact h1
    have target : (5 / (8 * nu * N)) ^ 2 * (Real.exp 1 * nu) =
        25 * Real.exp 1 / (64 * nu * N ^ 2) := by field_simp; ring
    rw [target, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left e_low (by positivity : (0 : ℝ) ≤ nu * N ^ 2)]
  have exp_half : Real.exp (-(1 / 2)) ≤ 5 / 8 := by
    have q := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  rcases le_or_gt h s₀ with short | long
  · obtain ⟨i, b⟩ := early h length short
    refine ⟨i, b.trans ?_⟩
    unfold tailJ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos viscous cutoff]
  · obtain ⟨i₀, b₀⟩ := early s₀ s₀_pos.le le_rfl
    set k : ℝ → ℝ := fun s => N * Real.exp (-(nu * N ^ 2 * s)) with k_def
    have kc : Continuous k := by rw [k_def]; fun_prop
    have eq : EqOn k (tailKernel nu N) (uIoc s₀ h) := by
      intro s hs
      rw [uIoc_of_le long.le] at hs
      exact (if_neg (not_le.mpr hs.1)).symm
    have i₁ : IntervalIntegrable (tailKernel nu N) volume s₀ h :=
      (kc.intervalIntegrable s₀ h).congr eq
    have deriv : ∀ s, HasDerivAt (fun s => -Real.exp (-(nu * N ^ 2 * s)) / (nu * N)) (k s) s :=
      fun s => by
        have := (((hasDerivAt_id' s).const_mul (nu * N ^ 2)).neg.exp.neg).div_const (nu * N)
        refine this.congr_deriv ?_
        simp only [Pi.neg_apply, k_def]
        field_simp
    have value : ∫ s in s₀..h, tailKernel nu N s =
        (Real.exp (-(nu * N ^ 2 * s₀)) - Real.exp (-(nu * N ^ 2 * h))) / (nu * N) := by
      rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => eq hs),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv s)
          (kc.intervalIntegrable s₀ h)]
      ring
    have b₁ : ∫ s in s₀..h, tailKernel nu N s ≤ 5 / (8 * nu * N) := by
      rw [value, half, div_le_div_iff₀ (by positivity) (by positivity)]
      have := Real.exp_pos (-(nu * N ^ 2 * h))
      nlinarith [mul_pos viscous cutoff]
    refine ⟨i₀.trans i₁, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i₀ i₁]
    have : 5 / (8 * nu * N) + 5 / (8 * nu * N) = tailJ nu N := by unfold tailJ; field_simp; ring
    linarith

/-- The kernel ending at `t`: `∫_a^t tailKernel ν N (t - τ) dτ ≤ J` for `a ≤ t`. -/
theorem integral_tailKernel_sub {nu N a t : ℝ} (viscous : 0 < nu) (cutoff : 0 < N) (hat : a ≤ t) :
    IntervalIntegrable (fun τ => tailKernel nu N (t - τ)) volume a t ∧
      ∫ τ in a..t, tailKernel nu N (t - τ) ≤ tailJ nu N := by
  obtain ⟨i, b⟩ := integral_tailKernel viscous cutoff (sub_nonneg.mpr hat)
  refine ⟨?_, ?_⟩
  · have := (i.comp_sub_left t).symm
    simpa using this
  · rw [intervalIntegral.integral_comp_sub_left (fun s => tailKernel nu N s), sub_self]
    exact b

/-! ### Heat integrals of constant sources -/

/-- `∫_a^t ν |κ l|² e^(-ν |κ l|² (t - τ)) dτ = 1 - e^(-ν |κ l|² (t - a))`. -/
theorem integral_rate_heat (nu : ℝ) (L : Lengths) (l : Mode) (a t : ℝ) :
    ∫ τ in a..t, nu * ‖kappa L l‖ ^ 2 * heat nu (t - τ) L l = 1 - heat nu (t - a) L l := by
  have deriv : ∀ τ, HasDerivAt (fun τ => heat nu (t - τ) L l)
      (nu * ‖kappa L l‖ ^ 2 * heat nu (t - τ) L l) τ := fun τ => by
    have := ((((hasDerivAt_id' τ).const_sub t).const_mul (nu * ‖kappa L l‖ ^ 2)).neg).exp
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply, heat]
    ring
  have cont : Continuous fun τ => nu * ‖kappa L l‖ ^ 2 * heat nu (t - τ) L l :=
    continuous_const.mul (continuous_heat nu L l t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => deriv τ)
    (cont.intervalIntegrable a t), sub_self, Gluing.heat_zero]

/-- A constant field is its own heat evolution under the source `ν A z`:
`z l = S(t - a) z l + ∫_a^t S(t - τ) ν |κ l|² z l dτ`. -/
theorem centre_duhamel (nu : ℝ) (L : Lengths) (z : Coeff) (l : Mode) (a t : ℝ) :
    z l = (heat nu (t - a) L l : ℂ) • z l +
      ∫ τ in a..t, (heat nu (t - τ) L l : ℂ) • viscous nu L z l := by
  have pointwise : ∀ τ, (heat nu (t - τ) L l : ℂ) • viscous nu L z l =
      (((nu * ‖kappa L l‖ ^ 2 * heat nu (t - τ) L l : ℝ) : ℂ)) • z l := fun τ => by
    simp only [viscous, smul_smul, ← Complex.ofReal_mul, mul_comm]
  simp_rw [pointwise]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal, integral_rate_heat,
    ← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]

/-- `∫_a^t e^(-ν q² (t - τ)) dτ ≤ 1 / (ν q²)` for `ν q² > 0`, either orientation. -/
theorem integral_heat_le {nu : ℝ} {L : Lengths} {l : Mode} (rate : 0 < nu * ‖kappa L l‖ ^ 2)
    (a t : ℝ) :
    ∫ τ in a..t, heat nu (t - τ) L l ≤ 1 / (nu * ‖kappa L l‖ ^ 2) := by
  have exact := integral_rate_heat nu L l a t
  rw [intervalIntegral.integral_const_mul] at exact
  rw [le_div_iff₀ rate, mul_comm, exact]
  linarith [heat_pos nu (t - a) L l]

/-! ### The perturbation Duhamel identity -/

/-- G1 per mode: along a solution with constant forcing and any constant `z`,
`u t l - z l = S(t - a) (u a l - z l) + ∫_a^t S(t - τ) (g l - B(u, u) l - ν |κ l|² z l)`. -/
theorem coeff_perturbation {nu ρ M T : ℝ} {L : Lengths} {u0 g0 z : Coeff} {u : ℝ → Coeff}
    (radius : 0 ≤ ρ) (sol : Solves nu ρ L M u0 (fun _ => g0) T u) {a t : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) (l : Mode) :
    u t l - z l = (heat nu (t - a) L l : ℂ) • (u a l - z l) +
      ∫ τ in a..t, (heat nu (t - τ) L l : ℂ) • (g0 l - B L (u τ) (u τ) l - viscous nu L z l) := by
  obtain ⟨Mu, adm⟩ := Error.exists_admissible radius sol.1 fun r hr => (sol.2 r hr).2.2.1
  have eu := Dissipation.coeff_restart (g := fun _ => g0) (fun _ => continuousOn_const)
    adm.continuousOn_B (fun r hr => (sol.2 r hr).2.2.2.2) ha hat ht l
  have ez := centre_duhamel nu L z l a t
  have i1 : IntervalIntegrable (fun τ => (heat nu (t - τ) L l : ℂ) • (g0 l - B L (u τ) (u τ) l))
      volume a t :=
    Error.integrable_heat (a := 0) (b := T) (continuousOn_const.sub (adm.continuousOn_B l)) ha hat
      ht t
  have i2 : IntervalIntegrable (fun τ => (heat nu (t - τ) L l : ℂ) • viscous nu L z l) volume a t :=
    ((Complex.continuous_ofReal.comp (continuous_heat nu L l t)).smul
      continuous_const).intervalIntegrable a t
  calc u t l - z l = ((heat nu (t - a) L l : ℂ) • u a l +
        ∫ τ in a..t, (heat nu (t - τ) L l : ℂ) • (g0 l - B L (u τ) (u τ) l)) -
        ((heat nu (t - a) L l : ℂ) • z l +
          ∫ τ in a..t, (heat nu (t - τ) L l : ℂ) • viscous nu L z l) := congrArg₂ _ eu ez
    _ = _ := by
        have split : ∫ τ in a..t, (heat nu (t - τ) L l : ℂ) •
            (g0 l - B L (u τ) (u τ) l - viscous nu L z l) =
            (∫ τ in a..t, (heat nu (t - τ) L l : ℂ) • (g0 l - B L (u τ) (u τ) l)) -
              ∫ τ in a..t, (heat nu (t - τ) L l : ℂ) • viscous nu L z l := by
          rw [← intervalIntegral.integral_sub i1 i2]
          simp only [smul_sub]
        rw [split, smul_sub]
        abel

/-! ### The output-frequency estimate on a subinterval -/

/-- `Mild.Admissible.piece_bound` with the paths controlled only on `(α, β)`: if
`c l s |κ l| ≤ K s` there, the weighted sum of the coefficient integrals of `c B(a, b)` is at
most `(∫ K) A B`. -/
theorem piece_bound_on {ρ A Bb α β : ℝ} {L : Lengths} {a b : ℝ → Coeff} (radius : 0 ≤ ρ)
    (hαβ : α ≤ β) (contB : ∀ l, ContinuousOn (fun s => B L (a s) (b s) l) (Icc α β))
    (sa : ∀ s ∈ Ioo α β, Solenoidal L (a s)) (fa : ∀ s ∈ Ioo α β, InX ρ L (a s))
    (fb : ∀ s ∈ Ioo α β, InX ρ L (b s)) (ba : ∀ s ∈ Ioo α β, normRho ρ L (a s) ≤ A)
    (bb : ∀ s ∈ Ioo α β, normRho ρ L (b s) ≤ Bb) (A0 : 0 ≤ A)
    {c : Mode → ℝ → ℝ} (cont : ∀ l, Continuous (c l)) (nonneg : ∀ l s, 0 ≤ c l s)
    {K : ℝ → ℝ} (Kint : IntervalIntegrable K volume α β)
    (bound : ∀ l, ∀ s ∈ Ioo α β, c l s * ‖kappa L l‖ ≤ K s) :
    Summable (fun l => weight ρ L l * ‖∫ s in α..β, (c l s : ℂ) • B L (a s) (b s) l‖) ∧
      ∑' l, weight ρ L l * ‖∫ s in α..β, (c l s : ℂ) • B L (a s) (b s) l‖ ≤
        (∫ s in α..β, K s) * (A * Bb) := by
  set f : Mode → ℝ → ℝ := fun l s => weight ρ L l * (c l s * ‖B L (a s) (b s) l‖) with f_def
  have f_nonneg : ∀ l s, 0 ≤ f l s := fun l s =>
    mul_nonneg (weight_pos ρ L l).le (mul_nonneg (nonneg l s) (norm_nonneg _))
  have fcont : ∀ l, ContinuousOn (f l) (Icc α β) := fun l =>
    continuousOn_const.mul ((cont l).continuousOn.mul (contB l).norm)
  have fint : ∀ l, IntervalIntegrable (f l) volume α β := fun l => by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hαβ]
    exact fcont l
  have norm_le : ∀ l, weight ρ L l * ‖∫ s in α..β, (c l s : ℂ) • B L (a s) (b s) l‖ ≤
      ∫ s in α..β, f l s := fun l => by
    have pointwise : (fun s => ‖(c l s : ℂ) • B L (a s) (b s) l‖) =
        fun s => c l s * ‖B L (a s) (b s) l‖ := funext fun s => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (nonneg l s)]
    have := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s => (c l s : ℂ) • B L (a s) (b s) l) hαβ
    rw [pointwise] at this
    rw [f_def, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left this (weight_pos ρ L l).le
  have at_time : ∀ s ∈ Ioo α β, Summable (fun l => f l s) ∧ ∑' l, f l s ≤ K s * (A * Bb) := by
    intro s hs
    obtain ⟨-, member, sum⟩ := multiplier_bound radius (sa s hs) (fa s hs) (fb s hs)
      (c := fun l => c l s) (K := K s) (fun l => nonneg l s) fun l => bound l s hs
    have K_nonneg : 0 ≤ K s :=
      (mul_nonneg (nonneg 0 s) (norm_nonneg _)).trans (bound 0 s hs)
    refine ⟨member, sum.trans (mul_le_mul_of_nonneg_left ?_ K_nonneg)⟩
    exact mul_le_mul (ba s hs) (bb s hs) (normRho_nonneg ρ L _) A0
  have finite : ∀ F : Finset Mode, ∑ l ∈ F, ∫ s in α..β, f l s ≤ (∫ s in α..β, K s) * (A * Bb) :=
    fun F => by
      rw [← intervalIntegral.integral_finsetSum fun l _ => fint l,
        ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on_of_le_Ioo hαβ
        (by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hαβ]
          exact continuousOn_finsetSum F fun l _ => fcont l)
        (Kint.mul_const _) fun s hs => ?_
      obtain ⟨member, sum⟩ := at_time s hs
      exact (member.sum_le_tsum F fun l _ => f_nonneg l s).trans sum
  have integral_nonneg : 0 ≤ fun l => ∫ s in α..β, f l s := fun l =>
    intervalIntegral.integral_nonneg hαβ fun s _ => f_nonneg l s
  have summable := summable_of_sum_le integral_nonneg finite
  have total := Real.tsum_le_of_sum_le integral_nonneg finite
  have member : Summable (fun l => weight ρ L l *
      ‖∫ s in α..β, (c l s : ℂ) • B L (a s) (b s) l‖) :=
    summable.of_nonneg_of_le (fun l => mul_nonneg (weight_pos ρ L l).le (norm_nonneg _)) norm_le
  exact ⟨member, (Summable.tsum_le_tsum norm_le member summable).trans total⟩

/-! ### High and low parts in the class -/

theorem highPart_high {L : Lengths} {N : ℝ} {w : Coeff} {k : Mode} (high : ¬‖kappa L k‖ ≤ N) :
    highPart L N w k = w k := by
  simp [highPart, high]

theorem lowPart_low {L : Lengths} {N : ℝ} {w : Coeff} {k : Mode} (low : ‖kappa L k‖ ≤ N) :
    lowPart L N w k = w k := by
  simp [lowPart, low]

theorem inX_highPart {ρ : ℝ} {L : Lengths} {N : ℝ} {w : Coeff} (hw : InX ρ L w) :
    InX ρ L (highPart L N w) :=
  hw.of_nonneg_of_le (term_nonneg ρ L _) fun l =>
    mul_le_mul_of_nonneg_left (norm_highPart_le L N w l) (weight_pos ρ L l).le

theorem inX_lowPart {ρ : ℝ} {L : Lengths} {N : ℝ} {w : Coeff} (hw : InX ρ L w) :
    InX ρ L (lowPart L N w) :=
  hw.of_nonneg_of_le (term_nonneg ρ L _) fun l =>
    mul_le_mul_of_nonneg_left (norm_lowPart_le L N w l) (weight_pos ρ L l).le

/-- `A_σ(w) = A_σ(P_N w) + A_σ(Q_N w)`. -/
theorem normRho_split {ρ : ℝ} {L : Lengths} {N : ℝ} {w : Coeff} (hw : InX ρ L w) :
    normRho ρ L w = normRho ρ L (lowPart L N w) + normRho ρ L (highPart L N w) := by
  rw [normRho, normRho, normRho, ← Summable.tsum_add (inX_lowPart hw) (inX_highPart hw)]
  refine tsum_congr fun l => ?_
  rw [← mul_add]
  congr 1
  simp only [lowPart, highPart]
  split_ifs <;> simp

theorem highPart_S (nu t : ℝ) (L : Lengths) (N : ℝ) (w : Coeff) :
    highPart L N (S nu t L w) = S nu t L (highPart L N w) := by
  funext l
  simp only [highPart, S]
  split_ifs <;> simp

/-- The residual of a finite centre is in `X_σ`. -/
theorem inX_residual {nu σ : ℝ} {L : Lengths} {s : Finset Mode} {g0 z : Coeff} (radius : 0 ≤ σ)
    (gfinite : InX σ L g0) (hz : FiniteSupport s z) : InX σ L (residual nu L g0 z) := by
  have hv : FiniteSupport s (viscous nu L z) := fun l hl => by simp [viscous, hz l hl]
  have hB : InX σ L (B L z z) :=
    (bilinear_estimate radius (FiniteSupport.inX hz)
      (FiniteSupport.summable hz fun l => weight σ L l * ‖kappa L l‖)).2.1
  exact ((FiniteSupport.inX hv).add hB).sub gfinite

/-- The heat tail of a constant source: `∑_(q > N) e^(σ q) |r l| / (ν q²)`. -/
noncomputable def residualTail (nu σ : ℝ) (L : Lengths) (N : ℝ) (r : Coeff) : ℝ :=
  ∑' l, weight σ L l * ‖highPart L N r l‖ / (nu * ‖kappa L l‖ ^ 2)

theorem summable_residualTail {nu σ N : ℝ} {L : Lengths} {r : Coeff} (viscous : 0 < nu)
    (cutoff : 0 < N) (hr : InX σ L r) :
    Summable fun l => weight σ L l * ‖highPart L N r l‖ / (nu * ‖kappa L l‖ ^ 2) := by
  refine (hr.div_const (nu * N ^ 2)).of_nonneg_of_le
    (fun l => div_nonneg (term_nonneg σ L _ l) (by positivity)) fun l => ?_
  by_cases low : ‖kappa L l‖ ≤ N
  · simp only [highPart_low low, norm_zero, mul_zero, zero_div]
    exact div_nonneg (term_nonneg σ L r l) (by positivity)
  · rw [highPart_high low]
    have q : N < ‖kappa L l‖ := not_le.mp low
    exact div_le_div₀ (term_nonneg σ L r l) le_rfl (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cutoff.le q.le 2) viscous.le)

/-! ### The tail estimate -/

/-- G3 and G4 along a solution: with `A_σ(z) ≤ S` and `A_σ(u - z) ≤ R` on `(a, t)`,
`A_σ(Q_N (u t - z)) ≤ A_σ(Q_N S(t - a) (u a - z)) + E_N(r_z) + J (2 S R + R²)`. -/
theorem tail_estimate {nu σ M T S R N : ℝ} {L : Lengths} {s0 : Finset Mode} {u0 g0 z : Coeff}
    {u : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 ≤ σ) (cutoff : 0 < N) (gfinite : InX σ L g0)
    (hz : FiniteSupport s0 z) (szl : Solenoidal L z) (sol : Solves nu σ L M u0 (fun _ => g0) T u)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (centre : normRho σ L z ≤ S)
    (R0 : 0 ≤ R) (inside : ∀ τ ∈ Ioo a t, normRho σ L (u τ - z) ≤ R) :
    normRho σ L (highPart L N (u t - z)) ≤
      normRho σ L (highPart L N (Mild.S nu (t - a) L (u a - z))) +
        residualTail nu σ L N (residual nu L g0 z) + tailJ nu N * (2 * S * R + R ^ 2) := by
  have zX : InX σ L z := FiniteSupport.inX hz
  have S0 : 0 ≤ S := (normRho_nonneg σ L z).trans centre
  have pz : PathIn σ L T fun _ => z := pathIn_const zX
  have pw : PathIn σ L T fun τ => u τ - z := PathIn.sub sol.1 pz
  have sw : ∀ τ ∈ Icc 0 T, Solenoidal L (u τ - z) := fun τ hτ =>
    Mild.Solenoidal.sub (sol.2 τ hτ).2.2.1 szl
  obtain ⟨Mw, admw⟩ := Error.exists_admissible radius pw sw
  have adm_zw : Admissible σ L T (normRho σ L z) Mw (fun _ => z) fun τ => u τ - z :=
    ⟨radius, pz, pw, fun _ _ => szl, fun _ _ => le_rfl, admw.bound_b⟩
  have adm_wz : Admissible σ L T Mw (normRho σ L z) (fun τ => u τ - z) fun _ => z :=
    ⟨radius, pw, pz, sw, admw.bound_a, fun _ _ => le_rfl⟩
  have sub : Icc a t ⊆ Icc 0 T := Icc_subset_Icc ha ht
  have open_sub : ∀ τ ∈ Ioo a t, τ ∈ Icc 0 T := fun τ hτ => sub (Ioo_subset_Icc_self hτ)
  have cB1 : ∀ l, ContinuousOn (fun τ => B L (u τ - z) (u τ - z) l) (Icc a t) := fun l =>
    (admw.continuousOn_B l).mono sub
  have cB2 : ∀ l, ContinuousOn (fun τ => B L (u τ - z) z l) (Icc a t) := fun l =>
    (adm_wz.continuousOn_B l).mono sub
  have cB3 : ∀ l, ContinuousOn (fun τ => B L z (u τ - z) l) (Icc a t) := fun l =>
    (adm_zw.continuousOn_B l).mono sub
  set c : Mode → ℝ → ℝ := fun l τ => if ‖kappa L l‖ ≤ N then 0 else heat nu (t - τ) L l
    with c_def
  have ccont : ∀ l, Continuous (c l) := fun l => by
    by_cases low : ‖kappa L l‖ ≤ N
    · simp only [c_def, if_pos low]
      exact continuous_const
    · simp only [c_def, if_neg low]
      exact continuous_heat nu L l t
  have cnonneg : ∀ l τ, 0 ≤ c l τ := fun l τ => by
    simp only [c_def]
    split_ifs
    · exact le_rfl
    · exact (heat_pos _ _ _ _).le
  obtain ⟨Kint, Kle⟩ := integral_tailKernel_sub viscous cutoff hat
  have Kbound : ∀ l, ∀ τ ∈ Ioo a t, c l τ * ‖kappa L l‖ ≤ tailKernel nu N (t - τ) :=
    fun l τ hτ => by
      have time : 0 < t - τ := sub_pos.mpr hτ.2
      by_cases low : ‖kappa L l‖ ≤ N
      · simp only [c_def, if_pos low, zero_mul]
        exact tailKernel_nonneg viscous cutoff.le time.le
      · simp only [c_def, if_neg low]
        rw [mul_comm]
        exact mul_exp_le_tailKernel viscous cutoff time (not_le.mp low).le
  have Kint0 : 0 ≤ ∫ τ in a..t, tailKernel nu N (t - τ) :=
    intervalIntegral.integral_nonneg hat fun τ hτ =>
      tailKernel_nonneg viscous cutoff.le (sub_nonneg.mpr hτ.2)
  obtain ⟨P1, Q1⟩ := piece_bound_on (a := fun τ => u τ - z) (b := fun τ => u τ - z) (A := R)
    (Bb := R) radius hat cB1 (fun τ hτ => sw τ (open_sub τ hτ))
    (fun τ hτ => pw.inX (open_sub τ hτ)) (fun τ hτ => pw.inX (open_sub τ hτ)) inside inside R0
    ccont cnonneg Kint Kbound
  obtain ⟨P2, Q2⟩ := piece_bound_on (a := fun τ => u τ - z) (b := fun _ => z) (A := R) (Bb := S)
    radius hat cB2 (fun τ hτ => sw τ (open_sub τ hτ)) (fun τ hτ => pw.inX (open_sub τ hτ))
    (fun _ _ => zX) inside (fun _ _ => centre) R0 ccont cnonneg Kint Kbound
  obtain ⟨P3, Q3⟩ := piece_bound_on (a := fun _ => z) (b := fun τ => u τ - z) (A := S) (Bb := R)
    radius hat cB3 (fun _ _ => szl) (fun _ _ => zX) (fun τ hτ => pw.inX (open_sub τ hτ))
    (fun _ _ => centre) inside S0 ccont cnonneg Kint Kbound
  set r := residual nu L g0 z with r_def
  have rX : InX σ L r := inX_residual radius gfinite hz
  have wa : InX σ L (u a - z) := pw.inX ⟨ha, hat.trans ht⟩
  have wt : InX σ L (u t - z) := pw.inX ⟨ha.trans hat, ht⟩
  have T1 : InX σ L (highPart L N (Mild.S nu (t - a) L (u a - z))) :=
    inX_highPart (normRho_S_le viscous.le (sub_nonneg.mpr hat) wa).1
  have T2 := summable_residualTail (N := N) viscous cutoff rX
  have pointwise : ∀ l, weight σ L l * ‖highPart L N (u t - z) l‖ ≤
      weight σ L l * ‖highPart L N (Mild.S nu (t - a) L (u a - z)) l‖ +
        weight σ L l * ‖highPart L N r l‖ / (nu * ‖kappa L l‖ ^ 2) +
        (weight σ L l * ‖∫ τ in a..t, (c l τ : ℂ) • B L (u τ - z) (u τ - z) l‖ +
          weight σ L l * ‖∫ τ in a..t, (c l τ : ℂ) • B L (u τ - z) z l‖ +
          weight σ L l * ‖∫ τ in a..t, (c l τ : ℂ) • B L z (u τ - z) l‖) := by
    intro l
    have w0 := (weight_pos σ L l).le
    by_cases low : ‖kappa L l‖ ≤ N
    · simp only [highPart_low low, norm_zero, mul_zero]
      positivity
    have hc : ∀ τ, c l τ = heat nu (t - τ) L l := fun τ => by simp only [c_def, if_neg low]
    simp only [hc, highPart_high low]
    have q : 0 < ‖kappa L l‖ := cutoff.trans (not_le.mp low)
    have rate : 0 < nu * ‖kappa L l‖ ^ 2 := by positivity
    have source : ∀ τ ∈ uIcc a t, (heat nu (t - τ) L l : ℂ) •
        (g0 l - B L (u τ) (u τ) l - EnergyIdentity.viscous nu L z l) =
        -((heat nu (t - τ) L l : ℂ) • r l) - (((heat nu (t - τ) L l : ℂ) •
          B L (u τ - z) (u τ - z) l + (heat nu (t - τ) L l : ℂ) • B L (u τ - z) z l) +
            (heat nu (t - τ) L l : ℂ) • B L z (u τ - z) l) := fun τ hτ => by
      rw [uIcc_of_le hat] at hτ
      have inside := sub hτ
      have split := congrFun (Error.B_error radius (sol.2 τ inside).2.2.1 szl
        (sol.1.inX inside) zX) l
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at split
      rw [r_def, EnergyIdentity.residual]
      simp only [Pi.sub_apply, Pi.add_apply, ← smul_add, ← smul_neg, ← smul_sub]
      congr 1
      have split' : B L (u τ - z) (u τ - z) l + B L (u τ - z) z l + B L z (u τ - z) l =
          B L (u τ) (u τ) l - B L z z l := by
        rw [← neg_neg (B L (u τ - z) (u τ - z) l + B L (u τ - z) z l + B L z (u τ - z) l),
          ← split, neg_sub]
      rw [split']
      abel
    have iR : IntervalIntegrable (fun τ => (heat nu (t - τ) L l : ℂ) • r l) volume a t :=
      ((Complex.continuous_ofReal.comp (continuous_heat nu L l t)).smul
        continuous_const).intervalIntegrable a t
    have i1 := Error.integrable_heat (nu := nu) (L := L) (l := l) (cB1 l) le_rfl hat le_rfl t
    have i2 := Error.integrable_heat (nu := nu) (L := L) (l := l) (cB2 l) le_rfl hat le_rfl t
    have i3 := Error.integrable_heat (nu := nu) (L := L) (l := l) (cB3 l) le_rfl hat le_rfl t
    have identity := coeff_perturbation (z := z) radius sol ha hat ht l
    rw [intervalIntegral.integral_congr source,
      intervalIntegral.integral_sub (f := fun τ => -((heat nu (t - τ) L l : ℂ) • r l))
        (g := fun τ => (heat nu (t - τ) L l : ℂ) • B L (u τ - z) (u τ - z) l +
          (heat nu (t - τ) L l : ℂ) • B L (u τ - z) z l +
          (heat nu (t - τ) L l : ℂ) • B L z (u τ - z) l) iR.neg ((i1.add i2).add i3),
      intervalIntegral.integral_neg,
      intervalIntegral.integral_add (f := fun τ => (heat nu (t - τ) L l : ℂ) •
          B L (u τ - z) (u τ - z) l + (heat nu (t - τ) L l : ℂ) • B L (u τ - z) z l)
        (g := fun τ => (heat nu (t - τ) L l : ℂ) • B L z (u τ - z) l) (i1.add i2) i3,
      intervalIntegral.integral_add (f := fun τ => (heat nu (t - τ) L l : ℂ) •
          B L (u τ - z) (u τ - z) l) (g := fun τ => (heat nu (t - τ) L l : ℂ) •
          B L (u τ - z) z l) i1 i2] at identity
    have rnorm : ‖∫ τ in a..t, (heat nu (t - τ) L l : ℂ) • r l‖ ≤
        ‖r l‖ / (nu * ‖kappa L l‖ ^ 2) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hat).trans ?_
      have pointwise : (fun τ => ‖(heat nu (t - τ) L l : ℂ) • r l‖) =
          fun τ => heat nu (t - τ) L l * ‖r l‖ := funext fun τ => by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (heat_pos _ _ _ _).le]
      rw [pointwise, intervalIntegral.integral_mul_const, div_eq_mul_one_div, mul_comm (‖r l‖)]
      exact mul_le_mul_of_nonneg_right (integral_heat_le rate a t) (norm_nonneg _)
    have free : ‖(heat nu (t - a) L l : ℂ) • (u a l - z l)‖ =
        ‖Mild.S nu (t - a) L (u a - z) l‖ := by simp only [Mild.S, Pi.sub_apply]
    have triangle : ‖u t l - z l‖ ≤ ‖Mild.S nu (t - a) L (u a - z) l‖ +
        ‖r l‖ / (nu * ‖kappa L l‖ ^ 2) +
        (‖∫ τ in a..t, (heat nu (t - τ) L l : ℂ) • B L (u τ - z) (u τ - z) l‖ +
          ‖∫ τ in a..t, (heat nu (t - τ) L l : ℂ) • B L (u τ - z) z l‖ +
          ‖∫ τ in a..t, (heat nu (t - τ) L l : ℂ) • B L z (u τ - z) l‖) := by
      have tri : ∀ x y0 y1 y2 y3 : EuclideanSpace ℂ (Fin 3),
          ‖x + (-y0 - ((y1 + y2) + y3))‖ ≤ ‖x‖ + ‖y0‖ + (‖y1‖ + ‖y2‖ + ‖y3‖) := by
        intro x y0 y1 y2 y3
        have h1 := norm_add_le x (-y0 - ((y1 + y2) + y3))
        have h2 := norm_sub_le (-y0) ((y1 + y2) + y3)
        have h3 := norm_add_le (y1 + y2) y3
        have h4 := norm_add_le y1 y2
        rw [norm_neg] at h2
        linarith
      rw [identity]
      refine (tri _ _ _ _ _).trans ?_
      rw [free]
      linarith [rnorm]
    have scaled := mul_le_mul_of_nonneg_left triangle w0
    simp only [Pi.sub_apply]
    rw [mul_div_assoc]
    linarith
  have T12 := Summable.add T1 T2
  have P12 := Summable.add P1 P2
  have total := Summable.tsum_le_tsum pointwise (inX_highPart wt)
    (Summable.add T12 (Summable.add P12 P3))
  rw [Summable.tsum_add T12 (Summable.add P12 P3), Summable.tsum_add T1 T2,
    Summable.tsum_add P12 P3, Summable.tsum_add P1 P2] at total
  have J0 : 0 ≤ tailJ nu N := by unfold tailJ; positivity
  have sums : ∑' l, weight σ L l * ‖∫ τ in a..t, (c l τ : ℂ) • B L (u τ - z) (u τ - z) l‖ +
      ∑' l, weight σ L l * ‖∫ τ in a..t, (c l τ : ℂ) • B L (u τ - z) z l‖ +
      ∑' l, weight σ L l * ‖∫ τ in a..t, (c l τ : ℂ) • B L z (u τ - z) l‖ ≤
      tailJ nu N * (2 * S * R + R ^ 2) := by
    have e1 := Q1.trans (mul_le_mul_of_nonneg_right Kle (mul_nonneg R0 R0))
    have e2 := Q2.trans (mul_le_mul_of_nonneg_right Kle (mul_nonneg R0 S0))
    have e3 := Q3.trans (mul_le_mul_of_nonneg_right Kle (mul_nonneg S0 R0))
    have expand : tailJ nu N * (R * R) + tailJ nu N * (R * S) + tailJ nu N * (S * R) =
        tailJ nu N * (2 * S * R + R ^ 2) := by ring
    linarith
  exact total.trans (by unfold normRho residualTail; linarith)

/-- The tail estimate with the data `d ≥ A_σ(Q_N (u a - z))` and `E ≥ E_N(r_z)`. -/
theorem tail_estimate_le {nu σ M T S R N d E : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 z : Coeff} {u : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 ≤ σ) (cutoff : 0 < N)
    (gfinite : InX σ L g0) (hz : FiniteSupport s0 z) (szl : Solenoidal L z)
    (sol : Solves nu σ L M u0 (fun _ => g0) T u) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ T) (centre : normRho σ L z ≤ S) (R0 : 0 ≤ R)
    (inside : ∀ τ ∈ Ioo a t, normRho σ L (u τ - z) ≤ R)
    (initial : normRho σ L (highPart L N (u a - z)) ≤ d)
    (tail : residualTail nu σ L N (residual nu L g0 z) ≤ E) :
    normRho σ L (highPart L N (u t - z)) ≤ d + E + tailJ nu N * (2 * S * R + R ^ 2) := by
  have wa : InX σ L (u a - z) := (sol.1.inX ⟨ha, hat.trans ht⟩).sub (FiniteSupport.inX hz)
  have contract : normRho σ L (highPart L N (Mild.S nu (t - a) L (u a - z))) ≤ d := by
    rw [highPart_S]
    exact (normRho_S_le viscous.le (sub_nonneg.mpr hat) (inX_highPart wa)).2.trans initial
  linarith [tail_estimate viscous radius cutoff gfinite hz szl sol ha hat ht centre R0 inside]

/-! ### The barrier -/

/-- G4, the first-contact barrier: with `A_σ(P_N (u - z)) ≤ x` on `[a, T]`,
`A_σ(Q_N (u a - z)) ≤ d`, `E_N(r_z) ≤ E` and the gate `x + d + E + J (2 S R + R²) < R`,
`A_σ(u t - z) < R` and `A_σ(Q_N (u t - z)) ≤ d + E + J (2 S R + R²)` on `[a, T]`. -/
theorem tail_barrier {nu σ M T S R N x d E : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 z : Coeff} {u : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 ≤ σ) (cutoff : 0 < N)
    (gfinite : InX σ L g0) (hz : FiniteSupport s0 z) (szl : Solenoidal L z)
    (sol : Solves nu σ L M u0 (fun _ => g0) T u) {a : ℝ} (ha : 0 ≤ a)
    (centre : normRho σ L z ≤ S) (R0 : 0 < R)
    (low : ∀ t ∈ Icc a T, normRho σ L (lowPart L N (u t - z)) ≤ x)
    (initial : normRho σ L (highPart L N (u a - z)) ≤ d)
    (tail : residualTail nu σ L N (residual nu L g0 z) ≤ E)
    (gate : x + d + E + tailJ nu N * (2 * S * R + R ^ 2) < R) :
    ∀ t ∈ Icc a T, normRho σ L (u t - z) < R ∧
      normRho σ L (highPart L N (u t - z)) ≤ d + E + tailJ nu N * (2 * S * R + R ^ 2) := by
  have zX : InX σ L z := FiniteSupport.inX hz
  have pw : PathIn σ L T fun τ => u τ - z := PathIn.sub sol.1 (pathIn_const zX)
  have fw : ∀ t ∈ Icc a T, InX σ L (u t - z) := fun t ht => pw.inX ⟨ha.trans ht.1, ht.2⟩
  have cont : ContinuousOn (fun t => normRho σ L (u t - z)) (Icc a T) :=
    ((continuous_norm.comp_continuousOn (PathIn.continuousOn_lift pw)).congr fun t ht =>
      (norm_lift (pw.inX ht)).symm).mono (Icc_subset_Icc_left ha)
  have estimate : ∀ t ∈ Icc a T, (∀ τ ∈ Ioo a t, normRho σ L (u τ - z) ≤ R) →
      normRho σ L (highPart L N (u t - z)) ≤ d + E + tailJ nu N * (2 * S * R + R ^ 2) :=
    fun t ht inside => tail_estimate_le viscous radius cutoff gfinite hz szl sol ha ht.1 ht.2
      centre R0.le inside initial tail
  have strict : ∀ t ∈ Icc a T, normRho σ L (u t - z) < R := by
    by_contra contact
    push Not at contact
    set K := Icc a T ∩ (fun t => normRho σ L (u t - z)) ⁻¹' Ici R with K_def
    have closed : IsClosed K := cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have compact : IsCompact K := isCompact_Icc.of_isClosed_subset closed inter_subset_left
    obtain ⟨t₀, ht₀, below⟩ := contact
    obtain ⟨t, ⟨ht, touch⟩, least⟩ := compact.exists_isLeast ⟨t₀, ht₀, below⟩
    have before : ∀ τ ∈ Ioo a t, normRho σ L (u τ - z) ≤ R := fun τ hτ => by
      by_contra above
      have : t ≤ τ := least ⟨⟨hτ.1.le, hτ.2.le.trans ht.2⟩, (not_le.mp above).le⟩
      exact absurd hτ.2 (not_lt.mpr this)
    have high := estimate t ht before
    have split := normRho_split (N := N) (fw t ht)
    have : R ≤ normRho σ L (u t - z) := touch
    linarith [low t ht]
  exact fun t ht => ⟨strict t ht,
    estimate t ht fun τ hτ => (strict τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).le⟩

/-! ### The low modes by energy -/

/-- Finitely many modes have `|kappa l| ≤ N`. -/
theorem finite_low (L : Lengths) (N : ℝ) : {l : Mode | ‖kappa L l‖ ≤ N}.Finite := by
  set n : ℤ := ⌈N / Spectrum.gap L⌉
  refine (Set.Finite.pi (t := fun _ : Fin 3 => Icc (-n) n) fun _ => finite_Icc _ _).subset ?_
  intro l hl i _
  have hl : ‖kappa L l‖ ≤ N := hl
  have coord := Spectrum.gap_mul_le L l i
  have real : |(l i : ℝ)| ≤ (n : ℝ) := by
    refine le_trans ?_ (Int.le_ceil _)
    rw [le_div_iff₀ (Spectrum.gap_pos L)]
    linarith
  have : |l i| ≤ n := by exact_mod_cast real
  exact abs_le.mp this

/-- The low lattice modes `l ∈ Λ`, `l ≠ 0`, `|kappa l| ≤ N`. -/
noncomputable def lowModes (L : Lengths) (Λ : AddSubgroup Mode) (N : ℝ) : Finset Mode :=
  ((finite_low L N).subset fun _ hl => hl.2.2 :
    {l : Mode | l ∈ Λ ∧ l ≠ 0 ∧ ‖kappa L l‖ ≤ N}.Finite).toFinset

/-- `C_N = (∑_(l ∈ Λ, 0 < |kappa l| ≤ N) e^(2 σ |kappa l|))^(1/2)`. -/
noncomputable def lowConst (σ : ℝ) (L : Lengths) (Λ : AddSubgroup Mode) (N : ℝ) : ℝ :=
  Real.sqrt (∑ l ∈ lowModes L Λ N, weight σ L l ^ 2)

/-- The finite Cauchy-Schwarz conversion `A_σ(P_N w) ≤ C_N √E(w)` for a `Λ`-supported mean-zero
field of finite energy. -/
theorem normRho_lowPart_le {σ N : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {w : Coeff}
    (support : Supported Λ w) (mean : MeanZero w) (hw : InE w) :
    normRho σ L (lowPart L N w) ≤ lowConst σ L Λ N * Real.sqrt (energy w) := by
  have finite : normRho σ L (lowPart L N w) = ∑ l ∈ lowModes L Λ N, weight σ L l * ‖w l‖ := by
    rw [normRho, tsum_eq_sum (s := lowModes L Λ N) fun l hl => ?_]
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp only [lowModes, Set.Finite.mem_toFinset, mem_setOf_eq] at hl
      rw [lowPart_low hl.2.2]
    · simp only [lowModes, Set.Finite.mem_toFinset, mem_setOf_eq, not_and_or, not_not] at hl
      rcases hl with out | zero | high
      · simp [lowPart, support l out]
      · rw [zero]
        simp [lowPart, show w 0 = 0 from mean]
      · simp [lowPart_high (not_le.mp high)]
  rw [finite]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  exact hw.sum_le_tsum _ fun _ _ => by positivity

/-- G4 with the low part from energy: on `Λ`-supported data, centre and forcing,
`√E(u t - z) ≤ δ` on `[a, T]` and `C_N δ ≤ x` give the low bound of `tail_barrier`. -/
theorem tail_barrier_energy {nu σ M T S R N x d E δ : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    {s0 : Finset Mode} {u0 g0 z : Coeff} {u : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 ≤ σ)
    (cutoff : 0 < N) (gfinite : InX σ L g0) (hz : FiniteSupport s0 z) (szl : Solenoidal L z)
    (mz : MeanZero z) (sol : Solves nu σ L M u0 (fun _ => g0) T u) (support : Supported Λ u0)
    (gsupport : Supported Λ g0) (zsupport : Supported Λ z) {a : ℝ} (ha : 0 ≤ a)
    (centre : normRho σ L z ≤ S) (R0 : 0 < R)
    (energyBound : ∀ t ∈ Icc a T, Real.sqrt (energy (u t - z)) ≤ δ)
    (conversion : lowConst σ L Λ N * δ ≤ x)
    (initial : normRho σ L (highPart L N (u a - z)) ≤ d)
    (tail : residualTail nu σ L N (residual nu L g0 z) ≤ E)
    (gate : x + d + E + tailJ nu N * (2 * S * R + R ^ 2) < R) :
    ∀ t ∈ Icc a T, normRho σ L (u t - z) < R ∧
      normRho σ L (highPart L N (u t - z)) ≤ d + E + tailJ nu N * (2 * S * R + R ^ 2) := by
  have su := solves_supported viscous radius sol support fun _ _ => gsupport
  refine tail_barrier viscous radius cutoff gfinite hz szl sol ha centre R0 (fun t ht => ?_)
    initial tail gate
  have inside : t ∈ Icc 0 T := ⟨ha.trans ht.1, ht.2⟩
  refine (normRho_lowPart_le ((su t inside).sub zsupport)
    (Local.MeanZero.sub (sol.2 t inside).2.1 mz)
    (inE_of_inX radius ((sol.1.inX inside).sub (FiniteSupport.inX hz)))).trans ?_
  exact (mul_le_mul_of_nonneg_left (energyBound t ht) (Real.sqrt_nonneg _)).trans conversion

end Navier.Stokes3Analytic.TailBarrier

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.TailBarrier.tailKernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.tailKernel_nonneg

/-- info: 'Navier.Stokes3Analytic.TailBarrier.mul_exp_le_tailKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.mul_exp_le_tailKernel

/-- info: 'Navier.Stokes3Analytic.TailBarrier.integral_tailKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.integral_tailKernel

/-- info: 'Navier.Stokes3Analytic.TailBarrier.integral_tailKernel_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.integral_tailKernel_sub

/-- info: 'Navier.Stokes3Analytic.TailBarrier.integral_rate_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.integral_rate_heat

/-- info: 'Navier.Stokes3Analytic.TailBarrier.centre_duhamel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.centre_duhamel

/-- info: 'Navier.Stokes3Analytic.TailBarrier.integral_heat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.integral_heat_le

/-- info: 'Navier.Stokes3Analytic.TailBarrier.coeff_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.coeff_perturbation

/-- info: 'Navier.Stokes3Analytic.TailBarrier.piece_bound_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.piece_bound_on

/-- info: 'Navier.Stokes3Analytic.TailBarrier.highPart_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.highPart_high

/-- info: 'Navier.Stokes3Analytic.TailBarrier.lowPart_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.lowPart_low

/-- info: 'Navier.Stokes3Analytic.TailBarrier.inX_highPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.inX_highPart

/-- info: 'Navier.Stokes3Analytic.TailBarrier.inX_lowPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.inX_lowPart

/-- info: 'Navier.Stokes3Analytic.TailBarrier.normRho_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.normRho_split

/-- info: 'Navier.Stokes3Analytic.TailBarrier.highPart_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.highPart_S

/-- info: 'Navier.Stokes3Analytic.TailBarrier.inX_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.inX_residual

/-- info: 'Navier.Stokes3Analytic.TailBarrier.summable_residualTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.summable_residualTail

/-- info: 'Navier.Stokes3Analytic.TailBarrier.tail_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.tail_estimate

/-- info: 'Navier.Stokes3Analytic.TailBarrier.tail_estimate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.tail_estimate_le

/-- info: 'Navier.Stokes3Analytic.TailBarrier.tail_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.tail_barrier

/-- info: 'Navier.Stokes3Analytic.TailBarrier.finite_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.finite_low

/-- info: 'Navier.Stokes3Analytic.TailBarrier.normRho_lowPart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.normRho_lowPart_le

/-- info: 'Navier.Stokes3Analytic.TailBarrier.tail_barrier_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TailBarrier.tail_barrier_energy
