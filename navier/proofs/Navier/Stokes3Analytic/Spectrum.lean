import Navier.Stokes3Analytic.Momentum

/-! Lattice sums and the uniform majorant of the momentum balance.

With `c = 2π / (L_0 + L_1 + L_2)`, `|kappa l| ≥ (c / 3) (|l_0| + |l_1| + |l_2|)`, so
`e^{-σ |kappa l|}` is dominated by a product of three geometric sequences over `ℤ` and is summable
over `Mode` (`summable_exp_neg`); `x^k e^{-ρ x} ≤ k! (2 / ρ)^k e^{-ρ x / 2}` gives
`summable_weight_inv`. A path in `X_ρ`, `ρ > 0`, is bounded in `X_ρ` on `[0, δ]` by compactness;
trading half the radius, `H_{ρ/2} ≤ A_ρ / (e ρ / 2)`, so the bilinear estimate at `ρ / 2` bounds
`B(u, u)` in `X_{ρ/2}` uniformly in time. Each coefficient is then at most its norm times
`e^{-ρ |kappa l| / 2}` and the three terms of the momentum balance have the summable majorant
`(ν M |kappa l|^2 + G + 2 M^2 / (e ρ)) e^{-ρ |kappa l| / 2}` (`majorant_of_bounds`), which
closes `momentum_balance` with no majorant hypothesis (`momentum_balance_of_class`). -/

namespace Navier.Stokes3Analytic.Spectrum

open Set Bilinear Pressure Physical Mild Local Momentum

/-! ### Lattice sums -/

/-- The lattice constant `2π / (L_0 + L_1 + L_2)`. -/
noncomputable def gap (L : Lengths) : ℝ := 2 * Real.pi / ∑ i, L.L i

theorem gap_pos (L : Lengths) : 0 < gap L :=
  div_pos (by positivity) (Finset.sum_pos (fun i _ => L.positive i) Finset.univ_nonempty)

theorem gap_mul_le (L : Lengths) (l : Mode) (i : Fin 3) :
    gap L * |(l i : ℝ)| ≤ ‖kappa L l‖ := by
  refine le_trans ?_ (norm_kappa_apply_le L l i)
  rw [kappa_apply, abs_div, abs_mul, abs_of_pos (L.positive i),
    abs_of_pos (by positivity : 0 < 2 * Real.pi), gap, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (L.positive i)
    (Finset.single_le_sum (fun j _ => (L.positive j).le) (Finset.mem_univ i))

theorem summable_geometric_int {r : ℝ} (nonneg : 0 ≤ r) (lt : r < 1) :
    Summable fun n : ℤ => r ^ n.natAbs := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_geometric_of_lt_one nonneg lt
  · simpa using summable_geometric_of_lt_one nonneg lt

/-- `Mode ≃ ℤ × ℤ × ℤ`. -/
def triple : Mode ≃ ℤ × ℤ × ℤ where
  toFun l := (l 0, l 1, l 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv l := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

theorem summable_geometric_mode {r : ℝ} (nonneg : 0 ≤ r) (lt : r < 1) :
    Summable fun l : Mode => r ^ (l 0).natAbs * r ^ (l 1).natAbs * r ^ (l 2).natAbs := by
  have one := summable_geometric_int nonneg lt
  have three := Summable.mul_of_nonneg one
    (Summable.mul_of_nonneg one one (fun _ => by positivity) fun _ => by positivity)
    (fun _ => by positivity) fun _ => by positivity
  have := (triple.summable_iff (f := fun p : ℤ × ℤ × ℤ =>
    r ^ p.1.natAbs * (r ^ p.2.1.natAbs * r ^ p.2.2.natAbs))).mpr three
  simpa [triple, Function.comp_def, mul_assoc] using this

/-- `e^{-σ |kappa l|}` is summable over the lattice for `σ > 0`. -/
theorem summable_exp_neg {σ : ℝ} (rate : 0 < σ) (L : Lengths) :
    Summable fun l => Real.exp (-(σ * ‖kappa L l‖)) := by
  have c := gap_pos L
  have r1 : Real.exp (-(σ * gap L / 3)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine (summable_geometric_mode (Real.exp_pos _).le r1).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) fun l => ?_
  have power : ∀ n : ℤ, Real.exp (-(σ * gap L / 3)) ^ n.natAbs =
      Real.exp (-(σ * gap L / 3) * |(n : ℝ)|) := fun n => by
    rw [← Real.exp_nat_mul, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, mul_comm]
  rw [power, power, power, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have sum : gap L * |(l 0 : ℝ)| + gap L * |(l 1 : ℝ)| + gap L * |(l 2 : ℝ)| ≤
      3 * ‖kappa L l‖ := by
    linarith [gap_mul_le L l 0, gap_mul_le L l 1, gap_mul_le L l 2]
  nlinarith [mul_le_mul_of_nonneg_left sum rate.le]

theorem pow_mul_exp_le {ρ x : ℝ} (radius : 0 < ρ) (nonneg : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-(ρ * x)) ≤
      k.factorial / (ρ / 2) ^ k * Real.exp (-(ρ / 2 * x)) := by
  have key := Real.pow_div_factorial_le_exp _ (mul_nonneg (half_pos radius).le nonneg) k
  rw [mul_pow, div_le_iff₀ (by positivity)] at key
  have split : Real.exp (-(ρ * x)) = Real.exp (-(ρ / 2 * x)) * Real.exp (-(ρ / 2 * x)) := by
    rw [← Real.exp_add]
    ring_nf
  have cancel : Real.exp (ρ / 2 * x) * Real.exp (-(ρ / 2 * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have positive : 0 < (ρ / 2) ^ k := pow_pos (half_pos radius) k
  rw [div_mul_eq_mul_div, le_div_iff₀ positive, split]
  have e0 := (Real.exp_pos (-(ρ / 2 * x))).le
  calc x ^ k * (Real.exp (-(ρ / 2 * x)) * Real.exp (-(ρ / 2 * x))) * (ρ / 2) ^ k
      = (ρ / 2) ^ k * x ^ k * Real.exp (-(ρ / 2 * x)) * Real.exp (-(ρ / 2 * x)) := by ring
    _ ≤ Real.exp (ρ / 2 * x) * k.factorial * Real.exp (-(ρ / 2 * x)) *
        Real.exp (-(ρ / 2 * x)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key e0) e0
    _ = k.factorial * Real.exp (-(ρ / 2 * x)) * (Real.exp (ρ / 2 * x) *
        Real.exp (-(ρ / 2 * x))) := by ring
    _ = _ := by rw [cancel, mul_one]

/-- The polynomially weighted inverse weights are summable: for `ρ > 0` and `k : ℕ`,
`∑_l |kappa l|^k e^{-ρ |kappa l|} < ∞`. -/
theorem summable_weight_inv {ρ : ℝ} (radius : 0 < ρ) (L : Lengths) (k : ℕ) :
    Summable fun l => ‖kappa L l‖ ^ k * Real.exp (-(ρ * ‖kappa L l‖)) :=
  ((summable_exp_neg (half_pos radius) L).mul_left _).of_nonneg_of_le (fun _ => by positivity)
    fun l => pow_mul_exp_le radius (norm_nonneg _) k

/-! ### The uniform majorant -/

/-- A coefficient is at most the weighted norm times the inverse weight. -/
theorem norm_le_exp {ρ : ℝ} {L : Lengths} {z : Coeff} (finite : InX ρ L z) (l : Mode) :
    ‖z l‖ ≤ normRho ρ L z * Real.exp (-(ρ * ‖kappa L l‖)) := by
  have := finite.le_tsum l fun m _ => term_nonneg ρ L z m
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact this

/-- A smaller radius: `A_σ ≤ A_ρ` for `0 ≤ σ ≤ ρ`. -/
theorem inX_of_le {σ ρ : ℝ} {L : Lengths} {z : Coeff} (le : σ ≤ ρ) (finite : InX ρ L z) :
    InX σ L z ∧ normRho σ L z ≤ normRho ρ L z := by
  have term : ∀ l, weight σ L l * ‖z l‖ ≤ weight ρ L l * ‖z l‖ := fun l =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right le (norm_nonneg _))) (norm_nonneg _)
  have member : InX σ L z := finite.of_nonneg_of_le (term_nonneg σ L z) term
  exact ⟨member, member.tsum_le_tsum term finite⟩

/-- Trading radius for the first moment: `H_σ ≤ A_ρ / (e (ρ - σ))` for `σ < ρ`. -/
theorem inH_of_lt {σ ρ : ℝ} {L : Lengths} {z : Coeff} (lt : σ < ρ) (finite : InX ρ L z) :
    InH σ L z ∧ H σ L z ≤ normRho ρ L z / (Real.exp 1 * (ρ - σ)) := by
  have gain := sub_pos.mpr lt
  have term : ∀ l, weight σ L l * ‖kappa L l‖ * ‖z l‖ ≤
      weight ρ L l * ‖z l‖ / (Real.exp 1 * (ρ - σ)) := fun l => by
    have bound := Trace.le_exp_div gain ‖kappa L l‖
    have split : weight ρ L l = weight σ L l * Real.exp ((ρ - σ) * ‖kappa L l‖) := by
      rw [weight, weight, ← Real.exp_add]
      ring_nf
    rw [split]
    calc weight σ L l * ‖kappa L l‖ * ‖z l‖
        ≤ weight σ L l * (Real.exp ((ρ - σ) * ‖kappa L l‖) / (Real.exp 1 * (ρ - σ))) * ‖z l‖ := by
          gcongr
          exact (weight_pos σ L l).le
      _ = _ := by ring
  have member : InH σ L z := (finite.div_const _).of_nonneg_of_le
    (fun l => mul_nonneg (mul_nonneg (weight_pos σ L l).le (norm_nonneg _)) (norm_nonneg _)) term
  refine ⟨member, ?_⟩
  rw [normRho, ← tsum_div_const]
  exact member.tsum_le_tsum term (finite.div_const _)

theorem exp_le_half {ρ x : ℝ} (radius : 0 < ρ) (nonneg : 0 ≤ x) :
    Real.exp (-(ρ * x)) ≤ Real.exp (-(ρ / 2 * x)) :=
  Real.exp_le_exp.mpr (by nlinarith)

/-- The uniform majorant: with `A_ρ(u s) ≤ M` and `A_ρ(g s) ≤ G` on a set `S` of times and
`ρ > 0`, `ν |kappa l|^2 |u_l| + |g_l| + |B(u, u)_l|` has a summable majorant independent of
`s ∈ S`. -/
theorem majorant_of_bounds {nu ρ M G : ℝ} {L : Lengths} {S : Set ℝ} {g u : ℝ → Coeff}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ)
    (finite_u : ∀ s ∈ S, InX ρ L (u s)) (bound_u : ∀ s ∈ S, normRho ρ L (u s) ≤ M)
    (finite_g : ∀ s ∈ S, InX ρ L (g s)) (bound_g : ∀ s ∈ S, normRho ρ L (g s) ≤ G) :
    ∃ D : Mode → ℝ, Summable D ∧ ∀ s ∈ S, ∀ l,
      nu * ‖kappa L l‖ ^ 2 * ‖u s l‖ + ‖g s l‖ + ‖B L (u s) (u s) l‖ ≤ D l := by
  set σ := ρ / 2 with σ_def
  have hσ : 0 < σ := half_pos radius
  set E : Mode → ℝ := fun l => Real.exp (-(σ * ‖kappa L l‖)) with E_def
  set C := M * (M / (Real.exp 1 * (ρ - σ))) with C_def
  refine ⟨fun l => nu * M * (‖kappa L l‖ ^ 2 * E l) + (G + C) * E l,
    ((summable_weight_inv hσ L 2).mul_left (nu * M)).add
      ((summable_exp_neg hσ L).mul_left (G + C)), fun s hs l => ?_⟩
  have M0 : 0 ≤ M := (normRho_nonneg ρ L _).trans (bound_u s hs)
  have halve : ∀ {z : Coeff}, InX ρ L z → ‖z l‖ ≤ normRho ρ L z * E l := fun finite =>
    (norm_le_exp finite l).trans (mul_le_mul_of_nonneg_left
      (exp_le_half radius (norm_nonneg _)) (normRho_nonneg ρ L _))
  have velocity : ‖u s l‖ ≤ M * E l := (halve (finite_u s hs)).trans
    (mul_le_mul_of_nonneg_right (bound_u s hs) (Real.exp_pos _).le)
  have forcing : ‖g s l‖ ≤ G * E l := (halve (finite_g s hs)).trans
    (mul_le_mul_of_nonneg_right (bound_g s hs) (Real.exp_pos _).le)
  obtain ⟨finite_σ, le_σ⟩ := inX_of_le (σ := σ) (by linarith) (finite_u s hs)
  obtain ⟨moment_σ, H_le⟩ := inH_of_lt (σ := σ) (by linarith) (finite_u s hs)
  obtain ⟨-, finite_B, bound_B⟩ := bilinear_estimate hσ.le finite_σ moment_σ
  have H0 : 0 ≤ H σ L (u s) := tsum_nonneg fun m =>
    mul_nonneg (mul_nonneg (weight_pos σ L m).le (norm_nonneg _)) (norm_nonneg _)
  have product : normRho σ L (u s) * H σ L (u s) ≤ C :=
    mul_le_mul (le_σ.trans (bound_u s hs))
      (H_le.trans (div_le_div_of_nonneg_right (bound_u s hs) (by
        have : 0 < ρ - σ := by linarith
        positivity))) H0 M0
  have convection : ‖B L (u s) (u s) l‖ ≤ C * E l :=
    (norm_le_exp finite_B l).trans
      (mul_le_mul_of_nonneg_right (bound_B.trans product) (Real.exp_pos _).le)
  have viscous : nu * ‖kappa L l‖ ^ 2 * ‖u s l‖ ≤ nu * M * (‖kappa L l‖ ^ 2 * E l) := by
    have := mul_le_mul_of_nonneg_left velocity
      (mul_nonneg viscosity (sq_nonneg ‖kappa L l‖))
    linarith
  linarith

/-- The uniform majorant of a path in the class: for `0 ≤ ν`, `0 < ρ` and paths `u`, `g` in `X_ρ`
on `[0, δ]`, `ν |kappa l|^2 |u_l| + |g_l| + |B(u, u)_l| ≤ D l` on `[0, δ]` with `D` summable. -/
theorem majorant_of_class {nu ρ δ : ℝ} {L : Lengths} {g u : ℝ → Coeff} (viscosity : 0 ≤ nu)
    (radius : 0 < ρ) (pu : PathIn ρ L δ u) (pg : PathIn ρ L δ g) :
    ∃ D : Mode → ℝ, Summable D ∧ ∀ s ∈ Icc 0 δ, ∀ l,
      nu * ‖kappa L l‖ ^ 2 * ‖u s l‖ + ‖g s l‖ + ‖B L (u s) (u s) l‖ ≤ D l := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (PathIn.continuousOn_lift pu)
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn (PathIn.continuousOn_lift pg)
  exact majorant_of_bounds viscosity radius (fun s hs => pu.inX hs)
    (fun s hs => by rw [← norm_lift (pu.inX hs)]; exact hM s hs) (fun s hs => pg.inX hs)
    (fun s hs => by rw [← norm_lift (pg.inX hs)]; exact hG s hs)

/-- The momentum balance for paths in the class: for `0 < ν`, `0 < ρ`, a mild solution that is a
path in `X_ρ` on `[0, δ]` with a forcing path in `X_ρ`, at an interior time with solenoidal
`u t`, `∂_t u = ν Δu - (u · ∇) u - ∇p + g` at every `x`, with no majorant hypothesis. -/
theorem momentum_balance_of_class {nu ρ δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 < ρ) (pu : PathIn ρ L δ u) (pg : PathIn ρ L δ g)
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {t : ℝ} (ht : t ∈ Ioo 0 δ)
    (solenoidal : Solenoidal L (u t)) (x : Fin 3 → ℝ) :
    HasDerivAt (fun s => field L (u s) x)
      ((nu : ℂ) • laplacian L (u t) x - convection L (u t) (u t) x -
        pressureGradient L (pressure L (u t) (u t)) x + field L (g t) x) t := by
  obtain ⟨D, summable, bound⟩ := majorant_of_class viscous.le radius pu pg
  exact momentum_balance viscous cg cB eu summable
    (fun s hs => bound s (Ioo_subset_Icc_self hs)) ht
    (Trace.inX_zero radius.le (pu.inX (Ioo_subset_Icc_self ht))) solenoidal x

end Navier.Stokes3Analytic.Spectrum

/-- info: 'Navier.Stokes3Analytic.Spectrum.gap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.gap_pos

/-- info: 'Navier.Stokes3Analytic.Spectrum.gap_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.gap_mul_le

/-- info: 'Navier.Stokes3Analytic.Spectrum.summable_geometric_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.summable_geometric_int

/-- info: 'Navier.Stokes3Analytic.Spectrum.summable_geometric_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.summable_geometric_mode

/-- info: 'Navier.Stokes3Analytic.Spectrum.summable_exp_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.summable_exp_neg

/-- info: 'Navier.Stokes3Analytic.Spectrum.pow_mul_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.pow_mul_exp_le

/-- info: 'Navier.Stokes3Analytic.Spectrum.summable_weight_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.summable_weight_inv

/-- info: 'Navier.Stokes3Analytic.Spectrum.norm_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.norm_le_exp

/-- info: 'Navier.Stokes3Analytic.Spectrum.inX_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.inX_of_le

/-- info: 'Navier.Stokes3Analytic.Spectrum.inH_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.inH_of_lt

/-- info: 'Navier.Stokes3Analytic.Spectrum.exp_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.exp_le_half

/-- info: 'Navier.Stokes3Analytic.Spectrum.majorant_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.majorant_of_bounds

/-- info: 'Navier.Stokes3Analytic.Spectrum.majorant_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.majorant_of_class

/-- info: 'Navier.Stokes3Analytic.Spectrum.momentum_balance_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Spectrum.momentum_balance_of_class
