import Navier.Stokes3Analytic.CentreTrap

/-! Theorem G at an exact steady centre, and an explicit bound on the conversion constant.

A finite centre `z` is an exact steady state for the forcing `g = ν A z + B(z, z)`: its
residual `r_z = ν A z + B(z, z) - g` vanishes, so Theorem G runs with `ε = 0` and the residual
tail `E = 0`, and every class fact of the forcing follows from the centre's (`steady_forcing`).
Along the global path the energy decay of Theorem G's energy leg with `ε = 0` is the
exponential convergence `√E(u t - z) ≤ e^(-α t) √E(u_T - z)` (`exact_centre_global`). With
`B(z, z) = 0` the forcing is `ν A z` (`exact_centre_global_of_B`).

The conversion constant `C_N` of `TailBarrier.lowConst` is a finite sum over the low lattice
modes. It grows with the lattice (`lowConst_mono`), and the low modes of every lattice lie in
the box `|l_i| ≤ n` without the origin as soon as `N L_i < 2π (n + 1)` for every `i`; for
`σ ≥ 0` every weight is at most `e^(σ N)`, hence `C_N ≤ √((2 n + 1)³ - 1) e^(σ N)` on every
lattice of every torus (`lowConst_le_box`), with no checker. -/

namespace Navier.Stokes3Analytic.ExactCentre

open Set Bilinear Mild Local Gluing Energy EnergyIdentity Lattice TailBarrier CentreTrap

/-! ### The forcing of an exact centre -/

/-- The residual of `z` against its own steady forcing vanishes. -/
theorem residual_steady (nu : ℝ) (L : Lengths) (z : Coeff) :
    residual nu L (viscous nu L z + B L z z) z = 0 := by
  simp [EnergyIdentity.residual]

/-- The heat tail of the zero residual vanishes. -/
theorem residualTail_zero (nu σ : ℝ) (L : Lengths) (N : ℝ) : residualTail nu σ L N 0 = 0 := by
  simp [residualTail, highPart]

theorem energy_zero : energy 0 = 0 := by
  simp [energy]

/-- The steady forcing `ν A z + B(z, z)` of a finite real mean-zero solenoidal `Λ`-supported
centre is in `X_σ`, real, mean-zero, solenoidal and `Λ`-supported. -/
theorem steady_forcing {nu σ : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {s0 : Finset Mode}
    {z : Coeff} (radius : 0 ≤ σ) (hz : FiniteSupport s0 z) (szl : Solenoidal L z)
    (rz : IsReal z) (mz : MeanZero z) (zsupport : Supported Λ z) :
    InX σ L (viscous nu L z + B L z z) ∧ IsReal (viscous nu L z + B L z z) ∧
      MeanZero (viscous nu L z + B L z z) ∧ Solenoidal L (viscous nu L z + B L z z) ∧
      Supported Λ (viscous nu L z + B L z z) := by
  have hv : FiniteSupport s0 (viscous nu L z) := fun l hl => by simp [viscous, hz l hl]
  obtain ⟨inner, hB, -⟩ := bilinear_estimate radius (FiniteSupport.inX hz)
    (FiniteSupport.summable hz fun l => weight σ L l * ‖kappa L l‖)
  have rv : IsReal (viscous nu L z) := fun l i => by
    simp only [viscous, PiLp.smul_apply, smul_eq_mul, kappa_neg, norm_neg, rz l i, map_mul,
      Complex.conj_ofReal]
  have mv : MeanZero (viscous nu L z) := by
    show viscous nu L z 0 = 0
    rw [viscous, show z 0 = 0 from mz, smul_zero]
  have sv : Solenoidal L (viscous nu L z) := fun l => by
    have e : ∑ i, ((kappa L l i : ℝ) : ℂ) * viscous nu L z l i =
        ((nu * ‖kappa L l‖ ^ 2 : ℝ) : ℂ) * ∑ i, ((kappa L l i : ℝ) : ℂ) * z l i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [viscous, PiLp.smul_apply, smul_eq_mul]
        ring
    rw [e, szl l, mul_zero]
  have pv : Supported Λ (viscous nu L z) := fun l hl => by rw [viscous, zsupport l hl, smul_zero]
  exact ⟨(FiniteSupport.inX hv).add hB, Local.IsReal.add rv (B_isReal rz rz inner),
    Local.MeanZero.add mv (B_meanZero L z z), Local.Solenoidal.add sv (B_solenoidal L z z),
    pv.add (supported_B L zsupport zsupport)⟩

/-! ### Theorem G at an exact centre -/

/-- Theorem G at an exact steady centre, with exponential convergence. On a lattice `Λ` and a
torus `L`, let `σ > 0`, `N > 0`, `ν > 0`, let `z` be a finite real mean-zero solenoidal
`Λ`-supported centre with `Q_z ≥ α E` on admissible fields, `α > 0`, and `A_σ(z) ≤ S`, and let
the forcing be its steady forcing `g = ν A z + B(z, z)`. For a real mean-zero solenoidal
`Λ`-supported datum `u_T` in `X_σ` with `√E(u_T - z) ≤ δ`, `δ > 0`, `C_N δ ≤ x`,
`A_σ(Q_N (u_T - z)) ≤ d`, `R > 0` and the gate `x + d + J (2 S R + R²) < R`,
`J = 5 / (4 ν N)`: one mild path solves on every `[0, T]` in the ball of radius `S + R`, with
`√E(u t - z) ≤ δ`, `A_σ(Q_N (u t - z)) < R - x` and `A_σ(u t) ≤ S + R` for all `t ≥ 0`; it
converges, `√E(u t - z) ≤ e^(-α t) √E(u_T - z)` for all `t ≥ 0`; and it is unique on every
`[0, T]` among continuous solenoidal mild paths in `X_σ`. -/
theorem exact_centre_global {nu σ α δ S R N x d : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    {s0 : Finset Mode} {uT g0 z : Coeff} (viscosity : 0 < nu) (radius : 0 < σ)
    (cutoff : 0 < N) (finite : InX σ L uT) (real : IsReal uT) (mean : MeanZero uT)
    (solenoidal : Solenoidal L uT) (support : Supported Λ uT) (zsupport : Supported Λ z)
    (hz : FiniteSupport s0 z) (szl : Solenoidal L z) (rz : IsReal z) (mz : MeanZero z)
    (steady : g0 = viscous nu L z + B L z z) (coercive : Coercive nu L Λ z α) (rate : 0 < α)
    (centre : normRho σ L z ≤ S) (positive : 0 < δ) (conversion : lowConst σ L Λ N * δ ≤ x)
    (initialTail : normRho σ L (highPart L N (uT - z)) ≤ d) (R0 : 0 < R)
    (gate : x + d + tailJ nu N * (2 * S * R + R ^ 2) < R)
    (entrance : Real.sqrt (energy (uT - z)) ≤ δ) :
    ∃ u : ℝ → Coeff, (∀ T, 0 ≤ T → Solves nu σ L (S + R) uT (fun _ => g0) T u) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - z)) ≤ δ ∧
        normRho σ L (highPart L N (u t - z)) < R - x ∧ normRho σ L (u t) ≤ S + R) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - z)) ≤
        Real.exp (-(α * t)) * Real.sqrt (energy (uT - z))) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn σ L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild nu L uT (fun _ => g0) v t) → ∀ t ∈ Icc 0 T, v t = u t := by
  obtain ⟨gfinite, greal, gmean, gsolenoidal, gsupport⟩ :=
    steady_forcing (nu := nu) radius.le hz szl rz mz zsupport
  rw [← steady] at gfinite greal gmean gsolenoidal gsupport
  have zero : residual nu L g0 z = 0 := by rw [steady]; exact residual_steady nu L z
  have resid : Real.sqrt (energy (residual nu L g0 z)) ≤ 0 := by
    rw [zero, energy_zero, Real.sqrt_zero]
  have tail : residualTail nu σ L N (residual nu L g0 z) ≤ 0 := by
    rw [zero, residualTail_zero]
  obtain ⟨u, solves, bounds, unique⟩ := global_trap viscosity radius cutoff finite real mean
    solenoidal support gfinite greal gmean gsolenoidal gsupport zsupport hz szl rz mz coercive
    rate resid centre positive conversion initialTail tail R0 (by linarith) entrance
    (mul_pos rate positive).le
  refine ⟨u, solves, bounds, fun t ht => ?_, unique⟩
  have sol := solves t ht
  have start : u 0 = uT := by rw [(sol.2 0 ⟨le_rfl, ht⟩).2.2.2.2, mild_zero]
  have decay := energy_decay viscosity radius gfinite sol support gsupport zsupport hz szl rz mz
    coercive rate resid le_rfl ht le_rfl
  rw [start, zero_div, sub_zero, zero_add, sub_zero, mul_comm] at decay
  exact decay

/-- `exact_centre_global` for a centre with `B(z, z) = 0`, whose steady forcing is `ν A z`. -/
theorem exact_centre_global_of_B {nu σ α δ S R N x d : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    {s0 : Finset Mode} {uT z : Coeff} (viscosity : 0 < nu) (radius : 0 < σ) (cutoff : 0 < N)
    (finite : InX σ L uT) (real : IsReal uT) (mean : MeanZero uT)
    (solenoidal : Solenoidal L uT) (support : Supported Λ uT) (zsupport : Supported Λ z)
    (hz : FiniteSupport s0 z) (szl : Solenoidal L z) (rz : IsReal z) (mz : MeanZero z)
    (selfAdvection : B L z z = 0) (coercive : Coercive nu L Λ z α) (rate : 0 < α)
    (centre : normRho σ L z ≤ S) (positive : 0 < δ) (conversion : lowConst σ L Λ N * δ ≤ x)
    (initialTail : normRho σ L (highPart L N (uT - z)) ≤ d) (R0 : 0 < R)
    (gate : x + d + tailJ nu N * (2 * S * R + R ^ 2) < R)
    (entrance : Real.sqrt (energy (uT - z)) ≤ δ) :
    ∃ u : ℝ → Coeff,
      (∀ T, 0 ≤ T → Solves nu σ L (S + R) uT (fun _ => viscous nu L z) T u) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - z)) ≤ δ ∧
        normRho σ L (highPart L N (u t - z)) < R - x ∧ normRho σ L (u t) ≤ S + R) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - z)) ≤
        Real.exp (-(α * t)) * Real.sqrt (energy (uT - z))) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn σ L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild nu L uT (fun _ => viscous nu L z) v t) →
          ∀ t ∈ Icc 0 T, v t = u t :=
  exact_centre_global viscosity radius cutoff finite real mean solenoidal support zsupport hz szl
    rz mz (by rw [selfAdvection, add_zero]) coercive rate centre positive conversion initialTail
    R0 gate entrance

/-! ### The conversion constant -/

theorem lowModes_mono {L : Lengths} {Λ Λ' : AddSubgroup Mode} {N : ℝ} (le : Λ ≤ Λ') :
    lowModes L Λ N ⊆ lowModes L Λ' N := fun l hl => by
  simp only [lowModes, Set.Finite.mem_toFinset, mem_setOf_eq] at hl ⊢
  exact ⟨le hl.1, hl.2⟩

/-- `C_N` grows with the lattice: `Λ ≤ Λ'` gives `C_N(Λ) ≤ C_N(Λ')`. -/
theorem lowConst_mono {σ N : ℝ} {L : Lengths} {Λ Λ' : AddSubgroup Mode} (le : Λ ≤ Λ') :
    lowConst σ L Λ N ≤ lowConst σ L Λ' N :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (lowModes_mono le)
    fun _ _ _ => by positivity)

/-- The low modes lie in the box `|l_i| ≤ n` without the origin when `N L_i < 2π (n + 1)` for
every `i`. -/
theorem lowModes_subset_box {L : Lengths} {Λ : AddSubgroup Mode} {N : ℝ} (n : ℕ)
    (box : ∀ i, N * L.L i < 2 * Real.pi * (n + 1)) :
    lowModes L Λ N ⊆ (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) n).erase 0 := by
  intro l hl
  simp only [lowModes, Set.Finite.mem_toFinset, mem_setOf_eq] at hl
  obtain ⟨-, nonzero, low⟩ := hl
  refine Finset.mem_erase.mpr ⟨nonzero, Fintype.mem_piFinset.mpr fun i => ?_⟩
  have coord := (Physical.norm_kappa_apply_le L l i).trans low
  have hL := L.positive i
  rw [kappa_apply, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
    abs_of_pos hL, div_le_iff₀ hL] at coord
  have real : |(l i : ℝ)| < n + 1 := by
    by_contra above
    have : 2 * Real.pi * (n + 1) ≤ 2 * Real.pi * |(l i : ℝ)| :=
      mul_le_mul_of_nonneg_left (not_lt.mp above) (by positivity)
    linarith [box i]
  have int : |l i| < (n : ℤ) + 1 := by exact_mod_cast real
  exact Finset.mem_Icc.mpr (abs_le.mp (Int.lt_add_one_iff.mp int))

/-- The box bound of the conversion constant on every lattice `Λ` of every torus: for `σ ≥ 0`
and `n` with `N L_i < 2π (n + 1)` for every `i`, `C_N ≤ √((2 n + 1)³ - 1) e^(σ N)`. On the `2π`
cube the condition is `N < n + 1`. -/
theorem lowConst_le_box {σ N : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} (n : ℕ) (radius : 0 ≤ σ)
    (box : ∀ i, N * L.L i < 2 * Real.pi * (n + 1)) :
    lowConst σ L Λ N ≤ Real.sqrt ((2 * n + 1) ^ 3 - 1) * Real.exp (σ * N) := by
  set P := (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) n).erase 0
  have card : (P.card : ℝ) = (2 * n + 1) ^ 3 - 1 := by
    have mem : (0 : Mode) ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) n :=
      Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ⟨by simp, by simp⟩
    have pi : (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) n).card =
        (2 * n + 1) ^ 3 := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      congr 1
      omega
    have one : 1 ≤ (2 * n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [Finset.card_erase_of_mem mem, pi, Nat.cast_sub one]
    push_cast
    ring
  have weight_le : ∀ l ∈ lowModes L Λ N, weight σ L l ^ 2 ≤ Real.exp (σ * N) ^ 2 := by
    intro l hl
    simp only [lowModes, Set.Finite.mem_toFinset, mem_setOf_eq] at hl
    exact pow_le_pow_left₀ (weight_pos σ L l).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl.2.2 radius)) 2
  have sum : ∑ l ∈ lowModes L Λ N, weight σ L l ^ 2 ≤
      ((2 * n + 1) ^ 3 - 1) * Real.exp (σ * N) ^ 2 := by
    calc ∑ l ∈ lowModes L Λ N, weight σ L l ^ 2
        ≤ ∑ _l ∈ lowModes L Λ N, Real.exp (σ * N) ^ 2 := Finset.sum_le_sum weight_le
      _ = (lowModes L Λ N).card * Real.exp (σ * N) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ P.card * Real.exp (σ * N) ^ 2 := by
          gcongr
          exact lowModes_subset_box n box
      _ = _ := by rw [card]
  calc lowConst σ L Λ N ≤ Real.sqrt (((2 * n + 1) ^ 3 - 1) * Real.exp (σ * N) ^ 2) :=
        Real.sqrt_le_sqrt sum
    _ = _ := by rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (Real.exp_pos _).le]

/-- `lowConst_le_box` on a cube of side `2π`, where `kappa l = l`: for `σ ≥ 0` and `N < n + 1`,
`C_N ≤ √((2 n + 1)³ - 1) e^(σ N)` on every lattice `Λ`. -/
theorem lowConst_le_cube {σ N : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} (n : ℕ)
    (radius : 0 ≤ σ) (cube : ∀ i, L.L i = 2 * Real.pi) (below : N < n + 1) :
    lowConst σ L Λ N ≤ Real.sqrt ((2 * n + 1) ^ 3 - 1) * Real.exp (σ * N) :=
  lowConst_le_box n radius fun i => by
    rw [cube i, mul_comm]
    exact mul_lt_mul_of_pos_left below (by positivity)

end Navier.Stokes3Analytic.ExactCentre

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.ExactCentre.residual_steady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ExactCentre.residual_steady

/-- info: 'Navier.Stokes3Analytic.ExactCentre.residualTail_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ExactCentre.residualTail_zero

/-- info: 'Navier.Stokes3Analytic.ExactCentre.energy_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ExactCentre.energy_zero

/-- info: 'Navier.Stokes3Analytic.ExactCentre.steady_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ExactCentre.steady_forcing

/-- info: 'Navier.Stokes3Analytic.ExactCentre.exact_centre_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ExactCentre.exact_centre_global

/-- info: 'Navier.Stokes3Analytic.ExactCentre.exact_centre_global_of_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ExactCentre.exact_centre_global_of_B

/-- info: 'Navier.Stokes3Analytic.ExactCentre.lowModes_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ExactCentre.lowModes_mono

/-- info: 'Navier.Stokes3Analytic.ExactCentre.lowConst_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ExactCentre.lowConst_mono

/-- info: 'Navier.Stokes3Analytic.ExactCentre.lowModes_subset_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ExactCentre.lowModes_subset_box

/-- info: 'Navier.Stokes3Analytic.ExactCentre.lowConst_le_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ExactCentre.lowConst_le_box

/-- info: 'Navier.Stokes3Analytic.ExactCentre.lowConst_le_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ExactCentre.lowConst_le_cube
