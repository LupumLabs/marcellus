import Mathlib

/-!
# 3D Periodic Fluid Conservation Laws, Vorticity Stretching, and Weak-Strong Uniqueness Hypotheses

Competing mathematical hypotheses and sharp falsifying counterexamples governing the
fundamental conservation laws, helicity/enstrophy obstructions, and weak-strong
continuation theory of 3D periodic Navier-Stokes on the unit torus `T_1^3`:

- **H1 (Exact 3D Galerkin Convection Skew-Symmetry vs. Non-Solenoidal Failure & Scalar Blowup)**:
  Proves exact skew-symmetry `trilinearForm S u v w + star (trilinearForm S u w v) = 0` and
  exact quadratic-form vanishing `(trilinearForm S u v v).re = 0` for EVERY finite mode set `S`,
  EVERY Hermitian solenoidal velocity `u`, and arbitrary `v, w`; refutes skew-symmetry without
  solenoidality via an explicit 2-mode Hermitian non-solenoidal advecting field `u` and test field
  `v` yielding `Re T(u, v, v) = 4 * pi != 0`, accompanied by a separate scalar ODE example
  `E' = c * E^(3/2)` showing finite-time blowup under positive `E^(3/2)` energy production.
- **H2 (2D Exact Zero Vortex Stretching vs. 3D Solenoidal Triad Positive Vortex Stretching)**:
  Proves that for every 2D planar field (`k_3 != 0 -> u_k = 0` and `u_{k,3} = 0`), the vorticity
  is purely vertical and every pairwise vortex-stretching interaction `(omega . nabla) u`
  vanishes identically; refutes 3D inviscid enstrophy monotonicity via an explicit 3-mode
  Hermitian solenoidal 3D triad (`(1,0,0), (0,1,0), (1,1,0)`) with strictly positive vortex
  stretching `Re <(omega . nabla) u, omega> = 16 * pi^3 > 0` while energy and helicity
  production vanish.
- **H3 (3D Inviscid Helicity Conservation vs. Viscous Helicity Non-Monotonicity on Beltrami Modes)**:
  Proves the exact 6-permutation 3D polynomial identity (`S6 = 0`) and exact Galerkin inviscid
  helicity conservation `trilinearForm S u u (curlMode u) = 0` for every symmetric finite mode
  set `S` and every Hermitian 3D field `u` supported in `S`; refutes viscous monotonicity of
  `|H(t)|` via an explicit 2-mode superposition of opposite-helicity Beltrami eigenmodes
  (`k_1 = (1,0,0), k_2 = (2,0,0)`) where `H(0) > 0` and `H'(0) > 0` strictly under viscosity.
- **H4 (Continuous Relative-Energy Gronwall Uniqueness vs. Scalar Delayed-Injection Example)**:
  Proves a scalar integral Gronwall stability bound `R(t) <= R(0) * exp(int_0^t 2 * C(s) ds)` and
  zero-initial-data persistence (`R(0) = 0 -> R(t) = 0`) for continuous relative energy `R` and
  continuous rate `C` on `[0, T]` (general Leray-Hopf weak solutions use an almost-everywhere
  integrable Gronwall counterpart); illustrates why the energy inequality cannot be dropped at the
  scalar level via a `C^1` delayed branch `R(t) = max(0, t - t_0)^2` solving the non-Lipschitz
  ODE `R'(t) = 2 * sqrt(R(t))` starting at `0`.
- **H5 (Beale-Kato-Majda Continuation, Cubic Enstrophy Trapping, Scalar Cubic Blowup, & `L^p` Obstruction)**:
  Proves BKM exponential enstrophy continuation `Z(t) <= Z(0) * exp(int_0^t M(s) ds)`, exact
  finite-interval small-data trapping (`C * Z(0)^2 < d`, specializing to `d = 2 * nu * q_*^2`
  on the unit torus) under `Z'(t) <= C * Z(t)^3 - d * Z(t)`, a companion scalar cubic ODE
  blowup example `Z' = C * Z^3` with exact blowup time `T_* = 1 / (2 * C * Z(0)^2)`,
  and establishes the scalar `L^p` (`0 < p < 1`) integrability obstruction on the blowup profile
  `(T - t)^(-1)`, whose `L^p` integral stays uniformly bounded by `T^(1 - p) / (1 - p)` up to
  blowup (showing that time-integrability control of a `1 / (T - t)` rate requires `p >= 1`).
-/

namespace Navier.FluidConservationWeakStrongHypotheses

open scoped BigOperators

/-! ## Core 3D Fourier Mode Algebra -/

/-- Integer wavevector `k : Fin 3 -> Z` dotted with a complex 3-vector `v : Fin 3 -> C`. -/
def kDotZ (k : Fin 3 → ℤ) (v : Fin 3 → ℂ) : ℂ :=
  ∑ i : Fin 3, ((k i : ℤ) : ℂ) * v i

/-- Complex cross product `k x v` of an integer wavevector `k` and complex 3-vector `v`. -/
def crossZ (k : Fin 3 → ℤ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![((k 1 : ℤ) : ℂ) * v 2 - ((k 2 : ℤ) : ℂ) * v 1,
    ((k 2 : ℤ) : ℂ) * v 0 - ((k 0 : ℤ) : ℂ) * v 2,
    ((k 0 : ℤ) : ℂ) * v 1 - ((k 1 : ℤ) : ℂ) * v 0]

/-- Hermitian inner product `sum_i a_i * conj(b_i)` on `C^3`. -/
def cvecHermInner (a b : Fin 3 → ℂ) : ℂ :=
  ∑ i : Fin 3, a i * star (b i)

/-- Fourier vorticity mode `omega_k = (2 * pi * I) * (k x u_k)` on `T_1^3`. -/
noncomputable def curlMode (u : (Fin 3 → ℤ) → (Fin 3 → ℂ)) (k : Fin 3 → ℤ) : Fin 3 → ℂ :=
  fun i => ((2 * Real.pi : ℝ) : ℂ) * Complex.I * crossZ k (u k) i

/-- Reality (Hermitian conjugate symmetry) predicate `u(-k) = conj(u(k))`. -/
def IsHermitian (u : (Fin 3 → ℤ) → (Fin 3 → ℂ)) : Prop :=
  ∀ k i, u (-k) i = star (u k i)

/-- Incompressibility (divergence-free) predicate `k . u(k) = 0` for all `k`. -/
def IsSolenoidal (u : (Fin 3 → ℤ) → (Fin 3 → ℂ)) : Prop :=
  ∀ k, kDotZ k (u k) = 0

/-- Exact 3D Fourier Galerkin trilinear convective form
`T_S(u, v, w) = sum_{k, l in S} (2 * pi * I) * (l . u_{k - l}) * <v_l, w_k>`. -/
noncomputable def trilinearForm (S : Finset (Fin 3 → ℤ))
    (u v w : (Fin 3 → ℤ) → (Fin 3 → ℂ)) : ℂ :=
  ∑ k ∈ S, ∑ l ∈ S,
    ((2 * Real.pi : ℝ) : ℂ) * Complex.I * kDotZ l (u (k - l)) * cvecHermInner (v l) (w k)

lemma star_cvecHermInner (a b : Fin 3 → ℂ) :
    star (cvecHermInner a b) = cvecHermInner b a := by
  unfold cvecHermInner
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, star_star]

lemma kDotZ_sub (a b : Fin 3 → ℤ) (v : Fin 3 → ℂ) :
    kDotZ (a - b) v = kDotZ a v - kDotZ b v := by
  unfold kDotZ
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.sub_apply, sub_mul]

lemma star_kDotZ (k : Fin 3 → ℤ) (v : Fin 3 → ℂ) :
    star (kDotZ k v) = kDotZ k (fun i => star (v i)) := by
  unfold kDotZ
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, mul_comm, Complex.star_def, map_intCast]

/-! ## H1: Exact 3D Galerkin Convection Skew-Symmetry vs. Non-Solenoidal Energy Blowup -/

/-- Exact 3D Galerkin trilinear skew-symmetry: for ANY finite mode set `S`, ANY Hermitian
solenoidal velocity `u`, and ANY fields `v, w`, `T_S(u, v, w) + conj(T_S(u, w, v)) = 0`. -/
theorem galerkin_trilinear_skew_symmetric (S : Finset (Fin 3 → ℤ))
    {u v w : (Fin 3 → ℤ) → (Fin 3 → ℂ)}
    (hu_herm : IsHermitian u) (hu_sol : IsSolenoidal u) :
    trilinearForm S u v w + star (trilinearForm S u w v) = 0 := by
  unfold trilinearForm
  rw [star_sum]
  simp_rw [star_sum]
  rw [Finset.sum_comm (s := S) (t := S)
    (f := fun k l => star (((2 * Real.pi : ℝ) : ℂ) * Complex.I * kDotZ l (u (k - l)) *
      cvecHermInner (w l) (v k)))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hstar_I : star (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    simp
  have hstar_u : (fun i => star (u (l - k) i)) = u (k - l) := by
    ext i
    have hneg : l - k = -(k - l) := by abel
    rw [hneg, hu_herm (k - l) i, star_star]
  have hstar_dot : star (kDotZ k (u (l - k))) = kDotZ l (u (k - l)) := by
    rw [star_kDotZ, hstar_u]
    have hsol : kDotZ (k - l) (u (k - l)) = 0 := hu_sol (k - l)
    rw [kDotZ_sub] at hsol
    exact sub_eq_zero.mp hsol
  rw [star_mul, star_mul, hstar_I, hstar_dot, star_cvecHermInner]
  ring

/-- Immediate corollary: exact inviscid Galerkin energy conservation `Re T_S(u, v, v) = 0` on
every finite truncation `S` whenever `u` is Hermitian and solenoidal. -/
theorem galerkin_convection_energy_vanishes (S : Finset (Fin 3 → ℤ))
    {u v : (Fin 3 → ℤ) → (Fin 3 → ℂ)}
    (hu_herm : IsHermitian u) (hu_sol : IsSolenoidal u) :
    (trilinearForm S u v v).re = 0 := by
  have hskew := galerkin_trilinear_skew_symmetric S (v := v) (w := v) hu_herm hu_sol
  have hre := congrArg Complex.re hskew
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
  linarith

/-- Counterexample 1a to dropping solenoidality: a 2-mode Hermitian non-solenoidal velocity
`u(±e1) = (±I, 0, 0)` with `v(e1) = (1,0,0), v(2*e1) = (1,0,0)` breaks skew-symmetry with exact
nonzero convective pairing `Re T_S(u, v, v) = 4 * pi != 0` (so under `dv/dt + P_S((u . nabla) v) = 0`,
`d/dt (1/2 ||v||^2) = -Re T_S(u, v, v) = -4 * pi != 0`, and `+4 * pi` for `-u`). -/
theorem non_solenoidal_mode_breaks_skew_symmetry :
    let e1 : Fin 3 → ℤ := ![1, 0, 0]
    let e2 : Fin 3 → ℤ := ![2, 0, 0]
    let S : Finset (Fin 3 → ℤ) := {e1, e2, -e1, -e2}
    let u : (Fin 3 → ℤ) → (Fin 3 → ℂ) := fun k =>
      if k = e1 then ![Complex.I, 0, 0]
      else if k = -e1 then ![-Complex.I, 0, 0]
      else 0
    let v : (Fin 3 → ℤ) → (Fin 3 → ℂ) := fun k =>
      if k = e1 ∨ k = e2 then ![1, 0, 0]
      else if k = -e1 ∨ k = -e2 then ![1, 0, 0]
      else 0
    IsHermitian u ∧
      kDotZ e1 (u e1) ≠ 0 ∧
      (trilinearForm S u v v).re = 4 * Real.pi ∧
      (trilinearForm S u v v).re ≠ 0 := by
  intro e1 e2 S u v
  have h_e1_ne_neg : e1 ≠ -e1 := by
    intro h; have := congrFun h 0; norm_num [e1] at this
  have h_e1_ne_e2 : e1 ≠ e2 := by
    intro h; have := congrFun h 0; norm_num [e1, e2] at this
  have h_e1_ne_nege2 : e1 ≠ -e2 := by
    intro h; have := congrFun h 0; norm_num [e1, e2] at this
  have h_e2_ne_nege1 : e2 ≠ -e1 := by
    intro h; have := congrFun h 0; norm_num [e1, e2] at this
  have h_e2_ne_nege2 : e2 ≠ -e2 := by
    intro h; have := congrFun h 0; norm_num [e2] at this
  have h_nege1_ne_nege2 : -e1 ≠ -e2 := by
    intro h; have := congrFun h 0; norm_num [e1, e2] at this
  have hu_e1 : u e1 = ![Complex.I, 0, 0] := by simp [u]
  have hu_nege1 : u (-e1) = ![-Complex.I, 0, 0] := by simp [u, h_e1_ne_neg.symm]
  have hherm : IsHermitian u := by
    intro k i
    by_cases hk1 : k = e1
    · subst hk1
      rw [hu_e1, hu_nege1]
      fin_cases i <;> simp
    · by_cases hk2 : k = -e1
      · subst hk2
        rw [neg_neg, hu_e1, hu_nege1]
        fin_cases i <;> simp
      · have h1 : -k ≠ e1 := fun h => hk2 (by rw [← neg_neg k, h])
        have h2 : -k ≠ -e1 := fun h => hk1 (neg_inj.mp h)
        simp [u, hk1, hk2, h1, h2]
  have hnonsol : kDotZ e1 (u e1) ≠ 0 := by
    rw [hu_e1]
    simp [kDotZ, e1, Fin.sum_univ_three]
  have hval : (trilinearForm S u v v).re = 4 * Real.pi := by
    have hpair1 : e2 - e1 = e1 := by ext i; fin_cases i <;> norm_num [e1, e2]
    have hpair2 : e1 - e2 = -e1 := by ext i; fin_cases i <;> norm_num [e1, e2]
    have hpair3 : (-e1) - (-e2) = e1 := by ext i; fin_cases i <;> norm_num [e1, e2]
    have hpair4 : (-e2) - (-e1) = -e1 := by ext i; fin_cases i <;> norm_num [e1, e2]
    have hneq_zero_e1 : (0 : Fin 3 → ℤ) ≠ e1 := by
      intro h; have := congrFun h 0; norm_num [e1] at this
    have hneq_zero_nege1 : (0 : Fin 3 → ℤ) ≠ -e1 := by
      intro h; have := congrFun h 0; norm_num [e1] at this
    have hneq_2e1 : e1 - (-e1) ≠ e1 ∧ e1 - (-e1) ≠ -e1 := by
      constructor <;> (intro h; have := congrFun h 0; norm_num [e1] at this)
    have hneq_n2e1 : (-e1) - e1 ≠ e1 ∧ (-e1) - e1 ≠ -e1 := by
      constructor <;> (intro h; have := congrFun h 0; norm_num [e1] at this)
    have hneq_3e1 : e1 - (-e2) ≠ e1 ∧ e1 - (-e2) ≠ -e1 := by
      constructor <;> (intro h; have := congrFun h 0; norm_num [e1, e2] at this)
    have hneq_3e2 : e2 - (-e1) ≠ e1 ∧ e2 - (-e1) ≠ -e1 := by
      constructor <;> (intro h; have := congrFun h 0; norm_num [e1, e2] at this)
    have hneq_4e : e2 - (-e2) ≠ e1 ∧ e2 - (-e2) ≠ -e1 := by
      constructor <;> (intro h; have := congrFun h 0; norm_num [e1, e2] at this)
    have hneq_n3e1 : (-e1) - e2 ≠ e1 ∧ (-e1) - e2 ≠ -e1 := by
      constructor <;> (intro h; have := congrFun h 0; norm_num [e1, e2] at this)
    have hneq_n3e2 : (-e2) - e1 ≠ e1 ∧ (-e2) - e1 ≠ -e1 := by
      constructor <;> (intro h; have := congrFun h 0; norm_num [e1, e2] at this)
    have hneq_n4e : (-e2) - e2 ≠ e1 ∧ (-e2) - e2 ≠ -e1 := by
      constructor <;> (intro h; have := congrFun h 0; norm_num [e1, e2] at this)
    have hS : S = {e1, e2, -e1, -e2} := rfl
    unfold trilinearForm
    rw [hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      h_e1_ne_e2, h_e1_ne_neg, h_e1_ne_nege2, h_e2_ne_nege1, h_e2_ne_nege2, h_nege1_ne_nege2,
      or_self, not_false_eq_true, sub_self]
    simp only [u, v, hpair1, hpair2, hpair3, hpair4, hneq_zero_e1, hneq_zero_nege1,
      hneq_2e1.1, hneq_2e1.2, hneq_n2e1.1, hneq_n2e1.2, hneq_3e1.1, hneq_3e1.2,
      hneq_3e2.1, hneq_3e2.2, hneq_4e.1, hneq_4e.2, hneq_n3e1.1, hneq_n3e1.2,
      hneq_n3e2.1, hneq_n3e2.2, hneq_n4e.1, hneq_n4e.2, h_e1_ne_neg.symm,
      ↓reduceIte, true_or, or_true]
    simp [kDotZ, cvecHermInner, e1, e2, Fin.sum_univ_three]
    ring
  refine ⟨hherm, hnonsol, hval, ?_⟩
  rw [hval]
  positivity

/-- Separate scalar ODE example illustrating how positive `E^(3/2)` energy production
`E' = c * E^(3/2)` (`c > 0, E0 > 0`) leads to finite-time blowup: the exact solution
`E(t) = (E0^(-1/2) - c * t / 2)^(-2)` diverges to `+infinity` at `T_* = 2 / (c * sqrt E0)`. -/
theorem non_solenoidal_energy_ode_finite_time_blowup {c E0 : ℝ} (hc : 0 < c) (hE0 : 0 < E0) :
    let Tstar : ℝ := 2 / (c * Real.sqrt E0)
    let E : ℝ → ℝ := fun t => ((Real.sqrt E0)⁻¹ - c * t / 2)⁻¹ ^ 2
    0 < Tstar ∧
      E 0 = E0 ∧
      (∀ t ∈ Set.Ico 0 Tstar, HasDerivAt E (c * (E t) ^ (3 / 2 : ℝ)) t) ∧
      ∀ M : ℝ, ∃ t ∈ Set.Ico 0 Tstar, M < E t := by
  intro Tstar E
  have hsE : 0 < Real.sqrt E0 := Real.sqrt_pos.mpr hE0
  have hTstar : 0 < Tstar := by positivity
  have hden_pos : ∀ t ∈ Set.Ico 0 Tstar, 0 < (Real.sqrt E0)⁻¹ - c * t / 2 := by
    intro t ht
    have htlt : t < 2 / (c * Real.sqrt E0) := ht.2
    have hmul : t * (c * Real.sqrt E0) < 2 := (lt_div_iff₀ (mul_pos hc hsE)).mp htlt
    have hrew : (Real.sqrt E0)⁻¹ - c * t / 2 =
        (2 - c * Real.sqrt E0 * t) / (2 * Real.sqrt E0) := by
      field_simp [ne_of_gt hsE]
    rw [hrew]
    exact div_pos (by linarith) (by positivity)
  refine ⟨hTstar, ?_, ?_, ?_⟩
  · dsimp only [E]
    rw [mul_zero, zero_div, sub_zero, inv_inv, Real.sq_sqrt (le_of_lt hE0)]
  · intro t ht
    have hdpos : 0 < (Real.sqrt E0)⁻¹ - c * t / 2 := hden_pos t ht
    have hdne : (Real.sqrt E0)⁻¹ - c * t / 2 ≠ 0 := ne_of_gt hdpos
    have hlin : HasDerivAt (fun s => (Real.sqrt E0)⁻¹ - c * s / 2) (-c / 2) t := by
      have h1 : HasDerivAt (fun s => c * s / 2) (c / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul c).div_const 2
      have h2 := (hasDerivAt_const t (Real.sqrt E0)⁻¹).fun_sub h1
      refine h2.congr_deriv ?_
      ring
    have hinv : HasDerivAt (fun s => ((Real.sqrt E0)⁻¹ - c * s / 2)⁻¹)
        (-(-c / 2) / ((Real.sqrt E0)⁻¹ - c * t / 2) ^ 2) t := hlin.fun_inv hdne
    have hsq := hinv.fun_pow 2
    refine hsq.congr_deriv ?_
    have hEt_rpow : (E t) ^ (3 / 2 : ℝ) = ((Real.sqrt E0)⁻¹ - c * t / 2)⁻¹ ^ 3 := by
      dsimp only [E]
      have hinv_nn : 0 ≤ ((Real.sqrt E0)⁻¹ - c * t / 2)⁻¹ := inv_nonneg.mpr (le_of_lt hdpos)
      rw [← Real.rpow_natCast (((Real.sqrt E0)⁻¹ - c * t / 2)⁻¹) 2,
        ← Real.rpow_mul hinv_nn]
      norm_num
    rw [hEt_rpow]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hdne]
  · intro M
    let eps : ℝ := min (Tstar / 2) (1 / (c * (Real.sqrt (max M 0 + 1))))
    have heps_pos : 0 < eps := by
      apply lt_min (by positivity)
      have : 0 < Real.sqrt (max M 0 + 1) := Real.sqrt_pos.mpr (by linarith [le_max_right M 0])
      positivity
    let t : ℝ := Tstar - eps
    have ht0 : 0 ≤ t := by
      have : eps ≤ Tstar / 2 := min_le_left _ _
      dsimp only [t]; linarith
    have htT : t < Tstar := by dsimp only [t]; linarith
    refine ⟨t, ⟨ht0, htT⟩, ?_⟩
    have hden_eq : (Real.sqrt E0)⁻¹ - c * t / 2 = c * eps / 2 := by
      dsimp only [t, Tstar]
      field_simp [ne_of_gt hc, ne_of_gt hsE]
      ring
    have heps_le : c * eps / 2 ≤ 1 / (2 * Real.sqrt (max M 0 + 1)) := by
      have h1 : eps ≤ 1 / (c * Real.sqrt (max M 0 + 1)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
      have hsimp : c * (1 / (c * Real.sqrt (max M 0 + 1))) = 1 / Real.sqrt (max M 0 + 1) := by
        field_simp [ne_of_gt hc]
      have hhalf : (1 / Real.sqrt (max M 0 + 1)) / 2 = 1 / (2 * Real.sqrt (max M 0 + 1)) := by
        ring
      linarith
    have hden_p : 0 < c * eps / 2 := by positivity
    have hinv_ge : 2 * Real.sqrt (max M 0 + 1) ≤ (c * eps / 2)⁻¹ := by
      have h1 := one_div_le_one_div_of_le hden_p heps_le
      simpa [one_div] using h1
    have hE_ge : 4 * (max M 0 + 1) ≤ E t := by
      dsimp only [E]
      rw [hden_eq]
      have hsq := pow_le_pow_left₀ (by positivity) hinv_ge 2
      have hlhs : (2 * Real.sqrt (max M 0 + 1)) ^ 2 = 4 * (max M 0 + 1) := by
        rw [mul_pow, Real.sq_sqrt (by linarith [le_max_right M 0])]
        ring
      linarith
    have hM : M < 4 * (max M 0 + 1) := by linarith [le_max_left M 0, le_max_right M 0]
    exact lt_of_lt_of_le hM hE_ge

/-! ## H2: 2D Exact Zero Vortex Stretching vs. 3D Solenoidal Triad Positive Vortex Stretching -/

/-- Exact 2D vanishing of vortex stretching: for any planar 2D velocity field
(`k_3 != 0 -> u_k = 0` and `u_{k,3} = 0`), vorticity is purely vertical (`omega_{k,0} = omega_{k,1} = 0`)
and EVERY pairwise stretching interaction `(l . omega_{k - l}) * u_l` is identically zero. -/
theorem planar_2d_vortex_stretching_identically_zero
    {u : (Fin 3 → ℤ) → (Fin 3 → ℂ)}
    (h2d_k : ∀ k, k 2 ≠ 0 → u k = 0)
    (h2d_v : ∀ k, u k 2 = 0) :
    (∀ k, curlMode u k 0 = 0 ∧ curlMode u k 1 = 0) ∧
      ∀ k l i, kDotZ l (curlMode u (k - l)) * u l i = 0 := by
  have hcurl01 : ∀ k, curlMode u k 0 = 0 ∧ curlMode u k 1 = 0 := by
    intro k
    by_cases hk2 : k 2 = 0
    · constructor <;> simp [curlMode, crossZ, hk2, h2d_v k]
    · have huk : u k = 0 := h2d_k k hk2
      constructor <;> simp [curlMode, crossZ, huk]
  refine ⟨hcurl01, fun k l i => ?_⟩
  by_cases hl2 : l 2 = 0
  · have hdot : kDotZ l (curlMode u (k - l)) = 0 := by
      unfold kDotZ
      simp [Fin.sum_univ_three, (hcurl01 (k - l)).1, (hcurl01 (k - l)).2, hl2]
    rw [hdot, zero_mul]
  · have hul : u l = 0 := h2d_k l hl2
    simp [hul]

/-! ## H3a: 3D Inviscid Helicity Conservation (Universal 6-Permutation Identity) -/

/-- Pure 3D vector-algebra helicity building block `(b . ua) * (ub . (c x uc))`. -/
def helicityTriadTerm (a b c : Fin 3 → ℤ) (ua ub uc : Fin 3 → ℂ) : ℂ :=
  let _ := a
  kDotZ b ua * ∑ i : Fin 3, ub i * crossZ c uc i

/-- Exact 6-permutation 3D polynomial identity (`S6 = 0`): for ANY three wavevectors `j, l, m`
with `j + l + m = 0` and ANY complex 3-vectors `uj, ul, um` (even without solenoidality,
reflecting `div(curl u) = 0`), the symmetrized 6-permutation helicity sum vanishes identically. -/
theorem helicity_six_perm_identity {j l m : Fin 3 → ℤ} (hsum : j + l + m = 0)
    (uj ul um : Fin 3 → ℂ) :
    helicityTriadTerm j l m uj ul um +
      helicityTriadTerm l m j ul um uj +
      helicityTriadTerm m j l um uj ul +
      helicityTriadTerm l j m ul uj um +
      helicityTriadTerm m l j um ul uj +
      helicityTriadTerm j m l uj um ul = 0 := by
  have hm : ∀ i : Fin 3, ((m i : ℤ) : ℂ) = -((j i : ℤ) : ℂ) - ((l i : ℤ) : ℂ) := by
    intro i
    have hi : j i + l i + m i = 0 := congrFun hsum i
    have hmi : m i = -j i - l i := by omega
    rw [hmi]; push_cast; ring
  unfold helicityTriadTerm kDotZ crossZ
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hm 0, hm 1, hm 2]
  ring

/-- Exact 3D Galerkin inviscid helicity conservation: for EVERY symmetric finite mode set `S`
(`k in S -> -k in S`) and EVERY Hermitian 3D velocity field `u` supported in `S`, the inviscid
helicity production `T_S(u, u, curl u)` vanishes identically in `C`. -/
theorem inviscid_helicity_trilinear_vanishes (S : Finset (Fin 3 → ℤ))
    (hS_sym : ∀ k ∈ S, -k ∈ S)
    {u : (Fin 3 → ℤ) → (Fin 3 → ℂ)}
    (hu_herm : IsHermitian u)
    (hu_supp : ∀ k, k ∉ S → u k = 0) :
    trilinearForm S u u (curlMode u) = 0 := by
  let T3 : ℂ := ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S,
    if j + l + m = 0 then helicityTriadTerm j l m (u j) (u l) (u m) else 0
  have hrel : trilinearForm S u u (curlMode u) = -(((2 * Real.pi) ^ 2 : ℝ) : ℂ) * T3 := by
    unfold trilinearForm
    have hbij_m :
        (∑ k ∈ S, ∑ l ∈ S,
          ((2 * Real.pi : ℝ) : ℂ) * Complex.I * kDotZ l (u (k - l)) *
            cvecHermInner (u l) (curlMode u k)) =
        (∑ m ∈ S, ∑ l ∈ S,
          ((2 * Real.pi : ℝ) : ℂ) * Complex.I * kDotZ l (u (-m - l)) *
            cvecHermInner (u l) (curlMode u (-m))) := by
      refine Finset.sum_bij (fun k _ => -k) (fun k hk => hS_sym k hk)
        (fun a _ b _ h => neg_inj.mp h)
        (fun m hm => ⟨-m, hS_sym m hm, neg_neg m⟩)
        (fun k _ => by simp)
    rw [hbij_m]
    have hT3_eq : T3 = ∑ m ∈ S, ∑ l ∈ S,
        helicityTriadTerm (-m - l) l m (u (-m - l)) (u l) (u m) := by
      dsimp only [T3]
      rw [Finset.sum_comm (s := S) (t := S)]
      conv_lhs =>
        arg 2; ext l
        rw [Finset.sum_comm (s := S) (t := S)]
      rw [Finset.sum_comm (s := S) (t := S)]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases hj : -m - l ∈ S
      · rw [Finset.sum_eq_single (-m - l)]
        · simp
        · intro j _ hne
          have h0 : j + l + m ≠ 0 := by
            intro h; apply hne
            ext i
            have := congrFun h i
            simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at this ⊢
            omega
          simp [h0]
        · intro hnot; exact False.elim (hnot hj)
      · have huz : u (-m - l) = 0 := hu_supp (-m - l) hj
        have hzero_rhs : helicityTriadTerm (-m - l) l m (u (-m - l)) (u l) (u m) = 0 := by
          simp [helicityTriadTerm, kDotZ, huz]
        rw [hzero_rhs]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h0
        · exfalso; apply hj
          have : j = -m - l := by
            ext i
            have := congrFun h0 i
            simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at this ⊢
            omega
          rwa [← this]
        · rfl
    rw [hT3_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hconj_curl : ∀ i : Fin 3,
        star (curlMode u (-m) i) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * crossZ m (u m) i := by
      intro i
      unfold curlMode crossZ
      have h0 := hu_herm m 0
      have h1 := hu_herm m 1
      have h2 := hu_herm m 2
      fin_cases i <;>
        simp [h0, h1, h2] <;> ring
    have hinner : cvecHermInner (u l) (curlMode u (-m)) =
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ∑ i : Fin 3, u l i * crossZ m (u m) i := by
      unfold cvecHermInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hconj_curl i]
      ring
    rw [hinner]
    unfold helicityTriadTerm
    push_cast
    calc ((2 * (Real.pi : ℂ)) * Complex.I * kDotZ l (u (-m - l)) *
          ((2 * (Real.pi : ℂ)) * Complex.I * ∑ i : Fin 3, u l i * crossZ m (u m) i))
        = (2 * (Real.pi : ℂ)) ^ 2 * (Complex.I ^ 2) *
          (kDotZ l (u (-m - l)) * ∑ i : Fin 3, u l i * crossZ m (u m) i) := by ring
      _ = -((2 * (Real.pi : ℂ)) ^ 2) *
          (kDotZ l (u (-m - l)) * ∑ i : Fin 3, u l i * crossZ m (u m) i) := by
          rw [Complex.I_sq]; ring
  have hT3_zero : T3 = 0 := by
    let g : (Fin 3 → ℤ) → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℂ := fun a b c =>
      if a + b + c = 0 then helicityTriadTerm a b c (u a) (u b) (u c) else 0
    have hperm_mjl : T3 = ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g m j l := by
      dsimp only [T3, g]
      rw [Finset.sum_comm (s := S) (t := S)]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm (s := S) (t := S)]
    have hperm_lmj : T3 = ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g l m j := by
      rw [hperm_mjl]
      rw [Finset.sum_comm (s := S) (t := S)]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm (s := S) (t := S)]
    have hperm_ljm : T3 = ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g l j m := by
      dsimp only [T3, g]
      rw [Finset.sum_comm (s := S) (t := S)]
    have hperm_mlj : T3 = ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g m l j := by
      rw [hperm_ljm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm (s := S) (t := S)]
      rw [Finset.sum_comm (s := S) (t := S)]
    have hperm_jml : T3 = ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g j m l := by
      dsimp only [T3, g]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have h6 : (6 : ℂ) * T3 =
        ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S,
          (g j l m + g l m j + g m j l + g l j m + g m l j + g j m l) := by
      calc (6 : ℂ) * T3
          = T3 + T3 + T3 + T3 + T3 + T3 := by ring
        _ = (∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g j l m) +
            (∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g l m j) +
            (∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g m j l) +
            (∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g l j m) +
            (∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g m l j) +
            (∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g j m l) := by
              rw [← hperm_lmj, ← hperm_mjl, ← hperm_ljm, ← hperm_mlj, ← hperm_jml]
        _ = ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S,
              (g j l m + g l m j + g m j l + g l j m + g m l j + g j m l) := by
              simp only [← Finset.sum_add_distrib]
    have hsum0 : (6 : ℂ) * T3 = 0 := by
      rw [h6]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ =>
        Finset.sum_eq_zero fun m _ => ?_
      dsimp only [g]
      by_cases h0 : j + l + m = 0
      · have h1 : l + m + j = 0 := by rw [← h0]; abel
        have h2 : m + j + l = 0 := by rw [← h0]; abel
        have h3 : l + j + m = 0 := by rw [← h0]; abel
        have h4 : m + l + j = 0 := by rw [← h0]; abel
        have h5 : j + m + l = 0 := by rw [← h0]; abel
        simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
        exact helicity_six_perm_identity h0 (u j) (u l) (u m)
      · have h1 : l + m + j ≠ 0 := fun h => h0 (by rw [← h]; abel)
        have h2 : m + j + l ≠ 0 := fun h => h0 (by rw [← h]; abel)
        have h3 : l + j + m ≠ 0 := fun h => h0 (by rw [← h]; abel)
        have h4 : m + l + j ≠ 0 := fun h => h0 (by rw [← h]; abel)
        have h5 : j + m + l ≠ 0 := fun h => h0 (by rw [← h]; abel)
        simp [h0, h1, h2, h3, h4, h5]
    exact (mul_eq_zero.mp hsum0).resolve_left (by norm_num)
  rw [hrel, hT3_zero, mul_zero]

/-- Counterexample to 3D inviscid enstrophy monotonicity: explicit 3-mode Hermitian solenoidal
3D triad on `±(1,0,0), ±(0,1,0), ±(1,1,0)` with exact zero energy and helicity production yet
strictly positive 3D inviscid vortex stretching `Re T_S(curl u, u, curl u) = 16 * pi^3 > 0`. -/
theorem three_d_solenoidal_triad_positive_vortex_stretching :
    let k1 : Fin 3 → ℤ := ![1, 0, 0]
    let k2 : Fin 3 → ℤ := ![0, 1, 0]
    let k3 : Fin 3 → ℤ := ![1, 1, 0]
    let S : Finset (Fin 3 → ℤ) := {k1, k2, k3, -k1, -k2, -k3}
    let u : (Fin 3 → ℤ) → (Fin 3 → ℂ) := fun k =>
      if k = k1 then ![0, 1, Complex.I]
      else if k = -k1 then ![0, 1, -Complex.I]
      else if k = k2 then ![1, 0, 1]
      else if k = -k2 then ![1, 0, 1]
      else if k = k3 then ![1, -1, 1]
      else if k = -k3 then ![1, -1, 1]
      else 0
    IsHermitian u ∧
      IsSolenoidal u ∧
      (trilinearForm S u u u).re = 0 ∧
      trilinearForm S u u (curlMode u) = 0 ∧
      (trilinearForm S (curlMode u) u (curlMode u)).re = 16 * Real.pi ^ 3 ∧
      0 < (trilinearForm S (curlMode u) u (curlMode u)).re := by
  intro k1 k2 k3 S u
  have hne : k1 ≠ k2 ∧ k1 ≠ k3 ∧ k1 ≠ -k1 ∧ k1 ≠ -k2 ∧ k1 ≠ -k3 ∧
      k2 ≠ k3 ∧ k2 ≠ -k1 ∧ k2 ≠ -k2 ∧ k2 ≠ -k3 ∧
      k3 ≠ -k1 ∧ k3 ≠ -k2 ∧ k3 ≠ -k3 ∧
      -k1 ≠ -k2 ∧ -k1 ≠ -k3 ∧ -k2 ≠ -k3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro h; have h0 := congrFun h 0; have h1 := congrFun h 1; simp [k1, k2, k3] at h0 h1)
  have hu1 : u k1 = ![0, 1, Complex.I] := by simp [u]
  have hun1 : u (-k1) = ![0, 1, -Complex.I] := by simp [u, hne.2.2.1.symm]
  have hu2 : u k2 = ![1, 0, 1] := by simp [u, hne.1.symm, hne.2.2.2.2.2.2.1]
  have hun2 : u (-k2) = ![1, 0, 1] := by
    simp [u, hne.2.2.2.1.symm, hne.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
  have hu3 : u k3 = ![1, -1, 1] := by
    simp [u, hne.2.1.symm, hne.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.2.2.2.2.1]
  have hun3 : u (-k3) = ![1, -1, 1] := by
    simp [u, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm]
  have hherm : IsHermitian u := by
    intro k i
    by_cases h1 : k = k1
    · subst h1; rw [hu1, hun1]; fin_cases i <;> simp
    · by_cases h2 : k = -k1
      · subst h2; rw [neg_neg, hu1, hun1]; fin_cases i <;> simp
      · by_cases h3 : k = k2
        · subst h3; rw [hu2, hun2]; fin_cases i <;> simp
        · by_cases h4 : k = -k2
          · subst h4; rw [neg_neg, hu2, hun2]; fin_cases i <;> simp
          · by_cases h5 : k = k3
            · subst h5; rw [hu3, hun3]; fin_cases i <;> simp
            · by_cases h6 : k = -k3
              · subst h6; rw [neg_neg, hu3, hun3]; fin_cases i <;> simp
              · have hm1 : -k ≠ k1 := fun h => h2 (by rw [← neg_neg k, h])
                have hm2 : -k ≠ -k1 := fun h => h1 (neg_inj.mp h)
                have hm3 : -k ≠ k2 := fun h => h4 (by rw [← neg_neg k, h])
                have hm4 : -k ≠ -k2 := fun h => h3 (neg_inj.mp h)
                have hm5 : -k ≠ k3 := fun h => h6 (by rw [← neg_neg k, h])
                have hm6 : -k ≠ -k3 := fun h => h5 (neg_inj.mp h)
                simp [u, h1, h2, h3, h4, h5, h6, hm1, hm2, hm3, hm4, hm5, hm6]
  have hsol : IsSolenoidal u := by
    intro k
    by_cases h1 : k = k1
    · subst h1; rw [hu1]; simp [kDotZ, k1, Fin.sum_univ_three]
    · by_cases h2 : k = -k1
      · subst h2; rw [hun1]; simp [kDotZ, k1, Fin.sum_univ_three]
      · by_cases h3 : k = k2
        · subst h3; rw [hu2]; simp [kDotZ, k2, Fin.sum_univ_three]
        · by_cases h4 : k = -k2
          · subst h4; rw [hun2]; simp [kDotZ, k2, Fin.sum_univ_three]
          · by_cases h5 : k = k3
            · subst h5; rw [hu3]; simp [kDotZ, k3, Fin.sum_univ_three]
            · by_cases h6 : k = -k3
              · subst h6; rw [hun3]; simp [kDotZ, k3, Fin.sum_univ_three]
              · simp [kDotZ, u, h1, h2, h3, h4, h5, h6]
  have heng : (trilinearForm S u u u).re = 0 :=
    galerkin_convection_energy_vanishes S hherm hsol
  -- Evaluate the exact 6x6 stretching sum by splitting off `(2 * pi)^3` and checking the finite sum
  -- Notice `curlMode u k = (2 * pi * I) * crossZ k (u k)`, so every `(k, l)` summand equals
  -- `((2 * pi : R)^3 : C) * (I * kDotZ l (I * crossZ (k - l) (u (k - l))) * cvecHermInner (u l) (I * crossZ k (u k)))`
  let cMode : (Fin 3 → ℤ) → (Fin 3 → ℂ) := fun k i => Complex.I * crossZ k (u k) i
  have hcurl_eq : ∀ k i, curlMode u k i = ((2 * Real.pi : ℝ) : ℂ) * cMode k i := by
    intro k i; unfold curlMode cMode; ring
  have hfactor : trilinearForm S (curlMode u) u (curlMode u) =
      (((2 * Real.pi) ^ 3 : ℝ) : ℂ) *
        ∑ k ∈ S, ∑ l ∈ S,
          Complex.I * kDotZ l (cMode (k - l)) * cvecHermInner (u l) (cMode k) := by
    unfold trilinearForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hdot_f : kDotZ l (curlMode u (k - l)) = ((2 * Real.pi : ℝ) : ℂ) * kDotZ l (cMode (k - l)) := by
      unfold kDotZ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcurl_eq]; ring
    have hinner_f : cvecHermInner (u l) (curlMode u k) =
        ((2 * Real.pi : ℝ) : ℂ) * cvecHermInner (u l) (cMode k) := by
      unfold cvecHermInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcurl_eq, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hdot_f, hinner_f]
    push_cast
    ring
  -- Compute the pure integer-complex finite sum over the 6-element list `[k1, k2, k3, -k1, -k2, -k3]`
  have hfin_re :
      (∑ k ∈ S, ∑ l ∈ S,
        Complex.I * kDotZ l (cMode (k - l)) * cvecHermInner (u l) (cMode k)).re = 2 := by
    have hS_eq : S = ({k1, k2, k3, -k1, -k2, -k3} : Finset (Fin 3 → ℤ)) := rfl
    rw [hS_eq]
    have h_u_zero : ∀ k, k ∉ ({k1, k2, k3, -k1, -k2, -k3} : Finset (Fin 3 → ℤ)) →
        cMode k = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      ext i
      have huk : u k = 0 := by
        simp [u, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2]
      fin_cases i <;> simp [cMode, crossZ, huk]
    -- Only 12 difference pairs `(k, l)` in `S x S` lie in `S` and have nonzero `cMode (k - l)`.
    let f : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℂ := fun k l =>
      Complex.I * kDotZ l (cMode (k - l)) * cvecHermInner (u l) (cMode k)
    have hsum_list :
        (∑ k ∈ ({k1, k2, k3, -k1, -k2, -k3} : Finset (Fin 3 → ℤ)),
          ∑ l ∈ ({k1, k2, k3, -k1, -k2, -k3} : Finset (Fin 3 → ℤ)), f k l) =
        ([k1, k2, k3, -k1, -k2, -k3].map fun k =>
          ([k1, k2, k3, -k1, -k2, -k3].map fun l => f k l).sum).sum := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
        hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2, or_self, not_false_eq_true,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hsum_list]
    have h_diff_in :
        k3 - k1 = k2 ∧ k3 - k2 = k1 ∧ k1 - k3 = -k2 ∧ k2 - k3 = -k1 ∧
        (-k3) - (-k1) = -k2 ∧ (-k3) - (-k2) = -k1 ∧ (-k1) - (-k3) = k2 ∧ (-k2) - (-k3) = k1 ∧
        k1 - (-k2) = k3 ∧ k2 - (-k1) = k3 ∧ (-k1) - k2 = -k3 ∧ (-k2) - k1 = -k3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (ext i; fin_cases i <;> norm_num [k1, k2, k3])
    have hzero_pair : ∀ a b : Fin 3 → ℤ,
        a - b ≠ k1 → a - b ≠ k2 → a - b ≠ k3 → a - b ≠ -k1 → a - b ≠ -k2 → a - b ≠ -k3 →
        f a b = 0 := by
      intro a b h1 h2 h3 h4 h5 h6
      have hc0 : cMode (a - b) = 0 := h_u_zero (a - b) (by simp [h1, h2, h3, h4, h5, h6])
      simp [f, hc0, kDotZ]
    have hcz : ∀ a b : Fin 3 → ℤ,
        a - b ∉ ({k1, k2, k3, -k1, -k2, -k3} : Finset (Fin 3 → ℤ)) → f a b = 0 := by
      intro a b hab
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hab
      exact hzero_pair a b hab.1 hab.2.1 hab.2.2.1 hab.2.2.2.1 hab.2.2.2.2.1 hab.2.2.2.2.2
    -- Prove each of the 6 row sums equals an explicit complex number!
    have hnot : ∀ x : Fin 3 → ℤ,
        (x 0 ≠ 1 ∨ x 1 ≠ 0) → (x 0 ≠ 0 ∨ x 1 ≠ 1) → (x 0 ≠ 1 ∨ x 1 ≠ 1) →
        (x 0 ≠ -1 ∨ x 1 ≠ 0) → (x 0 ≠ 0 ∨ x 1 ≠ -1) → (x 0 ≠ -1 ∨ x 1 ≠ -1) →
        x ∉ ({k1, k2, k3, -k1, -k2, -k3} : Finset (Fin 3 → ℤ)) := by
      intro x p1 p2 p3 p4 p5 p6 hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp [k1, k2, k3] at p1 p2 p3 p4 p5 p6)
    have hrow_k1 : ([k1, k2, k3, -k1, -k2, -k3].map fun l => f k1 l).sum =
        f k1 k3 + f k1 (-k2) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have z1 : f k1 k1 = 0 := hcz _ _ (hnot _ (by norm_num [k1]) (by norm_num [k1])
        (by norm_num [k1]) (by norm_num [k1]) (by norm_num [k1]) (by norm_num [k1]))
      have z2 : f k1 k2 = 0 := hcz _ _ (hnot _ (by norm_num [k1, k2]) (by norm_num [k1, k2])
        (by norm_num [k1, k2]) (by norm_num [k1, k2]) (by norm_num [k1, k2]) (by norm_num [k1, k2]))
      have z4 : f k1 (-k1) = 0 := hcz _ _ (hnot _ (by norm_num [k1]) (by norm_num [k1])
        (by norm_num [k1]) (by norm_num [k1]) (by norm_num [k1]) (by norm_num [k1]))
      have z6 : f k1 (-k3) = 0 := hcz _ _ (hnot _ (by norm_num [k1, k3]) (by norm_num [k1, k3])
        (by norm_num [k1, k3]) (by norm_num [k1, k3]) (by norm_num [k1, k3]) (by norm_num [k1, k3]))
      rw [z1, z2, z4, z6]; ring
    have hrow_k2 : ([k1, k2, k3, -k1, -k2, -k3].map fun l => f k2 l).sum =
        f k2 k3 + f k2 (-k1) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have z1 : f k2 k1 = 0 := hcz _ _ (hnot _ (by norm_num [k1, k2]) (by norm_num [k1, k2])
        (by norm_num [k1, k2]) (by norm_num [k1, k2]) (by norm_num [k1, k2]) (by norm_num [k1, k2]))
      have z2 : f k2 k2 = 0 := hcz _ _ (hnot _ (by norm_num [k2]) (by norm_num [k2])
        (by norm_num [k2]) (by norm_num [k2]) (by norm_num [k2]) (by norm_num [k2]))
      have z5 : f k2 (-k2) = 0 := hcz _ _ (hnot _ (by norm_num [k2]) (by norm_num [k2])
        (by norm_num [k2]) (by norm_num [k2]) (by norm_num [k2]) (by norm_num [k2]))
      have z6 : f k2 (-k3) = 0 := hcz _ _ (hnot _ (by norm_num [k2, k3]) (by norm_num [k2, k3])
        (by norm_num [k2, k3]) (by norm_num [k2, k3]) (by norm_num [k2, k3]) (by norm_num [k2, k3]))
      rw [z1, z2, z5, z6]; ring
    have hrow_k3 : ([k1, k2, k3, -k1, -k2, -k3].map fun l => f k3 l).sum =
        f k3 k1 + f k3 k2 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have z3 : f k3 k3 = 0 := hcz _ _ (hnot _ (by norm_num [k3]) (by norm_num [k3])
        (by norm_num [k3]) (by norm_num [k3]) (by norm_num [k3]) (by norm_num [k3]))
      have z4 : f k3 (-k1) = 0 := hcz _ _ (hnot _ (by norm_num [k1, k3]) (by norm_num [k1, k3])
        (by norm_num [k1, k3]) (by norm_num [k1, k3]) (by norm_num [k1, k3]) (by norm_num [k1, k3]))
      have z5 : f k3 (-k2) = 0 := hcz _ _ (hnot _ (by norm_num [k2, k3]) (by norm_num [k2, k3])
        (by norm_num [k2, k3]) (by norm_num [k2, k3]) (by norm_num [k2, k3]) (by norm_num [k2, k3]))
      have z6 : f k3 (-k3) = 0 := hcz _ _ (hnot _ (by norm_num [k3]) (by norm_num [k3])
        (by norm_num [k3]) (by norm_num [k3]) (by norm_num [k3]) (by norm_num [k3]))
      rw [z3, z4, z5, z6]; ring
    have hrow_nk1 : ([k1, k2, k3, -k1, -k2, -k3].map fun l => f (-k1) l).sum =
        f (-k1) k2 + f (-k1) (-k3) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have z1 : f (-k1) k1 = 0 := hcz _ _ (hnot _ (by norm_num [k1]) (by norm_num [k1])
        (by norm_num [k1]) (by norm_num [k1]) (by norm_num [k1]) (by norm_num [k1]))
      have z3 : f (-k1) k3 = 0 := hcz _ _ (hnot _ (by norm_num [k1, k3]) (by norm_num [k1, k3])
        (by norm_num [k1, k3]) (by norm_num [k1, k3]) (by norm_num [k1, k3]) (by norm_num [k1, k3]))
      have z4 : f (-k1) (-k1) = 0 := hcz _ _ (hnot _ (by norm_num [k1]) (by norm_num [k1])
        (by norm_num [k1]) (by norm_num [k1]) (by norm_num [k1]) (by norm_num [k1]))
      have z5 : f (-k1) (-k2) = 0 := hcz _ _ (hnot _ (by norm_num [k1, k2]) (by norm_num [k1, k2])
        (by norm_num [k1, k2]) (by norm_num [k1, k2]) (by norm_num [k1, k2]) (by norm_num [k1, k2]))
      rw [z1, z3, z4, z5]; ring
    have hrow_nk2 : ([k1, k2, k3, -k1, -k2, -k3].map fun l => f (-k2) l).sum =
        f (-k2) k1 + f (-k2) (-k3) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have z2 : f (-k2) k2 = 0 := hcz _ _ (hnot _ (by norm_num [k2]) (by norm_num [k2])
        (by norm_num [k2]) (by norm_num [k2]) (by norm_num [k2]) (by norm_num [k2]))
      have z3 : f (-k2) k3 = 0 := hcz _ _ (hnot _ (by norm_num [k2, k3]) (by norm_num [k2, k3])
        (by norm_num [k2, k3]) (by norm_num [k2, k3]) (by norm_num [k2, k3]) (by norm_num [k2, k3]))
      have z4 : f (-k2) (-k1) = 0 := hcz _ _ (hnot _ (by norm_num [k1, k2]) (by norm_num [k1, k2])
        (by norm_num [k1, k2]) (by norm_num [k1, k2]) (by norm_num [k1, k2]) (by norm_num [k1, k2]))
      have z5 : f (-k2) (-k2) = 0 := hcz _ _ (hnot _ (by norm_num [k2]) (by norm_num [k2])
        (by norm_num [k2]) (by norm_num [k2]) (by norm_num [k2]) (by norm_num [k2]))
      rw [z2, z3, z4, z5]; ring
    have hrow_nk3 : ([k1, k2, k3, -k1, -k2, -k3].map fun l => f (-k3) l).sum =
        f (-k3) (-k1) + f (-k3) (-k2) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have z1 : f (-k3) k1 = 0 := hcz _ _ (hnot _ (by norm_num [k1, k3]) (by norm_num [k1, k3])
        (by norm_num [k1, k3]) (by norm_num [k1, k3]) (by norm_num [k1, k3]) (by norm_num [k1, k3]))
      have z2 : f (-k3) k2 = 0 := hcz _ _ (hnot _ (by norm_num [k2, k3]) (by norm_num [k2, k3])
        (by norm_num [k2, k3]) (by norm_num [k2, k3]) (by norm_num [k2, k3]) (by norm_num [k2, k3]))
      have z3 : f (-k3) k3 = 0 := hcz _ _ (hnot _ (by norm_num [k3]) (by norm_num [k3])
        (by norm_num [k3]) (by norm_num [k3]) (by norm_num [k3]) (by norm_num [k3]))
      have z6 : f (-k3) (-k3) = 0 := hcz _ _ (hnot _ (by norm_num [k3]) (by norm_num [k3])
        (by norm_num [k3]) (by norm_num [k3]) (by norm_num [k3]) (by norm_num [k3]))
      rw [z1, z2, z3, z6]; ring
    let rowSum : (Fin 3 → ℤ) → ℂ := fun k =>
      ([k1, k2, k3, -k1, -k2, -k3].map fun l => f k l).sum
    have houter :
        (([k1, k2, k3, -k1, -k2, -k3].map fun k =>
          ([k1, k2, k3, -k1, -k2, -k3].map fun l => f k l).sum).sum) =
        rowSum k1 + rowSum k2 + rowSum k3 + rowSum (-k1) + rowSum (-k2) + rowSum (-k3) := by
      change ([k1, k2, k3, -k1, -k2, -k3].map rowSum).sum = _
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring
    rw [houter]
    dsimp only [rowSum]
    rw [hrow_k1, hrow_k2, hrow_k3, hrow_nk1, hrow_nk2, hrow_nk3]
    simp only [f, h_diff_in.1, h_diff_in.2.1, h_diff_in.2.2.1, h_diff_in.2.2.2.1,
      h_diff_in.2.2.2.2.1, h_diff_in.2.2.2.2.2.1, h_diff_in.2.2.2.2.2.2.1,
      h_diff_in.2.2.2.2.2.2.2.1, h_diff_in.2.2.2.2.2.2.2.2.1,
      h_diff_in.2.2.2.2.2.2.2.2.2.1, h_diff_in.2.2.2.2.2.2.2.2.2.2.1,
      h_diff_in.2.2.2.2.2.2.2.2.2.2.2]
    simp only [cMode, crossZ, kDotZ, cvecHermInner, hu1, hun1, hu2, hun2, hu3, hun3]
    simp [k1, k2, k3, Fin.sum_univ_three]
    norm_num
  have hhel : trilinearForm S u u (curlMode u) = 0 := by
    have hS_sym : ∀ k ∈ S, -k ∈ S := by
      intro k hk
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hS_supp : ∀ k, k ∉ S → u k = 0 := by
      intro k hk
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [u, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2]
    exact inviscid_helicity_trilinear_vanishes S hS_sym hherm hS_supp
  have hstretch : (trilinearForm S (curlMode u) u (curlMode u)).re = 16 * Real.pi ^ 3 := by
    rw [hfactor]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hfin_re]
    ring
  refine ⟨hherm, hsol, heng, hhel, hstretch, ?_⟩
  rw [hstretch]
  positivity

/-! ## H3b: Viscous Helicity Non-Monotonicity on Beltrami Superposition -/

/-- Counterexample to viscous helicity monotonicity: explicit 4-mode Hermitian solenoidal
superposition `u(t)` on `S = {±k_1, ±k_2}` of opposite-helicity Beltrami eigenmodes
(`k_1 = (1, 0, 0)` with `+2*pi` helicity eigenvalue and `k_2 = (2, 0, 0)` with `-4*pi`
helicity eigenvalue) with heat-decay amplitudes `3 * exp(-4 * pi^2 * nu * t)` and
`2 * exp(-16 * pi^2 * nu * t)`. Every pairwise nonlinear convection term vanishes identically
in `Z^3` so `u(t)` is an exact viscous Navier-Stokes heat-decay solution, yet its Fourier
helicity `H(t) = Re sum_{k in S} <u_k(t), (curl u)_k(t)>` satisfies `H(0) > 0` and
`H'(0) = 1472 * pi^3 * nu > 0` strictly under viscosity `nu > 0`. -/
theorem viscous_helicity_increases_on_beltrami_superposition {nu : ℝ} (hnu : 0 < nu) :
    let k1 : Fin 3 → ℤ := ![1, 0, 0]
    let k2 : Fin 3 → ℤ := ![2, 0, 0]
    let S : Finset (Fin 3 → ℤ) := {k1, -k1, k2, -k2}
    let ePlus : Fin 3 → ℂ := ![0, 1, Complex.I]
    let eMinus : Fin 3 → ℂ := ![0, 1, -Complex.I]
    let a : ℝ → ℂ := fun t => ((3 * Real.exp (-4 * Real.pi ^ 2 * nu * t) : ℝ) : ℂ)
    let b : ℝ → ℂ := fun t => ((2 * Real.exp (-16 * Real.pi ^ 2 * nu * t) : ℝ) : ℂ)
    let u : ℝ → (Fin 3 → ℤ) → (Fin 3 → ℂ) := fun t k =>
      if k = k1 then fun i => a t * ePlus i
      else if k = -k1 then fun i => a t * star (ePlus i)
      else if k = k2 then fun i => b t * eMinus i
      else if k = -k2 then fun i => b t * star (eMinus i)
      else 0
    let H : ℝ → ℝ := fun t => (∑ k ∈ S, cvecHermInner (u t k) (curlMode (u t) k)).re
    (∀ t, IsHermitian (u t)) ∧
      (∀ t, IsSolenoidal (u t)) ∧
      (∀ t k l i, kDotZ l (u t (k - l)) * u t l i = 0) ∧
      (∀ t, H t = 8 * Real.pi * (9 * Real.exp (-8 * Real.pi ^ 2 * nu * t) -
        8 * Real.exp (-32 * Real.pi ^ 2 * nu * t))) ∧
      (∀ i, ((2 * Real.pi : ℝ) : ℂ) * Complex.I * crossZ k1 ePlus i =
        ((2 * Real.pi : ℝ) : ℂ) * ePlus i) ∧
      (∀ i, ((2 * Real.pi : ℝ) : ℂ) * Complex.I * crossZ k2 eMinus i =
        -((4 * Real.pi : ℝ) : ℂ) * eMinus i) ∧
      0 < H 0 ∧
      HasDerivAt H (1472 * Real.pi ^ 3 * nu) 0 ∧
      0 < 1472 * Real.pi ^ 3 * nu ∧
      ∃ t > 0, H 0 < H t := by
  intro k1 k2 S ePlus eMinus a b u H
  have hne : k1 ≠ -k1 ∧ k1 ≠ k2 ∧ k1 ≠ -k2 ∧ -k1 ≠ k2 ∧ -k1 ≠ -k2 ∧ k2 ≠ -k2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro h; have h0 := congrFun h 0; simp [k1, k2] at h0)
  have hu_k1 : ∀ t, u t k1 = fun i => a t * ePlus i := fun t => by simp [u]
  have hu_nk1 : ∀ t, u t (-k1) = fun i => a t * star (ePlus i) := fun t => by
    simp [u, hne.1.symm]
  have hu_k2 : ∀ t, u t k2 = fun i => b t * eMinus i := fun t => by
    simp [u, hne.2.1.symm, hne.2.2.2.1.symm]
  have hu_nk2 : ∀ t, u t (-k2) = fun i => b t * star (eMinus i) := fun t => by
    simp [u, hne.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]
  have hstar_a : ∀ t, star (a t) = a t := fun t => by
    dsimp only [a]; rw [Complex.star_def, Complex.conj_ofReal]
  have hstar_b : ∀ t, star (b t) = b t := fun t => by
    dsimp only [b]; rw [Complex.star_def, Complex.conj_ofReal]
  have hherm : ∀ t, IsHermitian (u t) := by
    intro t k i
    by_cases h1 : k = k1
    · subst h1; rw [hu_k1, hu_nk1]; simp [star_mul, hstar_a, mul_comm]
    · by_cases h2 : k = -k1
      · subst h2; rw [neg_neg, hu_k1, hu_nk1]; simp [star_mul, hstar_a, mul_comm]
      · by_cases h3 : k = k2
        · subst h3; rw [hu_k2, hu_nk2]; simp [star_mul, hstar_b, mul_comm]
        · by_cases h4 : k = -k2
          · subst h4; rw [neg_neg, hu_k2, hu_nk2]; simp [star_mul, hstar_b, mul_comm]
          · have hm1 : -k ≠ k1 := fun h => h2 (by rw [← neg_neg k, h])
            have hm2 : -k ≠ -k1 := fun h => h1 (neg_inj.mp h)
            have hm3 : -k ≠ k2 := fun h => h4 (by rw [← neg_neg k, h])
            have hm4 : -k ≠ -k2 := fun h => h3 (neg_inj.mp h)
            simp [u, h1, h2, h3, h4, hm1, hm2, hm3, hm4]
  have hu0 : ∀ t k, u t k 0 = 0 := by
    intro t k
    by_cases h1 : k = k1
    · subst h1; simp [hu_k1, ePlus]
    · by_cases h2 : k = -k1
      · subst h2; simp [hu_nk1, ePlus]
      · by_cases h3 : k = k2
        · subst h3; simp [hu_k2, eMinus]
        · by_cases h4 : k = -k2
          · subst h4; simp [hu_nk2, eMinus]
          · simp [u, h1, h2, h3, h4]
  have hsol : ∀ t, IsSolenoidal (u t) := by
    intro t k
    by_cases h1 : k = k1
    · subst h1; simp [kDotZ, k1, hu0, Fin.sum_univ_three]
    · by_cases h2 : k = -k1
      · subst h2; simp [kDotZ, k1, hu0, Fin.sum_univ_three]
      · by_cases h3 : k = k2
        · subst h3; simp [kDotZ, k2, hu0, Fin.sum_univ_three]
        · by_cases h4 : k = -k2
          · subst h4; simp [kDotZ, k2, hu0, Fin.sum_univ_three]
          · simp [kDotZ, u, h1, h2, h3, h4]
  have hconv : ∀ t k l i, kDotZ l (u t (k - l)) * u t l i = 0 := by
    intro t k l i
    by_cases h1 : l = k1
    · subst h1
      have hdot : kDotZ k1 (u t (k - k1)) = 0 := by
        simp [kDotZ, k1, hu0, Fin.sum_univ_three]
      rw [hdot, zero_mul]
    · by_cases h2 : l = -k1
      · subst h2
        have hdot : kDotZ (-k1) (u t (k - -k1)) = 0 := by
          simp [kDotZ, k1, hu0, Fin.sum_univ_three]
        rw [hdot, zero_mul]
      · by_cases h3 : l = k2
        · subst h3
          have hdot : kDotZ k2 (u t (k - k2)) = 0 := by
            simp [kDotZ, k2, hu0, Fin.sum_univ_three]
          rw [hdot, zero_mul]
        · by_cases h4 : l = -k2
          · subst h4
            have hdot : kDotZ (-k2) (u t (k - -k2)) = 0 := by
              simp [kDotZ, k2, hu0, Fin.sum_univ_three]
            rw [hdot, zero_mul]
          · simp [u, h1, h2, h3, h4]
  have heig1 : ∀ i, ((2 * Real.pi : ℝ) : ℂ) * Complex.I * crossZ k1 ePlus i =
      ((2 * Real.pi : ℝ) : ℂ) * ePlus i := by
    intro i
    fin_cases i
    · simp [crossZ, k1, ePlus]
    · simp [crossZ, k1, ePlus]
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(2 * (Real.pi : ℂ))) * this
    · simp [crossZ, k1, ePlus]
  have heig2 : ∀ i, ((2 * Real.pi : ℝ) : ℂ) * Complex.I * crossZ k2 eMinus i =
      -((4 * Real.pi : ℝ) : ℂ) * eMinus i := by
    intro i
    fin_cases i
    · simp [crossZ, k2, eMinus]
    · simp [crossZ, k2, eMinus]
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (4 * (Real.pi : ℂ)) * this
    · simp [crossZ, k2, eMinus]; ring
  let Hform : ℝ → ℝ := fun t =>
    8 * Real.pi * (9 * Real.exp (-8 * Real.pi ^ 2 * nu * t) -
      8 * Real.exp (-32 * Real.pi ^ 2 * nu * t))
  have hH_eq : ∀ t, H t = Hform t := by
    intro t
    dsimp only [H, Hform]
    have hsum4 :
        (∑ k ∈ S, cvecHermInner (u t k) (curlMode (u t) k)) =
        cvecHermInner (u t k1) (curlMode (u t) k1) +
        cvecHermInner (u t (-k1)) (curlMode (u t) (-k1)) +
        cvecHermInner (u t k2) (curlMode (u t) k2) +
        cvecHermInner (u t (-k2)) (curlMode (u t) (-k2)) := by
      simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
        hne.2.2.2.2.2, or_self, not_false_eq_true]
      ring
    rw [hsum4]
    have hterm1 : cvecHermInner (u t k1) (curlMode (u t) k1) =
        ((4 * Real.pi : ℝ) : ℂ) * (a t) ^ 2 := by
      simp only [cvecHermInner, curlMode, crossZ, hu_k1, k1, ePlus, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp [star_mul, hstar_a]
      linear_combination -(4 * (Real.pi : ℂ) * (a t) ^ 2) * Complex.I_sq
    have hterm_n1 : cvecHermInner (u t (-k1)) (curlMode (u t) (-k1)) =
        ((4 * Real.pi : ℝ) : ℂ) * (a t) ^ 2 := by
      simp only [cvecHermInner, curlMode, crossZ, hu_nk1, k1, ePlus, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp [star_mul, hstar_a]
      linear_combination -(4 * (Real.pi : ℂ) * (a t) ^ 2) * Complex.I_sq
    have hterm2 : cvecHermInner (u t k2) (curlMode (u t) k2) =
        -((8 * Real.pi : ℝ) : ℂ) * (b t) ^ 2 := by
      simp only [cvecHermInner, curlMode, crossZ, hu_k2, k2, eMinus, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp [star_mul, hstar_b]
      linear_combination (8 * (Real.pi : ℂ) * (b t) ^ 2) * Complex.I_sq
    have hterm_n2 : cvecHermInner (u t (-k2)) (curlMode (u t) (-k2)) =
        -((8 * Real.pi : ℝ) : ℂ) * (b t) ^ 2 := by
      simp only [cvecHermInner, curlMode, crossZ, hu_nk2, k2, eMinus, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp [star_mul, hstar_b]
      linear_combination (8 * (Real.pi : ℂ) * (b t) ^ 2) * Complex.I_sq
    rw [hterm1, hterm_n1, hterm2, hterm_n2]
    have ha_sq : (a t) ^ 2 = ((9 * Real.exp (-8 * Real.pi ^ 2 * nu * t) : ℝ) : ℂ) := by
      dsimp only [a]
      rw [← Complex.ofReal_pow]
      congr 1
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * (-4 * Real.pi ^ 2 * nu * t) = -8 * Real.pi ^ 2 * nu * t := by
        push_cast; ring
      rw [hexp]; norm_num
    have hb_sq : (b t) ^ 2 = ((4 * Real.exp (-32 * Real.pi ^ 2 * nu * t) : ℝ) : ℂ) := by
      dsimp only [b]
      rw [← Complex.ofReal_pow]
      congr 1
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * (-16 * Real.pi ^ 2 * nu * t) = -32 * Real.pi ^ 2 * nu * t := by
        push_cast; ring
      rw [hexp]; norm_num
    rw [ha_sq, hb_sq]
    norm_cast
    ring
  have hH_fun : H = Hform := funext hH_eq
  rw [hH_fun]
  have hH0 : 0 < Hform 0 := by
    dsimp only [Hform]
    simp only [mul_zero, Real.exp_zero]
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  have hderiv : HasDerivAt Hform (1472 * Real.pi ^ 3 * nu) 0 := by
    have h1 : HasDerivAt (fun t => Real.exp (-8 * Real.pi ^ 2 * nu * t))
        (-8 * Real.pi ^ 2 * nu) 0 := by
      have hlin : HasDerivAt (fun t => -(8 * Real.pi ^ 2 * nu * t)) (-(8 * Real.pi ^ 2 * nu)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (8 * Real.pi ^ 2 * nu)).fun_neg
      have hexp := hlin.exp
      have hfun : (fun t => Real.exp (-(8 * Real.pi ^ 2 * nu * t))) =
          (fun t => Real.exp (-8 * Real.pi ^ 2 * nu * t)) := by
        ext t; congr 1; ring
      rw [hfun] at hexp
      simpa using hexp
    have h2 : HasDerivAt (fun t => Real.exp (-32 * Real.pi ^ 2 * nu * t))
        (-32 * Real.pi ^ 2 * nu) 0 := by
      have hlin : HasDerivAt (fun t => -(32 * Real.pi ^ 2 * nu * t)) (-(32 * Real.pi ^ 2 * nu)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (32 * Real.pi ^ 2 * nu)).fun_neg
      have hexp := hlin.exp
      have hfun : (fun t => Real.exp (-(32 * Real.pi ^ 2 * nu * t))) =
          (fun t => Real.exp (-32 * Real.pi ^ 2 * nu * t)) := by
        ext t; congr 1; ring
      rw [hfun] at hexp
      simpa using hexp
    have hcomb := ((h1.const_mul 9).fun_sub (h2.const_mul 8)).const_mul (8 * Real.pi)
    refine hcomb.congr_deriv ?_
    ring
  have hd_pos : 0 < 1472 * Real.pi ^ 3 * nu := by positivity
  have hinc : ∃ t > 0, Hform 0 < Hform t := by
    have htend := hderiv.tendsto_slope_zero_right
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds (1472 * Real.pi ^ 3 * nu) := Ioi_mem_nhds hd_pos
    have hev := htend.eventually hmem
    rw [Filter.eventually_iff_exists_mem] at hev
    obtain ⟨U, hU, hU_pos⟩ := hev
    obtain ⟨delta, hdelta_pos, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let t : ℝ := delta / 2
    have ht_pos : 0 < t := by positivity
    have ht_mem : t ∈ Metric.ball (0 : ℝ) delta ∩ Set.Ioi 0 := by
      refine ⟨?_, ht_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      dsimp only [t]; linarith
    refine ⟨t, ht_pos, ?_⟩
    have hslope : 0 < t⁻¹ • (Hform (0 + t) - Hform 0) := hU_pos t (hsub ht_mem)
    rw [zero_add, smul_eq_mul] at hslope
    have hmul := mul_pos ht_pos hslope
    have hcancel : t * (t⁻¹ * (Hform t - Hform 0)) = Hform t - Hform 0 := by
      field_simp [ne_of_gt ht_pos]
    linarith
  exact ⟨hherm, hsol, hconv, fun _ => rfl, heig1, heig2, hH0, hderiv, hd_pos, hinc⟩

/-! ## H4: Continuous Relative-Energy Gronwall Uniqueness vs. Scalar Delayed-Injection Example -/

/-- Scalar integral Gronwall bound and uniqueness for continuous relative energy:
if a continuous nonnegative function `R : R -> R` satisfies
`R(t) <= R(0) + int_0^t 2 * C(s) * R(s) ds` for a continuous rate `C >= 0` on `[0, T]`, then
`R(t) <= R(0) * exp(2 * int_0^t C(s) ds)` on `[0, T]`; in particular `R(0) = 0` forces `R(t) = 0`
identically on `[0, T]` (general Leray-Hopf weak-strong uniqueness replaces continuity with
almost-everywhere integrability). -/
theorem continuous_relative_energy_gronwall_uniqueness {R C : ℝ → ℝ} {T : ℝ}
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hC_cont : ContinuousOn C (Set.Icc 0 T))
    (hR_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ R t)
    (hC_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C t)
    (hineq : ∀ t ∈ Set.Icc 0 T, R t ≤ R 0 + ∫ s in (0 : ℝ)..t, 2 * C s * R s) :
    (∀ t ∈ Set.Icc 0 T, R t ≤ R 0 * Real.exp (∫ s in (0 : ℝ)..t, 2 * C s)) ∧
      (R 0 = 0 → ∀ t ∈ Set.Icc 0 T, R t = 0) := by
  have hmain : ∀ t ∈ Set.Icc 0 T, R t ≤ R 0 * Real.exp (∫ s in (0 : ℝ)..t, 2 * C s) := by
    intro t ht
    -- Define the `C^1` envelope `F(x) = R 0 + int_0^x 2 * C(s) * R(s) ds` and
    -- `Phi(x) = int_0^x 2 * C(s) ds`; show `x -> F(x) * exp(-Phi(x))` is antitone on `[0, T]`!
    let clamp : ℝ → ℝ := fun s => max 0 (min T s)
    have hT0 : 0 ≤ T := le_trans ht.1 ht.2
    have hclamp_mem : ∀ s, clamp s ∈ Set.Icc 0 T := fun s =>
      ⟨le_max_left _ _, max_le hT0 (min_le_left _ _)⟩
    have hclamp_id : ∀ s ∈ Set.Icc 0 T, clamp s = s := fun s hs => by
      dsimp only [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    let Rext : ℝ → ℝ := fun s => R (clamp s)
    let Cext : ℝ → ℝ := fun s => C (clamp s)
    have hRext : Continuous Rext := hR_cont.comp_continuous hclamp_cont hclamp_mem
    have hCext : Continuous Cext := hC_cont.comp_continuous hclamp_cont hclamp_mem
    let F : ℝ → ℝ := fun x => R 0 + ∫ s in (0 : ℝ)..x, 2 * Cext s * Rext s
    let Phi : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, 2 * Cext s
    let G : ℝ → ℝ := fun x => F x * Real.exp (-Phi x)
    have hF_deriv : ∀ x, HasDerivAt F (2 * Cext x * Rext x) x := by
      intro x
      have hcr : Continuous (fun s => 2 * Cext s * Rext s) :=
        (continuous_const.mul hCext).mul hRext
      have hi := intervalIntegral.integral_hasDerivAt_right (hcr.intervalIntegrable 0 x)
        (hcr.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hcr.continuousAt
      have hadd := (hasDerivAt_const x (R 0)).fun_add hi
      simpa [F] using hadd
    have hPhi_deriv : ∀ x, HasDerivAt Phi (2 * Cext x) x := by
      intro x
      have hc : Continuous (fun s => 2 * Cext s) := continuous_const.mul hCext
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
        (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hc.continuousAt
    have hG_deriv : ∀ x, HasDerivAt G ((2 * Cext x * (Rext x - F x)) * Real.exp (-Phi x)) x := by
      intro x
      have hexp : HasDerivAt (fun s => Real.exp (-Phi s))
          (Real.exp (-Phi x) * (-(2 * Cext x))) x := (hPhi_deriv x).fun_neg.exp
      have hmul := (hF_deriv x).fun_mul hexp
      refine hmul.congr_deriv ?_
      ring
    have hF_eq : ∀ x ∈ Set.Icc 0 T, F x = R 0 + ∫ s in (0 : ℝ)..x, 2 * C s * R s := by
      intro x hx
      dsimp only [F]; congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hx.1] at hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 hx.2⟩
      dsimp only [Rext, Cext]; rw [hclamp_id s hsT]
    have hPhi_eq : ∀ x ∈ Set.Icc 0 T, Phi x = ∫ s in (0 : ℝ)..x, 2 * C s := by
      intro x hx
      dsimp only [Phi]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hx.1] at hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 hx.2⟩
      dsimp only [Cext]; rw [hclamp_id s hsT]
    have hG_anti : AntitoneOn G (Set.Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun x _ => (hG_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hG_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hG_deriv x).deriv]
          have hxT : x ∈ Set.Icc 0 T := interior_subset hx
          have hCx : 0 ≤ Cext x := by
            dsimp only [Cext]; rw [hclamp_id x hxT]; exact hC_nn x hxT
          have hRx_le : Rext x ≤ F x := by
            dsimp only [Rext]; rw [hclamp_id x hxT, hF_eq x hxT]
            exact hineq x hxT
          have hexp_nn : 0 ≤ Real.exp (-Phi x) := le_of_lt (Real.exp_pos _)
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hRx_le)) hexp_nn)
    have hGt_le : G t ≤ G 0 := hG_anti ⟨le_rfl, hT0⟩ ht ht.1
    have hG0 : G 0 = R 0 := by simp [G, F, Phi]
    rw [hG0] at hGt_le
    have hFt : F t ≤ R 0 * Real.exp (Phi t) := by
      dsimp only [G] at hGt_le
      have hpos : 0 < Real.exp (Phi t) := Real.exp_pos (Phi t)
      have hmul := mul_le_mul_of_nonneg_right hGt_le (le_of_lt hpos)
      have hcancel : F t * Real.exp (-Phi t) * Real.exp (Phi t) = F t := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    rw [hF_eq t ht, hPhi_eq t ht] at hFt
    exact le_trans (hineq t ht) hFt
  refine ⟨hmain, fun hR0 t ht => ?_⟩
  have hle := hmain t ht
  rw [hR0, zero_mul] at hle
  exact le_antisymm hle (hR_nn t ht)

/-- Scalar relative-energy example illustrating why the Gronwall/energy inequality cannot be
dropped: the `C^1` delayed energy-injecting branch `R(t) = max(0, t - t_0)^2` vanishes identically
on `[0, t_0]` (`R(0) = 0`), solves the non-Lipschitz scalar ODE `R'(t) = 2 * sqrt(R(t))` alongside
the identically-zero branch `R_0(t) = 0`, yet becomes strictly positive (`(T - t_0)^2 > 0`) on
`(t_0, T]` and violates `R(t) <= R(0)`. -/
theorem scalar_relative_energy_delayed_injection_branch {t0 T : ℝ} (ht0 : 0 < t0) (hT : t0 < T) :
    let R : ℝ → ℝ := fun t => (max 0 (t - t0)) ^ 2
    (∀ t ∈ Set.Icc 0 t0, R t = 0) ∧
      (∀ t, 0 ≤ R t) ∧
      (∀ t, HasDerivAt R (2 * max 0 (t - t0)) t) ∧
      0 < R T ∧
      ¬ (∀ t ∈ Set.Icc 0 T, R t ≤ R 0) := by
  intro R
  have hzero : ∀ t ∈ Set.Icc 0 t0, R t = 0 := by
    intro t ht
    dsimp only [R]
    have hle : t - t0 ≤ 0 := by linarith [ht.2]
    rw [max_eq_left hle]
    norm_num
  have hnn : ∀ t, 0 ≤ R t := fun t => sq_nonneg _
  have hderiv : ∀ t, HasDerivAt R (2 * max 0 (t - t0)) t := by
    intro t
    by_cases hlt : t < t0
    · have hev : R =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        have hst : s < t0 := Set.mem_Iio.mp hs
        dsimp only [R]
        rw [max_eq_left (by linarith : s - t0 ≤ 0)]
        norm_num
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
      have hmax : max 0 (t - t0) = 0 := max_eq_left (by linarith)
      rw [hmax, mul_zero]
      exact h0.congr_of_eventuallyEq hev
    · by_cases hgt : t0 < t
      · have hev : R =ᶠ[nhds t] (fun s => (s - t0) ^ 2) := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs
          have hst : t0 < s := Set.mem_Ioi.mp hs
          dsimp only [R]
          rw [max_eq_right (by linarith : 0 ≤ s - t0)]
        have hlin : HasDerivAt (fun s => s - t0) 1 t := (hasDerivAt_id t).sub_const t0
        have hsq : HasDerivAt (fun s => (s - t0) ^ 2) (2 * (t - t0)) t := by
          simpa using hlin.fun_pow 2
        have hmax : max 0 (t - t0) = t - t0 := max_eq_right (by linarith)
        rw [hmax]
        exact hsq.congr_of_eventuallyEq hev
      · have heq : t = t0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst heq
        rw [sub_self, max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        dsimp only [R]
        simp only [sub_self, max_self, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
          smul_eq_mul, mul_zero, Real.norm_eq_abs, add_sub_cancel_left]
        have hle_abs : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
        have hsq_le : |(max 0 h) ^ 2| ≤ |h| ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (le_max_left 0 h) hle_abs 2
        have hch : |h| ^ 2 ≤ c * |h| := by
          have : |h| ≤ c := le_of_lt hh
          nlinarith [abs_nonneg h]
        linarith
  have hRT : 0 < R T := by
    dsimp only [R]
    rw [max_eq_right (by linarith : 0 ≤ T - t0)]
    exact sq_pos_of_pos (by linarith)
  have hnot : ¬ (∀ t ∈ Set.Icc 0 T, R t ≤ R 0) := by
    intro hall
    have h0 : R 0 = 0 := hzero 0 ⟨le_rfl, le_of_lt ht0⟩
    have hle := hall T ⟨le_of_lt (lt_trans ht0 hT), le_rfl⟩
    linarith
  exact ⟨hzero, hnn, hderiv, hRT, hnot⟩

/-! ## H5: Beale-Kato-Majda Continuation & 3D Enstrophy Ceiling vs. `p < 1` Sharpness -/

/-- Exact Beale-Kato-Majda differential enstrophy continuation: if `Z'(t) <= M(t) * Z(t)` on
`[0, T]` with continuous `M`, then `Z(t) <= Z(0) * exp(int_0^t M(s) ds)` for all `t in [0, T]`. -/
theorem bkm_vorticity_integral_controls_enstrophy {Z M : ℝ → ℝ} {T : ℝ}
    (hM_cont : ContinuousOn M (Set.Icc 0 T))
    (hZ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt Z (deriv Z t) t)
    (hZ_ineq : ∀ t ∈ Set.Icc 0 T, deriv Z t ≤ M t * Z t) :
    ∀ t ∈ Set.Icc 0 T, Z t ≤ Z 0 * Real.exp (∫ s in (0 : ℝ)..t, M s) := by
  intro t ht
  have hT0 : 0 ≤ T := le_trans ht.1 ht.2
  let clamp : ℝ → ℝ := fun s => max 0 (min T s)
  have hclamp_mem : ∀ s, clamp s ∈ Set.Icc 0 T := fun s =>
    ⟨le_max_left _ _, max_le hT0 (min_le_left _ _)⟩
  have hclamp_id : ∀ s ∈ Set.Icc 0 T, clamp s = s := fun s hs => by
    dsimp only [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let Mext : ℝ → ℝ := fun s => M (clamp s)
  have hMext : Continuous Mext :=
    hM_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  let Phi : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, Mext s
  let G : ℝ → ℝ := fun x => Z x * Real.exp (-Phi x)
  have hPhi_deriv : ∀ x, HasDerivAt Phi (Mext x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hMext.intervalIntegrable 0 x)
      (hMext.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hMext.continuousAt
  have hG_deriv : ∀ x ∈ Set.Icc 0 T,
      HasDerivAt G ((deriv Z x - Mext x * Z x) * Real.exp (-Phi x)) x := by
    intro x hx
    have hexp : HasDerivAt (fun s => Real.exp (-Phi s))
        (Real.exp (-Phi x) * (-Mext x)) x := (hPhi_deriv x).fun_neg.exp
    have hmul := (hZ_deriv x hx).fun_mul hexp
    refine hmul.congr_deriv ?_
    ring
  have hG_anti : AntitoneOn G (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun x hx => (hG_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hG_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hxT : x ∈ Set.Icc 0 T := interior_subset hx
        rw [(hG_deriv x hxT).deriv]
        have hMx : Mext x = M x := by dsimp only [Mext]; rw [hclamp_id x hxT]
        rw [hMx]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hZ_ineq x hxT))
          (le_of_lt (Real.exp_pos _)))
  have hGt : G t ≤ G 0 := hG_anti ⟨le_rfl, hT0⟩ ht ht.1
  have hG0 : G 0 = Z 0 := by simp [G, Phi]
  rw [hG0] at hGt
  have hPhi_t : Phi t = ∫ s in (0 : ℝ)..t, M s := by
    dsimp only [Phi]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    dsimp only [Mext]; rw [hclamp_id s ⟨hs.1, le_trans hs.2 ht.2⟩]
  dsimp only [G] at hGt
  have hpos : 0 < Real.exp (Phi t) := Real.exp_pos (Phi t)
  have hmul := mul_le_mul_of_nonneg_right hGt (le_of_lt hpos)
  have hcancel : Z t * Real.exp (-Phi t) * Real.exp (Phi t) = Z t := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hcancel, hPhi_t] at hmul
  exact hmul

/-- Half-open Beale-Kato-Majda enstrophy continuation up to a candidate singular time `T > 0`:
assuming `Z'(t) <= M(t) * Z(t)` only on `[0, T)` (with no regularity or continuity required at `T`)
and nonnegative integrable `M` on `[0, T]`, `Z` stays uniformly bounded on `[0, T)` by
`Z(0) * exp(int_0^T M(s) ds)`. -/
theorem bkm_vorticity_integral_controls_enstrophy_half_open {Z M : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T)
    (hZ0_nn : 0 ≤ Z 0)
    (hM_nn : ∀ t ∈ Set.Ico 0 T, 0 ≤ M t)
    (hM_cont : ContinuousOn M (Set.Ico 0 T))
    (hM_int : IntervalIntegrable M MeasureTheory.volume 0 T)
    (hZ_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivAt Z (deriv Z t) t)
    (hZ_ineq : ∀ t ∈ Set.Ico 0 T, deriv Z t ≤ M t * Z t) :
    ∀ t ∈ Set.Ico 0 T, Z t ≤ Z 0 * Real.exp (∫ s in (0 : ℝ)..T, M s) := by
  intro t ht
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ico 0 T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have h_closed := bkm_vorticity_integral_controls_enstrophy
    (hM_cont.mono hsub)
    (fun s hs => hZ_deriv s (hsub hs))
    (fun s hs => hZ_ineq s (hsub hs))
    t ⟨ht.1, le_rfl⟩
  have hInt_0t : IntervalIntegrable M MeasureTheory.volume 0 t :=
    hM_int.mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (le_of_lt hT)]
      exact fun s hs => ⟨hs.1, le_trans hs.2 (le_of_lt ht.2)⟩)
  have hInt_tT : IntervalIntegrable M MeasureTheory.volume t T :=
    hM_int.mono_set (by
      rw [Set.uIcc_of_le (le_of_lt ht.2), Set.uIcc_of_le (le_of_lt hT)]
      exact fun s hs => ⟨le_trans ht.1 hs.1, hs.2⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt_0t hInt_tT
  have htail_nn : 0 ≤ ∫ s in t..T, M s := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict (le_of_lt ht.2)
    change ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t T), 0 ≤ M s
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton T)] with s hs hmem
    have hs_lt : s < T := lt_of_le_of_ne hmem.2 hs
    exact hM_nn s ⟨le_trans ht.1 hmem.1, hs_lt⟩
  have hint_le : (∫ s in (0 : ℝ)..t, M s) ≤ ∫ s in (0 : ℝ)..T, M s := by linarith
  have hexp_le : Real.exp (∫ s in (0 : ℝ)..t, M s) ≤ Real.exp (∫ s in (0 : ℝ)..T, M s) :=
    Real.exp_le_exp.mpr hint_le
  exact le_trans h_closed (mul_le_mul_of_nonneg_left hexp_le hZ0_nn)

/-- Scalar cubic enstrophy comparison and blowup example:
(1) Small-data finite-interval trapping (giving an a priori continuation bound on ANY finite
interval `[0, T]` once a PDE supplies the differential inequality): if
`Z'(t) <= C * Z(t)^3 - d * Z(t)` on `[0, T]` with `0 <= Z` on `[0, T]`, `C > 0`, `d > 0`, and
`C * Z(0)^2 < d`, then `Z(t) <= Z(0) * exp(-(d - C * Z(0)^2) * t)` for all `t in [0, T]`;
(2) Scalar cubic ODE blowup example (`d = 0`): the exact equality solution
`Z(t) = Z0 / sqrt(1 - 2 * C * Z0^2 * t)` solves `Z' = C * Z^3` on `[0, T_*)` and diverges to
`+infinity` as `t -> T_* = 1 / (2 * C * Z0^2)`. -/
theorem scalar_cubic_small_data_trapping_and_ode_blowup :
    (∀ {Z : ℝ → ℝ} {C d T : ℝ}, 0 < C → 0 < d → 0 ≤ T →
      (∀ t ∈ Set.Icc 0 T, 0 ≤ Z t) →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt Z (deriv Z t) t) →
      (∀ t ∈ Set.Icc 0 T, deriv Z t ≤ C * (Z t) ^ 3 - d * Z t) →
      C * (Z 0) ^ 2 < d →
      ∀ t ∈ Set.Icc 0 T, Z t ≤ Z 0 * Real.exp (-(d - C * (Z 0) ^ 2) * t)) ∧
    (∀ {C Z0 : ℝ}, 0 < C → 0 < Z0 →
      let Tstar : ℝ := 1 / (2 * C * Z0 ^ 2)
      let Z : ℝ → ℝ := fun t => Z0 / Real.sqrt (1 - 2 * C * Z0 ^ 2 * t)
      0 < Tstar ∧
        Z 0 = Z0 ∧
        (∀ t ∈ Set.Ico 0 Tstar, HasDerivAt Z (C * (Z t) ^ 3) t) ∧
        ∀ M : ℝ, ∃ t ∈ Set.Ico 0 Tstar, M < Z t) := by
  constructor
  · intro Z C d T hC hd hT hZ_nn hZ_deriv hZ_ineq hsmall
    -- Step 1: First-contact trapping `Z t <= Z 0` for all `t in [0, T]`
    -- Choose `eps > 0` small enough that `C * (Z 0 + eps)^2 < d`, show `Z t < Z 0 + eps` on `[0, T]`
    have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have htrap : ∀ t ∈ Set.Icc 0 T, Z t ≤ Z 0 := by
      have h_eps : ∀ eps : ℝ, 0 < eps → C * (Z 0 + eps) ^ 2 < d →
          ∀ t ∈ Set.Icc 0 T, Z t < Z 0 + eps := by
        intro eps heps hceps t ht
        by_contra hnot
        push Not at hnot
        let S : Set ℝ := {s ∈ Set.Icc 0 t | Z 0 + eps ≤ Z s}
        have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩
        have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
        let t1 := sInf S
        have hS_closed : IsClosed S := by
          have hZ_cont : ContinuousOn Z (Set.Icc 0 t) :=
            fun s hs => (hZ_deriv s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt
          exact hZ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        have ht1_mem : t1 ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
        have ht1_T : t1 ∈ Set.Icc 0 T := ⟨ht1_mem.1.1, le_trans ht1_mem.1.2 ht.2⟩
        have ht1_pos : 0 < t1 := by
          rcases eq_or_lt_of_le ht1_mem.1.1 with h0 | hp
          · exfalso; have := ht1_mem.2; rw [← h0] at this; linarith
          · exact hp
        have ht1_eq : Z t1 = Z 0 + eps := by
          apply le_antisymm _ ht1_mem.2
          by_contra hgt
          push Not at hgt
          have hcont_at : ContinuousAt Z t1 := (hZ_deriv t1 ht1_T).continuousAt
          have hev := hcont_at.eventually (Ioi_mem_nhds hgt)
          rw [Metric.eventually_nhds_iff] at hev
          obtain ⟨r, hr_pos, hr⟩ := hev
          let s := max 0 (t1 - r / 2)
          have hs_lt : s < t1 := max_lt ht1_pos (by linarith)
          have hs_dist : dist s t1 < r := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
            have : t1 - r / 2 ≤ s := le_max_right _ _
            linarith
          have hs_mem : s ∈ S := ⟨⟨le_max_left _ _, le_trans (le_of_lt hs_lt) ht1_mem.1.2⟩,
            le_of_lt (hr hs_dist)⟩
          have hle := csInf_le hS_bdd hs_mem
          linarith
        -- At `t1 > 0`, `deriv Z t1 <= Z t1 * (C * Z t1^2 - d) < 0`, so `Z s > Z t1` for `s < t1` near `t1`!
        have hderiv_neg : deriv Z t1 < 0 := by
          have h1 := hZ_ineq t1 ht1_T
          rw [ht1_eq] at h1
          have hpos_val : 0 < Z 0 + eps := by linarith [hZ_nn 0 h0T]
          have hfac : C * (Z 0 + eps) ^ 3 - d * (Z 0 + eps) =
              (Z 0 + eps) * (C * (Z 0 + eps) ^ 2 - d) := by ring
          nlinarith
        have hslope := (hZ_deriv t1 ht1_T).tendsto_slope_zero_left
        have hev := hslope.eventually (Iio_mem_nhds hderiv_neg)
        rw [Filter.eventually_iff_exists_mem] at hev
        obtain ⟨U, hU, hU_neg⟩ := hev
        obtain ⟨delta, hdelta_pos, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
        let h := -(min (delta / 2) (t1 / 2))
        have hh_neg : h < 0 := by
          have : 0 < min (delta / 2) (t1 / 2) := lt_min (by positivity) (by positivity)
          dsimp only [h]; linarith
        have hh_mem : h ∈ Metric.ball (0 : ℝ) delta ∩ Set.Iio 0 := by
          refine ⟨?_, hh_neg⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hh_neg]
          have : min (delta / 2) (t1 / 2) ≤ delta / 2 := min_le_left _ _
          dsimp only [h]; linarith
        have hsl : h⁻¹ • (Z (t1 + h) - Z t1) < 0 := hU_neg h (hsub hh_mem)
        rw [smul_eq_mul] at hsl
        have hZ_gt : Z t1 < Z (t1 + h) := by
          have hmul : 0 < h * (h⁻¹ * (Z (t1 + h) - Z t1)) :=
            mul_pos_of_neg_of_neg hh_neg hsl
          have hcan : h * (h⁻¹ * (Z (t1 + h) - Z t1)) = Z (t1 + h) - Z t1 := by
            field_simp [ne_of_lt hh_neg]
          linarith
        have hs0 : 0 ≤ t1 + h := by
          have : min (delta / 2) (t1 / 2) ≤ t1 / 2 := min_le_right _ _
          dsimp only [h]; linarith
        have hsS : t1 + h ∈ S := ⟨⟨hs0, by linarith [ht1_mem.1.2]⟩, by linarith [ht1_eq]⟩
        have hle := csInf_le hS_bdd hsS
        linarith
      intro t ht
      by_contra hgt
      push Not at hgt
      -- Pick `eps > 0` smaller than BOTH `Z t - Z 0` and the quadratic margin to `d / C`
      let gap := d - C * (Z 0) ^ 2
      have hgap : 0 < gap := sub_pos.mpr hsmall
      let eps := min ((Z t - Z 0) / 2) (min 1 (gap / (2 * C * (2 * Z 0 + 1) + 1)))
      have hZ0_nn : 0 ≤ Z 0 := hZ_nn 0 h0T
      have heps_pos : 0 < eps := by
        apply lt_min (by linarith)
        apply lt_min (by norm_num)
        positivity
      have heps1 : eps ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
      have heps_quad : C * (Z 0 + eps) ^ 2 < d := by
        have h1 : eps ≤ gap / (2 * C * (2 * Z 0 + 1) + 1) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hden : 0 < 2 * C * (2 * Z 0 + 1) + 1 := by positivity
        have h2 : eps * (2 * C * (2 * Z 0 + 1) + 1) ≤ gap := (le_div_iff₀ hden).mp h1
        have h3 : eps ^ 2 ≤ eps := by nlinarith
        have h4 : C * (Z 0 + eps) ^ 2 - C * (Z 0) ^ 2 = C * (2 * Z 0 * eps + eps ^ 2) := by ring
        have h5 : C * (2 * Z 0 * eps + eps ^ 2) ≤ C * (2 * Z 0 + 1) * eps := by nlinarith
        have h6 : C * (2 * Z 0 + 1) * eps < gap := by nlinarith
        dsimp only [gap] at h6
        linarith
      have hlt := h_eps eps heps_pos heps_quad t ht
      have heps_z : eps ≤ (Z t - Z 0) / 2 := min_le_left _ _
      linarith
    -- Step 2: Apply `bkm_vorticity_integral_controls_enstrophy` with constant `M = -(d - C * Z 0^2)`
    intro t ht
    have hM_ineq : ∀ s ∈ Set.Icc 0 t, deriv Z s ≤ (-(d - C * (Z 0) ^ 2)) * Z s := by
      intro s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hZs_le : Z s ≤ Z 0 := htrap s hsT
      have hZs_nn : 0 ≤ Z s := hZ_nn s hsT
      have hsq : (Z s) ^ 2 ≤ (Z 0) ^ 2 := pow_le_pow_left₀ hZs_nn hZs_le 2
      have h1 := hZ_ineq s hsT
      have h2 : C * (Z s) ^ 3 - d * Z s = (C * (Z s) ^ 2 - d) * Z s := by ring
      have h3 : C * (Z s) ^ 2 - d ≤ -(d - C * (Z 0) ^ 2) := by nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 hZs_nn
      linarith
    have hbkm := bkm_vorticity_integral_controls_enstrophy (T := t) continuousOn_const
      (fun s hs => hZ_deriv s ⟨hs.1, le_trans hs.2 ht.2⟩) hM_ineq t ⟨ht.1, le_rfl⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hbkm
    simpa [mul_comm] using hbkm
  · intro C Z0 hC hZ0 Tstar Z
    have hTstar : 0 < Tstar := by positivity
    have hrad_pos : ∀ t ∈ Set.Ico 0 Tstar, 0 < 1 - 2 * C * Z0 ^ 2 * t := by
      intro t ht
      have h1 : t < 1 / (2 * C * Z0 ^ 2) := ht.2
      have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * C * Z0 ^ 2)).mp h1
      linarith
    refine ⟨hTstar, ?_, ?_, ?_⟩
    · simp [Z]
    · intro t ht
      have hpos : 0 < 1 - 2 * C * Z0 ^ 2 * t := hrad_pos t ht
      have hsqrt_pos : 0 < Real.sqrt (1 - 2 * C * Z0 ^ 2 * t) := Real.sqrt_pos.mpr hpos
      have hlin : HasDerivAt (fun s => 1 - 2 * C * Z0 ^ 2 * s) (-(2 * C * Z0 ^ 2)) t := by
        have h1 : HasDerivAt (fun s => 2 * C * Z0 ^ 2 * s) (2 * C * Z0 ^ 2) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * C * Z0 ^ 2)
        have h2 := (hasDerivAt_const t (1 : ℝ)).fun_sub h1
        refine h2.congr_deriv ?_
        ring
      have hsq := hlin.sqrt (ne_of_gt hpos)
      have hdiv := (hasDerivAt_const t Z0).fun_div hsq (ne_of_gt hsqrt_pos)
      refine hdiv.congr_deriv ?_
      dsimp only [Z]
      have hsq_eq : Real.sqrt (1 - 2 * C * Z0 ^ 2 * t) ^ 2 = 1 - 2 * C * Z0 ^ 2 * t :=
        Real.sq_sqrt (le_of_lt hpos)
      field_simp [ne_of_gt hsqrt_pos]
      ring
    · intro M
      let eps : ℝ := min (Tstar / 2) (1 / (2 * C * (max M 0 + 1) ^ 2))
      have heps_pos : 0 < eps := by
        apply lt_min (by positivity)
        have : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
        positivity
      let t : ℝ := Tstar - eps
      have ht0 : 0 ≤ t := by
        have : eps ≤ Tstar / 2 := min_le_left _ _
        dsimp only [t]; linarith
      have htT : t < Tstar := by dsimp only [t]; linarith
      refine ⟨t, ⟨ht0, htT⟩, ?_⟩
      have hrad_eq : 1 - 2 * C * Z0 ^ 2 * t = 2 * C * Z0 ^ 2 * eps := by
        dsimp only [t, Tstar]
        field_simp [ne_of_gt hC, ne_of_gt hZ0]
        ring
      have hrad_le : 2 * C * Z0 ^ 2 * eps ≤ (Z0 / (max M 0 + 1)) ^ 2 := by
        have h1 : eps ≤ 1 / (2 * C * (max M 0 + 1) ^ 2) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C * Z0 ^ 2)
        have hsimp : 2 * C * Z0 ^ 2 * (1 / (2 * C * (max M 0 + 1) ^ 2)) =
            (Z0 / (max M 0 + 1)) ^ 2 := by
          have hm : max M 0 + 1 ≠ 0 := ne_of_gt (by linarith [le_max_right M 0])
          field_simp [ne_of_gt hC, hm]
        linarith
      have hsqrt_le : Real.sqrt (1 - 2 * C * Z0 ^ 2 * t) ≤ Z0 / (max M 0 + 1) := by
        rw [hrad_eq]
        have hnn : 0 ≤ Z0 / (max M 0 + 1) := by
          have : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
          positivity
        exact (Real.sqrt_le_left hnn).mpr hrad_le
      have hsqrt_p : 0 < Real.sqrt (1 - 2 * C * Z0 ^ 2 * t) :=
        Real.sqrt_pos.mpr (hrad_pos t ⟨ht0, htT⟩)
      have hZ_ge : max M 0 + 1 ≤ Z t := by
        dsimp only [Z]
        rw [le_div_iff₀ hsqrt_p]
        have hm_pos : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
        have := mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hm_pos)
        have hcan : (max M 0 + 1) * (Z0 / (max M 0 + 1)) = Z0 := by
          field_simp [ne_of_gt hm_pos]
        linarith
      have hM : M < max M 0 + 1 := lt_of_le_of_lt (le_max_left M 0) (by linarith)
      exact lt_of_lt_of_le hM hZ_ge

/-- Scalar `L^p` (`0 < p < 1`) integrability obstruction for BKM-type time integrals: for EVERY
`T > 0` and EVERY `p in (0, 1)`, the scalar blowup profile `omega(t) = (T - t)^(-1)` diverges to
`+infinity` as `t -> T-`, yet its `L^p` integral `int_0^t (T - s)^(-p) ds` is uniformly bounded
by `T^(1 - p) / (1 - p)` on all of `[0, T)` (showing that scalar `L^p` integrability alone
cannot rule out a `(T - t)^(-1)` blowup rate when `p < 1`). -/
theorem scalar_blowup_profile_subcritical_lp_integrability_obstruction {T p : ℝ} (hT : 0 < T)
    (hp0 : 0 < p) (hp1 : p < 1) :
    let omega : ℝ → ℝ := fun t => (T - t)⁻¹
    (∀ M : ℝ, ∃ t ∈ Set.Ico 0 T, M < omega t) ∧
      ∀ t ∈ Set.Ico 0 T,
        (∫ s in (0 : ℝ)..t, (omega s) ^ p) = (T ^ (1 - p) - (T - t) ^ (1 - p)) / (1 - p) ∧
        (∫ s in (0 : ℝ)..t, (omega s) ^ p) ≤ T ^ (1 - p) / (1 - p) := by
  intro omega
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  constructor
  · intro M
    let eps : ℝ := min (T / 2) (1 / (max M 0 + 1))
    have heps : 0 < eps := lt_min (by positivity) (by
      have : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
      positivity)
    refine ⟨T - eps, ⟨by linarith [min_le_left (T / 2) (1 / (max M 0 + 1))], by linarith⟩, ?_⟩
    dsimp only [omega]
    rw [show T - (T - eps) = eps by ring]
    have h1 : eps ≤ 1 / (max M 0 + 1) := min_le_right _ _
    have h2 : max M 0 + 1 ≤ eps⁻¹ := by
      have := one_div_le_one_div_of_le heps h1
      simpa [one_div] using this
    linarith [le_max_left M 0]
  · intro t ht
    have hTt_pos : 0 < T - t := sub_pos.mpr ht.2
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x => -((T - x) ^ (1 - p)) / (1 - p)) ((omega s) ^ p) s := by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      have hTs : 0 < T - s := by linarith [hs.2]
      have hlin : HasDerivAt (fun x => T - x) (-1) s := by
        simpa using (hasDerivAt_const s T).fun_sub (hasDerivAt_id s)
      have hrp : HasDerivAt (fun x => (T - x) ^ (1 - p))
          ((1 - p) * (T - s) ^ ((1 - p) - 1) * (-1)) s :=
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hTs))).comp s hlin
      have hneg := hrp.fun_neg.div_const (1 - p)
      refine hneg.congr_deriv ?_
      dsimp only [omega]
      rw [Real.inv_rpow (le_of_lt hTs), ← Real.rpow_neg (le_of_lt hTs)]
      have hexp : (1 - p) - 1 = -p := by ring
      rw [hexp]
      field_simp [ne_of_gt h1mp]
    have hint : IntervalIntegrable (fun s => (omega s) ^ p) MeasureTheory.volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht.1
      intro s hs
      have hTs : 0 < T - s := by linarith [hs.2]
      have hcont : ContinuousAt (fun x => (T - x)⁻¹ ^ p) s :=
        ((continuousAt_const.sub continuousAt_id).inv₀ (ne_of_gt hTs)).rpow_const
          (Or.inl (inv_ne_zero (ne_of_gt hTs)))
      exact hcont.continuousWithinAt
    have heval : (∫ s in (0 : ℝ)..t, (omega s) ^ p) =
        (T ^ (1 - p) - (T - t) ^ (1 - p)) / (1 - p) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
      rw [sub_zero]
      ring
    refine ⟨heval, ?_⟩
    rw [heval]
    have hnn : 0 ≤ (T - t) ^ (1 - p) := Real.rpow_nonneg (le_of_lt hTt_pos) _
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1mp)

end Navier.FluidConservationWeakStrongHypotheses
