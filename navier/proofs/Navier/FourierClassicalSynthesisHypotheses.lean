import Mathlib

/-!
# Axiom-Free Fourier-to-Classical 3D Periodic Navier-Stokes Synthesis Hypotheses

Formalizes the genuine continuum synthesis bridge from arbitrary-index `ell^1`
weighted Wiener Fourier trajectories on `Wave := Fin 3 -> Int` to classical
jointly `C^{1,2}` solutions of the 3D periodic incompressible
Navier-Stokes equations on the unit torus `T_1^3` (`q_k = 2 * pi * k`), tested
against sharp counterexamples:

- **H1 (Arbitrary-Index `ell^1` Synthesis: `ContDiff ℝ 2` & Exact Partial Derivatives / Laplacian vs. `H^2 \ A_2` Refutation)**:
  Proves for every `InWiener 1 a` exact term-by-term coordinate partial derivatives
  `HasDerivAt (fun s => synthVec a (Function.update x j s) i) (synthVec (derivMode j a) x i) (x j)`
  via `hasDerivAt_tsum` (with zero `Countable` coercion), proves for every
  `InWiener 2 a` exact second coordinate partial derivatives, exact Laplacian
  `laplacian (synthVec a) x i = synthVec (laplacianMode a) x i`, and genuine
  spatial `ContDiff ℝ 2 (fun x => synthVec a x i)` via `contDiff_tsum`.
  Simultaneously refutes `H^2 -> A_2` via the explicit `n^{-3}` sequence whose
  `H^2` sum is bounded by `2` while its `A_2` partial sums diverge as `H_N`.
- **H2 (1-Periodicity, Hermitian Real-Valuedness, Solenoidal Divergence-Free & Refutations)**:
  Proves exact 1-periodicity along every coordinate axis (`Complex.exp_int_mul_two_pi_mul_I`),
  real-valuedness `(synthVec a x i).im = 0` from Hermitian symmetry `a (-k) i = star (a k i)`
  (`tsum_star` + `Equiv.tsum_eq`), and pointwise incompressibility
  `sum_j partial_j (synthVec a) x j = 0` from modewise `q_k . a_k = 0`.
  Refutes real-valuedness without Hermitian symmetry and divergence-free without
  modewise solenoidal orthogonality via explicit 1-mode witnesses.
- **H3 (Discrete Fubini Cauchy-Product Convection Identity & Zero-Mode Cancellation vs. Non-Solenoidal Refutation)**:
  Defines `convectionCoeff a k i = ∑' l, (∑ j, a (k - l) j * (I * q_l^j)) * a l i`,
  proves `InWiener 1 a -> InWiener 0 (convectionCoeff a)` and the exact pointwise
  product identity
    `∑ j, synthVec a x j * partial_j (synthVec a) x i = synthVec (convectionCoeff a) x i`
  via `tsum_mul_tsum_of_summable_norm`, `Equiv.tsum_eq`, and `Summable.tsum_prod`.
  Proves exact zero-mode cancellation `convectionCoeff a 0 i = 0` for solenoidal
  `a`, and refutes zero-mode cancellation for non-solenoidal fields via an
  explicit 2-mode witness.
- **H4 (Exact Fourier Pressure Reconstruction & Classical 3D Periodic Navier-Stokes PDE Closing Theorem)**:
  Defines `pressureCoeff a k` and `lerayProj h k`, proves `InWiener 1 a` with
  `IsSolenoidal a` gives `InWienerScalar 1 (pressureCoeff a)` with exact spatial
  partial derivatives satisfying
    `(u(x) . nabla) u_i(x) + partial_i p(x) = synthVec (lerayProj (convectionCoeff a)) x i`,
  and closes the end-to-end theorem `fourierIntegralSolution_to_classical_navier_stokes_pde`:
  any time-continuous Hermitian solenoidal family `a(t)` with uniform `InWiener 2`
  majorant obeying the modewise integral Navier-Stokes equation on `[t0, t1]`
  synthesizes a 1-periodic (in both `u` and `p`), divergence-free real velocity-pressure
  pair `(u, p)` with spatial `ContDiff ℝ 2` at each `t in [t0, t1]`, joint space-time
  continuity on `[t0, t1] x ℝ^3` of `u`, `∂_t u`, all first and second spatial
  derivatives `∂_j u` and `∂_l ∂_j u`, `p`, and `∂_i p`, and pointwise momentum balance
    `partial_t u_i + (u . nabla) u_i + partial_i p = nu * Delta u_i`
  on `(t0, t1) x ℝ^3`, with all spatial and temporal partial derivatives explicitly
  witnessed by `HasDerivAt`.
-/

namespace Navier.FourierClassicalSynthesisHypotheses

open scoped Real

abbrev Wave := Fin 3 → ℤ

noncomputable def qVec (k : Wave) : Fin 3 → ℝ :=
  fun j => 2 * Real.pi * (k j : ℝ)

noncomputable def qNormSq (k : Wave) : ℝ :=
  ∑ j : Fin 3, (qVec k j) ^ 2

noncomputable def qNorm (k : Wave) : ℝ :=
  Real.sqrt (qNormSq k)

noncomputable def wWeight (m : ℕ) (k : Wave) : ℝ :=
  (max 1 (qNorm k)) ^ m

noncomputable def cNorm (v : Fin 3 → ℂ) : ℝ :=
  Real.sqrt (∑ j : Fin 3, Complex.normSq (v j))

def InWiener (m : ℕ) (a : Wave → Fin 3 → ℂ) : Prop :=
  Summable (fun k => wWeight m k * cNorm (a k))

def InWienerScalar (m : ℕ) (p : Wave → ℂ) : Prop :=
  Summable (fun k => wWeight m k * ‖p k‖)

def IsHermitian (a : Wave → Fin 3 → ℂ) : Prop :=
  ∀ k i, a (-k) i = star (a k i)

def IsSolenoidal (a : Wave → Fin 3 → ℂ) : Prop :=
  ∀ k, (∑ j : Fin 3, (qVec k j : ℂ) * a k j) = 0

/-- Real phase `2*pi * (k . x)` and unit-modulus Fourier character `exp(i * 2*pi * (k . x))`. -/
noncomputable def phase (k : Wave) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, qVec k j * x j

noncomputable def eChar (k : Wave) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp ((phase k x : ℂ) * Complex.I)

/-- Continuous `ℝ`-linear map `x ↦ (phase k x : ℂ) * I` used for `ContDiff ℝ 2` synthesis. -/
noncomputable def phaseCLM (k : Wave) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  ∑ j : Fin 3,
    ((qVec k j : ℂ) * Complex.I) •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j))

/-- Synthesized complex vector and scalar fields on `ℝ^3`. -/
noncomputable def synthVec (a : Wave → Fin 3 → ℂ) (x : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  ∑' k : Wave, a k i * eChar k x

noncomputable def synthScalar (p : Wave → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  ∑' k : Wave, p k * eChar k x

/-- Coordinate derivative, Laplacian, convection, Leray projection, and pressure Fourier multipliers. -/
noncomputable def derivMode (j : Fin 3) (a : Wave → Fin 3 → ℂ) (k : Wave) (i : Fin 3) : ℂ :=
  ((qVec k j : ℂ) * Complex.I) * a k i

noncomputable def scalarDerivMode (j : Fin 3) (p : Wave → ℂ) (k : Wave) : ℂ :=
  ((qVec k j : ℂ) * Complex.I) * p k

noncomputable def laplacianMode (a : Wave → Fin 3 → ℂ) (k : Wave) (i : Fin 3) : ℂ :=
  (-(qNormSq k : ℂ)) * a k i

noncomputable def convectionCoeff (a : Wave → Fin 3 → ℂ) (k : Wave) (i : Fin 3) : ℂ :=
  ∑' l : Wave, (∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)) * a l i

noncomputable def pressureCoeff (a : Wave → Fin 3 → ℂ) (k : Wave) : ℂ :=
  if k = 0 then 0
  else (Complex.I / (qNormSq k : ℂ)) * (∑ j : Fin 3, (qVec k j : ℂ) * convectionCoeff a k j)

noncomputable def lerayProj (h : Wave → Fin 3 → ℂ) (k : Wave) (i : Fin 3) : ℂ :=
  if k = 0 then h 0 i
  else h k i -
    ((qVec k i : ℂ) / (qNormSq k : ℂ)) * (∑ j : Fin 3, (qVec k j : ℂ) * h k j)

/-- Constant periodic vector fields are divergence-free and preserved by `lerayProj`. -/
theorem lerayProj_const_field_fixed (c : Fin 3 → ℂ) (k : Wave) (i : Fin 3) :
    let h : Wave → Fin 3 → ℂ := fun m j => if m = 0 then c j else 0
    lerayProj h k i = h k i := by
  intro h
  by_cases hk : k = 0
  · subst hk; simp [lerayProj]
  · simp [lerayProj, h, hk]

noncomputable def nsRhsMode (nu : ℝ) (a : Wave → Fin 3 → ℂ) (k : Wave) (i : Fin 3) : ℂ :=
  (nu : ℂ) * laplacianMode a k i - lerayProj (convectionCoeff a) k i

/-! ## Elementary Norm & Weight Lemmas -/

lemma qNormSq_nonneg (k : Wave) : 0 ≤ qNormSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma qNorm_nonneg (k : Wave) : 0 ≤ qNorm k :=
  Real.sqrt_nonneg _

lemma qNorm_sq (k : Wave) : (qNorm k) ^ 2 = qNormSq k :=
  Real.sq_sqrt (qNormSq_nonneg k)

lemma abs_qVec_le_qNorm (k : Wave) (j : Fin 3) : |qVec k j| ≤ qNorm k := by
  have hle : (qVec k j) ^ 2 ≤ qNormSq k :=
    Finset.single_le_sum (f := fun r : Fin 3 => (qVec k r) ^ 2)
      (fun r _ => sq_nonneg _) (Finset.mem_univ j)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

lemma qNormSq_pos_of_ne_zero {k : Wave} (hk : k ≠ 0) : 0 < qNormSq k := by
  have hex : ∃ j : Fin 3, k j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (funext hall)
  rcases hex with ⟨j, hj⟩
  have hterm : 0 < (qVec k j) ^ 2 := by
    unfold qVec
    have hjr : (k j : ℝ) ≠ 0 := by exact_mod_cast hj
    have hne : 2 * Real.pi * (k j : ℝ) ≠ 0 := mul_ne_zero (by positivity) hjr
    exact sq_pos_of_ne_zero hne
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun r : Fin 3 => (qVec k r) ^ 2)
      (fun r _ => sq_nonneg _) (Finset.mem_univ j))

lemma cNorm_nonneg (v : Fin 3 → ℂ) : 0 ≤ cNorm v :=
  Real.sqrt_nonneg _

lemma norm_coord_le_cNorm (v : Fin 3 → ℂ) (i : Fin 3) : ‖v i‖ ≤ cNorm v := by
  have hle : Complex.normSq (v i) ≤ ∑ j : Fin 3, Complex.normSq (v j) :=
    Finset.single_le_sum (f := fun j : Fin 3 => Complex.normSq (v j))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [← Real.sqrt_sq (norm_nonneg (v i)), ← Complex.normSq_eq_norm_sq]
  exact Real.sqrt_le_sqrt hle

lemma wWeight_pos (m : ℕ) (k : Wave) : 0 < wWeight m k := by
  unfold wWeight
  have h1 : (1 : ℝ) ≤ max 1 (qNorm k) := le_max_left _ _
  positivity

lemma wWeight_mono {m n : ℕ} (hmn : m ≤ n) (k : Wave) : wWeight m k ≤ wWeight n k := by
  unfold wWeight
  exact pow_le_pow_right₀ (le_max_left 1 (qNorm k)) hmn

lemma qNorm_le_wWeight_one (k : Wave) : qNorm k ≤ wWeight 1 k := by
  simp [wWeight]

lemma qNormSq_le_wWeight_two (k : Wave) : qNormSq k ≤ wWeight 2 k := by
  unfold wWeight
  rw [← qNorm_sq]
  exact pow_le_pow_left₀ (qNorm_nonneg k) (le_max_right 1 (qNorm k)) 2

lemma inWiener_mono {m n : ℕ} (hmn : m ≤ n) {a : Wave → Fin 3 → ℂ} (ha : InWiener n a) :
    InWiener m a := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (le_of_lt (wWeight_pos m k)) (cNorm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (wWeight_mono hmn k) (cNorm_nonneg _)) ha

lemma inWiener_summable_coord {m : ℕ} {a : Wave → Fin 3 → ℂ} (ha : InWiener m a) (i : Fin 3) :
    Summable (fun k => ‖a k i‖) := by
  have h0 := inWiener_mono (Nat.zero_le m) ha
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) h0
  simpa [wWeight] using norm_coord_le_cNorm (a k) i

lemma norm_eChar (k : Wave) (x : Fin 3 → ℝ) : ‖eChar k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (phase k x)

lemma eChar_add (p l : Wave) (x : Fin 3 → ℝ) :
    eChar p x * eChar l x = eChar (p + l) x := by
  unfold eChar phase qVec
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_add]
  simp only [Fin.sum_univ_three]
  ring

lemma star_eChar (k : Wave) (x : Fin 3 → ℝ) :
    star (eChar k x) = eChar (-k) x := by
  unfold eChar phase qVec
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg]
  simp only [Fin.sum_univ_three]
  ring

lemma phaseCLM_apply (k : Wave) (x : Fin 3 → ℝ) :
    phaseCLM k x = (phase k x : ℂ) * Complex.I := by
  unfold phaseCLM phase
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [Fin.sum_univ_three]
  ring

lemma opNorm_phaseCLM_le (k : Wave) : ‖phaseCLM k‖ ≤ 3 * qNorm k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (qNorm_nonneg k)) fun x => ?_
  rw [phaseCLM_apply, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  unfold phase
  calc |∑ j : Fin 3, qVec k j * x j|
      ≤ ∑ j : Fin 3, |qVec k j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 3, |qVec k j| * |x j| := by
        refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ _j : Fin 3, qNorm k * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : |qVec k j| ≤ qNorm k := abs_qVec_le_qNorm k j
        have h2 : |x j| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
        exact mul_le_mul h1 h2 (abs_nonneg _) (qNorm_nonneg k)
    _ = 3 * qNorm k * ‖x‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        ring

lemma hasDerivAt_eChar_coord (k : Wave) (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => eChar k (Function.update x j s))
      (((qVec k j : ℂ) * Complex.I) * eChar k x) (x j) := by
  have hphase : HasDerivAt (fun s : ℝ => phase k (Function.update x j s)) (qVec k j) (x j) := by
    have hsplit : (fun s : ℝ => phase k (Function.update x j s)) =
        fun s : ℝ => qVec k j * s + ∑ r ∈ Finset.univ.erase j, qVec k r * x r := by
      ext s
      unfold phase
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [hsplit]
    have h1 : HasDerivAt (fun s : ℝ => qVec k j * s) (qVec k j) (x j) := by
      simpa using (hasDerivAt_id (x j)).const_mul (qVec k j)
    have hadd := h1.add (hasDerivAt_const (x j) (∑ r ∈ Finset.univ.erase j, qVec k r * x r))
    have hval : qVec k j + 0 = qVec k j := add_zero _
    rwa [hval] at hadd
  have hofReal : HasDerivAt (fun s : ℝ => (phase k (Function.update x j s) : ℂ))
      (qVec k j : ℂ) (x j) :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x j) hphase
  have hmul : HasDerivAt (fun s : ℝ => (phase k (Function.update x j s) : ℂ) * Complex.I)
      ((qVec k j : ℂ) * Complex.I) (x j) := by
    simpa using hofReal.mul_const Complex.I
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((phase k (Function.update x j s) : ℂ) * Complex.I))
      (Complex.exp ((phase k (Function.update x j (x j)) : ℂ) * Complex.I) *
        ((qVec k j : ℂ) * Complex.I)) (x j) :=
    (Complex.hasDerivAt_exp _).comp (x j) hmul
  have hupd : Function.update x j (x j) = x := Function.update_eq_self j x
  rw [hupd] at hexp
  have hcomm : Complex.exp ((phase k x : ℂ) * Complex.I) * ((qVec k j : ℂ) * Complex.I) =
      ((qVec k j : ℂ) * Complex.I) * eChar k x := by
    unfold eChar; ring
  rwa [hcomm] at hexp

/-! ## H1: Arbitrary-Index `ell^1` Fourier Synthesis (`ContDiff ℝ 2`, Partials, Laplacian) & `H^2` Refutation -/

/-- Exact coordinate partial derivative of a synthesized vector field for any `InWiener 1 a`
(using `hasDerivAt_tsum` directly on `Wave := Fin 3 → ℤ` with zero `Countable` coercion). -/
theorem synthVec_hasPartialDeriv {a : Wave → Fin 3 → ℂ} (ha : InWiener 1 a)
    (x : Fin 3 → ℝ) (j i : Fin 3) :
    HasDerivAt (fun s : ℝ => synthVec a (Function.update x j s) i)
      (synthVec (derivMode j a) x i) (x j) := by
  have hu : Summable (fun k : Wave => wWeight 1 k * cNorm (a k)) := ha
  have hsum : Summable (fun k : Wave => a k i * eChar k (Function.update x j (x j))) := by
    refine Summable.of_norm ?_
    have hnorm : (fun k : Wave => ‖a k i * eChar k (Function.update x j (x j))‖) =
        fun k => ‖a k i‖ := by
      ext k; rw [norm_mul, norm_eChar, mul_one]
    rw [hnorm]
    exact inWiener_summable_coord ha i
  have hderiv : ∀ k : Wave, ∀ s : ℝ,
      HasDerivAt (fun t : ℝ => a k i * eChar k (Function.update x j t))
        (derivMode j a k i * eChar k (Function.update x j s)) s := by
    intro k s
    have hupd : Function.update (Function.update x j s) j = Function.update x j := by
      ext t r
      by_cases hr : r = j
      · subst hr; simp
      · simp [Function.update_of_ne hr]
    have h0 := hasDerivAt_eChar_coord k (Function.update x j s) j
    rw [Function.update_self] at h0
    have hfun : (fun t => eChar k (Function.update (Function.update x j s) j t)) =
        fun t => eChar k (Function.update x j t) := by
      ext t; rw [congrFun hupd t]
    rw [hfun] at h0
    have h1 := h0.const_mul (a k i)
    have hval : a k i * (((qVec k j : ℂ) * Complex.I) * eChar k (Function.update x j s)) =
        derivMode j a k i * eChar k (Function.update x j s) := by
      unfold derivMode; ring
    rwa [hval] at h1
  have hbound : ∀ k : Wave, ∀ s : ℝ,
      ‖derivMode j a k i * eChar k (Function.update x j s)‖ ≤ wWeight 1 k * cNorm (a k) := by
    intro k s
    unfold derivMode
    rw [norm_mul, norm_mul, norm_mul, norm_eChar, mul_one, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (le_trans (abs_qVec_le_qNorm k j) (qNorm_le_wWeight_one k))
      (norm_coord_le_cNorm (a k) i) (norm_nonneg _) (le_of_lt (wWeight_pos 1 k))
  have htsum := hasDerivAt_tsum hu hderiv hbound hsum (x j)
  have hupd : Function.update x j (x j) = x := Function.update_eq_self j x
  simpa [synthVec, hupd] using htsum

/-- Exact coordinate partial derivative of a synthesized scalar field for any `InWienerScalar 1 p`. -/
theorem synthScalar_hasPartialDeriv {p : Wave → ℂ} (hp : InWienerScalar 1 p)
    (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => synthScalar p (Function.update x j s))
      (synthScalar (scalarDerivMode j p) x) (x j) := by
  have hu : Summable (fun k : Wave => wWeight 1 k * ‖p k‖) := hp
  have hsum : Summable (fun k : Wave => p k * eChar k (Function.update x j (x j))) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hu
    rw [norm_mul, norm_eChar, mul_one]
    have h1 : (1 : ℝ) ≤ wWeight 1 k := by simp [wWeight]
    nlinarith [norm_nonneg (p k)]
  have hderiv : ∀ k : Wave, ∀ s : ℝ,
      HasDerivAt (fun t : ℝ => p k * eChar k (Function.update x j t))
        (scalarDerivMode j p k * eChar k (Function.update x j s)) s := by
    intro k s
    have h0 := hasDerivAt_eChar_coord k (Function.update x j s) j
    rw [Function.update_self] at h0
    have hfun : (fun t => eChar k (Function.update (Function.update x j s) j t)) =
        fun t => eChar k (Function.update x j t) := by
      ext t; simp [Function.update_idem]
    rw [hfun] at h0
    have h1 := h0.const_mul (p k)
    have hval : p k * (((qVec k j : ℂ) * Complex.I) * eChar k (Function.update x j s)) =
        scalarDerivMode j p k * eChar k (Function.update x j s) := by
      unfold scalarDerivMode; ring
    rwa [hval] at h1
  have hbound : ∀ k : Wave, ∀ s : ℝ,
      ‖scalarDerivMode j p k * eChar k (Function.update x j s)‖ ≤ wWeight 1 k * ‖p k‖ := by
    intro k s
    unfold scalarDerivMode
    rw [norm_mul, norm_mul, norm_mul, norm_eChar, mul_one, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (le_trans (abs_qVec_le_qNorm k j) (qNorm_le_wWeight_one k)) (norm_nonneg _)
  have htsum := hasDerivAt_tsum hu hderiv hbound hsum (x j)
  have hupd : Function.update x j (x j) = x := Function.update_eq_self j x
  simpa [synthScalar, hupd] using htsum

lemma derivMode_inWiener_one {a : Wave → Fin 3 → ℂ} (ha : InWiener 2 a) (j : Fin 3) :
    InWiener 1 (derivMode j a) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (le_of_lt (wWeight_pos 1 k)) (cNorm_nonneg _)) (fun k => ?_) ha
  have hc : cNorm (derivMode j a k) ≤ qNorm k * cNorm (a k) := by
    unfold cNorm derivMode
    have hsq : ∑ i : Fin 3, Complex.normSq (((qVec k j : ℂ) * Complex.I) * a k i) =
        (qVec k j) ^ 2 * ∑ i : Fin 3, Complex.normSq (a k i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_qVec_le_qNorm k j) (Real.sqrt_nonneg _)
  calc wWeight 1 k * cNorm (derivMode j a k)
      ≤ wWeight 1 k * (qNorm k * cNorm (a k)) :=
        mul_le_mul_of_nonneg_left hc (le_of_lt (wWeight_pos 1 k))
    _ = (wWeight 1 k * qNorm k) * cNorm (a k) := by ring
    _ ≤ wWeight 2 k * cNorm (a k) := by
        apply mul_le_mul_of_nonneg_right _ (cNorm_nonneg _)
        unfold wWeight
        have hq : qNorm k ≤ max 1 (qNorm k) := le_max_right _ _
        have hm : 0 ≤ max 1 (qNorm k) := le_trans (by norm_num) (le_max_left _ _)
        nlinarith [pow_one (max 1 (qNorm k)), sq (max 1 (qNorm k))]

/-- Exact second coordinate partial derivatives and Laplacian of `synthVec a` for `InWiener 2 a`:
  `sum_{j=0}^2 partial_j^2 (synthVec a) x i = synthVec (laplacianMode a) x i`. -/
theorem synthVec_laplacian_eq {a : Wave → Fin 3 → ℂ} (ha : InWiener 2 a)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    (∀ j : Fin 3,
      HasDerivAt (fun s : ℝ => synthVec (derivMode j a) (Function.update x j s) i)
        (synthVec (derivMode j (derivMode j a)) x i) (x j)) ∧
    (∑ j : Fin 3, synthVec (derivMode j (derivMode j a)) x i) =
      synthVec (laplacianMode a) x i := by
  constructor
  · intro j
    exact synthVec_hasPartialDeriv (derivMode_inWiener_one ha j) x j i
  · have hsum_j : ∀ j : Fin 3,
        Summable (fun k : Wave => derivMode j (derivMode j a) k i * eChar k x) := by
      intro j
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) ha
      unfold derivMode
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_eChar, mul_one,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |qVec k j| * (|qVec k j| * ‖a k i‖) = (qVec k j) ^ 2 * ‖a k i‖ := by
        rw [← mul_assoc, ← sq, sq_abs]
      rw [h1]
      have hq : (qVec k j) ^ 2 ≤ qNormSq k :=
        Finset.single_le_sum (f := fun r : Fin 3 => (qVec k r) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      exact mul_le_mul (le_trans hq (qNormSq_le_wWeight_two k))
        (norm_coord_le_cNorm (a k) i) (norm_nonneg _) (le_of_lt (wWeight_pos 2 k))
    unfold synthVec
    rw [← Summable.tsum_finsetSum (fun j _ => hsum_j j)]
    congr 1
    ext k
    unfold derivMode laplacianMode qNormSq
    simp only [Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_pow]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (qVec k 0 : ℂ) * Complex.I * ((qVec k 0 : ℂ) * Complex.I * a k i) * eChar k x +
          (qVec k 1 : ℂ) * Complex.I * ((qVec k 1 : ℂ) * Complex.I * a k i) * eChar k x +
          (qVec k 2 : ℂ) * Complex.I * ((qVec k 2 : ℂ) * Complex.I * a k i) * eChar k x
        = Complex.I ^ 2 * ((qVec k 0 : ℂ) ^ 2 + (qVec k 1 : ℂ) ^ 2 + (qVec k 2 : ℂ) ^ 2) *
            a k i * eChar k x := by ring
      _ = -((qVec k 0 : ℂ) ^ 2 + (qVec k 1 : ℂ) ^ 2 + (qVec k 2 : ℂ) ^ 2) *
            a k i * eChar k x := by rw [hI2]; ring

/-- Positive Bridge H1a (Genuine Spatial `ContDiff ℝ 2` via `contDiff_tsum`):
For every `InWiener 2 a`, the synthesized complex vector field `x ↦ synthVec a x i`
is genuinely twice continuously Fréchet-differentiable (`ContDiff ℝ 2`) on `ℝ^3`! -/
theorem synthVec_contDiff_two {a : Wave → Fin 3 → ℂ} (ha : InWiener 2 a) (i : Fin 3) :
    ContDiff ℝ 2 (fun x : Fin 3 → ℝ => synthVec a x i) := by
  let f : Wave → (Fin 3 → ℝ) → ℂ := fun k x => a k i * eChar k x
  let u : ℕ → Wave → ℝ := fun _ k => 9 * wWeight 2 k * cNorm (a k)
  have hf_smooth : ∀ k : Wave, ContDiff ℝ 2 (f k) := by
    intro k
    have heq : f k = fun x => a k i * Complex.exp (phaseCLM k x) := by
      ext x; simp [f, eChar, phaseCLM_apply]
    rw [heq]
    exact contDiff_const.mul
      ((ContDiff.restrict_scalars ℝ (𝕜' := ℂ) (Complex.contDiff_exp (n := (2 : ℕ)))).comp
        (phaseCLM k).contDiff)
  have hu_sum : ∀ m : ℕ, (m : ℕ∞) ≤ (2 : ℕ) → Summable (u m) := by
    intro m _
    have hrew : u m = fun k => 9 * (wWeight 2 k * cNorm (a k)) := by ext k; dsimp only [u]; ring
    rw [hrew]
    exact ha.mul_left 9
  have hiter_le : ∀ (m : ℕ) (k : Wave) (x : Fin 3 → ℝ), (m : ℕ∞) ≤ (2 : ℕ) →
      ‖iteratedFDeriv ℝ m (f k) x‖ ≤ u m k := by
    intro m k x hm
    have hm_nat : m ≤ 2 := by exact_mod_cast hm
    have hL_norm : ‖phaseCLM k‖ ≤ 3 * qNorm k := opNorm_phaseCLM_le k
    have hL_le : ‖phaseCLM k‖ ≤ 3 * max 1 (qNorm k) :=
      le_trans hL_norm (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have hm1 : (1 : ℝ) ≤ max 1 (qNorm k) := le_max_left _ _
    have hf_fderiv : ∀ y : Fin 3 → ℝ,
        HasFDerivAt (f k) ((a k i * eChar k y) • phaseCLM k) y := by
      intro y
      have h1 : HasFDerivAt (fun z => Complex.exp (phaseCLM k z))
          (Complex.exp (phaseCLM k y) • phaseCLM k) y := by
        have hexp := (Complex.hasDerivAt_exp (phaseCLM k y)).hasFDerivAt.restrictScalars ℝ
        have hcomp := hexp.comp y (phaseCLM k).hasFDerivAt
        have hclm :
            (ContinuousLinearMap.restrictScalars ℝ
              (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (phaseCLM k y)))).comp
              (phaseCLM k) =
            Complex.exp (phaseCLM k y) • phaseCLM k := by
          ext v
          simp [mul_comm]
        rw [hclm] at hcomp
        exact hcomp
      have h2 := h1.const_mul (a k i)
      have hfun : (fun z => a k i * Complex.exp (phaseCLM k z)) = f k := by
        ext z; simp [f, eChar, phaseCLM_apply]
      have hclm2 : a k i • (Complex.exp (phaseCLM k y) • phaseCLM k) =
          (a k i * eChar k y) • phaseCLM k := by
        ext v
        simp [eChar, phaseCLM_apply, mul_assoc]
      rw [hfun, hclm2] at h2
      exact h2
    have hf_fderiv_eq : fderiv ℝ (f k) = fun y => (a k i * eChar k y) • phaseCLM k := by
      ext y v
      rw [(hf_fderiv y).fderiv]
    interval_cases m
    · rw [norm_iteratedFDeriv_zero]
      dsimp only [f, u, wWeight]
      rw [norm_mul, norm_eChar, mul_one]
      have h1 : (1 : ℝ) ≤ (max 1 (qNorm k)) ^ 2 := one_le_pow₀ hm1
      nlinarith [norm_coord_le_cNorm (a k) i, cNorm_nonneg (a k)]
    · rw [norm_iteratedFDeriv_one, hf_fderiv_eq]
      dsimp only [u, wWeight]
      calc ‖(a k i * eChar k x) • phaseCLM k‖
          ≤ ‖a k i * eChar k x‖ * ‖phaseCLM k‖ := norm_smul_le _ _
        _ = ‖a k i‖ * ‖phaseCLM k‖ := by rw [norm_mul, norm_eChar, mul_one]
        _ ≤ cNorm (a k) * (3 * max 1 (qNorm k)) :=
            mul_le_mul (norm_coord_le_cNorm (a k) i) hL_le (norm_nonneg _) (cNorm_nonneg _)
        _ ≤ 9 * (max 1 (qNorm k)) ^ 2 * cNorm (a k) := by
            have hsq : max 1 (qNorm k) ≤ (max 1 (qNorm k)) ^ 2 := by nlinarith
            nlinarith [cNorm_nonneg (a k)]
    · have h2_eq : ‖iteratedFDeriv ℝ 2 (f k) x‖ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ (f k)) x‖ :=
        (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f k) (x := x) (n := 1)).symm
      rw [h2_eq, norm_iteratedFDeriv_one, hf_fderiv_eq]
      have h2_fderiv :
          HasFDerivAt (fun y : Fin 3 → ℝ => (a k i * eChar k y) • phaseCLM k)
            (((a k i * eChar k x) • phaseCLM k).smulRight (phaseCLM k)) x := by
        have hscalar : HasFDerivAt (fun y => a k i * eChar k y)
            ((a k i * eChar k x) • phaseCLM k) x := hf_fderiv x
        exact hscalar.smul_const (phaseCLM k)
      rw [h2_fderiv.fderiv]
      dsimp only [u, wWeight]
      have hsmul_le : ‖((a k i * eChar k x) • phaseCLM k).smulRight (phaseCLM k)‖ ≤
          ‖(a k i * eChar k x) • phaseCLM k‖ * ‖phaseCLM k‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
        rw [ContinuousLinearMap.smulRight_apply]
        calc ‖((a k i * eChar k x) • phaseCLM k) v • phaseCLM k‖
            ≤ ‖((a k i * eChar k x) • phaseCLM k) v‖ * ‖phaseCLM k‖ := norm_smul_le _ _
          _ ≤ (‖(a k i * eChar k x) • phaseCLM k‖ * ‖v‖) * ‖phaseCLM k‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)
          _ = ‖(a k i * eChar k x) • phaseCLM k‖ * ‖phaseCLM k‖ * ‖v‖ := by ring
      calc ‖((a k i * eChar k x) • phaseCLM k).smulRight (phaseCLM k)‖
          ≤ ‖(a k i * eChar k x) • phaseCLM k‖ * ‖phaseCLM k‖ := hsmul_le
        _ ≤ (‖a k i * eChar k x‖ * ‖phaseCLM k‖) * ‖phaseCLM k‖ :=
            mul_le_mul_of_nonneg_right (norm_smul_le _ _) (norm_nonneg _)
        _ = ‖a k i‖ * ‖phaseCLM k‖ ^ 2 := by rw [norm_mul, norm_eChar, mul_one]; ring
        _ ≤ cNorm (a k) * (3 * max 1 (qNorm k)) ^ 2 :=
            mul_le_mul (norm_coord_le_cNorm (a k) i)
              (pow_le_pow_left₀ (norm_nonneg _) hL_le 2) (sq_nonneg _) (cNorm_nonneg _)
        _ = 9 * (max 1 (qNorm k)) ^ 2 * cNorm (a k) := by ring
  exact contDiff_tsum hf_smooth hu_sum hiter_le

/-- Refutation H1b (`H^2` Summability Does NOT Imply `A_2` Wiener Summability):
Along the 1D ray `a_n = n^{-3}` (`n >= 1`), the squared `H^2` sum
  `sum_{n=1}^N n^4 * (n^{-3})^2 = sum_{n=1}^N 1/n^2 <= 2`
is uniformly bounded for all `N`, whereas the `A_2` sum
  `sum_{n=1}^N n^2 * n^{-3} = sum_{n=1}^N 1/n >= 1 + m / 2` (at `N = 2^m`)
diverges logarithmically to `+infinity`! -/
theorem sobolev_h2_not_wiener_a2_refutation (N m : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 4 * ((1 : ℝ) / (n : ℝ) ^ 3) ^ 2) ≤ 2 ∧
    1 + (m : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (n : ℝ) ^ 2 * ((1 : ℝ) / (n : ℝ) ^ 3) := by
  constructor
  · have hrew : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 4 * ((1 : ℝ) / (n : ℝ) ^ 3) ^ 2) =
        ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      field_simp [ne_of_gt hnp]
    rw [hrew]
    cases N with
    | zero => simp
    | succ k =>
      have hstrong : ∀ K : ℕ, 1 ≤ K →
          (∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 2 - 1 / (K : ℝ) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => simp; norm_num
        | succ r hr ihr =>
          rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp)]
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
          have hdiff : 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) -
              1 / ((r + 1 : ℕ) : ℝ) ^ 2 =
              1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2) := by
            push_cast
            field_simp [ne_of_gt hr_pos, (by positivity : (r : ℝ) + 1 ≠ 0)]
            ring
          have hnn : 0 ≤ 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2) := by positivity
          linarith
      have hs := hstrong (k + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
  · have hrew : (∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (n : ℝ) ^ 2 * ((1 : ℝ) / (n : ℝ) ^ 3)) =
        ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnp : (0 : ℝ) < (n : ℝ) := by
        have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1
      field_simp [ne_of_gt hnp]
    rw [hrew]
    clear hrew
    induction m with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
          Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k))
          (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hblock : (1 / 2 : ℝ) ≤
          ∑ n ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) := by
        have hterm : ∀ n ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)),
            (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 1 / (n : ℝ) := by
          intro n hn
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have h1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
          have h2 : n ≤ 2 ^ (k + 1) := (Finset.mem_Icc.mp hn).2
          have h1p : (0 : ℝ) < (n : ℝ) := by
            exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1
          exact one_div_le_one_div_of_le h1p (by exact_mod_cast h2)
        have hsum_ge := Finset.sum_le_sum hterm
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_ge
        have hcard : 2 ^ (k + 1) + 1 - (2 ^ k + 1) = 2 ^ k := by
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega
        rw [hcard] at hsum_ge
        have hval : ((2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ (k + 1) : ℕ) : ℝ)) = 1 / 2 := by
          push_cast
          have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
          rw [pow_succ]
          field_simp [hne]
        linarith
      push_cast
      linarith

/-! ## H2: 1-Periodicity, Hermitian Real-Valuedness, Solenoidal Divergence-Free & Refutations -/

/-- Exact 1-periodicity along every coordinate axis via `Complex.exp_int_mul_two_pi_mul_I`. -/
theorem synthVec_periodic_axis (a : Wave → Fin 3 → ℂ) (x : Fin 3 → ℝ)
    (j i : Fin 3) (n : ℤ) :
    synthVec a (Function.update x j (x j + (n : ℝ))) i = synthVec a x i := by
  unfold synthVec
  congr 1
  ext k
  congr 1
  unfold eChar phase qVec
  have hsum : (∑ r : Fin 3, 2 * Real.pi * (k r : ℝ) * Function.update x j (x j + (n : ℝ)) r) =
      (∑ r : Fin 3, 2 * Real.pi * (k r : ℝ) * x r) + ((k j * n : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (f := fun r : Fin 3 => 2 * Real.pi * (k r : ℝ) * x r) _ (Finset.mem_univ j)]
    have hrest : ∑ r ∈ Finset.univ.erase j, 2 * Real.pi * (k r : ℝ) * Function.update x j (x j + (n : ℝ)) r =
        ∑ r ∈ Finset.univ.erase j, 2 * Real.pi * (k r : ℝ) * x r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [Function.update_self, hrest]
    push_cast
    ring
  rw [hsum, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hper : Complex.exp ((((k j * n : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
    have hcast : ((((k j * n : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        ((k j * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hcast]
    exact Complex.exp_int_mul_two_pi_mul_I (k j * n)
  rw [hper, mul_one]

/-- Exact 1-periodicity of scalar Fourier synthesis `synthScalar` along every coordinate axis. -/
theorem synthScalar_periodic_axis (c : Wave → ℂ) (x : Fin 3 → ℝ) (j : Fin 3) (n : ℤ) :
    synthScalar c (Function.update x j (x j + (n : ℝ))) = synthScalar c x :=
  synthVec_periodic_axis (fun k _ => c k) x j 0 n

/-- Positive Bridge H2a (Hermitian Real-Valuedness):
If `a` satisfies `a (-k) i = star (a k i)`, then `(synthVec a x i).im = 0` for all `x, i`. -/
theorem synthVec_im_eq_zero_of_hermitian {a : Wave → Fin 3 → ℂ}
    (hh : IsHermitian a) (x : Fin 3 → ℝ) (i : Fin 3) :
    (synthVec a x i).im = 0 := by
  have hstar : star (synthVec a x i) = synthVec a x i := by
    unfold synthVec
    rw [tsum_star]
    have hterm : (fun k : Wave => star (a k i * eChar k x)) =
        fun k => a (-k) i * eChar (-k) x := by
      ext k
      rw [star_mul', ← hh k i, star_eChar]
    rw [hterm]
    exact Equiv.tsum_eq (Equiv.neg Wave) (fun k => a k i * eChar k x)
  rw [Complex.star_def] at hstar
  exact Complex.conj_eq_iff_im.mp hstar

/-- Positive Bridge H2b (Pointwise Incompressibility from Modewise Solenoidal Orthogonality):
If `InWiener 1 a` and `IsSolenoidal a`, then `∑ j, ∂_j (synthVec a) x j = 0` everywhere. -/
theorem synthVec_div_eq_zero_of_solenoidal {a : Wave → Fin 3 → ℂ}
    (ha : InWiener 1 a) (hsol : IsSolenoidal a) (x : Fin 3 → ℝ) :
    (∑ j : Fin 3, synthVec (derivMode j a) x j) = 0 := by
  have hsum : ∀ j : Fin 3, Summable (fun k : Wave => derivMode j a k j * eChar k x) := by
    intro j
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) ha
    unfold derivMode
    rw [norm_mul, norm_mul, norm_mul, norm_eChar, mul_one, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (le_trans (abs_qVec_le_qNorm k j) (qNorm_le_wWeight_one k))
      (norm_coord_le_cNorm (a k) j) (norm_nonneg _) (le_of_lt (wWeight_pos 1 k))
  unfold synthVec
  rw [← Summable.tsum_finsetSum (fun j _ => hsum j)]
  have hzero : ∀ k : Wave, (∑ j : Fin 3, derivMode j a k j * eChar k x) = 0 := by
    intro k
    have hfac : (∑ j : Fin 3, derivMode j a k j * eChar k x) =
        (∑ j : Fin 3, (qVec k j : ℂ) * a k j) * (Complex.I * eChar k x) := by
      unfold derivMode
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, hsol k, zero_mul]
  simp [hzero]

/-- Refutation H2c (Single-Mode Non-Hermitian & Non-Solenoidal Counterexamples):
Placing `a(e_1) = (I, 0, 0)` (zero elsewhere) breaks both Hermitian real-valuedness
(`(synthVec a 0 0).im = 1 != 0`) and incompressibility (`div u(0) = -2*pi != 0`). -/
theorem non_hermitian_non_solenoidal_refutation :
    let k1 : Wave := fun j => if j = 0 then 1 else 0
    let a : Wave → Fin 3 → ℂ := fun k i => if k = k1 ∧ i = 0 then Complex.I else 0
    (synthVec a 0 0).im = 1 ∧
      (∑ j : Fin 3, synthVec (derivMode j a) 0 j) = (-2 * Real.pi : ℂ) := by
  intro k1 a
  have he0 : eChar k1 0 = 1 := by simp [eChar, phase]
  constructor
  · have hval : synthVec a 0 0 = Complex.I := by
      unfold synthVec
      rw [tsum_eq_single k1]
      · simp [a, he0]
      · intro k hk; simp [a, hk]
    rw [hval]
    simp
  · have hdiv : ∀ j : Fin 3, synthVec (derivMode j a) 0 j =
        if j = 0 then (-2 * Real.pi : ℂ) else 0 := by
      intro j
      unfold synthVec
      rw [tsum_eq_single k1]
      · by_cases hj : j = 0
        · subst hj
          simp [derivMode, a, k1, qVec, he0]
          ring_nf
          rw [Complex.I_sq]
          ring
        · simp [derivMode, a, hj]
      · intro k hk; simp [derivMode, a, hk]
    simp only [Fin.sum_univ_three, hdiv]
    simp

/-! ## H3: Discrete Fubini Cauchy-Product Convection Identity & Zero-Mode Cancellation -/

lemma summable_tsum_of_prod {α β E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : α × β → E} (hf : Summable f) :
    Summable (fun a => ∑' b, f (a, b)) := by
  have hsig : HasSum (fun p : (Σ _ : α, β) => f (p.1, p.2)) (∑' p, f p) :=
    ((Equiv.sigmaEquivProd α β).hasSum_iff).mpr hf.hasSum
  exact (hsig.sigma fun a => (hf.prod_factor a).hasSum).summable

/-- Exact discrete Cauchy-product identity on `Wave := Fin 3 → ℤ`:
for any norm-summable `f, g : Wave → ℂ`,
  `(∑' p, f p) * (∑' l, g l) = ∑' k, ∑' l, f (k - l) * g l`. -/
theorem tsum_mul_tsum_cauchy_wave {f g : Wave → ℂ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun l => ‖g l‖)) :
    (∑' p : Wave, f p) * (∑' l : Wave, g l) =
      ∑' k : Wave, ∑' l : Wave, f (k - l) * g l := by
  rw [tsum_mul_tsum_of_summable_norm hf hg]
  let e : Wave × Wave ≃ Wave × Wave :=
    { toFun := fun z => (z.1 - z.2, z.2)
      invFun := fun z => (z.1 + z.2, z.2)
      left_inv := fun ⟨k, l⟩ => by ext <;> simp
      right_inv := fun ⟨p, l⟩ => by ext <;> simp }
  rw [← Equiv.tsum_eq e (fun z : Wave × Wave => f z.1 * g z.2)]
  have hprod_norm : Summable (fun z : Wave × Wave => ‖f z.1 * g z.2‖) := by
    have hrew : (fun z : Wave × Wave => ‖f z.1 * g z.2‖) = fun z => ‖f z.1‖ * ‖g z.2‖ := by
      ext z; exact norm_mul _ _
    rw [hrew]
    exact hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod_e : Summable (fun z : Wave × Wave => f (z.1 - z.2) * g z.2) := by
    have hcomp : Summable (fun z : Wave × Wave => f (e z).1 * g (e z).2) :=
      (e.summable_iff).2 (Summable.of_norm hprod_norm)
    exact hcomp
  exact hprod_e.tsum_prod

/-- Positive Bridge H3a (Pointwise Convection Identity `(u . nabla) u = synth (convectionCoeff a)`):
For every `InWiener 1 a`, the synthesized velocity satisfies the exact pointwise product identity
  `∑ j, synthVec a x j * synthVec (derivMode j a) x i = synthVec (convectionCoeff a) x i`
(and `convectionCoeff_inWiener_zero` below proves `InWiener 0 (convectionCoeff a)`). -/
theorem synthVec_convection_eq {a : Wave → Fin 3 → ℂ} (ha : InWiener 1 a)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j : Fin 3, synthVec a x j * synthVec (derivMode j a) x i) =
      synthVec (convectionCoeff a) x i := by
  have hsum_u : ∀ j : Fin 3, Summable (fun p : Wave => ‖a p j * eChar p x‖) := by
    intro j
    have hrew : (fun p : Wave => ‖a p j * eChar p x‖) = fun p => ‖a p j‖ := by
      ext p; rw [norm_mul, norm_eChar, mul_one]
    rw [hrew]
    exact inWiener_summable_coord ha j
  have hsum_du : ∀ j : Fin 3, Summable (fun l : Wave => ‖derivMode j a l i * eChar l x‖) := by
    intro j
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) ha
    unfold derivMode
    rw [norm_mul, norm_mul, norm_mul, norm_eChar, mul_one, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (le_trans (abs_qVec_le_qNorm l j) (qNorm_le_wWeight_one l))
      (norm_coord_le_cNorm (a l) i) (norm_nonneg _) (le_of_lt (wWeight_pos 1 l))
  -- For each `j`, apply `tsum_mul_tsum_cauchy_wave` and pull out `eChar k x` via `eChar (k - l) x * eChar l x = eChar k x`.
  have hterm_j : ∀ j : Fin 3,
      synthVec a x j * synthVec (derivMode j a) x i =
        ∑' k : Wave, (∑' l : Wave, a (k - l) j * ((qVec l j : ℂ) * Complex.I) * a l i) * eChar k x := by
    intro j
    unfold synthVec
    rw [tsum_mul_tsum_cauchy_wave (hsum_u j) (hsum_du j)]
    congr 1
    ext k
    rw [← tsum_mul_right]
    congr 1
    ext l
    unfold derivMode
    have he : eChar (k - l) x * eChar l x = eChar k x := by
      rw [eChar_add, sub_add_cancel]
    calc (a (k - l) j * eChar (k - l) x) * (((qVec l j : ℂ) * Complex.I) * a l i * eChar l x)
        = (a (k - l) j * ((qVec l j : ℂ) * Complex.I) * a l i) * (eChar (k - l) x * eChar l x) := by
          ring
      _ = (a (k - l) j * ((qVec l j : ℂ) * Complex.I) * a l i) * eChar k x := by rw [he]
  have houter_sum : ∀ j : Fin 3,
      Summable (fun k : Wave =>
        (∑' l : Wave, a (k - l) j * ((qVec l j : ℂ) * Complex.I) * a l i) * eChar k x) := by
    intro j
    let e : Wave × Wave ≃ Wave × Wave :=
      { toFun := fun z => (z.1 - z.2, z.2)
        invFun := fun z => (z.1 + z.2, z.2)
        left_inv := fun ⟨k, l⟩ => by ext <;> simp
        right_inv := fun ⟨p, l⟩ => by ext <;> simp }
    have hprod_norm : Summable (fun z : Wave × Wave =>
        ‖a z.1 j * eChar z.1 x‖ * ‖derivMode j a z.2 i * eChar z.2 x‖) :=
      (hsum_u j).mul_of_nonneg (hsum_du j) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hprod_e : Summable (fun z : Wave × Wave =>
        (a (z.1 - z.2) j * eChar (z.1 - z.2) x) * (derivMode j a z.2 i * eChar z.2 x)) := by
      have h1 : Summable (fun z : Wave × Wave =>
          (a z.1 j * eChar z.1 x) * (derivMode j a z.2 i * eChar z.2 x)) := by
        refine Summable.of_norm ?_
        simpa [norm_mul] using hprod_norm
      exact (e.summable_iff).2 h1
    have hproj := summable_tsum_of_prod hprod_e
    have hrew : (fun k : Wave =>
        ∑' l : Wave, (a (k - l) j * eChar (k - l) x) * (derivMode j a l i * eChar l x)) =
        fun k => (∑' l : Wave, a (k - l) j * ((qVec l j : ℂ) * Complex.I) * a l i) * eChar k x := by
      ext k
      rw [← tsum_mul_right]
      congr 1; ext l
      unfold derivMode
      have he : eChar (k - l) x * eChar l x = eChar k x := by rw [eChar_add, sub_add_cancel]
      calc (a (k - l) j * eChar (k - l) x) * (((qVec l j : ℂ) * Complex.I) * a l i * eChar l x)
          = (a (k - l) j * ((qVec l j : ℂ) * Complex.I) * a l i) * (eChar (k - l) x * eChar l x) := by
            ring
        _ = (a (k - l) j * ((qVec l j : ℂ) * Complex.I) * a l i) * eChar k x := by rw [he]
    rwa [hrew] at hproj
  have hinner_sum : ∀ k : Wave, ∀ j : Fin 3,
      Summable (fun l : Wave => a (k - l) j * ((qVec l j : ℂ) * Complex.I) * a l i) := by
    intro k j
    refine Summable.of_norm ?_
    have hbound : ∀ l : Wave,
        ‖a (k - l) j * ((qVec l j : ℂ) * Complex.I) * a l i‖ ≤
          (∑' p : Wave, cNorm (a p)) * (wWeight 1 l * cNorm (a l)) := by
      intro l
      have h0 : Summable (fun p : Wave => cNorm (a p)) := by
        have h := inWiener_mono (Nat.zero_le 1) ha
        unfold InWiener wWeight at h
        simpa using h
      have hkle : cNorm (a (k - l)) ≤ ∑' p : Wave, cNorm (a p) :=
        h0.le_tsum (k - l) (fun _ _ => cNorm_nonneg _)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖a (k - l) j‖ ≤ ∑' p : Wave, cNorm (a p) :=
        le_trans (norm_coord_le_cNorm _ _) hkle
      have h2 : |qVec l j| * ‖a l i‖ ≤ wWeight 1 l * cNorm (a l) :=
        mul_le_mul (le_trans (abs_qVec_le_qNorm l j) (qNorm_le_wWeight_one l))
          (norm_coord_le_cNorm _ _) (norm_nonneg _) (le_of_lt (wWeight_pos 1 l))
      calc ‖a (k - l) j‖ * |qVec l j| * ‖a l i‖
          = ‖a (k - l) j‖ * (|qVec l j| * ‖a l i‖) := by ring
        _ ≤ (∑' p : Wave, cNorm (a p)) * (wWeight 1 l * cNorm (a l)) :=
            mul_le_mul h1 h2 (by positivity) (tsum_nonneg fun _ => cNorm_nonneg _)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (ha.mul_left _)
  simp_rw [hterm_j]
  rw [← Summable.tsum_finsetSum (fun j _ => houter_sum j)]
  unfold synthVec convectionCoeff
  congr 1
  ext k
  rw [← Finset.sum_mul, ← Summable.tsum_finsetSum (fun j _ => hinner_sum k j)]
  congr 1
  congr 1
  ext l
  rw [Finset.sum_mul]

/-- Positive Bridge H3b (Exact Zero-Mode Cancellation for Solenoidal Fields):
If `IsSolenoidal a`, then `convectionCoeff a 0 i = 0` term-by-term because
`a (-l) . q_l = -(a (-l) . q_{-l}) = 0` for every wavevector `l`! -/
theorem convectionCoeff_zero_eq_zero_of_solenoidal {a : Wave → Fin 3 → ℂ}
    (hsol : IsSolenoidal a) (i : Fin 3) :
    convectionCoeff a 0 i = 0 := by
  unfold convectionCoeff
  have hterm : ∀ l : Wave,
      (∑ j : Fin 3, a (0 - l) j * ((qVec l j : ℂ) * Complex.I)) * a l i = 0 := by
    intro l
    have hdot : (∑ j : Fin 3, a (0 - l) j * ((qVec l j : ℂ) * Complex.I)) =
        -(Complex.I * ∑ j : Fin 3, (qVec (-l) j : ℂ) * a (-l) j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0l : (0 - l : Wave) = -l := zero_sub l
      have hqneg : qVec (-l) j = -qVec l j := by unfold qVec; simp
      rw [h0l, hqneg, Complex.ofReal_neg]
      ring
    rw [hdot, hsol (-l), mul_zero, neg_zero, zero_mul]
  rw [show (fun l : Wave => (∑ j : Fin 3, a (0 - l) j * ((qVec l j : ℂ) * Complex.I)) * a l i) =
      fun _ => 0 from funext hterm, tsum_zero]

/-- Refutation H3c (Nonzero Zero-Mode Convection Without Incompressibility):
For the non-solenoidal 2-mode field `a(e_1) = (1, 0, 0)`, `a(-e_1) = (1, 1, 0)`,
the `l = -e_1` contribution to `convectionCoeff a 0 1` equals `-2 * pi * I != 0`
while all other terms vanish, refuting zero-mode cancellation without modewise
solenoidal orthogonality. -/
theorem non_solenoidal_nonzero_zero_mode_convection_refutation :
    let k1 : Wave := fun j => if j = 0 then 1 else 0
    let a : Wave → Fin 3 → ℂ := fun k i =>
      if k = k1 ∧ i = 0 then 1
      else if k = -k1 ∧ i = 0 then 1
      else if k = -k1 ∧ i = 1 then 1
      else 0
    convectionCoeff a 0 1 = -(2 * Real.pi : ℂ) * Complex.I := by
  intro k1 a
  have hne : (-k1 : Wave) ≠ k1 := by
    intro h
    have h0 := congrFun h 0
    simp [k1] at h0
  unfold convectionCoeff
  rw [tsum_eq_single (-k1)]
  · have hsub : (0 - (-k1) : Wave) = k1 := by ext j; simp
    rw [hsub]
    simp only [Fin.sum_univ_three]
    have h1 : a k1 0 = 1 := by simp [a]
    have h2 : a k1 1 = 0 := by simp [a, hne.symm]
    have h3 : a k1 2 = 0 := by simp [a]
    have h4 : a (-k1) 1 = 1 := by simp [a, hne]
    have hq0 : qVec (-k1) 0 = -(2 * Real.pi) := by unfold qVec; simp [k1]
    rw [h1, h2, h3, h4, hq0]
    simp
  · intro l hl
    have ha_zero : a l 1 = 0 := by
      simp [a, hl]
    rw [ha_zero, mul_zero]

/-! ## H4: Exact Fourier Pressure Reconstruction & Classical `C^{1,2}` 3D Navier-Stokes PDE Theorem -/

/-- Exact modewise algebraic Leray-pressure identity on `Wave`:
for every `k` and every solenoidal `a`,
  `convectionCoeff a k i + scalarDerivMode i (pressureCoeff a) k = lerayProj (convectionCoeff a) k i`,
matching the incompressible Navier-Stokes sign `(u . nabla) u + nabla p = P ((u . nabla) u)`! -/
theorem fourier_convection_add_pressureGrad_eq_leray_mode (a : Wave → Fin 3 → ℂ)
    (hsol : IsSolenoidal a) (k : Wave) (i : Fin 3) :
    convectionCoeff a k i + scalarDerivMode i (pressureCoeff a) k =
      lerayProj (convectionCoeff a) k i := by
  by_cases hk : k = 0
  · subst hk
    simp [scalarDerivMode, pressureCoeff, lerayProj, qVec,
      convectionCoeff_zero_eq_zero_of_solenoidal hsol i]
  · unfold scalarDerivMode pressureCoeff lerayProj
    rw [if_neg hk, if_neg hk]
    have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    set s : ℂ := ∑ j : Fin 3, (qVec k j : ℂ) * convectionCoeff a k j
    calc convectionCoeff a k i + (qVec k i : ℂ) * Complex.I * (Complex.I / (qNormSq k : ℂ) * s)
        = convectionCoeff a k i +
            (Complex.I * Complex.I) * ((qVec k i : ℂ) / (qNormSq k : ℂ) * s) := by ring
      _ = convectionCoeff a k i + (-1) * ((qVec k i : ℂ) / (qNormSq k : ℂ) * s) := by rw [hI2]
      _ = convectionCoeff a k i - (qVec k i : ℂ) / (qNormSq k : ℂ) * s := by ring

/-- Pointwise bound on the convection mode under any `A_1` summable majorant `M : Wave → ℝ`. -/
lemma norm_convectionCoeff_le_majorant {a : Wave → Fin 3 → ℂ} {M : Wave → ℝ}
    (hM_nn : ∀ k, 0 ≤ M k) (hM1 : Summable (fun k => wWeight 1 k * M k))
    (haM : ∀ k, cNorm (a k) ≤ M k) (k : Wave) (i : Fin 3) :
    ‖convectionCoeff a k i‖ ≤
      ∑' l : Wave, (3 * M (k - l)) * (wWeight 1 l * M l) := by
  have hM0 : Summable M := by
    refine Summable.of_nonneg_of_le hM_nn (fun l => ?_) hM1
    have h1 : (1 : ℝ) ≤ wWeight 1 l := by simp [wWeight]
    nlinarith [hM_nn l]
  have hsum_maj : Summable (fun l : Wave => (3 * M (k - l)) * (wWeight 1 l * M l)) := by
    have htop : ∀ l : Wave, (3 * M (k - l)) * (wWeight 1 l * M l) ≤
        (3 * ∑' p : Wave, M p) * (wWeight 1 l * M l) := by
      intro l
      have hle : M (k - l) ≤ ∑' p : Wave, M p := hM0.le_tsum (k - l) (fun _ _ => hM_nn _)
      have hwM : 0 ≤ wWeight 1 l * M l := mul_nonneg (le_of_lt (wWeight_pos 1 l)) (hM_nn l)
      nlinarith
    exact Summable.of_nonneg_of_le
      (fun l => mul_nonneg (mul_nonneg (by norm_num) (hM_nn _))
        (mul_nonneg (le_of_lt (wWeight_pos 1 l)) (hM_nn l))) htop (hM1.mul_left _)
  have hterm : ∀ l : Wave,
      ‖(∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)) * a l i‖ ≤
        (3 * M (k - l)) * (wWeight 1 l * M l) := by
    intro l
    rw [norm_mul]
    have hdot : ‖∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)‖ ≤
        3 * M (k - l) * wWeight 1 l := by
      calc ‖∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)‖
          ≤ ∑ j : Fin 3, ‖a (k - l) j * ((qVec l j : ℂ) * Complex.I)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, M (k - l) * wWeight 1 l := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (le_trans (norm_coord_le_cNorm _ _) (haM (k - l)))
              (le_trans (abs_qVec_le_qNorm l j) (qNorm_le_wWeight_one l))
              (abs_nonneg _) (hM_nn _)
        _ = 3 * M (k - l) * wWeight 1 l := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num; ring
    have ha_l : ‖a l i‖ ≤ M l := le_trans (norm_coord_le_cNorm _ _) (haM l)
    have h3_nn : 0 ≤ 3 * M (k - l) * wWeight 1 l :=
      mul_nonneg (mul_nonneg (by norm_num) (hM_nn _)) (le_of_lt (wWeight_pos 1 l))
    calc ‖∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)‖ * ‖a l i‖
        ≤ (3 * M (k - l) * wWeight 1 l) * M l :=
          mul_le_mul hdot ha_l (norm_nonneg _) h3_nn
      _ = (3 * M (k - l)) * (wWeight 1 l * M l) := by ring
  unfold convectionCoeff
  exact le_trans (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_maj))
    (Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_maj) hsum_maj)

/-- Summability of the discrete convolution majorant `convMajorant M k := ∑' l, 3 * M (k - l) * (wWeight 1 l * M l)`. -/
noncomputable def convMajorant (M : Wave → ℝ) (k : Wave) : ℝ :=
  ∑' l : Wave, (3 * M (k - l)) * (wWeight 1 l * M l)

lemma convMajorant_nonneg {M : Wave → ℝ} (hM_nn : ∀ k, 0 ≤ M k) (k : Wave) :
    0 ≤ convMajorant M k :=
  tsum_nonneg fun l => mul_nonneg (mul_nonneg (by norm_num) (hM_nn _))
    (mul_nonneg (le_of_lt (wWeight_pos 1 l)) (hM_nn l))

lemma summable_convMajorant {M : Wave → ℝ} (hM_nn : ∀ k, 0 ≤ M k)
    (hM1 : Summable (fun k => wWeight 1 k * M k)) :
    Summable (convMajorant M) := by
  have hM0 : Summable M := by
    refine Summable.of_nonneg_of_le hM_nn (fun l => ?_) hM1
    have h1 : (1 : ℝ) ≤ wWeight 1 l := by simp [wWeight]
    nlinarith [hM_nn l]
  let g : Wave × Wave → ℝ := fun z => (3 * M z.1) * (wWeight 1 z.2 * M z.2)
  have hprod : Summable g :=
    (hM0.mul_left 3).mul_of_nonneg hM1 (fun p => mul_nonneg (by norm_num) (hM_nn p))
      (fun l => mul_nonneg (le_of_lt (wWeight_pos 1 l)) (hM_nn l))
  have hinj : Function.Injective (fun z : Wave × Wave => (z.1 - z.2, z.2)) := by
    intro ⟨k1, l1⟩ ⟨k2, l2⟩ h
    have h1 : k1 - l1 = k2 - l2 := congrArg Prod.fst h
    have h2 : l1 = l2 := congrArg Prod.snd h
    subst h2
    exact Prod.ext (sub_left_injective h1) rfl
  have hprod_e : Summable (fun z : Wave × Wave => g (z.1 - z.2, z.2)) :=
    hprod.comp_injective hinj
  exact summable_tsum_of_prod hprod_e

/-- Positive Bridge H3a' (`InWiener 1 a -> InWiener 0 (convectionCoeff a)`):
Every `InWiener 1` velocity field has an `ell^1`-summable (`InWiener 0`) convection spectrum. -/
theorem convectionCoeff_inWiener_zero {a : Wave → Fin 3 → ℂ} (ha : InWiener 1 a) :
    InWiener 0 (convectionCoeff a) := by
  let M : Wave → ℝ := fun k => cNorm (a k)
  have hM_nn : ∀ k, 0 ≤ M k := fun k => cNorm_nonneg (a k)
  have hmaj_sum : Summable (convMajorant M) := summable_convMajorant hM_nn ha
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (le_of_lt (wWeight_pos 0 k)) (cNorm_nonneg _))
    (fun k => ?_) (hmaj_sum.mul_left 3)
  have hcoord : ∀ i : Fin 3, ‖convectionCoeff a k i‖ ≤ convMajorant M k :=
    fun i => norm_convectionCoeff_le_majorant hM_nn ha (fun _ => le_refl _) k i
  have hc : cNorm (convectionCoeff a k) ≤ 3 * convMajorant M k := by
    unfold cNorm
    have hsq : ∑ i : Fin 3, Complex.normSq (convectionCoeff a k i) ≤
        (3 * convMajorant M k) ^ 2 := by
      have hterm : ∀ i : Fin 3, Complex.normSq (convectionCoeff a k i) ≤ (convMajorant M k) ^ 2 := by
        intro i
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      have h3 : ∑ i : Fin 3, Complex.normSq (convectionCoeff a k i) ≤
          ∑ _i : Fin 3, (convMajorant M k) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have hnn : 0 ≤ (convMajorant M k) ^ 2 := sq_nonneg _
      norm_num at h3
      nlinarith
    rw [Real.sqrt_le_iff]
    exact ⟨mul_nonneg (by norm_num) (convMajorant_nonneg hM_nn k), hsq⟩
  simpa [wWeight] using hc

/-- Pointwise bound on `lerayProj h k i` and `pressureCoeff a k` from any coordinate bound `B k`. -/
lemma norm_lerayProj_le {h : Wave → Fin 3 → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ j : Fin 3, ‖h k j‖ ≤ B) (i : Fin 3) :
    ‖lerayProj h k i‖ ≤ 4 * B := by
  by_cases hk : k = 0
  · subst hk; simp [lerayProj]; linarith [hbound i]
  · unfold lerayProj
    rw [if_neg hk]
    have hq_pos : 0 < qNormSq k := qNormSq_pos_of_ne_zero hk
    have hdot : ‖((qVec k i : ℂ) / (qNormSq k : ℂ)) *
        (∑ j : Fin 3, (qVec k j : ℂ) * h k j)‖ ≤ 3 * B := by
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq_pos]
      have hsum : ‖∑ j : Fin 3, (qVec k j : ℂ) * h k j‖ ≤ 3 * qNorm k * B := by
        calc ‖∑ j : Fin 3, (qVec k j : ℂ) * h k j‖
            ≤ ∑ j : Fin 3, ‖(qVec k j : ℂ) * h k j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin 3, qNorm k * B := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (abs_qVec_le_qNorm k j) (hbound j) (norm_nonneg _) (qNorm_nonneg k)
          _ = 3 * qNorm k * B := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              norm_num; ring
      calc (|qVec k i| / qNormSq k) * ‖∑ j : Fin 3, (qVec k j : ℂ) * h k j‖
          ≤ (qNorm k / qNormSq k) * (3 * qNorm k * B) :=
            mul_le_mul (div_le_div_of_nonneg_right (abs_qVec_le_qNorm k i) (le_of_lt hq_pos))
              hsum (norm_nonneg _) (div_nonneg (qNorm_nonneg k) (le_of_lt hq_pos))
        _ = 3 * B := by
            have hsq : (qNorm k) * (qNorm k) = qNormSq k := by rw [← sq, qNorm_sq]
            have hne : qNormSq k ≠ 0 := ne_of_gt hq_pos
            field_simp [hne]
            nlinarith [hsq]
    calc ‖h k i - ((qVec k i : ℂ) / (qNormSq k : ℂ)) *
            (∑ j : Fin 3, (qVec k j : ℂ) * h k j)‖
        ≤ ‖h k i‖ + ‖((qVec k i : ℂ) / (qNormSq k : ℂ)) *
            (∑ j : Fin 3, (qVec k j : ℂ) * h k j)‖ := norm_sub_le _ _
      _ ≤ B + 3 * B := add_le_add (hbound i) hdot
      _ = 4 * B := by ring

lemma wWeight_one_mul_norm_pressureCoeff_le {a : Wave → Fin 3 → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ j : Fin 3, ‖convectionCoeff a k j‖ ≤ B) :
    wWeight 1 k * ‖pressureCoeff a k‖ ≤ 3 * B := by
  by_cases hk : k = 0
  · subst hk; simp [pressureCoeff]; linarith
  · unfold pressureCoeff
    rw [if_neg hk]
    have hq_pos : 0 < qNormSq k := qNormSq_pos_of_ne_zero hk
    have hq_ge1 : 1 ≤ qNorm k := by
      have hex : ∃ j : Fin 3, k j ≠ 0 := by
        by_contra hall; push Not at hall; exact hk (funext hall)
      rcases hex with ⟨j, hj⟩
      have hj1 : (1 : ℝ) ≤ |(k j : ℝ)| := by
        have : (1 : ℤ) ≤ |k j| := Int.one_le_abs hj
        exact_mod_cast this
      have hqj : 2 * Real.pi ≤ |qVec k j| := by
        unfold qVec
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
      exact le_trans (le_of_lt hpi) (le_trans hqj (abs_qVec_le_qNorm k j))
    have hw1 : wWeight 1 k = qNorm k := by
      simp [wWeight, max_eq_right hq_ge1]
    rw [hw1, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hq_pos]
    have hsum : ‖∑ j : Fin 3, (qVec k j : ℂ) * convectionCoeff a k j‖ ≤ 3 * qNorm k * B := by
      calc ‖∑ j : Fin 3, (qVec k j : ℂ) * convectionCoeff a k j‖
          ≤ ∑ j : Fin 3, ‖(qVec k j : ℂ) * convectionCoeff a k j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, qNorm k * B := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (abs_qVec_le_qNorm k j) (hbound j) (norm_nonneg _) (qNorm_nonneg k)
        _ = 3 * qNorm k * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num; ring
    calc qNorm k * (1 / qNormSq k * ‖∑ j : Fin 3, (qVec k j : ℂ) * convectionCoeff a k j‖)
        ≤ qNorm k * (1 / qNormSq k * (3 * qNorm k * B)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum (by positivity)) (qNorm_nonneg k)
      _ = 3 * B := by
          have hsq : qNorm k * qNorm k = qNormSq k := by rw [← sq, qNorm_sq]
          have hne : qNormSq k ≠ 0 := ne_of_gt hq_pos
          field_simp [hne]
          nlinarith [hsq]

/-- Positive Bridge H4a (Pointwise Pressure Reconstruction & Leray-Convection Decomposition):
For any `InWiener 1 a` with `IsSolenoidal a`, `pressureCoeff a` lies in `InWienerScalar 1`,
its synthesized scalar pressure `p(x) = synthScalar (pressureCoeff a) x` has exact
partial derivatives `partial_i p(x) = synthScalar (scalarDerivMode i (pressureCoeff a)) x`,
and satisfies the exact pointwise Navier-Stokes Hodge-Helmholtz decomposition:
  `(u(x) . nabla) u_i(x) + partial_i p(x) = synthVec (lerayProj (convectionCoeff a)) x i`. -/
theorem convection_add_pressureGrad_eq_leray {a : Wave → Fin 3 → ℂ}
    (ha : InWiener 1 a) (hsol : IsSolenoidal a) (x : Fin 3 → ℝ) (i : Fin 3) :
    InWienerScalar 1 (pressureCoeff a) ∧
    HasDerivAt (fun s : ℝ => synthScalar (pressureCoeff a) (Function.update x i s))
      (synthScalar (scalarDerivMode i (pressureCoeff a)) x) (x i) ∧
    (∑ j : Fin 3, synthVec a x j * synthVec (derivMode j a) x i) +
        synthScalar (scalarDerivMode i (pressureCoeff a)) x =
      synthVec (lerayProj (convectionCoeff a)) x i := by
  let M : Wave → ℝ := fun k => cNorm (a k)
  have hM_nn : ∀ k, 0 ≤ M k := fun k => cNorm_nonneg (a k)
  have hM1 : Summable (fun k => wWeight 1 k * M k) := ha
  have hmaj_sum : Summable (convMajorant M) := summable_convMajorant hM_nn hM1
  have hconv_le : ∀ k j, ‖convectionCoeff a k j‖ ≤ convMajorant M k :=
    fun k j => norm_convectionCoeff_le_majorant hM_nn hM1 (fun _ => le_refl _) k j
  have hp1 : InWienerScalar 1 (pressureCoeff a) := by
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (le_of_lt (wWeight_pos 1 k)) (norm_nonneg _))
      (fun k => wWeight_one_mul_norm_pressureCoeff_le (convMajorant_nonneg hM_nn k) (hconv_le k))
      (hmaj_sum.mul_left 3)
  refine ⟨hp1, synthScalar_hasPartialDeriv hp1 x i, ?_⟩
  rw [synthVec_convection_eq ha x i]
  have hsum_c : Summable (fun k : Wave => convectionCoeff a k i * eChar k x) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hmaj_sum
    rw [norm_mul, norm_eChar, mul_one]
    exact hconv_le k i
  have hsum_p : Summable (fun k : Wave => scalarDerivMode i (pressureCoeff a) k * eChar k x) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hp1
    unfold scalarDerivMode
    rw [norm_mul, norm_mul, norm_mul, norm_eChar, mul_one, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (le_trans (abs_qVec_le_qNorm k i) (qNorm_le_wWeight_one k)) (norm_nonneg _)
  unfold synthScalar synthVec
  rw [← hsum_c.tsum_add hsum_p]
  congr 1
  ext k
  rw [← add_mul, fourier_convection_add_pressureGrad_eq_leray_mode a hsol k i]

private lemma continuous_eChar (k : Wave) : Continuous (eChar k) := by
  unfold eChar phase
  have hphase : Continuous (fun x : Fin 3 → ℝ => ∑ j : Fin 3, qVec k j * x j) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hphase).mul continuous_const)

private lemma continuousOn_spaceTime_tsum
    {t0 t1 : ℝ} (b : ℝ → Wave → ℂ) {B : Wave → ℝ}
    (hb_cont : ∀ k, ContinuousOn (fun s => b s k) (Set.Icc t0 t1))
    (hB_sum : Summable B)
    (hb_le : ∀ s ∈ Set.Icc t0 t1, ∀ k, ‖b s k‖ ≤ B k) :
    ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => ∑' k : Wave, b tx.1 k * eChar k tx.2)
      (Set.Icc t0 t1 ×ˢ (Set.univ : Set (Fin 3 → ℝ))) := by
  refine continuousOn_tsum (fun k => ?_) hB_sum (fun k tx htx => ?_)
  · exact ((hb_cont k).comp continuous_fst.continuousOn (fun tx htx => htx.1)).mul
      ((continuous_eChar k).comp continuous_snd).continuousOn
  · rw [norm_mul, norm_eChar, mul_one]
    exact hb_le tx.1 htx.1 k

private lemma fourierIntegralSolution_joint_continuous
    {nu t0 t1 : ℝ} (hnu : 0 ≤ nu) (ht01 : t0 < t1)
    {a : ℝ → Wave → Fin 3 → ℂ} {M : Wave → ℝ}
    (hM_nn : ∀ k, 0 ≤ M k)
    (hM2 : Summable (fun k => wWeight 2 k * M k))
    (haM : ∀ t ∈ Set.Icc t0 t1, ∀ k, cNorm (a t k) ≤ M k)
    (hrhs_cont : ∀ k i, ContinuousOn (fun s => nsRhsMode nu (a s) k i) (Set.Icc t0 t1))
    (hinteg : ∀ t ∈ Set.Icc t0 t1, ∀ k i,
      a t k i = a t0 k i + ∫ s in t0..t, nsRhsMode nu (a s) k i) :
    let stDomain : Set (ℝ × (Fin 3 → ℝ)) := Set.Icc t0 t1 ×ˢ (Set.univ : Set (Fin 3 → ℝ))
    (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => (synthVec (a tx.1) tx.2 i).re) stDomain) ∧
    (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => (synthVec (nsRhsMode nu (a tx.1)) tx.2 i).re) stDomain) ∧
    (∀ j i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => (synthVec (derivMode j (a tx.1)) tx.2 i).re) stDomain) ∧
    (∀ l j i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
      (synthVec (derivMode l (derivMode j (a tx.1))) tx.2 i).re) stDomain) ∧
    ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => (synthScalar (pressureCoeff (a tx.1)) tx.2).re) stDomain ∧
    (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
      (synthScalar (scalarDerivMode i (pressureCoeff (a tx.1))) tx.2).re) stDomain) := by
  intro stDomain
  have hM1 : Summable (fun k => wWeight 1 k * M k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (le_of_lt (wWeight_pos 1 k)) (hM_nn k))
      (fun k => mul_le_mul_of_nonneg_right (wWeight_mono (by norm_num : 1 ≤ 2) k) (hM_nn k)) hM2
  have hM0 : Summable M :=
    Summable.of_nonneg_of_le hM_nn
      (fun k => by
        simpa [wWeight] using
          mul_le_mul_of_nonneg_right (wWeight_mono (by norm_num : 0 ≤ 2) k) (hM_nn k)) hM2
  have hmaj_sum : Summable (convMajorant M) := summable_convMajorant hM_nn hM1
  have ha_cont : ∀ k i, ContinuousOn (fun s => a s k i) (Set.Icc t0 t1) := by
    intro k i
    have hprim : ContinuousOn (fun s => a t0 k i + ∫ r in t0..s, nsRhsMode nu (a r) k i)
        (Set.Icc t0 t1) := by
      refine continuousOn_const.add ?_
      have hint : MeasureTheory.IntegrableOn (fun r => nsRhsMode nu (a r) k i)
          (Set.uIcc t0 t1) MeasureTheory.volume := by
        rw [Set.uIcc_of_le (le_of_lt ht01)]
        exact (hrhs_cont k i).integrableOn_Icc
      have hcont := intervalIntegral.continuousOn_primitive_interval hint
      simpa [Set.uIcc_of_le (le_of_lt ht01)] using hcont
    exact hprim.congr (fun s hs => hinteg s hs k i)
  have hconv_cont : ∀ k i, ContinuousOn (fun s => convectionCoeff (a s) k i) (Set.Icc t0 t1) := by
    intro k i
    have hterm_sum : Summable (fun l : Wave => (3 * M (k - l)) * (wWeight 1 l * M l)) := by
      have htop : ∀ l : Wave, (3 * M (k - l)) * (wWeight 1 l * M l) ≤
          (3 * ∑' r : Wave, M r) * (wWeight 1 l * M l) := by
        intro l
        have hle : M (k - l) ≤ ∑' r : Wave, M r := hM0.le_tsum (k - l) (fun _ _ => hM_nn _)
        have hwM : 0 ≤ wWeight 1 l * M l := mul_nonneg (le_of_lt (wWeight_pos 1 l)) (hM_nn l)
        nlinarith
      exact Summable.of_nonneg_of_le
        (fun l => mul_nonneg (mul_nonneg (by norm_num) (hM_nn _))
          (mul_nonneg (le_of_lt (wWeight_pos 1 l)) (hM_nn l))) htop (hM1.mul_left _)
    refine continuousOn_tsum (fun l => ?_) hterm_sum (fun l s hs => ?_)
    · exact (continuousOn_finsetSum _ fun j _ => (ha_cont (k - l) j).mul continuousOn_const).mul
        (ha_cont l i)
    · rw [norm_mul]
      have hsum_le : ‖∑ j : Fin 3, a s (k - l) j * ((qVec l j : ℂ) * Complex.I)‖ ≤
          3 * M (k - l) * wWeight 1 l := by
        calc ‖∑ j : Fin 3, a s (k - l) j * ((qVec l j : ℂ) * Complex.I)‖
            ≤ ∑ j : Fin 3, ‖a s (k - l) j * ((qVec l j : ℂ) * Complex.I)‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin 3, M (k - l) * wWeight 1 l := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (le_trans (norm_coord_le_cNorm _ j) (haM s hs (k - l)))
                (le_trans (abs_qVec_le_qNorm l j) (qNorm_le_wWeight_one l))
                (abs_nonneg _) (hM_nn _)
          _ = 3 * M (k - l) * wWeight 1 l := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              norm_num; ring
      have hal_le : ‖a s l i‖ ≤ M l := le_trans (norm_coord_le_cNorm _ i) (haM s hs l)
      calc ‖∑ j : Fin 3, a s (k - l) j * ((qVec l j : ℂ) * Complex.I)‖ * ‖a s l i‖
          ≤ (3 * M (k - l) * wWeight 1 l) * M l :=
            mul_le_mul hsum_le hal_le (norm_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) (hM_nn _)) (le_of_lt (wWeight_pos 1 l)))
        _ = (3 * M (k - l)) * (wWeight 1 l * M l) := by ring
  have hpress_cont : ∀ k, ContinuousOn (fun s => pressureCoeff (a s) k) (Set.Icc t0 t1) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [pressureCoeff]; exact continuousOn_const
    · have hrew : (fun s => pressureCoeff (a s) k) =
          fun s => (Complex.I / (qNormSq k : ℂ)) *
            ∑ j : Fin 3, (qVec k j : ℂ) * convectionCoeff (a s) k j := by
        ext s; unfold pressureCoeff; rw [if_neg hk]
      rw [hrew]
      exact continuousOn_const.mul
        (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hconv_cont k j))
  let U : Wave → ℝ := fun k => nu * (wWeight 2 k * M k) + 4 * convMajorant M k
  have hU_sum : Summable U := (hM2.mul_left nu).add (hmaj_sum.mul_left 4)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_spaceTime_tsum (fun s k => a s k i) (fun k => ha_cont k i) hM0
        (fun s hs k => le_trans (norm_coord_le_cNorm _ i) (haM s hs k)))
  · intro i
    exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_spaceTime_tsum (fun s k => nsRhsMode nu (a s) k i) (fun k => hrhs_cont k i) hU_sum
        (fun s hs k => by
          unfold nsRhsMode laplacianMode
          have hlap : ‖(nu : ℂ) * (-(qNormSq k : ℂ) * a s k i)‖ ≤ nu * (wWeight 2 k * M k) := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnu, abs_of_nonneg (qNormSq_nonneg k)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (qNormSq_le_wWeight_two k)
                (le_trans (norm_coord_le_cNorm _ _) (haM s hs k))
                (norm_nonneg _) (le_of_lt (wWeight_pos 2 k))) hnu
          have hconv_s : ∀ j, ‖convectionCoeff (a s) k j‖ ≤ convMajorant M k :=
            fun j => norm_convectionCoeff_le_majorant hM_nn hM1 (haM s hs) k j
          have hleray : ‖lerayProj (convectionCoeff (a s)) k i‖ ≤ 4 * convMajorant M k :=
            norm_lerayProj_le (convMajorant_nonneg hM_nn k) hconv_s i
          exact le_trans (norm_sub_le _ _) (add_le_add hlap hleray)))
  · intro j i
    exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_spaceTime_tsum (fun s k => derivMode j (a s) k i)
        (fun k => continuousOn_const.mul (ha_cont k i)) hM1
        (fun s hs k => by
          unfold derivMode
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (le_trans (abs_qVec_le_qNorm k j) (qNorm_le_wWeight_one k))
            (le_trans (norm_coord_le_cNorm _ i) (haM s hs k))
            (norm_nonneg _) (le_of_lt (wWeight_pos 1 k))))
  · intro l j i
    exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_spaceTime_tsum (fun s k => derivMode l (derivMode j (a s)) k i)
        (fun k => continuousOn_const.mul (continuousOn_const.mul (ha_cont k i))) hM2
        (fun s hs k => by
          unfold derivMode
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have hw2 : wWeight 1 k * wWeight 1 k = wWeight 2 k := by simp [wWeight, sq]
          have h1 : |qVec k l| ≤ wWeight 1 k :=
            le_trans (abs_qVec_le_qNorm k l) (qNorm_le_wWeight_one k)
          have h2 : |qVec k j| ≤ wWeight 1 k :=
            le_trans (abs_qVec_le_qNorm k j) (qNorm_le_wWeight_one k)
          have hprod : |qVec k l| * |qVec k j| ≤ wWeight 2 k := by
            rw [← hw2]
            exact mul_le_mul h1 h2 (abs_nonneg _) (le_of_lt (wWeight_pos 1 k))
          calc |qVec k l| * (|qVec k j| * 1 * ‖a s k i‖)
              = (|qVec k l| * |qVec k j|) * ‖a s k i‖ := by ring
            _ ≤ wWeight 2 k * M k :=
              mul_le_mul hprod (le_trans (norm_coord_le_cNorm _ i) (haM s hs k))
                (norm_nonneg _) (le_of_lt (wWeight_pos 2 k))))
  · exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_spaceTime_tsum (fun s k => pressureCoeff (a s) k) hpress_cont (hmaj_sum.mul_left 3)
        (fun s hs k => by
          have h1 : (1 : ℝ) ≤ wWeight 1 k := by simp [wWeight]
          have hle := wWeight_one_mul_norm_pressureCoeff_le (convMajorant_nonneg hM_nn k)
            (fun j => norm_convectionCoeff_le_majorant hM_nn hM1 (haM s hs) k j)
          nlinarith [norm_nonneg (pressureCoeff (a s) k)]))
  · intro i
    exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_spaceTime_tsum (fun s k => scalarDerivMode i (pressureCoeff (a s)) k)
        (fun k => continuousOn_const.mul (hpress_cont k)) (hmaj_sum.mul_left 3)
        (fun s hs k => by
          unfold scalarDerivMode
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hle := wWeight_one_mul_norm_pressureCoeff_le (convMajorant_nonneg hM_nn k)
            (fun j => norm_convectionCoeff_le_majorant hM_nn hM1 (haM s hs) k j)
          exact le_trans
            (mul_le_mul_of_nonneg_right
              (le_trans (abs_qVec_le_qNorm k i) (qNorm_le_wWeight_one k)) (norm_nonneg _)) hle))

/-- Positive Bridge H4b (End-to-End Axiom-Free Fourier-to-Classical `C^{1,2}` 3D Periodic Navier-Stokes PDE Theorem):
Let `a : ℝ → Wave → Fin 3 → ℂ` be a family of Hermitian, solenoidal Fourier modes
on `[t0, t1]` (`t0 < t1`) admitting a uniform `InWiener 2` majorant `M : Wave → ℝ`
(`Summable (fun k => wWeight 2 k * M k)` and `cNorm (a t k) <= M k` on `[t0, t1]`),
such that for each mode `k, i`, `s ↦ nsRhsMode nu (a s) k i` is continuous on `[t0, t1]`
and satisfies the modewise Duhamel/integral Navier-Stokes identity
  `a t k i = a t0 k i + ∫ s in t0..t, nsRhsMode nu (a s) k i` for all `t ∈ [t0, t1]`.
Then the synthesized real velocity `u(t, x, i) := (synthVec (a t) x i).re` and
real pressure `p(t, x) := (synthScalar (pressureCoeff (a t)) x).re` satisfy:
1. Spatial `ContDiff ℝ 2 (fun x => u t x i)` for all `t ∈ [t0, t1]`, AND joint space-time
   continuity on `[t0, t1] × ℝ^3` of `u`, `∂_t u`, all first and second spatial derivatives
   `∂_j u` and `∂_l ∂_j u`, `p`, and `∂_i p`;
2. Exact 1-periodicity along every coordinate axis for BOTH `u` and `p`;
3. Pointwise incompressibility `∑ j, ∂_j u_j(t, x) = 0` with every `∂_j u_j` witnessed by `HasDerivAt`;
4. Exact temporal `HasDerivAt` (`∂_t u`), first and second spatial `HasDerivAt` partials of `u`,
   first spatial `HasDerivAt` partial `∂_i p` of `p`, and the pointwise 3D periodic
   Navier-Stokes momentum PDE:
     `dt_u + ∑ j, u t x j * du_j_i + dp_i = nu * ∑ j, d2u_j_i`
   at EVERY `t ∈ (t0, t1)`, `x ∈ ℝ^3`, `i ∈ Fin 3`. -/
theorem fourierIntegralSolution_to_classical_navier_stokes_pde
    {nu t0 t1 : ℝ} (hnu : 0 ≤ nu) (ht01 : t0 < t1)
    {a : ℝ → Wave → Fin 3 → ℂ} {M : Wave → ℝ}
    (hM_nn : ∀ k, 0 ≤ M k)
    (hM2 : Summable (fun k => wWeight 2 k * M k))
    (haM : ∀ t ∈ Set.Icc t0 t1, ∀ k, cNorm (a t k) ≤ M k)
    (hherm : ∀ t ∈ Set.Icc t0 t1, IsHermitian (a t))
    (hsol : ∀ t ∈ Set.Icc t0 t1, IsSolenoidal (a t))
    (hrhs_cont : ∀ k i, ContinuousOn (fun s => nsRhsMode nu (a s) k i) (Set.Icc t0 t1))
    (hinteg : ∀ t ∈ Set.Icc t0 t1, ∀ k i,
      a t k i = a t0 k i + ∫ s in t0..t, nsRhsMode nu (a s) k i) :
    let u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun t x i => (synthVec (a t) x i).re
    let p : ℝ → (Fin 3 → ℝ) → ℝ := fun t x => (synthScalar (pressureCoeff (a t)) x).re
    let stDomain : Set (ℝ × (Fin 3 → ℝ)) := Set.Icc t0 t1 ×ˢ (Set.univ : Set (Fin 3 → ℝ))
    -- (1) Spatial C^2 regularity on `[t0, t1]` and joint space-time continuity of `u, ∂_t u, ∂_j u, ∂_l ∂_j u, p, ∂_i p`
    ((∀ t ∈ Set.Icc t0 t1, ∀ i, ContDiff ℝ 2 (fun x => u t x i)) ∧
     (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => u tx.1 tx.2 i) stDomain) ∧
     (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => (synthVec (nsRhsMode nu (a tx.1)) tx.2 i).re) stDomain) ∧
     (∀ j i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => (synthVec (derivMode j (a tx.1)) tx.2 i).re) stDomain) ∧
     (∀ l j i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
       (synthVec (derivMode l (derivMode j (a tx.1))) tx.2 i).re) stDomain) ∧
     ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => p tx.1 tx.2) stDomain ∧
     (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
       (synthScalar (scalarDerivMode i (pressureCoeff (a tx.1))) tx.2).re) stDomain)) ∧
    -- (2) Exact 1-periodicity of both velocity `u` and pressure `p`
    ((∀ t x j i (n : ℤ), u t (Function.update x j (x j + (n : ℝ))) i = u t x i) ∧
     (∀ t x j (n : ℤ), p t (Function.update x j (x j + (n : ℝ))) = p t x)) ∧
    -- (3) Pointwise incompressibility on `[t0, t1]` with explicit `HasDerivAt` partials
    (∀ t ∈ Set.Icc t0 t1, ∀ x,
      (∀ j, HasDerivAt (fun r => u t (Function.update x j r) j)
        ((synthVec (derivMode j (a t)) x j).re) (x j)) ∧
      (∑ j : Fin 3, (synthVec (derivMode j (a t)) x j).re) = 0) ∧
    -- (4) Exact pointwise classical `C^{1,2}` 3D Navier-Stokes PDE on `(t0, t1) x ℝ^3`
    (∀ t ∈ Set.Ioo t0 t1, ∀ x i,
      let dt_u := (synthVec (nsRhsMode nu (a t)) x i).re
      let du_j := fun j => (synthVec (derivMode j (a t)) x i).re
      let d2u_lj := fun l j => (synthVec (derivMode l (derivMode j (a t))) x i).re
      let conv_i := ∑ j : Fin 3, u t x j * du_j j
      let dp_i := (synthScalar (scalarDerivMode i (pressureCoeff (a t))) x).re
      let lap_i := ∑ j : Fin 3, d2u_lj j j
      ContinuousOn (fun s => (synthVec (nsRhsMode nu (a s)) x i).re) (Set.Icc t0 t1) ∧
      HasDerivAt (fun s => u s x i) dt_u t ∧
      (∀ j, HasDerivAt (fun r => u t (Function.update x j r) i) (du_j j) (x j)) ∧
      (∀ l j, HasDerivAt (fun r => (synthVec (derivMode j (a t)) (Function.update x l r) i).re)
        (d2u_lj l j) (x l)) ∧
      HasDerivAt (fun s => p t (Function.update x i s)) dp_i (x i) ∧
      dt_u + conv_i + dp_i = nu * lap_i) := by
  intro u p stDomain
  have hM1 : Summable (fun k => wWeight 1 k * M k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (le_of_lt (wWeight_pos 1 k)) (hM_nn k))
      (fun k => mul_le_mul_of_nonneg_right (wWeight_mono (by norm_num : 1 ≤ 2) k) (hM_nn k)) hM2
  have ha2 : ∀ t ∈ Set.Icc t0 t1, InWiener 2 (a t) := fun t ht =>
    Summable.of_nonneg_of_le (fun k => mul_nonneg (le_of_lt (wWeight_pos 2 k)) (cNorm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (haM t ht k) (le_of_lt (wWeight_pos 2 k))) hM2
  have ha1 : ∀ t ∈ Set.Icc t0 t1, InWiener 1 (a t) := fun t ht =>
    inWiener_mono (by norm_num : 1 ≤ 2) (ha2 t ht)
  have hmaj_sum : Summable (convMajorant M) := summable_convMajorant hM_nn hM1
  have hjoint := fourierIntegralSolution_joint_continuous hnu ht01 hM_nn hM2 haM hrhs_cont hinteg
  refine ⟨⟨fun t ht i => Complex.reCLM.contDiff.comp (synthVec_contDiff_two (ha2 t ht) i), hjoint⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t x j i n
    dsimp only [u]
    rw [synthVec_periodic_axis]
  · intro t x j n
    dsimp only [p]
    rw [synthScalar_periodic_axis]
  · intro t ht x
    refine ⟨fun j => Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x j)
      (synthVec_hasPartialDeriv (ha1 t ht) x j j), ?_⟩
    have hdiv := synthVec_div_eq_zero_of_solenoidal (ha1 t ht) (hsol t ht) x
    have hre : (∑ j : Fin 3, synthVec (derivMode j (a t)) x j).re = 0 := by rw [hdiv]; simp
    simpa [Complex.re_sum] using hre
  · intro t ht x i
    have ht_icc : t ∈ Set.Icc t0 t1 := Set.Ioo_subset_Icc_self ht
    let U : Wave → ℝ := fun k => nu * (wWeight 2 k * M k) + 4 * convMajorant M k
    have hU_sum : Summable U := (hM2.mul_left nu).add (hmaj_sum.mul_left 4)
    have hU_bound : ∀ s ∈ Set.Icc t0 t1, ∀ k : Wave,
        ‖nsRhsMode nu (a s) k i * eChar k x‖ ≤ U k := by
      intro s hs k
      rw [norm_mul, norm_eChar, mul_one]
      unfold nsRhsMode laplacianMode
      have hlap : ‖(nu : ℂ) * (-(qNormSq k : ℂ) * a s k i)‖ ≤ nu * (wWeight 2 k * M k) := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnu, abs_of_nonneg (qNormSq_nonneg k)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (qNormSq_le_wWeight_two k)
            (le_trans (norm_coord_le_cNorm _ _) (haM s hs k))
            (norm_nonneg _) (le_of_lt (wWeight_pos 2 k))) hnu
      have hconv_s : ∀ j, ‖convectionCoeff (a s) k j‖ ≤ convMajorant M k :=
        fun j => norm_convectionCoeff_le_majorant hM_nn hM1 (haM s hs) k j
      have hleray : ‖lerayProj (convectionCoeff (a s)) k i‖ ≤ 4 * convMajorant M k :=
        norm_lerayProj_le (convMajorant_nonneg hM_nn k) hconv_s i
      exact le_trans (norm_sub_le _ _) (add_le_add hlap hleray)
    -- Modewise time derivative on `(t0, t1)` via FTC on `[t0, t1]`.
    have hmode_deriv : ∀ k : Wave, ∀ s ∈ Set.Ioo t0 t1,
        HasDerivAt (fun r => a r k i * eChar k x)
          (nsRhsMode nu (a s) k i * eChar k x) s := by
      intro k s hs
      have hmem : Set.Icc t0 t1 ∈ nhds s := Icc_mem_nhds hs.1 hs.2
      have hint_s : IntervalIntegrable (fun r => nsRhsMode nu (a r) k i)
          MeasureTheory.volume t0 s :=
        ((hrhs_cont k i).intervalIntegrable_of_Icc (le_of_lt ht01)).mono_set
          (by
            rw [Set.uIcc_of_le (le_of_lt ht01)]
            exact Set.uIcc_subset_Icc ⟨le_refl t0, le_of_lt ht01⟩ (Set.Ioo_subset_Icc_self hs))
      have hftc : HasDerivAt (fun r => a t0 k i + ∫ r' in t0..r, nsRhsMode nu (a r') k i)
          (nsRhsMode nu (a s) k i) s := by
        have hcont_at : ContinuousAt (fun r => nsRhsMode nu (a r) k i) s :=
          (hrhs_cont k i).continuousAt hmem
        have hmeas : StronglyMeasurableAtFilter
            (fun r => nsRhsMode nu (a r) k i) (nhds s) MeasureTheory.volume :=
          ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            ((hrhs_cont k i).mono Set.Ioo_subset_Icc_self) s hs
        have h0 := intervalIntegral.integral_hasDerivAt_right hint_s hmeas hcont_at
        have hadd := (hasDerivAt_const s (a t0 k i)).add h0
        have hval : (0 : ℂ) + nsRhsMode nu (a s) k i = nsRhsMode nu (a s) k i := zero_add _
        rwa [hval] at hadd
      have heq_nhds : (fun r => a r k i) =ᶠ[nhds s]
          (fun r => a t0 k i + ∫ r' in t0..r, nsRhsMode nu (a r') k i) := by
        filter_upwards [hmem] with r hr
        exact hinteg r hr k i
      exact (hftc.congr_of_eventuallyEq heq_nhds).mul_const (eChar k x)
    -- Apply `hasDerivAt_tsum_of_isPreconnected` on the open interval `Set.Ioo t0 t1`!
    have hsum_t : Summable (fun k : Wave => a t k i * eChar k x) := by
      refine Summable.of_norm ?_
      have hrew : (fun k : Wave => ‖a t k i * eChar k x‖) = fun k => ‖a t k i‖ := by
        ext k; rw [norm_mul, norm_eChar, mul_one]
      rw [hrew]
      exact inWiener_summable_coord (ha2 t ht_icc) i
    have htsum_deriv : HasDerivAt (fun s => synthVec (a s) x i)
        (synthVec (nsRhsMode nu (a t)) x i) t :=
      hasDerivAt_tsum_of_isPreconnected hU_sum isOpen_Ioo isPreconnected_Ioo
        (fun k s hs => hmode_deriv k s hs)
        (fun k s hs => hU_bound s (Set.Ioo_subset_Icc_self hs) k) ht hsum_t ht
    have hdt_cont : ContinuousOn (fun s => (synthVec (nsRhsMode nu (a s)) x i).re) (Set.Icc t0 t1) := by
      have hcont_c : ContinuousOn (fun s => synthVec (nsRhsMode nu (a s)) x i) (Set.Icc t0 t1) :=
        continuousOn_tsum (fun k => (hrhs_cont k i).mul continuousOn_const) hU_sum
          (fun k s hs => hU_bound s hs k)
      exact Complex.reCLM.continuous.comp_continuousOn hcont_c
    have hdt_re : HasDerivAt (fun s => u s x i) (synthVec (nsRhsMode nu (a t)) x i).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t htsum_deriv
    have hdu_re : ∀ j, HasDerivAt (fun r => u t (Function.update x j r) i)
        ((synthVec (derivMode j (a t)) x i).re) (x j) := fun j =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x j)
        (synthVec_hasPartialDeriv (ha1 t ht_icc) x j i)
    have hlap_full := synthVec_laplacian_eq (ha2 t ht_icc) x i
    have hd2u_re : ∀ l j,
        HasDerivAt (fun r => (synthVec (derivMode j (a t)) (Function.update x l r) i).re)
          ((synthVec (derivMode l (derivMode j (a t))) x i).re) (x l) := fun l j =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x l)
        (synthVec_hasPartialDeriv (derivMode_inWiener_one (ha2 t ht_icc) j) x l i)
    have hpress := convection_add_pressureGrad_eq_leray (ha1 t ht_icc) (hsol t ht_icc) x i
    have hdp_re : HasDerivAt (fun s => p t (Function.update x i s))
        (synthScalar (scalarDerivMode i (pressureCoeff (a t))) x).re (x i) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x i) hpress.2.1
    refine ⟨hdt_cont, hdt_re, hdu_re, hd2u_re, hdp_re, ?_⟩
    -- Combine complex identities and take real parts using Hermitian real-valuedness!
    have hsum_lap : Summable (fun k : Wave => ((nu : ℂ) * laplacianMode (a t) k i) * eChar k x) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hM2.mul_left nu)
      unfold laplacianMode
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_eChar, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnu,
        abs_of_nonneg (qNormSq_nonneg k)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (qNormSq_le_wWeight_two k)
          (le_trans (norm_coord_le_cNorm _ _) (haM t ht_icc k))
          (norm_nonneg _) (le_of_lt (wWeight_pos 2 k))) hnu
    have hsum_leray : Summable (fun k : Wave => lerayProj (convectionCoeff (a t)) k i * eChar k x) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hmaj_sum.mul_left 4)
      rw [norm_mul, norm_eChar, mul_one]
      exact norm_lerayProj_le (convMajorant_nonneg hM_nn k)
        (fun j => norm_convectionCoeff_le_majorant hM_nn hM1 (haM t ht_icc) k j) i
    have hrhs_split : synthVec (nsRhsMode nu (a t)) x i =
        (nu : ℂ) * synthVec (laplacianMode (a t)) x i -
          synthVec (lerayProj (convectionCoeff (a t))) x i := by
      unfold synthVec nsRhsMode
      have hsub : (fun k : Wave => ((nu : ℂ) * laplacianMode (a t) k i -
            lerayProj (convectionCoeff (a t)) k i) * eChar k x) =
          fun k => ((nu : ℂ) * laplacianMode (a t) k i) * eChar k x -
            lerayProj (convectionCoeff (a t)) k i * eChar k x := by
        ext k; ring
      rw [hsub, hsum_lap.tsum_sub hsum_leray]
      congr 1
      have hmul : (fun k : Wave => ((nu : ℂ) * laplacianMode (a t) k i) * eChar k x) =
          fun k => (nu : ℂ) * (laplacianMode (a t) k i * eChar k x) := by ext k; ring
      rw [hmul, tsum_mul_left]
    -- Complex momentum identity: `dt_u_C + conv_C + dp_C = nu * lap_C`.
    have hcomplex_pde : synthVec (nsRhsMode nu (a t)) x i +
        (∑ j : Fin 3, synthVec (a t) x j * synthVec (derivMode j (a t)) x i) +
        synthScalar (scalarDerivMode i (pressureCoeff (a t))) x =
        (nu : ℂ) * synthVec (laplacianMode (a t)) x i := by
      rw [hrhs_split, add_assoc, hpress.2.2]
      ring
    -- Take real part; since `synthVec (a t) x j` has zero imaginary part (Hermitian!),
    -- `(synthVec (a t) x j * synthVec (derivMode j (a t)) x i).re = u t x j * (synthVec (derivMode j (a t)) x i).re`!
    have hre_pde := congrArg Complex.re hcomplex_pde
    simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre_pde
    have hconv_re : (∑ j : Fin 3,
        ((synthVec (a t) x j).re * (synthVec (derivMode j (a t)) x i).re -
          (synthVec (a t) x j).im * (synthVec (derivMode j (a t)) x i).im)) =
        ∑ j : Fin 3, u t x j * (synthVec (derivMode j (a t)) x i).re := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [synthVec_im_eq_zero_of_hermitian (hherm t ht_icc) x j, zero_mul, sub_zero]
    rw [hconv_re] at hre_pde
    have hlap_re : (synthVec (laplacianMode (a t)) x i).re =
        ∑ j : Fin 3, (synthVec (derivMode j (derivMode j (a t))) x i).re := by
      rw [← hlap_full.2, Complex.re_sum]
    rw [hlap_re] at hre_pde
    exact hre_pde

end Navier.FourierClassicalSynthesisHypotheses
