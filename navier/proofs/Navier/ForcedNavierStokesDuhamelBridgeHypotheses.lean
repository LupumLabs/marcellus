import Mathlib
import Navier.FourierClassicalSynthesisHypotheses

/-!
# Forced 3D Periodic Navier-Stokes Duhamel-to-Classical Bridge & Exact Fourier Conservation Laws

Ambitious in-house mechanization closing the remaining continuum gaps between Banach
Duhamel contractions, forced classical `C^(1,2)` 3D periodic Navier-Stokes PDEs, and exact
Fourier Parseval energy/enstrophy conservation laws, tested by sharp counterexamples:

- **H1 (Exact Duhamel-to-Differential Equivalence vs. Discontinuous-Forcing Refutation)**:
  Proves via `intervalIntegral.integral_hasDerivAt_right` + exponential integrating factor
  that any continuous forcing `g` on `[t0, t1]` produces a `C^1` Duhamel mild curve
  `u(t) = exp(-lam*(t - t0)) * u0 + ∫ s in t0..t, exp(-lam*(t - s)) * g s` satisfying
  `HasDerivAt u (-lam * u t + g t) t` on `(t0, t1)`, and refutes differentiability at a
  jump discontinuity of `g`.
- **H2 (Forced Duhamel Mild-to-Classical `C^(1,2)` 3D Periodic Navier-Stokes PDE Bridge vs. Non-Solenoidal Refutation)**:
  Extends `FourierClassicalSynthesisHypotheses` to **forced** 3D periodic Navier-Stokes
  `partial_t u + (u . nabla) u + nabla p = nu * Delta u + F` directly from a modewise
  Duhamel mild solution with uniform `InWiener 2` velocity and `InWiener 0` solenoidal
  forcing majorants, and refutes momentum balance for non-solenoidal forcing without
  pressure absorption.
- **H3 (Exact 3D Fourier Parseval Convection Skew-Symmetry vs. Compressible Refutation)**:
  Proves directly on arbitrary negation-closed finite supports `S` that every Hermitian
  solenoidal 3D Fourier velocity field satisfies `∑_{k in S} ⟨a_k, conv_k(a)⟩ = 0`,
  and exhibits an explicit 3-mode-pair compressible Hermitian field where the sum is nonzero.
- **H4 (Exact 2D Roll Fourier Enstrophy Cancellation vs. 2.5D Full-Velocity Enstrophy Witness)**:
  Proves directly on arbitrary negation-closed finite supports of `x`-independent modes
  that every 2D streamfunction-generated Hermitian solenoidal planar roll field satisfies
  `∑_{k in S} |q_k|^2 ⟨v_k, conv_k(v)⟩ = 0` (exact planar 2D enstrophy conservation), and exhibits
  an explicit 3-mode-pair 2.5D (three-component, two-coordinate, `k_z = 0`) Hermitian solenoidal
  field whose full velocity enstrophy convection is strictly nonzero (`-16 * pi^3 != 0`).
- **H5 (Forced Kolmogorov Laminar Classical Solution vs. Cyclic-Sine Non-Beltrami Refutation)**:
  Proves steady forced Kolmogorov flow `u_K(y) = a * sin(2*pi*y) e_1` with forcing
  `f_K = nu * (2*pi)^2 * u_K` has identically zero Fourier convection, solves the forced
  Duhamel equation, and synthesizes a classical `C^(1,2)` forced 3D Navier-Stokes solution,
  while proving cyclic-sine `(sin(2*pi*y), sin(2*pi*z), sin(2*pi*x))` has nonzero
  Leray-projected convection and is not a laminar equilibrium under `f = nu * q^2 * u`.
-/

namespace Navier
namespace ForcedNavierStokesDuhamelBridge

open Navier.FourierClassicalSynthesisHypotheses
open scoped Real

/-! ## H1: Exact Duhamel-to-Differential Equivalence & Discontinuous-Forcing Refutation -/

/-- Exact complex Duhamel variation-of-constants derivative theorem:
if `g : ℝ → ℂ` is continuous on `[t0, t1]` (`t0 < t1`), then the mild curve
`u(t) = exp(-lam * (t - t0)) * u0 + ∫ s in t0..t, exp(-lam * (t - s)) * g s`
satisfies `HasDerivAt u (-lam * u t + g t) t` for every `t ∈ (t0, t1)`. -/
theorem duhamel_mild_hasDerivAt
    {lam t0 t1 : ℝ} {u0 : ℂ} {g : ℝ → ℂ} (ht01 : t0 < t1)
    (hg : ContinuousOn g (Set.Icc t0 t1)) :
    let u (t : ℝ) : ℂ :=
      Complex.exp (-(lam : ℂ) * ((t - t0 : ℝ) : ℂ)) * u0 +
        ∫ s in t0..t, Complex.exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ)) * g s
    ∀ t ∈ Set.Ioo t0 t1, HasDerivAt u (-(lam : ℂ) * u t + g t) t := by
  intro u t ht
  have hmem : Set.Icc t0 t1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  -- Rewrite using the integrating factor `E(t) = exp(-lam * t)`:
  -- `u(t) = exp(-lam * t) * (exp(lam * t0) * u0 + ∫ s in t0..t, exp(lam * s) * g s)`.
  let h : ℝ → ℂ := fun s => Complex.exp ((lam : ℂ) * (s : ℂ)) * g s
  have hh_cont : ContinuousOn h (Set.Icc t0 t1) := by
    have hexp : Continuous (fun s : ℝ => Complex.exp ((lam : ℂ) * (s : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hexp.continuousOn.mul hg
  have hint_t : IntervalIntegrable h MeasureTheory.volume t0 t :=
    (hh_cont.intervalIntegrable_of_Icc ht01.le).mono_set (by
      rw [Set.uIcc_of_le ht01.le]
      exact Set.uIcc_subset_Icc ⟨le_refl t0, ht01.le⟩ (Set.Ioo_subset_Icc_self ht))
  have hI_deriv : HasDerivAt (fun r => ∫ s in t0..r, h s) (h t) t := by
    have hcont_at : ContinuousAt h t := hh_cont.continuousAt hmem
    have hmeas : StronglyMeasurableAtFilter h (nhds t) MeasureTheory.volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hh_cont.mono Set.Ioo_subset_Icc_self) t ht
    exact intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcont_at
  have hE_deriv : HasDerivAt (fun r : ℝ => Complex.exp (-(lam : ℂ) * (r : ℂ)))
      (-(lam : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun r : ℝ => -(lam : ℂ) * (r : ℂ)) (-(lam : ℂ)) t := by
      have hof : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using hof.const_mul (-(lam : ℂ))
    have hexp := (Complex.hasDerivAt_exp (-(lam : ℂ) * (t : ℂ))).scomp t hlin
    simpa [Function.comp_def, smul_eq_mul] using hexp
  let F : ℝ → ℂ := fun r =>
    Complex.exp ((lam : ℂ) * (t0 : ℂ)) * u0 + ∫ s in t0..r, h s
  have hF_deriv : HasDerivAt F (h t) t := by
    simpa [F] using hI_deriv.const_add (Complex.exp ((lam : ℂ) * (t0 : ℂ)) * u0)
  have hprod := hE_deriv.mul hF_deriv
  -- Prove `u r = exp(-lam * r) * F r` for all `r : ℝ`.
  have hu_eq : ∀ r : ℝ, u r = Complex.exp (-(lam : ℂ) * (r : ℂ)) * F r := by
    intro r
    dsimp only [u, F, h]
    have h1 : Complex.exp (-(lam : ℂ) * ((r - t0 : ℝ) : ℂ)) * u0 =
        Complex.exp (-(lam : ℂ) * (r : ℂ)) * (Complex.exp ((lam : ℂ) * (t0 : ℂ)) * u0) := by
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    have h2 : (∫ s in t0..r, Complex.exp (-(lam : ℂ) * ((r - s : ℝ) : ℂ)) * g s) =
        Complex.exp (-(lam : ℂ) * (r : ℂ)) *
          ∫ s in t0..r, Complex.exp ((lam : ℂ) * (s : ℂ)) * g s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [h1, h2, mul_add]
  have hu_fun : u = fun r : ℝ => Complex.exp (-(lam : ℂ) * (r : ℂ)) * F r := funext hu_eq
  have hder_eq :
      -(lam : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ)) * F t +
        Complex.exp (-(lam : ℂ) * (t : ℂ)) * h t =
      -(lam : ℂ) * u t + g t := by
    rw [hu_eq t]
    dsimp only [h]
    have hcancel : Complex.exp (-(lam : ℂ) * (t : ℂ)) *
        (Complex.exp ((lam : ℂ) * (t : ℂ)) * g t) = g t := by
      rw [← mul_assoc, ← Complex.exp_add]
      have hzero : -(lam : ℂ) * (t : ℂ) + (lam : ℂ) * (t : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero, one_mul]
    rw [hcancel]
    ring
  rw [← hder_eq, hu_fun]
  exact hprod

/-- **Counterexample H1-CE (Discontinuous Forcing Breaks Duhamel Differentiability):**
With `lam = 0`, `u0 = 0`, and step forcing `g(s) = 1_{[1/2, 1]}(s)`, the Duhamel integral is
`u(t) = max 0 (t - 1/2)`, which is NOT differentiable at `t = 1/2` (slope `0` from the left
vs. slope `1` from the right). -/
theorem duhamel_discontinuous_forcing_nondifferentiable :
    ¬ DifferentiableAt ℝ (fun t : ℝ => max (0 : ℝ) (t - 1 / 2)) (1 / 2) := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  set d := deriv (fun t : ℝ => max (0 : ℝ) (t - 1 / 2)) (1 / 2)
  have hleft : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (1 / 2) := hasDerivAt_const (1 / 2) 0
  have hd_within_left : HasDerivWithinAt (fun t : ℝ => max (0 : ℝ) (t - 1 / 2)) d
      (Set.Iio (1 / 2)) (1 / 2) := hd.hasDerivWithinAt
  have h0_within_left : HasDerivWithinAt (fun t : ℝ => max (0 : ℝ) (t - 1 / 2)) 0
      (Set.Iio (1 / 2)) (1 / 2) := by
    refine hleft.hasDerivWithinAt.congr (fun t ht => ?_) (by norm_num)
    have : t - 1 / 2 ≤ 0 := by linarith [Set.mem_Iio.mp ht]
    exact max_eq_left this
  have hd0 : d = 0 := by
    have h1 := hd_within_left.derivWithin (uniqueDiffWithinAt_Iio (1 / 2))
    have h2 := h0_within_left.derivWithin (uniqueDiffWithinAt_Iio (1 / 2))
    linarith
  have hright : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)
  have hd_within_right : HasDerivWithinAt (fun t : ℝ => max (0 : ℝ) (t - 1 / 2)) d
      (Set.Ioi (1 / 2)) (1 / 2) := hd.hasDerivWithinAt
  have h1_within_right : HasDerivWithinAt (fun t : ℝ => max (0 : ℝ) (t - 1 / 2)) 1
      (Set.Ioi (1 / 2)) (1 / 2) := by
    refine hright.hasDerivWithinAt.congr (fun t ht => ?_) (by norm_num)
    have : 0 ≤ t - 1 / 2 := by linarith [Set.mem_Ioi.mp ht]
    exact max_eq_right this
  have hd1 : d = 1 := by
    have h1 := hd_within_right.derivWithin (uniqueDiffWithinAt_Ioi (1 / 2))
    have h2 := h1_within_right.derivWithin (uniqueDiffWithinAt_Ioi (1 / 2))
    linarith
  linarith

/-! ## H2: Forced Duhamel Mild-to-Classical `C^(1,2)` 3D Periodic Navier-Stokes Bridge -/

/-- Modewise forced Navier-Stokes right-hand side `nu * laplacianMode a - leray(conv(a)) + f`. -/
noncomputable def forcedNsRhsMode (nu : ℝ) (a f : Wave → Fin 3 → ℂ) (k : Wave) (i : Fin 3) : ℂ :=
  nsRhsMode nu a k i + f k i

private lemma continuous_eChar_forced (k : Wave) : Continuous (eChar k) := by
  unfold eChar phase
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))).mul
      continuous_const)

private lemma continuousOn_spaceTime_tsum_forced {t0 t1 : ℝ} (b : ℝ → Wave → ℂ) {B : Wave → ℝ}
    (hb_cont : ∀ k, ContinuousOn (fun s => b s k) (Set.Icc t0 t1))
    (hB_sum : Summable B)
    (hb_le : ∀ s ∈ Set.Icc t0 t1, ∀ k, ‖b s k‖ ≤ B k) :
    ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => ∑' k : Wave, b tx.1 k * eChar k tx.2)
      (Set.Icc t0 t1 ×ˢ (Set.univ : Set (Fin 3 → ℝ))) := by
  refine continuousOn_tsum (fun k => ?_) hB_sum (fun k tx htx => ?_)
  · exact ((hb_cont k).comp continuous_fst.continuousOn (fun tx htx => htx.1)).mul
      ((continuous_eChar_forced k).comp continuous_snd).continuousOn
  · rw [norm_mul, norm_eChar, mul_one]
    exact hb_le tx.1 htx.1 k

private lemma forcedDuhamel_joint_continuous
    {nu t0 t1 : ℝ} (hnu : 0 ≤ nu) (ht01 : t0 < t1)
    {a f : ℝ → Wave → Fin 3 → ℂ} {M Mf : Wave → ℝ}
    (hM_nn : ∀ k, 0 ≤ M k)
    (hM2 : Summable (fun k => wWeight 2 k * M k))
    (haM : ∀ t ∈ Set.Icc t0 t1, ∀ k, cNorm (a t k) ≤ M k)
    (hMf0 : Summable Mf)
    (hfM : ∀ t ∈ Set.Icc t0 t1, ∀ k, cNorm (f t k) ≤ Mf k)
    (hnl_cont : ∀ k i, ContinuousOn
      (fun t => f t k i - lerayProj (convectionCoeff (a t)) k i) (Set.Icc t0 t1))
    (hrhs_cont : ∀ k i, ContinuousOn (fun t => forcedNsRhsMode nu (a t) (f t) k i) (Set.Icc t0 t1))
    (hduhamel : ∀ t ∈ Set.Icc t0 t1, ∀ k i,
      a t k i =
        Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((t - t0 : ℝ) : ℂ)) * a t0 k i +
        ∫ s in t0..t,
          Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((t - s : ℝ) : ℂ)) *
            (f s k i - lerayProj (convectionCoeff (a s)) k i)) :
    let stDomain : Set (ℝ × (Fin 3 → ℝ)) := Set.Icc t0 t1 ×ˢ (Set.univ : Set (Fin 3 → ℝ))
    (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => (synthVec (a tx.1) tx.2 i).re) stDomain) ∧
    (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
      (synthVec (forcedNsRhsMode nu (a tx.1) (f tx.1)) tx.2 i).re) stDomain) ∧
    (∀ j i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
      (synthVec (derivMode j (a tx.1)) tx.2 i).re) stDomain) ∧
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
  -- Modewise continuity of `a s k i` on `[t0, t1]` via integrating factor + primitive continuity.
  have ha_cont : ∀ k i, ContinuousOn (fun s => a s k i) (Set.Icc t0 t1) := by
    intro k i
    let lam : ℝ := nu * qNormSq k
    let g : ℝ → ℂ := fun s => f s k i - lerayProj (convectionCoeff (a s)) k i
    let h : ℝ → ℂ := fun s => Complex.exp ((lam : ℂ) * (s : ℂ)) * g s
    have hexp_pos : Continuous (fun s : ℝ => Complex.exp ((lam : ℂ) * (s : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hexp_neg : Continuous (fun s : ℝ => Complex.exp (-(lam : ℂ) * (s : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hh_cont : ContinuousOn h (Set.Icc t0 t1) := hexp_pos.continuousOn.mul (hnl_cont k i)
    have hint : MeasureTheory.IntegrableOn h (Set.uIcc t0 t1) MeasureTheory.volume := by
      rw [Set.uIcc_of_le (le_of_lt ht01)]
      exact hh_cont.integrableOn_Icc
    have hprim : ContinuousOn (fun s => ∫ r in t0..s, h r) (Set.Icc t0 t1) := by
      have hcont := intervalIntegral.continuousOn_primitive_interval hint
      simpa [Set.uIcc_of_le (le_of_lt ht01)] using hcont
    have hfact_cont : ContinuousOn
        (fun s : ℝ => Complex.exp (-(lam : ℂ) * (s : ℂ)) *
          (Complex.exp ((lam : ℂ) * (t0 : ℂ)) * a t0 k i + ∫ r in t0..s, h r))
        (Set.Icc t0 t1) :=
      hexp_neg.continuousOn.mul (continuousOn_const.add hprim)
    refine hfact_cont.congr fun s hs => ?_
    rw [hduhamel s hs k i]
    have h1 : Complex.exp (-(lam : ℂ) * ((s - t0 : ℝ) : ℂ)) * a t0 k i =
        Complex.exp (-(lam : ℂ) * (s : ℂ)) * (Complex.exp ((lam : ℂ) * (t0 : ℂ)) * a t0 k i) := by
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have h2 : (∫ r in t0..s, Complex.exp (-(lam : ℂ) * ((s - r : ℝ) : ℂ)) * g r) =
        Complex.exp (-(lam : ℂ) * (s : ℂ)) * ∫ r in t0..s, h r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      dsimp only [h]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    dsimp only [lam, g] at h1 h2 ⊢
    rw [h1, h2, mul_add]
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
  let U : Wave → ℝ := fun k => nu * (wWeight 2 k * M k) + 4 * convMajorant M k + Mf k
  have hU_sum : Summable U := ((hM2.mul_left nu).add (hmaj_sum.mul_left 4)).add hMf0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_spaceTime_tsum_forced (fun s k => a s k i) (fun k => ha_cont k i) hM0
        (fun s hs k => le_trans (norm_coord_le_cNorm _ i) (haM s hs k)))
  · intro i
    exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_spaceTime_tsum_forced (fun s k => forcedNsRhsMode nu (a s) (f s) k i)
        (fun k => hrhs_cont k i) hU_sum
        (fun s hs k => by
          unfold forcedNsRhsMode nsRhsMode laplacianMode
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
          have hf_le : ‖f s k i‖ ≤ Mf k := le_trans (norm_coord_le_cNorm _ _) (hfM s hs k)
          have hsub : ‖(nu : ℂ) * (-(qNormSq k : ℂ) * a s k i) -
              lerayProj (convectionCoeff (a s)) k i‖ ≤
              nu * (wWeight 2 k * M k) + 4 * convMajorant M k :=
            le_trans (norm_sub_le _ _) (add_le_add hlap hleray)
          exact le_trans (norm_add_le _ _) (add_le_add hsub hf_le)))
  · intro j i
    exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_spaceTime_tsum_forced (fun s k => derivMode j (a s) k i)
        (fun k => continuousOn_const.mul (ha_cont k i)) hM1
        (fun s hs k => by
          unfold derivMode
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (le_trans (abs_qVec_le_qNorm k j) (qNorm_le_wWeight_one k))
            (le_trans (norm_coord_le_cNorm _ i) (haM s hs k))
            (norm_nonneg _) (le_of_lt (wWeight_pos 1 k))))
  · intro l j i
    exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_spaceTime_tsum_forced (fun s k => derivMode l (derivMode j (a s)) k i)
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
      (continuousOn_spaceTime_tsum_forced (fun s k => pressureCoeff (a s) k) hpress_cont
        (hmaj_sum.mul_left 3)
        (fun s hs k => by
          have h1 : (1 : ℝ) ≤ wWeight 1 k := by simp [wWeight]
          have hle := wWeight_one_mul_norm_pressureCoeff_le (convMajorant_nonneg hM_nn k)
            (fun j => norm_convectionCoeff_le_majorant hM_nn hM1 (haM s hs) k j)
          nlinarith [norm_nonneg (pressureCoeff (a s) k)]))
  · intro i
    exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_spaceTime_tsum_forced (fun s k => scalarDerivMode i (pressureCoeff (a s)) k)
        (fun k => continuousOn_const.mul (hpress_cont k)) (hmaj_sum.mul_left 3)
        (fun s hs k => by
          unfold scalarDerivMode
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hle := wWeight_one_mul_norm_pressureCoeff_le (convMajorant_nonneg hM_nn k)
            (fun j => norm_convectionCoeff_le_majorant hM_nn hM1 (haM s hs) k j)
          exact le_trans
            (mul_le_mul_of_nonneg_right
              (le_trans (abs_qVec_le_qNorm k i) (qNorm_le_wWeight_one k)) (norm_nonneg _)) hle))

/-- **Positive Bridge H2 (Forced Duhamel Mild-to-Classical `C^(1,2)` 3D Periodic Navier-Stokes PDE):**
Any Hermitian solenoidal velocity trajectory `a(t)` with uniform `InWiener 2` majorant `M`
and forcing `f(t)` with uniform `InWiener 0` majorant `Mf` (taken as solenoidal/Leray-projected
forcing directly in the Duhamel input, since `p` is reconstructed solely from convection;
for a general non-solenoidal force, pass `lerayProj (f t)` and absorb the longitudinal part into
pressure, as illustrated by `non_solenoidal_forcing_breaks_leray_balance`) satisfying:
- modewise continuity `hnl_cont` (`t ↦ f t k i - lerayProj (convectionCoeff (a t)) k i` continuous on `[t0, t1]`),
- modewise continuity `hrhs_cont` (`t ↦ forcedNsRhsMode nu (a t) (f t) k i` continuous on `[t0, t1]`), and
- the modewise **Duhamel mild equation** on `[t0, t1]`
synthesizes a classical 1-periodic, divergence-free, jointly space-time `C^(1,2)` real solution
`(u, p)` (with joint space-time continuity on `[t0, t1] × ℝ^3` of `u`, `∂_t u`, all first and second
spatial partials `∂_j u` and `∂_l ∂_j u`, `p`, and `∂_i p`) of the **forced 3D periodic
incompressible Navier-Stokes PDE**:
  `partial_t u_i + (u . nabla) u_i + partial_i p = nu * Delta u_i + F_i`
pointwise on `(t0, t1) × ℝ^3`. -/
theorem forced_duhamel_to_classical_navier_stokes_pde
    {nu t0 t1 : ℝ} (hnu : 0 ≤ nu) (ht01 : t0 < t1)
    {a f : ℝ → Wave → Fin 3 → ℂ} {M Mf : Wave → ℝ}
    (hM_nn : ∀ k, 0 ≤ M k)
    (hM2 : Summable (fun k => wWeight 2 k * M k))
    (haM : ∀ t ∈ Set.Icc t0 t1, ∀ k, cNorm (a t k) ≤ M k)
    (hMf0 : Summable Mf)
    (hfM : ∀ t ∈ Set.Icc t0 t1, ∀ k, cNorm (f t k) ≤ Mf k)
    (hherm : ∀ t ∈ Set.Icc t0 t1, IsHermitian (a t))
    (hsol : ∀ t ∈ Set.Icc t0 t1, IsSolenoidal (a t))
    (hnl_cont : ∀ k i, ContinuousOn
      (fun t => f t k i - lerayProj (convectionCoeff (a t)) k i) (Set.Icc t0 t1))
    (hrhs_cont : ∀ k i, ContinuousOn (fun t => forcedNsRhsMode nu (a t) (f t) k i) (Set.Icc t0 t1))
    (hduhamel : ∀ t ∈ Set.Icc t0 t1, ∀ k i,
      a t k i =
        Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((t - t0 : ℝ) : ℂ)) * a t0 k i +
        ∫ s in t0..t,
          Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((t - s : ℝ) : ℂ)) *
            (f s k i - lerayProj (convectionCoeff (a s)) k i)) :
    let u := fun t x i => (synthVec (a t) x i).re
    let p := fun t x => (synthScalar (pressureCoeff (a t)) x).re
    let F := fun t x i => (synthVec (f t) x i).re
    let stDomain : Set (ℝ × (Fin 3 → ℝ)) := Set.Icc t0 t1 ×ˢ (Set.univ : Set (Fin 3 → ℝ))
    ((∀ t ∈ Set.Icc t0 t1, ∀ i, ContDiff ℝ 2 (fun x => u t x i)) ∧
     (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => u tx.1 tx.2 i) stDomain) ∧
     (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
       (synthVec (forcedNsRhsMode nu (a tx.1) (f tx.1)) tx.2 i).re) stDomain) ∧
     (∀ j i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
       (synthVec (derivMode j (a tx.1)) tx.2 i).re) stDomain) ∧
     (∀ l j i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
       (synthVec (derivMode l (derivMode j (a tx.1))) tx.2 i).re) stDomain) ∧
     ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => p tx.1 tx.2) stDomain ∧
     (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
       (synthScalar (scalarDerivMode i (pressureCoeff (a tx.1))) tx.2).re) stDomain)) ∧
    ((∀ t x j i (n : ℤ), u t (Function.update x j (x j + n)) i = u t x i) ∧
     (∀ t x j (n : ℤ), p t (Function.update x j (x j + n)) = p t x)) ∧
    (∀ t ∈ Set.Icc t0 t1, ∀ x,
      (∀ j, HasDerivAt (fun s => u t (Function.update x j s) j)
        ((synthVec (derivMode j (a t)) x j).re) (x j)) ∧
      (∑ j : Fin 3, (synthVec (derivMode j (a t)) x j).re) = 0) ∧
    (∀ t ∈ Set.Ioo t0 t1, ∀ x i,
      let dt_u := (synthVec (forcedNsRhsMode nu (a t) (f t)) x i).re
      let du_j := fun j => (synthVec (derivMode j (a t)) x i).re
      let d2u_lj := fun l j => (synthVec (derivMode l (derivMode j (a t))) x i).re
      let conv_i := ∑ j : Fin 3, u t x j * du_j j
      let dp_i := (synthScalar (scalarDerivMode i (pressureCoeff (a t))) x).re
      let lap_i := ∑ j : Fin 3, d2u_lj j j
      ContinuousOn (fun s => (synthVec (forcedNsRhsMode nu (a s) (f s)) x i).re) (Set.Icc t0 t1) ∧
      HasDerivAt (fun s => u s x i) dt_u t ∧
      (∀ j, HasDerivAt (fun r => u t (Function.update x j r) i) (du_j j) (x j)) ∧
      (∀ l j, HasDerivAt (fun r => (synthVec (derivMode j (a t)) (Function.update x l r) i).re)
        (d2u_lj l j) (x l)) ∧
      HasDerivAt (fun s => p t (Function.update x i s)) dp_i (x i) ∧
      dt_u + conv_i + dp_i = nu * lap_i + F t x i) := by
  intro u p F stDomain
  have hM1 : Summable (fun k => wWeight 1 k * M k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (le_of_lt (wWeight_pos 1 k)) (hM_nn k))
      (fun k => mul_le_mul_of_nonneg_right (wWeight_mono (by norm_num : 1 ≤ 2) k) (hM_nn k)) hM2
  have ha2 : ∀ t ∈ Set.Icc t0 t1, InWiener 2 (a t) := fun t ht =>
    Summable.of_nonneg_of_le (fun k => mul_nonneg (le_of_lt (wWeight_pos 2 k)) (cNorm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (haM t ht k) (le_of_lt (wWeight_pos 2 k))) hM2
  have ha1 : ∀ t ∈ Set.Icc t0 t1, InWiener 1 (a t) := fun t ht =>
    inWiener_mono (by norm_num : 1 ≤ 2) (ha2 t ht)
  have hjoint := forcedDuhamel_joint_continuous hnu ht01 hM_nn hM2 haM hMf0 hfM hnl_cont hrhs_cont hduhamel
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
    have hmaj_sum : Summable (convMajorant M) := summable_convMajorant hM_nn hM1
    let U : Wave → ℝ := fun k => nu * (wWeight 2 k * M k) + 4 * convMajorant M k + Mf k
    have hU_sum : Summable U := ((hM2.mul_left nu).add (hmaj_sum.mul_left 4)).add hMf0
    have hU_bound : ∀ s ∈ Set.Icc t0 t1, ∀ k : Wave,
        ‖forcedNsRhsMode nu (a s) (f s) k i * eChar k x‖ ≤ U k := by
      intro s hs k
      rw [norm_mul, norm_eChar, mul_one]
      unfold forcedNsRhsMode nsRhsMode laplacianMode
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
      have hf_le : ‖f s k i‖ ≤ Mf k := le_trans (norm_coord_le_cNorm _ _) (hfM s hs k)
      have hsub : ‖(nu : ℂ) * (-(qNormSq k : ℂ) * a s k i) -
          lerayProj (convectionCoeff (a s)) k i‖ ≤
          nu * (wWeight 2 k * M k) + 4 * convMajorant M k :=
        le_trans (norm_sub_le _ _) (add_le_add hlap hleray)
      exact le_trans (norm_add_le _ _) (add_le_add hsub hf_le)
    -- Modewise time derivative on `(t0, t1)` directly from H1 (`duhamel_mild_hasDerivAt`)!
    have hmode_deriv : ∀ k : Wave, ∀ s ∈ Set.Ioo t0 t1,
        HasDerivAt (fun r => a r k i * eChar k x)
          (forcedNsRhsMode nu (a s) (f s) k i * eChar k x) s := by
      intro k s hs
      have hmem : Set.Icc t0 t1 ∈ nhds s := Icc_mem_nhds hs.1 hs.2
      have hduh := duhamel_mild_hasDerivAt (lam := nu * qNormSq k) (u0 := a t0 k i)
        ht01 (hnl_cont k i) s hs
      have heq_nhds : (fun r => a r k i) =ᶠ[nhds s]
          (fun r =>
            Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((r - t0 : ℝ) : ℂ)) * a t0 k i +
            ∫ r' in t0..r,
              Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((r - r' : ℝ) : ℂ)) *
                (f r' k i - lerayProj (convectionCoeff (a r')) k i)) := by
        filter_upwards [hmem] with r hr
        exact hduhamel r hr k i
      have hderiv_a := hduh.congr_of_eventuallyEq heq_nhds
      have hval :
          -((nu * qNormSq k : ℝ) : ℂ) *
            (Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((s - t0 : ℝ) : ℂ)) * a t0 k i +
              ∫ r' in t0..s,
                Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((s - r' : ℝ) : ℂ)) *
                  (f r' k i - lerayProj (convectionCoeff (a r')) k i)) +
            (f s k i - lerayProj (convectionCoeff (a s)) k i) =
          forcedNsRhsMode nu (a s) (f s) k i := by
        rw [← hduhamel s (Set.Ioo_subset_Icc_self hs) k i]
        unfold forcedNsRhsMode nsRhsMode laplacianMode
        push_cast; ring
      rw [hval] at hderiv_a
      exact hderiv_a.mul_const (eChar k x)
    have hsum_t : Summable (fun k : Wave => a t k i * eChar k x) := by
      refine Summable.of_norm ?_
      have hrew : (fun k : Wave => ‖a t k i * eChar k x‖) = fun k => ‖a t k i‖ := by
        ext k; rw [norm_mul, norm_eChar, mul_one]
      rw [hrew]
      exact inWiener_summable_coord (ha2 t ht_icc) i
    have htsum_deriv : HasDerivAt (fun s => synthVec (a s) x i)
        (synthVec (forcedNsRhsMode nu (a t) (f t)) x i) t :=
      hasDerivAt_tsum_of_isPreconnected hU_sum isOpen_Ioo isPreconnected_Ioo
        (fun k s hs => hmode_deriv k s hs)
        (fun k s hs => hU_bound s (Set.Ioo_subset_Icc_self hs) k) ht hsum_t ht
    have hdt_cont : ContinuousOn (fun s => (synthVec (forcedNsRhsMode nu (a s) (f s)) x i).re)
        (Set.Icc t0 t1) := by
      have hcont_c : ContinuousOn (fun s => synthVec (forcedNsRhsMode nu (a s) (f s)) x i)
          (Set.Icc t0 t1) :=
        continuousOn_tsum (fun k => (hrhs_cont k i).mul continuousOn_const) hU_sum
          (fun k s hs => hU_bound s hs k)
      exact Complex.reCLM.continuous.comp_continuousOn hcont_c
    have hdt_re : HasDerivAt (fun s => u s x i)
        (synthVec (forcedNsRhsMode nu (a t) (f t)) x i).re t :=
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
    -- Split `forcedNsRhsMode` into `nu * laplacian - leray(conv) + f` and take real parts.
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
    have hsum_f : Summable (fun k : Wave => f t k i * eChar k x) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hMf0
      rw [norm_mul, norm_eChar, mul_one]
      exact le_trans (norm_coord_le_cNorm _ _) (hfM t ht_icc k)
    have hrhs_split : synthVec (forcedNsRhsMode nu (a t) (f t)) x i =
        (nu : ℂ) * synthVec (laplacianMode (a t)) x i -
          synthVec (lerayProj (convectionCoeff (a t))) x i +
          synthVec (f t) x i := by
      unfold synthVec forcedNsRhsMode nsRhsMode
      have hrew : (fun k : Wave => (((nu : ℂ) * laplacianMode (a t) k i -
            lerayProj (convectionCoeff (a t)) k i) + f t k i) * eChar k x) =
          fun k => (((nu : ℂ) * laplacianMode (a t) k i) * eChar k x -
            lerayProj (convectionCoeff (a t)) k i * eChar k x) +
            f t k i * eChar k x := by ext k; ring
      rw [hrew, (hsum_lap.sub hsum_leray).tsum_add hsum_f, hsum_lap.tsum_sub hsum_leray]
      congr 2
      have hmul : (fun k : Wave => ((nu : ℂ) * laplacianMode (a t) k i) * eChar k x) =
          fun k => (nu : ℂ) * (laplacianMode (a t) k i * eChar k x) := by ext k; ring
      rw [hmul, tsum_mul_left]
    have hcomplex_pde : synthVec (forcedNsRhsMode nu (a t) (f t)) x i +
        (∑ j : Fin 3, synthVec (a t) x j * synthVec (derivMode j (a t)) x i) +
        synthScalar (scalarDerivMode i (pressureCoeff (a t))) x =
        (nu : ℂ) * synthVec (laplacianMode (a t)) x i + synthVec (f t) x i := by
      rw [hrhs_split]
      have hp_eq := hpress.2.2
      linear_combination hp_eq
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

/-- **Counterexample H2-CE (Non-Solenoidal Forcing Leaves Uncancelled Longitudinal Residual):**
A purely longitudinal mode `f` supported at `e1 = (1, 0, 0)` with `f e1 = (1, 0, 0)` has
`lerayProj f e1 0 = 0 != 1 = f e1 0`. -/
theorem non_solenoidal_forcing_breaks_leray_balance :
    let e1 : Wave := ![1, 0, 0]
    let f : Wave → Fin 3 → ℂ := fun k i => if k = e1 ∧ i = 0 then 1 else 0
    lerayProj f e1 0 = 0 ∧ f e1 0 = 1 := by
  intro e1 f
  have he1_ne : e1 ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [e1] at this
  have hq0 : qVec e1 0 = 2 * Real.pi := by simp [qVec, e1]
  have hq1 : qVec e1 1 = 0 := by simp [qVec, e1]
  have hq2 : qVec e1 2 = 0 := by simp [qVec, e1]
  have hqsq : qNormSq e1 = (2 * Real.pi) ^ 2 := by
    simp [qNormSq, Fin.sum_univ_three, hq0, hq1, hq2]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  refine ⟨?_, by simp [f]⟩
  unfold lerayProj
  rw [if_neg he1_ne]
  simp only [Fin.sum_univ_three, f, hq0, hq1, hq2, hqsq, and_true, ↓reduceIte,
    Fin.one_eq_zero_iff, Fin.reduceEq, and_false, mul_zero, add_zero, mul_one]
  push_cast
  field_simp [hpi]
  ring

/-! ## H3: Exact 3D Fourier Parseval Convection Skew-Symmetry vs. Compressible Refutation -/

/-- Finite-support Fourier convection coefficient on a finite mode set `S`. -/
noncomputable def convFin (S : Finset Wave) (a : Wave → Fin 3 → ℂ) (k : Wave) (i : Fin 3) : ℂ :=
  ∑ l ∈ S, (∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)) * a l i

private lemma qVec_sub (k l : Wave) (j : Fin 3) :
    qVec (k - l) j = qVec k j - qVec l j := by
  simp [qVec, Pi.sub_apply]; ring

private lemma qVec_neg (k : Wave) (j : Fin 3) :
    qVec (-k) j = -qVec k j := by
  simp [qVec, Pi.neg_apply]

/-- **Positive Bridge H3 (Exact 3D Fourier Parseval Convection Skew-Symmetry):**
For ANY finite negation-closed support `S` and ANY Hermitian solenoidal 3D Fourier velocity
field `a`, the Parseval energy convection inner product vanishes identically:
  `∑ k ∈ S, ∑ i : Fin 3, star (a k i) * convFin S a k i = 0`. -/
theorem finite_solenoidal_convection_energy_skew_zero
    (S : Finset Wave) (hS_neg : ∀ k ∈ S, -k ∈ S)
    {a : Wave → Fin 3 → ℂ} (hherm : IsHermitian a) (hsol : IsSolenoidal a) :
    ∑ k ∈ S, ∑ i : Fin 3, star (a k i) * convFin S a k i = 0 := by
  -- Expand into a double sum over `(k, l) ∈ S × S`:
  -- `T(k, l) = (∑ j, a (k - l) j * (q_l^j * I)) * (∑ i, star (a k i) * a l i)`.
  set T : Wave → Wave → ℂ := fun k l =>
    (∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)) *
      (∑ i : Fin 3, star (a k i) * a l i)
  have hlhs : (∑ k ∈ S, ∑ i : Fin 3, star (a k i) * convFin S a k i) =
      ∑ k ∈ S, ∑ l ∈ S, T k l := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold convFin
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- Key involution symmetry: `T (-l) (-k) = -T k l` using Hermitian symmetry + incompressibility!
  have hanti : ∀ k l : Wave, T (-l) (-k) = -T k l := by
    intro k l
    dsimp only [T]
    have hsub : -l - -k = k - l := by abel
    have hdot_eq : (∑ i : Fin 3, star (a (-l) i) * a (-k) i) =
        ∑ i : Fin 3, star (a k i) * a l i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hherm l i, hherm k i, star_star, mul_comm]
    have hsol_kl : ∑ j : Fin 3, a (k - l) j * (((qVec k j - qVec l j : ℝ) : ℂ) * Complex.I) = 0 := by
      have hs := hsol (k - l)
      have hrew : (∑ j : Fin 3, a (k - l) j * (((qVec k j - qVec l j : ℝ) : ℂ) * Complex.I)) =
          Complex.I * (∑ j : Fin 3, (qVec (k - l) j : ℂ) * a (k - l) j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [qVec_sub]; ring
      rw [hrew, hs, mul_zero]
    have hadv_neg : (∑ j : Fin 3, a (-l - -k) j * ((qVec (-k) j : ℂ) * Complex.I)) =
        -(∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)) := by
      rw [hsub]
      have hsum_zero :
          (∑ j : Fin 3, a (k - l) j * ((qVec (-k) j : ℂ) * Complex.I)) +
          (∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)) = 0 := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ j : Fin 3,
            a (k - l) j * ((qVec (-k) j : ℂ) * Complex.I) +
              a (k - l) j * ((qVec l j : ℂ) * Complex.I) =
            -(a (k - l) j * (((qVec k j - qVec l j : ℝ) : ℂ) * Complex.I)) := by
          intro j; rw [qVec_neg]; push_cast; ring
        simp_rw [hterm, Finset.sum_neg_distrib, hsol_kl, neg_zero]
      exact eq_neg_of_add_eq_zero_left hsum_zero
    rw [hdot_eq, hadv_neg]
    ring
  -- Swap sum by `(k, l) ↦ (-l, -k)` on `S × S`!
  have hsum_eq_neg : (∑ k ∈ S, ∑ l ∈ S, T k l) = -(∑ k ∈ S, ∑ l ∈ S, T k l) := by
    have h1 : (∑ k ∈ S, ∑ l ∈ S, T k l) = ∑ l ∈ S, ∑ k ∈ S, T k l := Finset.sum_comm
    have h2 : (∑ l ∈ S, ∑ k ∈ S, T k l) = ∑ l ∈ S, ∑ k ∈ S, T (-k) (-l) := by
      refine Finset.sum_bij (fun l _ => -l) (fun l hl => hS_neg l hl)
        (fun _ _ _ _ h => neg_inj.mp h)
        (fun l hl => ⟨-l, hS_neg l hl, neg_neg l⟩) (fun l _ => ?_)
      refine Finset.sum_bij (fun k _ => -k) (fun k hk => hS_neg k hk)
        (fun _ _ _ _ h => neg_inj.mp h)
        (fun k hk => ⟨-k, hS_neg k hk, neg_neg k⟩) (fun k _ => ?_)
      rw [neg_neg, neg_neg]
    have h3 : (∑ l ∈ S, ∑ k ∈ S, T (-k) (-l)) = -(∑ l ∈ S, ∑ k ∈ S, T l k) := by
      simp_rw [hanti, Finset.sum_neg_distrib]
    calc (∑ k ∈ S, ∑ l ∈ S, T k l)
        = ∑ l ∈ S, ∑ k ∈ S, T k l := h1
      _ = ∑ l ∈ S, ∑ k ∈ S, T (-k) (-l) := h2
      _ = -(∑ l ∈ S, ∑ k ∈ S, T l k) := h3
      _ = -(∑ k ∈ S, ∑ l ∈ S, T k l) := rfl
  rw [hlhs]
  have h2z : (2 : ℂ) * (∑ k ∈ S, ∑ l ∈ S, T k l) = 0 := by
    linear_combination hsum_eq_neg
  exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)

/-- **Counterexample H3-CE (Compressible Hermitian Field Breaks Convection Skew-Symmetry):**
For the 2D compressible Hermitian field with `a(±k1) = (1, 0, 0)` (`k1 = (1, 0, 0)`, longitudinal),
`a(±k2) = (0, 1, 0)` (`k2 = (0, 1, 0)`), and `a(±k3) = (0, ∓I, 0)` (`k3 = (1, 1, 0)`),
the Parseval energy convection inner product equals `+4 * pi != 0`. -/
theorem compressible_field_breaks_convection_skew_symmetry :
    let k1 : Wave := ![1, 0, 0]
    let k2 : Wave := ![0, 1, 0]
    let k3 : Wave := ![1, 1, 0]
    let S : Finset Wave := {k1, -k1, k2, -k2, k3, -k3}
    let a : Wave → Fin 3 → ℂ := fun k i =>
      match i with
      | 0 => if k = k1 ∨ k = -k1 then 1 else 0
      | 1 => if k = k2 ∨ k = -k2 then 1 else if k = k3 then -Complex.I else if k = -k3 then Complex.I else 0
      | 2 => 0
    IsHermitian a ∧
    (∑ k ∈ S, ∑ i : Fin 3, star (a k i) * convFin S a k i) ≠ 0 := by
  intro k1 k2 k3 S a
  have h1n1 : k1 ≠ -k1 := by intro h; have := congrFun h 0; simp [k1] at this
  have h12 : k1 ≠ k2 := by intro h; have := congrFun h 0; simp [k1, k2] at this
  have h1n2 : k1 ≠ -k2 := by intro h; have := congrFun h 0; simp [k1, k2] at this
  have h13 : k1 ≠ k3 := by intro h; have := congrFun h 1; simp [k1, k3] at this
  have h1n3 : k1 ≠ -k3 := by intro h; have := congrFun h 1; simp [k1, k3] at this
  have hn12 : -k1 ≠ k2 := by intro h; have := congrFun h 0; simp [k1, k2] at this
  have hn1n2 : -k1 ≠ -k2 := by intro h; have := congrFun h 0; simp [k1, k2] at this
  have hn13 : -k1 ≠ k3 := by intro h; have := congrFun h 0; simp [k1, k3] at this
  have hn1n3 : -k1 ≠ -k3 := by intro h; have := congrFun h 1; simp [k1, k3] at this
  have h2n2 : k2 ≠ -k2 := by intro h; have := congrFun h 1; simp [k2] at this
  have h23 : k2 ≠ k3 := by intro h; have := congrFun h 0; simp [k2, k3] at this
  have h2n3 : k2 ≠ -k3 := by intro h; have := congrFun h 0; simp [k2, k3] at this
  have hn23 : -k2 ≠ k3 := by intro h; have := congrFun h 0; simp [k2, k3] at this
  have hn2n3 : -k2 ≠ -k3 := by intro h; have := congrFun h 0; simp [k2, k3] at this
  have h3n3 : k3 ≠ -k3 := by intro h; have := congrFun h 0; simp [k3] at this
  refine ⟨?_, ?_⟩
  · intro k i
    fin_cases i
    · by_cases h : k = k1 ∨ k = -k1
      · rcases h with rfl | rfl <;> simp only [a, neg_neg, true_or, or_true, ↓reduceIte, star_one]
      · have hn : ¬(-k = k1 ∨ -k = -k1) := by
          intro h'; rcases h' with h' | h'
          · exact h (Or.inr (by rw [← neg_neg k, h']))
          · exact h (Or.inl (neg_inj.mp h'))
        simp only [a, h, hn, ↓reduceIte, star_zero]
    · by_cases c2 : k = k2 ∨ k = -k2
      · rcases c2 with rfl | rfl <;> simp only [a, neg_neg, true_or, or_true, ↓reduceIte, star_one]
      · by_cases c3 : k = k3
        · subst c3
          simp only [a, c2, h2n3.symm, hn2n3.symm, h3n3.symm, or_self, ↓reduceIte,
            Complex.star_def, map_neg, Complex.conj_I, neg_neg]
        · by_cases cn3 : k = -k3
          · subst cn3
            simp only [a, c2, c3, h23.symm, hn23.symm, neg_neg, or_self, ↓reduceIte,
              Complex.star_def, Complex.conj_I]
          · have nc2 : ¬(-k = k2 ∨ -k = -k2) := by
              intro h'; rcases h' with h' | h'
              · exact c2 (Or.inr (by rw [← neg_neg k, h']))
              · exact c2 (Or.inl (neg_inj.mp h'))
            have nc3 : -k ≠ k3 := fun h' => cn3 (by rw [← neg_neg k, h'])
            have ncn3 : -k ≠ -k3 := fun h' => c3 (neg_inj.mp h')
            simp only [a, c2, c3, cn3, nc2, nc3, ncn3, ↓reduceIte, star_zero]
    · simp only [a, star_zero]
  · have hval : (∑ k ∈ S, ∑ i : Fin 3, star (a k i) * convFin S a k i) = (4 * Real.pi : ℂ) := by
      have hconv_rew : ∀ k ∈ S,
          (∑ i : Fin 3, star (a k i) * convFin S a k i) =
            ∑ l ∈ S, (a (k - l) 0 * ((qVec l 0 : ℂ) * Complex.I) +
                      a (k - l) 1 * ((qVec l 1 : ℂ) * Complex.I)) *
              (star (a k 0) * a l 0 + star (a k 1) * a l 1) := by
        intro k _
        unfold convFin
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Fin.sum_univ_three, a, star_zero, zero_mul, add_zero]
        ring
      have hsum_rew : (∑ k ∈ S, ∑ i : Fin 3, star (a k i) * convFin S a k i) =
          ∑ k ∈ S, ∑ l ∈ S,
            (a (k - l) 0 * ((qVec l 0 : ℂ) * Complex.I) +
             a (k - l) 1 * ((qVec l 1 : ℂ) * Complex.I)) *
            (star (a k 0) * a l 0 + star (a k 1) * a l 1) :=
        Finset.sum_congr rfl hconv_rew
      rw [hsum_rew]
      -- Evaluate the 6×6 sum using compact mode-table evaluations for `a` and `qVec`:
      have ha_k1 : a k1 0 = 1 ∧ a k1 1 = 0 := by simp [a, h12, h1n2, h13, h1n3]
      have ha_nk1 : a (-k1) 0 = 1 ∧ a (-k1) 1 = 0 := by simp [a, hn12, hn1n2, hn13, hn1n3]
      have ha_k2 : a k2 0 = 0 ∧ a k2 1 = 1 := by simp [a, h12.symm, hn12.symm]
      have ha_nk2 : a (-k2) 0 = 0 ∧ a (-k2) 1 = 1 := by simp [a, h1n2.symm, hn1n2.symm]
      have ha_k3 : a k3 0 = 0 ∧ a k3 1 = -Complex.I := by
        simp [a, h13.symm, hn13.symm, h23.symm, hn23.symm]
      have ha_nk3 : a (-k3) 0 = 0 ∧ a (-k3) 1 = Complex.I := by
        simp [a, h1n3.symm, hn1n3.symm, h2n3.symm, hn2n3.symm, h3n3.symm]
      have ha_off : ∀ w : Wave,
          ((w 0 = 0 ∧ w 1 = 0) ∨ w 0 = 2 ∨ w 0 = -2 ∨ w 1 = 2 ∨ w 1 = -2) →
          a w 0 = 0 ∧ a w 1 = 0 := by
        intro w hw
        have hne : w ≠ k1 ∧ w ≠ -k1 ∧ w ≠ k2 ∧ w ≠ -k2 ∧ w ≠ k3 ∧ w ≠ -k3 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
            have h0 := congrFun h 0 <;> have h1 := congrFun h 1 <;>
            simp [k1, k2, k3] at h0 h1 <;> omega
        simp [a, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
      have hterm_zero : ∀ k l : Wave,
          ((k - l) 0 = 0 ∧ (k - l) 1 = 0 ∨ (k - l) 0 = 2 ∨ (k - l) 0 = -2 ∨
           (k - l) 1 = 2 ∨ (k - l) 1 = -2) →
          (a (k - l) 0 * ((qVec l 0 : ℂ) * Complex.I) +
           a (k - l) 1 * ((qVec l 1 : ℂ) * Complex.I)) *
          (star (a k 0) * a l 0 + star (a k 1) * a l 1) = 0 := by
        intro k l hkl
        rcases ha_off (k - l) hkl with ⟨h0, h1⟩
        simp [h0, h1]
      have hpair_zero : ∀ k l : Wave,
          (a k 0 = 0 ∧ a l 1 = 0) ∨ (a k 1 = 0 ∧ a l 0 = 0) →
          (a (k - l) 0 * ((qVec l 0 : ℂ) * Complex.I) +
           a (k - l) 1 * ((qVec l 1 : ℂ) * Complex.I)) *
          (star (a k 0) * a l 0 + star (a k 1) * a l 1) = 0 := by
        intro k l hkl
        rcases hkl with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
      have hk3_k2 : k3 - k2 = k1 := by ext j; fin_cases j <;> simp [k1, k2, k3]
      have hnk3_nk2 : -k3 - -k2 = -k1 := by ext j; fin_cases j <;> simp [k1, k2, k3]
      have hk2_k3 : k2 - k3 = -k1 := by ext j; fin_cases j <;> simp [k1, k2, k3]
      have hnk2_nk3 : -k2 - -k3 = k1 := by ext j; fin_cases j <;> simp [k1, k2, k3]
      have hq_k2_0 : qVec k2 0 = 0 := by simp [qVec, k2]
      have hq_nk2_0 : qVec (-k2) 0 = 0 := by simp [qVec, k2]
      have hq_k3_0 : qVec k3 0 = 2 * Real.pi := by simp [qVec, k3]
      have hq_nk3_0 : qVec (-k3) 0 = -(2 * Real.pi) := by simp [qVec, k3]
      have hrow : ∀ k ∈ S,
          (∑ l ∈ S,
            (a (k - l) 0 * ((qVec l 0 : ℂ) * Complex.I) +
             a (k - l) 1 * ((qVec l 1 : ℂ) * Complex.I)) *
            (star (a k 0) * a l 0 + star (a k 1) * a l 1)) =
            if k = k2 ∨ k = -k2 then 2 * (Real.pi : ℂ) else 0 := by
        intro k hk
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, h1n1, h12, h1n2, h13, h1n3, hn12, hn1n2, hn13, hn1n3,
          h2n2, h23, h2n3, hn23, hn2n3, h3n3, or_self, not_false_eq_true]
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [h12, h1n2, or_self, ↓reduceIte,
            hterm_zero k1 k1 (by left; simp [k1]),
            hterm_zero k1 (-k1) (by right; left; simp [k1]),
            hpair_zero k1 k2 (Or.inr ⟨ha_k1.2, ha_k2.1⟩),
            hpair_zero k1 (-k2) (Or.inr ⟨ha_k1.2, ha_nk2.1⟩),
            hpair_zero k1 k3 (Or.inr ⟨ha_k1.2, ha_k3.1⟩),
            hpair_zero k1 (-k3) (Or.inr ⟨ha_k1.2, ha_nk3.1⟩), add_zero]
        · simp only [hn12, hn1n2, or_self, ↓reduceIte,
            hterm_zero (-k1) k1 (by right; right; left; simp [k1]),
            hterm_zero (-k1) (-k1) (by left; simp [k1]),
            hpair_zero (-k1) k2 (Or.inr ⟨ha_nk1.2, ha_k2.1⟩),
            hpair_zero (-k1) (-k2) (Or.inr ⟨ha_nk1.2, ha_nk2.1⟩),
            hpair_zero (-k1) k3 (Or.inr ⟨ha_nk1.2, ha_k3.1⟩),
            hpair_zero (-k1) (-k3) (Or.inr ⟨ha_nk1.2, ha_nk3.1⟩), add_zero]
        · rw [hpair_zero k2 k1 (Or.inl ⟨ha_k2.1, ha_k1.2⟩),
              hpair_zero k2 (-k1) (Or.inl ⟨ha_k2.1, ha_nk1.2⟩),
              hterm_zero k2 k2 (by left; simp [k2]),
              hterm_zero k2 (-k2) (by right; right; right; left; simp [k2]),
              hterm_zero k2 (-k3) (by right; right; right; left; simp [k2, k3])]
          simp only [true_or, ↓reduceIte, hk2_k3, ha_nk1.1, ha_nk1.2, ha_k2.1, ha_k2.2,
            ha_k3.1, ha_k3.2, hq_k3_0, star_zero, star_one, mul_zero, zero_mul, add_zero,
            zero_add, one_mul]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          push_cast; linear_combination -(2 * (Real.pi : ℂ)) * hI2
        · rw [hpair_zero (-k2) k1 (Or.inl ⟨ha_nk2.1, ha_k1.2⟩),
              hpair_zero (-k2) (-k1) (Or.inl ⟨ha_nk2.1, ha_nk1.2⟩),
              hterm_zero (-k2) k2 (by right; right; right; right; simp [k2]),
              hterm_zero (-k2) (-k2) (by left; simp [k2]),
              hterm_zero (-k2) k3 (by right; right; right; right; simp [k2, k3])]
          simp only [or_true, ↓reduceIte, hnk2_nk3, ha_k1.1, ha_k1.2, ha_nk2.1, ha_nk2.2,
            ha_nk3.1, ha_nk3.2, hq_nk3_0, star_zero, star_one, mul_zero, zero_mul, add_zero,
            zero_add, one_mul]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          push_cast; linear_combination -(2 * (Real.pi : ℂ)) * hI2
        · rw [hpair_zero k3 k1 (Or.inl ⟨ha_k3.1, ha_k1.2⟩),
              hpair_zero k3 (-k1) (Or.inl ⟨ha_k3.1, ha_nk1.2⟩),
              hterm_zero k3 (-k2) (by right; right; right; left; simp [k2, k3]),
              hterm_zero k3 k3 (by left; simp [k3]),
              hterm_zero k3 (-k3) (by right; left; simp [k3])]
          simp only [h23.symm, hn23.symm, or_self, ↓reduceIte,
            hk3_k2, ha_k1.1, ha_k1.2, hq_k2_0,
            Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
        · rw [hpair_zero (-k3) k1 (Or.inl ⟨ha_nk3.1, ha_k1.2⟩),
              hpair_zero (-k3) (-k1) (Or.inl ⟨ha_nk3.1, ha_nk1.2⟩),
              hterm_zero (-k3) k2 (by right; right; right; right; simp [k2, k3]),
              hterm_zero (-k3) k3 (by right; right; left; simp [k3]),
              hterm_zero (-k3) (-k3) (by left; simp [k3])]
          simp only [h2n3.symm, hn2n3.symm, or_self, ↓reduceIte,
            hnk3_nk2, ha_nk1.1, ha_nk1.2, hq_nk2_0,
            Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_congr rfl hrow]
      simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, h1n1, h12, h1n2, h13, h1n3, hn12, hn1n2, hn13, hn1n3,
        h2n2, h23, h2n3, hn23, hn2n3, h3n3, h23.symm, h2n3.symm, hn23.symm, hn2n3.symm,
        or_self, not_false_eq_true, true_or, or_true, ↓reduceIte, add_zero, zero_add]
      ring
    rw [hval]
    have hne : (4 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    exact_mod_cast hne

/-! ## H4: Exact 2D / 2.5D Fourier Roll Enstrophy Cancellation vs. 3D Vortex-Stretching Witness -/

/-- Streamfunction-generated 2D roll velocity on the `(y, z)` plane (`k 0 = 0`, `v_0 = 0`):
`v_k = (0, -I * q_k^2 * psi_k, I * q_k^1 * psi_k)`.
Automatically solenoidal (`q_k . v_k = 0`) and satisfies exact scalar vorticity
`omega_k = (i q_k^1 v_k^2 - i q_k^2 v_k^1) = -|q_k|^2 * psi_k`. -/
noncomputable def rollVel (psi : Wave → ℂ) (k : Wave) : Fin 3 → ℂ
  | 0 => 0
  | 1 => -(Complex.I * (qVec k 2 : ℂ) * psi k)
  | 2 => Complex.I * (qVec k 1 : ℂ) * psi k

lemma rollVel_solenoidal (psi : Wave → ℂ) (k : Wave) :
    (∑ j : Fin 3, (qVec k j : ℂ) * rollVel psi k j) = 0 := by
  simp [rollVel, Fin.sum_univ_three]; ring

lemma rollVel_hermitian {psi : Wave → ℂ} (hpsi : ∀ k, psi (-k) = star (psi k)) :
    IsHermitian (rollVel psi) := by
  intro k i
  fin_cases i <;> simp [rollVel, qVec_neg, hpsi k]

/-- **Positive Bridge H4 (Exact 2D / 2.5D Fourier Roll Enstrophy Cancellation!):**
For ANY negation-closed finite support `S` of `x`-independent modes (`∀ k ∈ S, k 0 = 0`)
and ANY Hermitian streamfunction `psi` supported on `S`, the exact Fourier enstrophy
convection inner product vanishes identically:
  `∑ k ∈ S, (qNormSq k : ℂ) * ∑ i : Fin 3, star (rollVel psi k i) * convFin S (rollVel psi) k i = 0`!
Proved cleanly by reducing to the totally symmetric triad set `{(a, b, c) ∈ S^3 | a + b + c = 0}`
and averaging the 6 permutations of `(a, b, c)`, where the polynomial triad weight vanishes
identically by `ring`. -/
theorem planar_2d_solenoidal_enstrophy_convection_zero
    (S : Finset Wave) (hS_neg : ∀ k ∈ S, -k ∈ S)
    (hS_2d : ∀ k ∈ S, k 0 = 0)
    {psi : Wave → ℂ} (hpsi : ∀ k, psi (-k) = star (psi k))
    (hpsi_supp : ∀ k, k ∉ S → psi k = 0) :
    ∑ k ∈ S, (qNormSq k : ℂ) *
      ∑ i : Fin 3, star (rollVel psi k i) * convFin S (rollVel psi) k i = 0 := by
  let dot2 : Wave → Wave → ℂ := fun u v =>
    (qVec u 1 : ℂ) * (qVec v 1 : ℂ) + (qVec u 2 : ℂ) * (qVec v 2 : ℂ)
  let det2 : Wave → Wave → ℂ := fun u v =>
    (qVec u 1 : ℂ) * (qVec v 2 : ℂ) - (qVec u 2 : ℂ) * (qVec v 1 : ℂ)
  let n2 : Wave → ℂ := fun u => (qVec u 1 : ℂ) ^ 2 + (qVec u 2 : ℂ) ^ 2
  let F : Wave → Wave → Wave → ℂ := fun a b c =>
    -(n2 a * dot2 a b * det2 a b * (psi a * psi b * psi c))
  -- Step 1: Rewrite the double sum over `(k, l) ∈ S × S` as a sum over the symmetric
  -- triad set `T_tri = {(a, b, c) ∈ S × S × S | a + b + c = 0}` via `(k, l) ↦ (-k, l, k - l)`.
  let tri : Finset (Wave × Wave × Wave) :=
    (S ×ˢ S ×ˢ S).filter (fun t => t.1 + t.2.1 + t.2.2 = 0)
  have hsum_tri :
      (∑ k ∈ S, (qNormSq k : ℂ) *
          ∑ i : Fin 3, star (rollVel psi k i) * convFin S (rollVel psi) k i) =
      ∑ t ∈ tri, F t.1 t.2.1 t.2.2 := by
    have hstep1 :
        (∑ k ∈ S, (qNormSq k : ℂ) *
            ∑ i : Fin 3, star (rollVel psi k i) * convFin S (rollVel psi) k i) =
        ∑ k ∈ S, ∑ l ∈ S, F (-k) l (k - l) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      unfold convFin
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hk0 : qVec k 0 = 0 := by simp [qVec, hS_2d k hk]
      have hqsq : (qNormSq k : ℂ) = n2 (-k) := by
        simp [qNormSq, n2, Fin.sum_univ_three, hk0, qVec_neg]
      have hdot : (∑ i : Fin 3, star (rollVel psi k i) * rollVel psi l i) =
          -(dot2 (-k) l * psi (-k) * psi l) := by
        have hpsik : (starRingEnd ℂ) (psi k) = psi (-k) := by
          rw [← Complex.star_def, hpsi k]
        simp only [Fin.sum_univ_three, rollVel,
          Complex.star_def, map_neg, map_mul,
          Complex.conj_I, Complex.conj_ofReal, hpsik, dot2, qVec_neg]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        push_cast
        linear_combination (-(qVec k 1 : ℂ) * (qVec l 1 : ℂ) * psi (-k) * psi l -
          (qVec k 2 : ℂ) * (qVec l 2 : ℂ) * psi (-k) * psi l) * hI2
      have hadv : (∑ j : Fin 3, rollVel psi (k - l) j * ((qVec l j : ℂ) * Complex.I)) =
          det2 (-k) l * psi (k - l) := by
        simp only [Fin.sum_univ_three, rollVel,
          zero_mul, zero_add, det2, qVec_sub, qVec_neg]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        push_cast
        linear_combination ((qVec k 1 : ℂ) * (qVec l 2 : ℂ) * psi (k - l) -
          (qVec k 2 : ℂ) * (qVec l 1 : ℂ) * psi (k - l)) * hI2
      have hrew : (∑ i : Fin 3, (qNormSq k : ℂ) * (star (rollVel psi k i) *
            ((∑ j : Fin 3, rollVel psi (k - l) j * ((qVec l j : ℂ) * Complex.I)) *
              rollVel psi l i))) =
          (qNormSq k : ℂ) *
            (∑ j : Fin 3, rollVel psi (k - l) j * ((qVec l j : ℂ) * Complex.I)) *
            (∑ i : Fin 3, star (rollVel psi k i) * rollVel psi l i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hrew, hqsq, hadv, hdot]
      dsimp only [F]
      ring
    rw [hstep1]
    have hstep2 : (∑ k ∈ S, ∑ l ∈ S, F (-k) l (k - l)) =
        ∑ a ∈ S, ∑ b ∈ S, F a b (-(a + b)) := by
      refine Finset.sum_bij (fun k _ => -k) (fun k hk => hS_neg k hk)
        (fun _ _ _ _ h => neg_inj.mp h)
        (fun a ha => ⟨-a, hS_neg a ha, neg_neg a⟩) (fun k _ => ?_)
      refine Finset.sum_congr rfl fun l _ => ?_
      have hsub : -(-k + l) = k - l := by abel
      rw [hsub]
    rw [hstep2]
    have hstep3 : (∑ t ∈ tri, F t.1 t.2.1 t.2.2) =
        ∑ a ∈ S, ∑ b ∈ S, F a b (-(a + b)) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun b _ => ?_
      have huniq : ∀ c ∈ S, (a + b + c = 0) ↔ c = -(a + b) := fun c _ => by
        constructor <;> intro h
        · exact eq_neg_of_add_eq_zero_right h
        · rw [h, add_neg_cancel]
      by_cases hmem : -(a + b) ∈ S
      · rw [Finset.sum_eq_single (-(a + b))]
        · simp [add_neg_cancel]
        · intro c hc hne
          rw [if_neg]
          intro h0; exact hne ((huniq c hc).mp h0)
        · intro habs; exact absurd hmem habs
      · have hzero : F a b (-(a + b)) = 0 := by
          dsimp only [F]; rw [hpsi_supp _ hmem]; ring
        rw [hzero]
        refine Finset.sum_eq_zero fun c hc => ?_
        rw [if_neg]
        intro h0; exact hmem ((huniq c hc).mp h0 ▸ hc)
    exact hstep3.symm
  -- Step 2: Every permutation of `(a, b, c)` is a bijection on `tri`.
  have hmem_tri : ∀ a b c : Wave, a ∈ S → b ∈ S → c ∈ S → a + b + c = 0 → (a, b, c) ∈ tri := by
    intro a b c ha hb hc h0
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, h0⟩
  have htri_parts : ∀ t ∈ tri, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 + t.2.1 + t.2.2 = 0 := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨hp, h0⟩
    rcases Finset.mem_product.mp hp with ⟨h1, hp2⟩
    rcases Finset.mem_product.mp hp2 with ⟨h2, h3⟩
    exact ⟨h1, h2, h3, h0⟩
  let sumF := ∑ t ∈ tri, F t.1 t.2.1 t.2.2
  have h_acb : sumF = ∑ t ∈ tri, F t.1 t.2.2 t.2.1 :=
    Finset.sum_bij (fun t _ => (t.1, t.2.2, t.2.1))
      (fun t ht => by
        rcases htri_parts t ht with ⟨h1, h2, h3, h0⟩
        exact hmem_tri _ _ _ h1 h3 h2 (by abel_nf at h0 ⊢; exact h0))
      (fun t1 _ t2 _ h => by rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩; simp_all)
      (fun t ht => by
        rcases htri_parts t ht with ⟨h1, h2, h3, h0⟩
        exact ⟨(t.1, t.2.2, t.2.1), hmem_tri _ _ _ h1 h3 h2 (by abel_nf at h0 ⊢; exact h0), rfl⟩)
      (fun _ _ => rfl)
  have h_bca : sumF = ∑ t ∈ tri, F t.2.1 t.2.2 t.1 :=
    Finset.sum_bij (fun t _ => (t.2.2, t.1, t.2.1))
      (fun t ht => by
        rcases htri_parts t ht with ⟨h1, h2, h3, h0⟩
        exact hmem_tri _ _ _ h3 h1 h2 (by abel_nf at h0 ⊢; exact h0))
      (fun t1 _ t2 _ h => by rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩; simp_all)
      (fun t ht => by
        rcases htri_parts t ht with ⟨h1, h2, h3, h0⟩
        exact ⟨(t.2.1, t.2.2, t.1), hmem_tri _ _ _ h2 h3 h1 (by abel_nf at h0 ⊢; exact h0), rfl⟩)
      (fun _ _ => rfl)
  have h_bac : sumF = ∑ t ∈ tri, F t.2.1 t.1 t.2.2 :=
    Finset.sum_bij (fun t _ => (t.2.1, t.1, t.2.2))
      (fun t ht => by
        rcases htri_parts t ht with ⟨h1, h2, h3, h0⟩
        exact hmem_tri _ _ _ h2 h1 h3 (by abel_nf at h0 ⊢; exact h0))
      (fun t1 _ t2 _ h => by rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩; simp_all)
      (fun t ht => by
        rcases htri_parts t ht with ⟨h1, h2, h3, h0⟩
        exact ⟨(t.2.1, t.1, t.2.2), hmem_tri _ _ _ h2 h1 h3 (by abel_nf at h0 ⊢; exact h0), rfl⟩)
      (fun _ _ => rfl)
  have h_cab : sumF = ∑ t ∈ tri, F t.2.2 t.1 t.2.1 :=
    Finset.sum_bij (fun t _ => (t.2.1, t.2.2, t.1))
      (fun t ht => by
        rcases htri_parts t ht with ⟨h1, h2, h3, h0⟩
        exact hmem_tri _ _ _ h2 h3 h1 (by abel_nf at h0 ⊢; exact h0))
      (fun t1 _ t2 _ h => by rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩; simp_all)
      (fun t ht => by
        rcases htri_parts t ht with ⟨h1, h2, h3, h0⟩
        exact ⟨(t.2.2, t.1, t.2.1), hmem_tri _ _ _ h3 h1 h2 (by abel_nf at h0 ⊢; exact h0), rfl⟩)
      (fun _ _ => rfl)
  have h_cba : sumF = ∑ t ∈ tri, F t.2.2 t.2.1 t.1 :=
    Finset.sum_bij (fun t _ => (t.2.2, t.2.1, t.1))
      (fun t ht => by
        rcases htri_parts t ht with ⟨h1, h2, h3, h0⟩
        exact hmem_tri _ _ _ h3 h2 h1 (by abel_nf at h0 ⊢; exact h0))
      (fun t1 _ t2 _ h => by rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩; simp_all)
      (fun t ht => by
        rcases htri_parts t ht with ⟨h1, h2, h3, h0⟩
        exact ⟨(t.2.2, t.2.1, t.1), hmem_tri _ _ _ h3 h2 h1 (by abel_nf at h0 ⊢; exact h0), rfl⟩)
      (fun _ _ => rfl)
  have halg6 : ∀ a1 a2 b1 b2 p : ℂ,
      let c1 := -(a1 + b1)
      let c2 := -(a2 + b2)
      let w := fun u1 u2 v1 v2 : ℂ => (u1 ^ 2 + u2 ^ 2) * (u1 * v1 + u2 * v2) * (u1 * v2 - u2 * v1)
      (-(w a1 a2 b1 b2 * p) + -(w a1 a2 c1 c2 * p) + -(w b1 b2 c1 c2 * p) +
       -(w b1 b2 a1 a2 * p) + -(w c1 c2 a1 a2 * p) + -(w c1 c2 b1 b2 * p)) = 0 := by
    intro a1 a2 b1 b2 p; dsimp only; ring
  have h6 : (6 : ℂ) * sumF = 0 := by
    calc (6 : ℂ) * sumF
        = sumF + sumF + sumF + sumF + sumF + sumF := by ring
      _ = (∑ t ∈ tri, F t.1 t.2.1 t.2.2) + (∑ t ∈ tri, F t.1 t.2.2 t.2.1) +
          (∑ t ∈ tri, F t.2.1 t.2.2 t.1) + (∑ t ∈ tri, F t.2.1 t.1 t.2.2) +
          (∑ t ∈ tri, F t.2.2 t.1 t.2.1) + (∑ t ∈ tri, F t.2.2 t.2.1 t.1) := by
          rw [← h_acb, ← h_bca, ← h_bac, ← h_cab, ← h_cba]
      _ = ∑ t ∈ tri,
            (F t.1 t.2.1 t.2.2 + F t.1 t.2.2 t.2.1 + F t.2.1 t.2.2 t.1 +
             F t.2.1 t.1 t.2.2 + F t.2.2 t.1 t.2.1 + F t.2.2 t.2.1 t.1) := by
          simp only [← Finset.sum_add_distrib]
      _ = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          rcases htri_parts t ht with ⟨_, _, _, h0⟩
          have hc1 : (qVec t.2.2 1 : ℂ) = -((qVec t.1 1 : ℂ) + (qVec t.2.1 1 : ℂ)) := by
            have h := congrFun h0 1
            have hc : t.2.2 1 = -(t.1 1 + t.2.1 1) := by
              simp only [Pi.add_apply, Pi.zero_apply] at h; omega
            simp [qVec, hc]; ring
          have hc2 : (qVec t.2.2 2 : ℂ) = -((qVec t.1 2 : ℂ) + (qVec t.2.1 2 : ℂ)) := by
            have h := congrFun h0 2
            have hc : t.2.2 2 = -(t.1 2 + t.2.1 2) := by
              simp only [Pi.add_apply, Pi.zero_apply] at h; omega
            simp [qVec, hc]; ring
          have hp_comm : ∀ x y z : ℂ, x * y * z = x * y * z := fun _ _ _ => rfl
          have hp1 : psi t.1 * psi t.2.2 * psi t.2.1 = psi t.1 * psi t.2.1 * psi t.2.2 := by ring
          have hp2 : psi t.2.1 * psi t.2.2 * psi t.1 = psi t.1 * psi t.2.1 * psi t.2.2 := by ring
          have hp3 : psi t.2.1 * psi t.1 * psi t.2.2 = psi t.1 * psi t.2.1 * psi t.2.2 := by ring
          have hp4 : psi t.2.2 * psi t.1 * psi t.2.1 = psi t.1 * psi t.2.1 * psi t.2.2 := by ring
          have hp5 : psi t.2.2 * psi t.2.1 * psi t.1 = psi t.1 * psi t.2.1 * psi t.2.2 := by ring
          dsimp only [F, n2, dot2, det2]
          rw [hc1, hc2, hp1, hp2, hp3, hp4, hp5]
          exact halg6 (qVec t.1 1 : ℂ) (qVec t.1 2 : ℂ) (qVec t.2.1 1 : ℂ) (qVec t.2.1 2 : ℂ)
            (psi t.1 * psi t.2.1 * psi t.2.2)
  rw [hsum_tri]
  exact (mul_eq_zero.mp h6).resolve_left (by norm_num)

/-- **Counterexample H4-CE (2.5D Three-Component Full-Velocity Enstrophy Witness):**
An explicit 3-mode-pair 2.5D (three-component, two-coordinate, `k_z = 0`, `z`-independent)
Hermitian solenoidal field supported on `±k1 = ±(1, 0, 0)` (polarization `+(0, 1, 0)`),
`±k2 = ±(0, 1, 0)` (polarization `+(0, 0, 1)`), and `±k3 = ±(1, 1, 0)` (polarization `(0, 0, ∓I)`)
is strictly Hermitian and divergence-free (`q_k . u_k = 0`), yet its exact full velocity
enstrophy convection inner product equals `-16 * pi^3 != 0` (showing that adding the third
velocity component breaks full-velocity enstrophy cancellation even for `z`-independent flows,
whereas the planar 2D roll theorem applies only to two-component planar flows). -/
theorem three_dim_solenoidal_vortex_stretching_nonzero :
    let k1 : Wave := ![1, 0, 0]
    let k2 : Wave := ![0, 1, 0]
    let k3 : Wave := ![1, 1, 0]
    let S : Finset Wave := {k1, -k1, k2, -k2, k3, -k3}
    let u : Wave → Fin 3 → ℂ := fun k i =>
      match i with
      | 0 => 0
      | 1 => if k = k1 ∨ k = -k1 then 1 else 0
      | 2 => if k = k2 ∨ k = -k2 then 1 else if k = k3 then -Complex.I else if k = -k3 then Complex.I else 0
    IsHermitian u ∧ IsSolenoidal u ∧
    (∑ k ∈ S, (qNormSq k : ℂ) * ∑ i : Fin 3, star (u k i) * convFin S u k i) = (-16 * Real.pi ^ 3 : ℂ) ∧
    (∑ k ∈ S, (qNormSq k : ℂ) * ∑ i : Fin 3, star (u k i) * convFin S u k i) ≠ 0 := by
  intro k1 k2 k3 S u
  have h1n1 : k1 ≠ -k1 := by intro h; have := congrFun h 0; simp [k1] at this
  have h12 : k1 ≠ k2 := by intro h; have := congrFun h 0; simp [k1, k2] at this
  have h1n2 : k1 ≠ -k2 := by intro h; have := congrFun h 0; simp [k1, k2] at this
  have h13 : k1 ≠ k3 := by intro h; have := congrFun h 1; simp [k1, k3] at this
  have h1n3 : k1 ≠ -k3 := by intro h; have := congrFun h 1; simp [k1, k3] at this
  have hn12 : -k1 ≠ k2 := by intro h; have := congrFun h 0; simp [k1, k2] at this
  have hn1n2 : -k1 ≠ -k2 := by intro h; have := congrFun h 0; simp [k1, k2] at this
  have hn13 : -k1 ≠ k3 := by intro h; have := congrFun h 0; simp [k1, k3] at this
  have hn1n3 : -k1 ≠ -k3 := by intro h; have := congrFun h 1; simp [k1, k3] at this
  have h2n2 : k2 ≠ -k2 := by intro h; have := congrFun h 1; simp [k2] at this
  have h23 : k2 ≠ k3 := by intro h; have := congrFun h 0; simp [k2, k3] at this
  have h2n3 : k2 ≠ -k3 := by intro h; have := congrFun h 0; simp [k2, k3] at this
  have hn23 : -k2 ≠ k3 := by intro h; have := congrFun h 0; simp [k2, k3] at this
  have hn2n3 : -k2 ≠ -k3 := by intro h; have := congrFun h 0; simp [k2, k3] at this
  have h3n3 : k3 ≠ -k3 := by intro h; have := congrFun h 0; simp [k3] at this
  refine ⟨?_, ?_, ?_⟩
  · intro k i
    fin_cases i
    · simp only [u, star_zero]
    · by_cases h : k = k1 ∨ k = -k1
      · rcases h with rfl | rfl <;> simp only [u, neg_neg, true_or, or_true, ↓reduceIte, star_one]
      · have hn : ¬(-k = k1 ∨ -k = -k1) := by
          intro h'; rcases h' with h' | h'
          · exact h (Or.inr (by rw [← neg_neg k, h']))
          · exact h (Or.inl (neg_inj.mp h'))
        simp only [u, h, hn, ↓reduceIte, star_zero]
    · by_cases c2 : k = k2 ∨ k = -k2
      · rcases c2 with rfl | rfl <;> simp only [u, neg_neg, true_or, or_true, ↓reduceIte, star_one]
      · by_cases c3 : k = k3
        · subst c3
          simp only [u, c2, h2n3.symm, hn2n3.symm, h3n3.symm, or_self, ↓reduceIte,
            Complex.star_def, map_neg, Complex.conj_I, neg_neg]
        · by_cases cn3 : k = -k3
          · subst cn3
            simp only [u, c2, c3, h23.symm, hn23.symm, neg_neg, or_self, ↓reduceIte,
              Complex.star_def, Complex.conj_I]
          · have nc2 : ¬(-k = k2 ∨ -k = -k2) := by
              intro h'; rcases h' with h' | h'
              · exact c2 (Or.inr (by rw [← neg_neg k, h']))
              · exact c2 (Or.inl (neg_inj.mp h'))
            have nc3 : -k ≠ k3 := fun h' => cn3 (by rw [← neg_neg k, h'])
            have ncn3 : -k ≠ -k3 := fun h' => c3 (neg_inj.mp h')
            simp only [u, c2, c3, cn3, nc2, nc3, ncn3, ↓reduceIte, star_zero]
  · intro k
    simp only [Fin.sum_univ_three, u, mul_zero, zero_add]
    have ht1 : (qVec k 1 : ℂ) * (if k = k1 ∨ k = -k1 then 1 else 0) = 0 := by
      split_ifs with h
      · rcases h with rfl | rfl <;> simp [qVec, k1]
      · ring
    have ht2 : (qVec k 2 : ℂ) *
        (if k = k2 ∨ k = -k2 then 1 else if k = k3 then -Complex.I else if k = -k3 then Complex.I else 0) = 0 := by
      split_ifs with h1 h2 h3
      · rcases h1 with rfl | rfl <;> simp [qVec, k2]
      · subst h2; simp [qVec, k3]
      · subst h3; simp [qVec, k3]
      · ring
    rw [ht1, ht2, add_zero]
  · have hval : (∑ k ∈ S, (qNormSq k : ℂ) * ∑ i : Fin 3, star (u k i) * convFin S u k i) =
        (-16 * Real.pi ^ 3 : ℂ) := by
      have hterm_simp : ∀ k ∈ S, ∀ l ∈ S,
          (∑ j : Fin 3, u (k - l) j * ((qVec l j : ℂ) * Complex.I)) =
            u (k - l) 1 * ((qVec l 1 : ℂ) * Complex.I) := by
        intro k _ l hl
        have hl2 : qVec l 2 = 0 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [qVec, k1, k2, k3]
        simp [Fin.sum_univ_three, u, hl2]
      have hconv_simp : ∀ k ∈ S,
          (∑ i : Fin 3, star (u k i) * convFin S u k i) =
            ∑ l ∈ S, u (k - l) 1 * ((qVec l 1 : ℂ) * Complex.I) *
              (∑ i : Fin 3, star (u k i) * u l i) := by
        intro k hk
        unfold convFin
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [hterm_simp k hk l hl]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hsum_rew : (∑ k ∈ S, (qNormSq k : ℂ) * ∑ i : Fin 3, star (u k i) * convFin S u k i) =
          ∑ k ∈ S, (qNormSq k : ℂ) *
            ∑ l ∈ S, u (k - l) 1 * ((qVec l 1 : ℂ) * Complex.I) *
              (∑ i : Fin 3, star (u k i) * u l i) :=
        Finset.sum_congr rfl fun k hk => by rw [hconv_simp k hk]
      rw [hsum_rew]
      have hq1 : qNormSq k1 = 4 * Real.pi ^ 2 := by simp [qNormSq, qVec, k1, Fin.sum_univ_three]; ring
      have hqn1 : qNormSq (-k1) = 4 * Real.pi ^ 2 := by simp [qNormSq, qVec, k1, Fin.sum_univ_three]; ring
      have hq2 : qNormSq k2 = 4 * Real.pi ^ 2 := by simp [qNormSq, qVec, k2, Fin.sum_univ_three]; ring
      have hqn2 : qNormSq (-k2) = 4 * Real.pi ^ 2 := by simp [qNormSq, qVec, k2, Fin.sum_univ_three]; ring
      have hq3 : qNormSq k3 = 8 * Real.pi ^ 2 := by simp [qNormSq, qVec, k3, Fin.sum_univ_three]; ring
      have hqn3 : qNormSq (-k3) = 8 * Real.pi ^ 2 := by simp [qNormSq, qVec, k3, Fin.sum_univ_three]; ring
      have hk3_k2 : k3 - k2 = k1 := by ext j; fin_cases j <;> simp [k1, k2, k3]
      have hnk3_nk2 : -k3 - -k2 = -k1 := by ext j; fin_cases j <;> simp [k1, k2, k3]
      have hk2_k3 : k2 - k3 = -k1 := by ext j; fin_cases j <;> simp [k1, k2, k3]
      have hnk2_nk3 : -k2 - -k3 = k1 := by ext j; fin_cases j <;> simp [k1, k2, k3]
      have hq1_0 : qVec k1 1 = 0 := by simp [qVec, k1]
      have hqn1_0 : qVec (-k1) 1 = 0 := by simp [qVec, k1]
      have hq2_1 : qVec k2 1 = 2 * Real.pi := by simp [qVec, k2]
      have hqn2_1 : qVec (-k2) 1 = -(2 * Real.pi) := by simp [qVec, k2]
      have hq3_1 : qVec k3 1 = 2 * Real.pi := by simp [qVec, k3]
      have hqn3_1 : qVec (-k3) 1 = -(2 * Real.pi) := by simp [qVec, k3]
      have hne_guard : ∀ a b : Wave, a 1 ≠ b 1 → ¬(a - b = k1 ∨ a - b = -k1) := by
        intro a b hab h
        rcases h with h | h <;> { have := congrFun h 1; simp [k1] at this; omega }
      have hne_guard0 : ∀ a b : Wave, a 0 - b 0 ≠ 1 ∧ a 0 - b 0 ≠ -1 →
          ¬(a - b = k1 ∨ a - b = -k1) := by
        intro a b hab h
        rcases h with h | h <;> { have := congrFun h 0; simp [k1] at this; omega }
      simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, h1n1, h12, h1n2, h13, h1n3, hn12, hn1n2, hn13, hn1n3,
        h2n2, h23, h2n3, hn23, hn2n3, h3n3, or_self, not_false_eq_true,
        hq1, hqn1, hq2, hqn2, hq3, hqn3, hk3_k2, hnk3_nk2, hk2_k3, hnk2_nk3,
        hq1_0, hqn1_0, hq2_1, hqn2_1, hq3_1, hqn3_1,
        Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add,
        u, Fin.sum_univ_three,
        hne_guard k1 k2 (by simp [k1, k2]), hne_guard k1 (-k2) (by simp [k1, k2]),
        hne_guard k1 k3 (by simp [k1, k3]), hne_guard k1 (-k3) (by simp [k1, k3]),
        hne_guard (-k1) k2 (by simp [k1, k2]), hne_guard (-k1) (-k2) (by simp [k1, k2]),
        hne_guard (-k1) k3 (by simp [k1, k3]), hne_guard (-k1) (-k3) (by simp [k1, k3]),
        hne_guard0 k2 k2 (by simp [k2]), hne_guard k2 (-k2) (by simp [k2]),
        hne_guard k2 (-k3) (by simp [k2, k3]),
        hne_guard (-k2) k2 (by simp [k2]), hne_guard0 (-k2) (-k2) (by simp [k2]),
        hne_guard (-k2) k3 (by simp [k2, k3]),
        hne_guard k3 (-k2) (by simp [k2, k3]), hne_guard0 k3 k3 (by simp [k3]),
        hne_guard k3 (-k3) (by simp [k3]),
        hne_guard (-k3) k2 (by simp [k2, k3]), hne_guard (-k3) k3 (by simp [k3]),
        hne_guard0 (-k3) (-k3) (by simp [k3]),
        h12.symm, hn12.symm, h1n2.symm, hn1n2.symm,
        h13.symm, hn13.symm, h23.symm, hn23.symm,
        h1n3.symm, hn1n3.symm, h2n3.symm, hn2n3.symm, h3n3.symm,
        or_false, or_true, ↓reduceIte,
        Complex.star_def, map_neg, map_one, Complex.conj_I,
        one_mul, mul_one]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      linear_combination (16 * (Real.pi : ℂ) ^ 3) * hI2
    refine ⟨hval, ?_⟩
    rw [hval]
    have hne : (-16 * Real.pi ^ 3 : ℝ) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 3 Real.pi_ne_zero)
    exact_mod_cast hne

/-! ## H5: Forced Kolmogorov Laminar Classical `C^(1,2)` Solution vs. Cyclic-Sine Refutation -/

/-- Steady Kolmogorov Fourier modes for `u_K(x) = a * sin(2*pi*y) e_1`:
`k = ±(0, 1, 0)`, `a_K(+(0,1,0)) = (-I * a / 2, 0, 0)`, `a_K(-(0,1,0)) = (+I * a / 2, 0, 0)`. -/
noncomputable def kolmMode (amp : ℝ) (k : Wave) (i : Fin 3) : ℂ :=
  if i ≠ 0 then 0
  else if k = ![0, 1, 0] then -(Complex.I * (amp : ℂ) / 2)
  else if k = -![0, 1, 0] then (Complex.I * (amp : ℂ) / 2)
  else 0

lemma kolmMode_convection_zero (amp : ℝ) (k : Wave) (i : Fin 3) :
    convectionCoeff (kolmMode amp) k i = 0 := by
  unfold convectionCoeff
  have hzero : (fun l : Wave =>
      (∑ j : Fin 3, kolmMode amp (k - l) j * ((qVec l j : ℂ) * Complex.I)) *
        kolmMode amp l i) = fun _ => 0 := by
    funext l
    by_cases hl : l = ![0, 1, 0] ∨ l = -![0, 1, 0]
    · have hl0 : qVec l 0 = 0 := by
        rcases hl with rfl | rfl <;> simp [qVec]
      simp [kolmMode, hl0]
    · have hl_zero : kolmMode amp l i = 0 := by
        push Not at hl
        unfold kolmMode
        rw [if_neg hl.1, if_neg hl.2]
        split_ifs <;> rfl
      simp [hl_zero]
  rw [hzero]
  exact tsum_zero

lemma kolmMode_hermitian (amp : ℝ) : IsHermitian (kolmMode amp) := by
  intro k i
  have hne : (![0, 1, 0] : Wave) ≠ -![0, 1, 0] := by
    intro h; have := congrFun h 1; simp at this
  by_cases hi : i = 0
  · subst hi
    by_cases h1 : k = ![0, 1, 0]
    · subst h1
      unfold kolmMode
      rw [if_neg (by decide : ¬((0 : Fin 3) ≠ 0)), if_neg hne.symm, if_pos rfl, if_pos rfl]
      simp; ring
    · by_cases h2 : k = -![0, 1, 0]
      · subst h2
        unfold kolmMode
        rw [if_neg (by decide : ¬((0 : Fin 3) ≠ 0)), neg_neg, if_pos rfl, if_neg hne.symm, if_pos rfl]
        simp; ring
      · have hn1 : -k ≠ ![0, 1, 0] := by intro h; exact h2 (by rw [← neg_neg k, h])
        have hn2 : -k ≠ -![0, 1, 0] := by intro h; exact h1 (neg_inj.mp h)
        unfold kolmMode
        rw [if_neg (by decide : ¬((0 : Fin 3) ≠ 0)), if_neg hn1, if_neg hn2, if_neg h1, if_neg h2]
        simp
  · simp [kolmMode, hi]

lemma kolmMode_solenoidal (amp : ℝ) : IsSolenoidal (kolmMode amp) := by
  intro k
  rw [Fin.sum_univ_three]
  have h1 : kolmMode amp k 1 = 0 := by simp [kolmMode]
  have h2 : kolmMode amp k 2 = 0 := by simp [kolmMode]
  rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero]
  by_cases hk : k = ![0, 1, 0] ∨ k = -![0, 1, 0]
  · have hq0 : qVec k 0 = 0 := by rcases hk with rfl | rfl <;> simp [qVec]
    simp [hq0]
  · push Not at hk
    have h0 : kolmMode amp k 0 = 0 := by
      unfold kolmMode; rw [if_neg (by decide), if_neg hk.1, if_neg hk.2]
    simp [h0]

/-- **Positive Bridge H5 (Forced Steady Kolmogorov Flow is an Axiom-Free Classical `C^(1,2)` Solution):**
With steady forcing `f_K = nu * (2*pi)^2 * kolmMode amp`, steady Kolmogorov flow satisfies
the exact forced Duhamel mild equation on `[t0, t1]` AND (by H2!) synthesizes a genuine
classical 1-periodic, divergence-free, spatially `ContDiff ℝ 2`, time-`C^1` solution of the
forced 3D periodic Navier-Stokes PDE pointwise on `(t0, t1) × ℝ^3`! -/
theorem forced_kolmogorov_classical_navier_stokes_solution
    {nu amp t0 t1 : ℝ} (hnu : 0 < nu) (ht01 : t0 < t1) :
    let a : ℝ → Wave → Fin 3 → ℂ := fun _ => kolmMode amp
    let f : ℝ → Wave → Fin 3 → ℂ := fun _ k i =>
      ((nu * qNormSq k : ℝ) : ℂ) * kolmMode amp k i
    let u := fun t x i => (synthVec (a t) x i).re
    let p := fun t x => (synthScalar (pressureCoeff (a t)) x).re
    let F := fun t x i => (synthVec (f t) x i).re
    let stDomain : Set (ℝ × (Fin 3 → ℝ)) := Set.Icc t0 t1 ×ˢ (Set.univ : Set (Fin 3 → ℝ))
    (∀ t ∈ Set.Icc t0 t1, ∀ k i,
      a t k i =
        Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((t - t0 : ℝ) : ℂ)) * a t0 k i +
        ∫ s in t0..t,
          Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((t - s : ℝ) : ℂ)) *
            (f s k i - lerayProj (convectionCoeff (a s)) k i)) ∧
    ((∀ t ∈ Set.Icc t0 t1, ∀ i, ContDiff ℝ 2 (fun x => u t x i)) ∧
     (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => u tx.1 tx.2 i) stDomain) ∧
     (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
       (synthVec (forcedNsRhsMode nu (a tx.1) (f tx.1)) tx.2 i).re) stDomain) ∧
     (∀ j i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
       (synthVec (derivMode j (a tx.1)) tx.2 i).re) stDomain) ∧
     (∀ l j i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
       (synthVec (derivMode l (derivMode j (a tx.1))) tx.2 i).re) stDomain) ∧
     ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => p tx.1 tx.2) stDomain ∧
     (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
       (synthScalar (scalarDerivMode i (pressureCoeff (a tx.1))) tx.2).re) stDomain)) ∧
    ((∀ t x j i (n : ℤ), u t (Function.update x j (x j + n)) i = u t x i) ∧
     (∀ t x j (n : ℤ), p t (Function.update x j (x j + n)) = p t x)) ∧
    (∀ t ∈ Set.Icc t0 t1, ∀ x,
      (∀ j, HasDerivAt (fun s => u t (Function.update x j s) j)
        ((synthVec (derivMode j (a t)) x j).re) (x j)) ∧
      (∑ j : Fin 3, (synthVec (derivMode j (a t)) x j).re) = 0) ∧
    (∀ t ∈ Set.Ioo t0 t1, ∀ x i,
      let dt_u := (synthVec (forcedNsRhsMode nu (a t) (f t)) x i).re
      let du_j := fun j => (synthVec (derivMode j (a t)) x i).re
      let d2u_lj := fun l j => (synthVec (derivMode l (derivMode j (a t))) x i).re
      let conv_i := ∑ j : Fin 3, u t x j * du_j j
      let dp_i := (synthScalar (scalarDerivMode i (pressureCoeff (a t))) x).re
      let lap_i := ∑ j : Fin 3, d2u_lj j j
      ContinuousOn (fun s => (synthVec (forcedNsRhsMode nu (a s) (f s)) x i).re) (Set.Icc t0 t1) ∧
      HasDerivAt (fun s => u s x i) dt_u t ∧
      (∀ j, HasDerivAt (fun r => u t (Function.update x j r) i) (du_j j) (x j)) ∧
      (∀ l j, HasDerivAt (fun r => (synthVec (derivMode j (a t)) (Function.update x l r) i).re)
        (d2u_lj l j) (x l)) ∧
      HasDerivAt (fun s => p t (Function.update x i s)) dp_i (x i) ∧
      dt_u + conv_i + dp_i = nu * lap_i + F t x i) := by
  intro a f u p F stDomain
  have hduhamel : ∀ t ∈ Set.Icc t0 t1, ∀ k i,
      a t k i =
        Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((t - t0 : ℝ) : ℂ)) * a t0 k i +
        ∫ s in t0..t,
          Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((t - s : ℝ) : ℂ)) *
            (f s k i - lerayProj (convectionCoeff (a s)) k i) := by
    intro t _ k i
    have hconv0 : ∀ s, lerayProj (convectionCoeff (a s)) k i = 0 := by
      intro s
      unfold lerayProj
      split_ifs <;> simp [a, kolmMode_convection_zero]
    simp_rw [hconv0, sub_zero]
    dsimp only [a, f]
    set lam : ℝ := nu * qNormSq k
    by_cases hlam : lam = 0
    · have hq0 : qNormSq k = 0 := (mul_eq_zero.mp hlam).resolve_left hnu.ne'
      have hk0 : k = 0 := by
        by_contra hne
        linarith [qNormSq_pos_of_ne_zero hne]
      subst hk0
      have hne1 : (0 : Wave) ≠ ![0, 1, 0] := by intro h; have := congrFun h 1; simp at this
      have hne2 : (0 : Wave) ≠ -![0, 1, 0] := by intro h; have := congrFun h 1; simp at this
      have hkm : kolmMode amp 0 i = 0 := by
        unfold kolmMode
        rw [if_neg hne1, if_neg hne2]
        split_ifs <;> rfl
      simp [hkm]
    · have hderiv : ∀ s ∈ Set.uIcc t0 t,
          HasDerivAt
            (fun r : ℝ => Complex.exp (-(lam : ℂ) * ((t - r : ℝ) : ℂ)))
            (Complex.exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ)) * (lam : ℂ)) s := by
        intro s _
        have hlin : HasDerivAt (fun r : ℝ => -(lam : ℂ) * ((t - r : ℝ) : ℂ)) (lam : ℂ) s := by
          have hr : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
          have hsub : HasDerivAt (fun r : ℝ => (t : ℂ) - (r : ℂ)) (-(1 : ℂ)) s := by
            simpa using hr.const_sub (t : ℂ)
          have hmul := hsub.const_mul (-(lam : ℂ))
          have hfun : (fun r : ℝ => -(lam : ℂ) * ((t - r : ℝ) : ℂ)) =
              (fun r : ℝ => -(lam : ℂ) * ((t : ℂ) - (r : ℂ))) := by
            ext r; push_cast; rfl
          have hder : -(lam : ℂ) * -(1 : ℂ) = (lam : ℂ) := by ring
          rw [hfun]
          simpa [hder] using hmul
        have hexp := (Complex.hasDerivAt_exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ))).scomp s hlin
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using hexp
      have hint_scalar :
          (∫ s in t0..t, Complex.exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ)) * (lam : ℂ)) =
            1 - Complex.exp (-(lam : ℂ) * ((t - t0 : ℝ) : ℂ)) := by
        have hcont : Continuous (fun s : ℝ =>
            Complex.exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ)) * (lam : ℂ)) :=
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).mul
            continuous_const
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
        simp
      have hint_mode :
          (∫ s in t0..t, Complex.exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ)) *
              ((lam : ℂ) * kolmMode amp k i)) =
          (1 - Complex.exp (-(lam : ℂ) * ((t - t0 : ℝ) : ℂ))) * kolmMode amp k i := by
        have hrew : (fun s : ℝ => Complex.exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ)) *
              ((lam : ℂ) * kolmMode amp k i)) =
            fun s => (Complex.exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ)) * (lam : ℂ)) *
              kolmMode amp k i := by ext s; ring
        rw [hrew, intervalIntegral.integral_mul_const, hint_scalar]
      rw [hint_mode]
      ring
  let supp : Finset Wave := {![0, 1, 0], -![0, 1, 0]}
  let M : Wave → ℝ := fun k => cNorm (kolmMode amp k)
  let Mf : Wave → ℝ := fun k => cNorm (f t0 k)
  have hM_supp : ∀ k, k ∉ supp → M k = 0 := by
    intro k hk
    have h1 : k ≠ ![0, 1, 0] := fun h => hk (by simp [supp, h])
    have h2 : k ≠ -![0, 1, 0] := fun h => hk (by simp [supp, h])
    have hkm : ∀ i, kolmMode amp k i = 0 := by
      intro i; unfold kolmMode; rw [if_neg h1, if_neg h2]; split_ifs <;> rfl
    simp [M, cNorm, hkm]
  have hMf_supp : ∀ k, k ∉ supp → Mf k = 0 := by
    intro k hk
    have h1 : k ≠ ![0, 1, 0] := fun h => hk (by simp [supp, h])
    have h2 : k ≠ -![0, 1, 0] := fun h => hk (by simp [supp, h])
    have hkm : ∀ i, kolmMode amp k i = 0 := by
      intro i; unfold kolmMode; rw [if_neg h1, if_neg h2]; split_ifs <;> rfl
    simp [Mf, f, cNorm, hkm]
  have hM2 : Summable (fun k => wWeight 2 k * M k) :=
    summable_of_ne_finset_zero (s := supp) fun k hk => by simp [hM_supp k hk]
  have hMf0 : Summable Mf :=
    summable_of_ne_finset_zero (s := supp) hMf_supp
  have hclassical :=
    forced_duhamel_to_classical_navier_stokes_pde hnu.le ht01
      (a := a) (f := f) (M := M) (Mf := Mf)
      (fun k => cNorm_nonneg _)
      hM2
      (fun _ _ _ => le_rfl)
      hMf0
      (fun _ _ _ => le_rfl)
      (fun _ _ => kolmMode_hermitian amp)
      (fun _ _ => kolmMode_solenoidal amp)
      (fun k i => by dsimp only [a, f]; exact continuousOn_const)
      (fun k i => by dsimp only [a, f]; exact continuousOn_const)
      hduhamel
  exact ⟨hduhamel, hclassical.1, hclassical.2.1, hclassical.2.2.1, hclassical.2.2.2⟩

/-- Exact 6-mode Fourier velocity field for cyclic-sine flow
`u_cs(x, y, z) = (sin(2*pi*y), sin(2*pi*z), sin(2*pi*x))`. -/
noncomputable def cyclicSineMode (k : Wave) (i : Fin 3) : ℂ :=
  match i with
  | 0 => if k = ![0, 1, 0] then -(Complex.I / 2) else if k = -![0, 1, 0] then (Complex.I / 2) else 0
  | 1 => if k = ![0, 0, 1] then -(Complex.I / 2) else if k = -![0, 0, 1] then (Complex.I / 2) else 0
  | 2 => if k = ![1, 0, 0] then -(Complex.I / 2) else if k = -![1, 0, 0] then (Complex.I / 2) else 0

/-- **Counterexample H5-CE (Cyclic-Sine is Non-Beltrami and Has Nonzero Leray-Projected Convection):**
The 6-mode Fourier field `cyclicSineMode` for `u_cs(x) = (sin(2*pi*y), sin(2*pi*z), sin(2*pi*x))`
is strictly Hermitian and divergence-free, yet its Leray-projected convection at wavevector
`k = (1, 1, 0)` in component `2` evaluates to `-(pi / 2) * I != 0`, proving `u_cs` is NOT
a laminar equilibrium under `f = nu * q^2 * u_cs`. -/
theorem cyclic_sine_non_beltrami_convection_curl_nonzero :
    IsHermitian cyclicSineMode ∧
    IsSolenoidal cyclicSineMode ∧
    lerayProj (convectionCoeff cyclicSineMode) ![1, 1, 0] 2 = -(Real.pi / 2 : ℂ) * Complex.I ∧
    lerayProj (convectionCoeff cyclicSineMode) ![1, 1, 0] 2 ≠ 0 := by
  have hherm_pair : ∀ (v : Wave), v ≠ -v → ∀ k : Wave,
      (if -k = v then -(Complex.I / 2) else if -k = -v then (Complex.I / 2) else 0) =
      star (if k = v then -(Complex.I / 2) else if k = -v then (Complex.I / 2) else 0) := by
    intro v hne k
    by_cases h1 : k = v
    · subst h1; rw [if_neg hne.symm, if_pos rfl, if_pos rfl]; simp; ring
    · by_cases h2 : k = -v
      · subst h2; rw [neg_neg, if_pos rfl, if_neg hne.symm, if_pos rfl]; simp; ring
      · have hn1 : -k ≠ v := fun h => h2 (by rw [← neg_neg k, h])
        have hn2 : -k ≠ -v := fun h => h1 (neg_inj.mp h)
        rw [if_neg hn1, if_neg hn2, if_neg h1, if_neg h2]; simp
  have hherm : IsHermitian cyclicSineMode := by
    intro k i
    fin_cases i
    · exact hherm_pair ![0, 1, 0] (by intro h; have := congrFun h 1; simp at this) k
    · exact hherm_pair ![0, 0, 1] (by intro h; have := congrFun h 2; simp at this) k
    · exact hherm_pair ![1, 0, 0] (by intro h; have := congrFun h 0; simp at this) k
  have hsol : IsSolenoidal cyclicSineMode := by
    intro k
    rw [Fin.sum_univ_three]
    have h0 : (qVec k 0 : ℂ) * cyclicSineMode k 0 = 0 := by
      by_cases hk : k = ![0, 1, 0] ∨ k = -![0, 1, 0]
      · rcases hk with rfl | rfl <;> simp [qVec]
      · push Not at hk; unfold cyclicSineMode; dsimp only; rw [if_neg hk.1, if_neg hk.2, mul_zero]
    have h1 : (qVec k 1 : ℂ) * cyclicSineMode k 1 = 0 := by
      by_cases hk : k = ![0, 0, 1] ∨ k = -![0, 0, 1]
      · rcases hk with rfl | rfl <;> simp [qVec]
      · push Not at hk; unfold cyclicSineMode; dsimp only; rw [if_neg hk.1, if_neg hk.2, mul_zero]
    have h2 : (qVec k 2 : ℂ) * cyclicSineMode k 2 = 0 := by
      by_cases hk : k = ![1, 0, 0] ∨ k = -![1, 0, 0]
      · rcases hk with rfl | rfl <;> simp [qVec]
      · push Not at hk; unfold cyclicSineMode; dsimp only; rw [if_neg hk.1, if_neg hk.2, mul_zero]
    rw [h0, h1, h2]; ring
  have hconv : convectionCoeff cyclicSineMode ![1, 1, 0] 2 = -(Real.pi / 2 : ℂ) * Complex.I := by
    unfold convectionCoeff
    rw [tsum_eq_single (![1, 0, 0] : Wave)]
    · have hsub : (![1, 1, 0] : Wave) - ![1, 0, 0] = ![0, 1, 0] := by
        ext j; fin_cases j <;> simp
      have hq0 : qVec ![1, 0, 0] 0 = 2 * Real.pi := by simp [qVec]
      have hq1 : qVec ![1, 0, 0] 1 = 0 := by simp [qVec]
      have hq2 : qVec ![1, 0, 0] 2 = 0 := by simp [qVec]
      rw [Fin.sum_univ_three, hsub, hq0, hq1, hq2]
      simp only [cyclicSineMode, ↓reduceIte, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      linear_combination (Real.pi / 2 : ℂ) * Complex.I * hI2
    · intro l hl
      by_cases hl2 : l = -![1, 0, 0]
      · subst hl2
        have hsub : (![1, 1, 0] : Wave) - -![1, 0, 0] = ![2, 1, 0] := by
          ext j; fin_cases j <;> simp
        have hq1 : qVec (-![1, 0, 0]) 1 = 0 := by simp [qVec]
        have hq2 : qVec (-![1, 0, 0]) 2 = 0 := by simp [qVec]
        have hne1 : (![2, 1, 0] : Wave) ≠ ![0, 1, 0] := by intro h; have := congrFun h 0; simp at this
        have hne2 : (![2, 1, 0] : Wave) ≠ -![0, 1, 0] := by intro h; have := congrFun h 0; simp at this
        have hcs0 : cyclicSineMode ![2, 1, 0] 0 = 0 := by
          unfold cyclicSineMode; dsimp only; rw [if_neg hne1, if_neg hne2]
        rw [Fin.sum_univ_three, hsub, hq1, hq2, hcs0]
        simp
      · have hzero : cyclicSineMode l 2 = 0 := by
          unfold cyclicSineMode; dsimp only; rw [if_neg hl, if_neg hl2]
        simp [hzero]
  have hleray : lerayProj (convectionCoeff cyclicSineMode) ![1, 1, 0] 2 =
      -(Real.pi / 2 : ℂ) * Complex.I := by
    unfold lerayProj
    have hne0 : (![1, 1, 0] : Wave) ≠ 0 := by intro h; have := congrFun h 0; simp at this
    have hq2 : qVec ![1, 1, 0] 2 = 0 := by simp [qVec]
    rw [if_neg hne0, hq2, hconv]
    simp
  refine ⟨hherm, hsol, hleray, ?_⟩
  rw [hleray]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by norm_num)))
    Complex.I_ne_zero

end ForcedNavierStokesDuhamelBridge
end Navier
