import Mathlib
import Navier.FourierClassicalSynthesisHypotheses

/-!
# Periodic 3D Navier-Stokes UPOs, Equivariant Hopf Reduction, Coupled Floquet Witnesses, and Tail Obstructions

Formalizes competing mathematical hypotheses and sharp counterexamples for:

1. **H1 (Zero-Weight Space-Time `ℓ^1(ℤ; A_2^+)` Temporal & Viscous Bootstraps + Exact Euclidean
   Leray Constant `C_P = C_Q = 1` vs. Solenoidal `ℓ^∞` Norm-Duality Violation, `ω = 0`, and
   Mixed-Wiener Summability Refutations)**:
   - Proves exact Pythagorean orthogonality of the Fourier Leray projector `lerayProj`, tightening
     `cNorm (lerayProj h k) ≤ cNorm (h k)` (`C_P = 1`) and `cNorm (h k - lerayProj h k) ≤ cNorm (h k)`
     (`C_Q = 1`);
   - Proves that any zero-spatial-mean periodic Fourier field `U : ℤ → Wave → Fin 3 → ℂ` solving
     `(nu * qNormSq k + 2*pi*I*m*omega) * U m k i = f m k i - lerayProj (c m) k i` with `nu > 0`,
     `omega > 0`, solenoidal forcing `f`, and `f, c ∈ ℓ^1(ℤ; A_0)` automatically satisfies BOTH
     `Summable (fun (m, k) => |m| * cNorm (U m k))` (zero-weight temporal bootstrap without `H^6`)
     AND `Summable (fun (m, k) => qNormSq k * cNorm (U m k))` (viscous `A_1 -> A_2` self-bootstrap),
     plus convection-induced pressure gradient `∇p ∈ ℓ^1(ℤ; A_0)` with exact constant `C_Q = 1`
     and common temporal period `1/omega`;
   - Refutes the unit-constant cross-mode dot-product estimate (used in the termwise convection
     bound) without a norm-duality factor via a strictly solenoidal `ℓ^∞` witness violating
     constant `1` by `√3`; proves a scalar counterexample showing that losing `|m|` control at
     `omega = 0` allows the `|m|`-weighted Fourier-index moment to diverge; and proves a scalar
     counterexample to mixed space-time Wiener summability (spatial `A_2` and temporal `|m|`
     weights stay bounded while mixed `|k| * |m|` weights diverge harmonically).

2. **H2 (Exact Affine `O_24` Preservation of Equal-ABC, Fourier Leray Equivariance, `T_1` Hopf-Center
   Character Calculation, & Transverse Trace Sign-Opposition vs. Unshifted Half-Turn and
   Spatial `D_4` Center-Elimination Refutations)**:
   - Proves all five affine equal-ABC generators (`r, c, h, b, d`) preserve the equal-ABC vector
     field pointwise on `ℝ^3`, proves `P_{R k} (R v) = R (P_k v)` for every orthogonal `3x3` matrix
     `R`, proves the `T_1 = ℂ^3` Hopf-center character calculation for `V_4 = ⟨(r^2, 0), (h, 1/2)⟩`
     and `Σ_{D2} = ⟨(d, 0), (s, 1/2)⟩` (yielding conditional Floquet block splittings whenever the
     monodromy/Hill operator commutes with the corresponding subgroup), and checks the sign-opposition
     relation `0 < -8 * c3 ∨ 0 < 8 * c3` (`c3 ≠ 0`) for the normal-form transverse trace formulas `±8 * c3`;
   - Refutes unshifted `h_old(x, y, z) = (1/2 - x, y, -z)` at `0` and proves pure spatial `D_4`
     kills the entire `T_1 = ℂ^3` Hopf center.

3. **H3 (Scalar Coupled Radii-Polynomial Margin Reduction `F1`, Unified Spherical/Shifted/
   Antiperiodic Hill Tail `S_tail`, & Neutral Tangent-Border Exclusion `F4` vs. Wrong-Sign
   Pencil, Box-Tail-vs-Spherical, Ignored-Error, and Arbitrary-Border Jordan Refutations)**.

4. **H4 (Scalar Periodic Lyapunov-Functional Integral Exclusion Supporting `F3` vs. Reversed-Sign
   1D Lyapunov and `μ = 1` Neutral-Tangent Integral Refutations)**.

5. **H5 (Numerical Bounds for Equal-ABC Wiener `ℓ^1(A_2^+)` Diagonal-Tail Formula `> 18` at `K = 5`
   vs. Hilbert Coercivity Cutoff at `K = 5`, & Scalar Norm-Bound Reductions for Heterogeneous
   Generalized Block-LDU Weighted-Sum + Max-Product Border Contraction Gate)**.
-/

namespace Navier
namespace PeriodicUpoEquivariantFloquet

open Navier.FourierClassicalSynthesisHypotheses

/-! ## H1: Exact Euclidean `C_P = C_Q = 1`, Zero-Weight Space-Time Bootstraps, & Refutations -/

/-- Exact Pythagorean norm decomposition for the Fourier Leray projector `lerayProj`:
for every `h : Wave → Fin 3 → ℂ` and `k : Wave`,
`∑ i, normSq (lerayProj h k i) + ∑ i, normSq (h k i - lerayProj h k i) = ∑ i, normSq (h k i)`. -/
theorem lerayProj_pythagorean_normSq (h : Wave → Fin 3 → ℂ) (k : Wave) :
    (∑ i : Fin 3, Complex.normSq (lerayProj h k i)) +
      (∑ i : Fin 3, Complex.normSq (h k i - lerayProj h k i)) =
    ∑ i : Fin 3, Complex.normSq (h k i) := by
  by_cases hk : k = 0
  · subst hk
    simp [lerayProj]
  · have hqpos : 0 < qNormSq k := qNormSq_pos_of_ne_zero hk
    set s : ℂ := (∑ j : Fin 3, (qVec k j : ℂ) * h k j) / (qNormSq k : ℂ)
    have hleray : ∀ i : Fin 3, lerayProj h k i = h k i - s * (qVec k i : ℂ) := by
      intro i
      unfold lerayProj
      rw [if_neg hk]
      dsimp [s]
      ring
    have hcomp : ∀ i : Fin 3, h k i - lerayProj h k i = s * (qVec k i : ℂ) := by
      intro i; rw [hleray i]; ring
    have hq_sum_re : (∑ i : Fin 3, (qVec k i) ^ 2) = qNormSq k := rfl
    have hcross : ∑ i : Fin 3,
        (Complex.normSq (h k i - s * (qVec k i : ℂ)) + Complex.normSq (s * (qVec k i : ℂ))) =
        ∑ i : Fin 3, Complex.normSq (h k i) := by
      have hpoint : ∀ i : Fin 3,
          Complex.normSq (h k i - s * (qVec k i : ℂ)) + Complex.normSq (s * (qVec k i : ℂ)) =
          Complex.normSq (h k i) +
            2 * Complex.normSq s * (qVec k i) ^ 2 -
            2 * (s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i)).re := by
        intro i
        have hre : (h k i * (starRingEnd ℂ) (s * (qVec k i : ℂ))).re =
            (s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i)).re := by
          have h1 := Complex.conj_re (s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i))
          rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
          have h2 : (starRingEnd ℂ) s * (starRingEnd ℂ) (qVec k i : ℂ) * h k i =
              h k i * (starRingEnd ℂ) (s * (qVec k i : ℂ)) := by rw [map_mul]; ring
          rw [h2] at h1
          exact h1
        rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hre]
        ring
      simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum_re]
      have hdot : (∑ i : Fin 3, (s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i)).re) =
          Complex.normSq s * qNormSq k := by
        have hsum_c : (∑ i : Fin 3, s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i)) =
            s * (starRingEnd ℂ) (∑ i : Fin 3, (qVec k i : ℂ) * h k i) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, Complex.conj_ofReal]
          ring
        have hnum : (∑ i : Fin 3, (qVec k i : ℂ) * h k i) = s * (qNormSq k : ℂ) := by
          dsimp [s]
          have hqne : (qNormSq k : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
          field_simp [hqne]
        have hre_sum : (∑ i : Fin 3, (s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i)).re) =
            (∑ i : Fin 3, s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i)).re := by
          rw [Complex.re_sum]
        rw [hre_sum, hsum_c, hnum, map_mul, Complex.conj_ofReal, ← mul_assoc,
          Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hdot]
      ring
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ => by rw [hcomp i, hleray i]).trans hcross

/-- Exact Euclidean Leray projection operator norm `C_P = 1` and complementary projection norm
`C_Q = 1` in Euclidean `cNorm` (vs. the coordinate-wise `ℓ^∞` factor `4` in `norm_lerayProj_le`). -/
theorem cNorm_lerayProj_and_comp_le_exact (h : Wave → Fin 3 → ℂ) (k : Wave) :
    cNorm (lerayProj h k) ≤ cNorm (h k) ∧
    cNorm (fun i => h k i - lerayProj h k i) ≤ cNorm (h k) := by
  have hpyth := lerayProj_pythagorean_normSq h k
  have hnn1 : 0 ≤ ∑ i : Fin 3, Complex.normSq (lerayProj h k i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hnn2 : 0 ≤ ∑ i : Fin 3, Complex.normSq (h k i - lerayProj h k i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  unfold cNorm
  exact ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith)⟩

/-- Exact Euclidean norm bound on the Fourier pressure gradient mode `i * q_k * p_hat(k)` from
convection `c_hat(k)`: `cNorm (fun i => (qVec k i * I) * p_k) ≤ cNorm (c k)` (`C_Q = 1`). -/
theorem cNorm_pressureGrad_le_cNorm_conv (c : Wave → Fin 3 → ℂ) (k : Wave) :
    let pk : ℂ := if k = 0 then 0 else
      (Complex.I * (∑ j : Fin 3, (qVec k j : ℂ) * c k j)) / (qNormSq k : ℂ)
    cNorm (fun i => ((qVec k i : ℂ) * Complex.I) * pk) ≤ cNorm (c k) := by
  intro pk
  by_cases hk : k = 0
  · subst hk
    have h0 : cNorm (fun i => ((qVec 0 i : ℂ) * Complex.I) * pk) = 0 := by
      unfold cNorm; simp [pk]
    rw [h0]
    exact Real.sqrt_nonneg _
  · have hcomp_eq : ∀ i : Fin 3,
        ((qVec k i : ℂ) * Complex.I) * pk = -(c k i - lerayProj c k i) := by
      intro i
      unfold lerayProj
      rw [if_neg hk]
      dsimp [pk]
      rw [if_neg hk]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hqne : (qNormSq k : ℂ) ≠ 0 := by exact_mod_cast (qNormSq_pos_of_ne_zero hk).ne'
      field_simp [hqne]
      linear_combination (qVec k i : ℂ) * (∑ j : Fin 3, (qVec k j : ℂ) * c k j) * hI2
    have hnorm_eq : cNorm (fun i => ((qVec k i : ℂ) * Complex.I) * pk) =
        cNorm (fun i => c k i - lerayProj c k i) := by
      unfold cNorm
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [hcomp_eq i, Complex.normSq_neg]
    rw [hnorm_eq]
    exact (cNorm_lerayProj_and_comp_le_exact c k).2

/-- **Positive Bridge H1 (Zero-Weight Space-Time `ℓ^1(ℤ; A_2^+)` Temporal Bootstrap, Viscous
`A_1 -> A_2` Self-Bootstrap, `∇p ∈ ℓ^1(ℤ; A_0)`, and Exact `1/ω` Periodicity):**
Given any space-time Fourier field `U : ℤ → Wave → Fin 3 → ℂ` with zero spatial mean
(`∀ m, U m 0 = 0`), forcing `f`, and convection `c` satisfying the algebraic periodic Navier-Stokes
coefficient equation
  `(nu * qNormSq k + 2 * pi * I * m * omega) * U m k i = f m k i - lerayProj (c m) k i`
with `nu > 0`, `omega > 0`, and `f, c ∈ ℓ^1(ℤ × Wave; A_0)`:
1. Pointwise modewise bounds hold with exact Euclidean `C_P = 1`:
   - `2 * pi * |m| * omega * cNorm (U m k) ≤ cNorm (f m k) + cNorm (c m k)`,
   - `nu * qNormSq k * cNorm (U m k) ≤ cNorm (f m k) + cNorm (c m k)`;
2. Global unweighted temporal-derivative summability `Summable (fun p => |(p.1 : ℝ)| * cNorm (U p.1 p.2))`
   holds with ZERO exponential temporal weight and ZERO `H^6` bootstrap;
3. Global viscous spatial `A_2` summability `Summable (fun p => qNormSq p.2 * cNorm (U p.1 p.2))`
   holds automatically (proving positive viscosity self-bootstraps `A_1 -> A_2` on algebraic solutions);
4. Global pressure-gradient summability `Summable (fun p => cNorm (gradP p.1 p.2))` holds with
   exact constant `C_Q = 1` (for the given forcing `f` and convection input `c ∈ ℓ^1(ℤ; A_0)`,
   assuming `f` is already divergence-free so `∇p` comes solely from `c`);
5. Every temporal Fourier character `exp(2 * pi * I * m * omega * t)` is strictly `1/omega`-periodic. -/
theorem zero_weight_spaceTime_bootstraps_and_periodicity
    {nu omega : ℝ} (hnu : 0 < nu) (homega : 0 < omega)
    {U f c : ℤ → Wave → Fin 3 → ℂ}
    (hmean : ∀ m : ℤ, U m 0 = 0)
    (heq : ∀ (m : ℤ) (k : Wave) (i : Fin 3),
      (((nu * qNormSq k : ℝ) : ℂ) + ((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) * Complex.I) *
        U m k i = f m k i - lerayProj (c m) k i)
    (hf : Summable (fun p : ℤ × Wave => cNorm (f p.1 p.2)))
    (hc : Summable (fun p : ℤ × Wave => cNorm (c p.1 p.2))) :
    (∀ (m : ℤ) (k : Wave),
      2 * Real.pi * |(m : ℝ)| * omega * cNorm (U m k) ≤ cNorm (f m k) + cNorm (c m k) ∧
      nu * qNormSq k * cNorm (U m k) ≤ cNorm (f m k) + cNorm (c m k)) ∧
    Summable (fun p : ℤ × Wave => |(p.1 : ℝ)| * cNorm (U p.1 p.2)) ∧
    Summable (fun p : ℤ × Wave => qNormSq p.2 * cNorm (U p.1 p.2)) ∧
    Summable (fun p : ℤ × Wave => wWeight 2 p.2 * cNorm (U p.1 p.2)) ∧
    Summable (fun p : ℤ × Wave =>
      let pk : ℂ := if p.2 = 0 then 0 else
        (Complex.I * (∑ j : Fin 3, (qVec p.2 j : ℂ) * c p.1 p.2 j)) / (qNormSq p.2 : ℂ)
      cNorm (fun i => ((qVec p.2 i : ℂ) * Complex.I) * pk)) ∧
    (∀ (m : ℤ) (t : ℝ),
      Complex.exp (((2 * Real.pi * (m : ℝ) * omega * (t + 1 / omega) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * (m : ℝ) * omega * t : ℝ) : ℂ) * Complex.I)) := by
  have htri : ∀ (u v : Fin 3 → ℂ), cNorm (fun i => u i - v i) ≤ cNorm u + cNorm v := by
    intro u v
    -- Cauchy-Schwarz in ℂ^3 via `cNorm`:
    have hnn1 : 0 ≤ cNorm u := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ cNorm v := Real.sqrt_nonneg _
    have hsq : (∑ i : Fin 3, Complex.normSq (u i - v i)) ≤ (cNorm u + cNorm v) ^ 2 := by
      have hcs : (∑ i : Fin 3, ‖u i‖ * ‖v i‖) ^ 2 ≤
          (∑ i : Fin 3, ‖u i‖ ^ 2) * (∑ i : Fin 3, ‖v i‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
      have hnormSq_eq : ∀ w : Fin 3 → ℂ, (∑ i : Fin 3, ‖w i‖ ^ 2) = ∑ i : Fin 3, Complex.normSq (w i) := by
        intro w; refine Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm]
      have hprod_le : (∑ i : Fin 3, ‖u i‖ * ‖v i‖) ≤ cNorm u * cNorm v := by
        have h1 : (∑ i : Fin 3, ‖u i‖ * ‖v i‖) ^ 2 ≤ (cNorm u * cNorm v) ^ 2 := by
          rw [mul_pow]
          unfold cNorm
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _),
              ← hnormSq_eq u, ← hnormSq_eq v]
          exact hcs
        have hnn_sum : 0 ≤ ∑ i : Fin 3, ‖u i‖ * ‖v i‖ := Finset.sum_nonneg fun _ _ => by positivity
        have hnn_prod : 0 ≤ cNorm u * cNorm v := mul_nonneg hnn1 hnn2
        nlinarith
      have hpt : ∀ i : Fin 3, Complex.normSq (u i - v i) ≤ ‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2 := by
        intro i
        rw [← Complex.sq_norm]
        have hsub : ‖u i - v i‖ ≤ ‖u i‖ + ‖v i‖ := norm_sub_le (u i) (v i)
        have hsq' := pow_le_pow_left₀ (norm_nonneg _) hsub 2
        nlinarith
      calc (∑ i : Fin 3, Complex.normSq (u i - v i))
          ≤ ∑ i : Fin 3, (‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = (∑ i : Fin 3, ‖u i‖ ^ 2) + 2 * (∑ i : Fin 3, ‖u i‖ * ‖v i‖) + (∑ i : Fin 3, ‖v i‖ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (cNorm u) ^ 2 + 2 * (cNorm u * cNorm v) + (cNorm v) ^ 2 := by
            have hu_sq : (∑ i : Fin 3, Complex.normSq (u i)) = (cNorm u) ^ 2 := by
              unfold cNorm; exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).symm
            have hv_sq : (∑ i : Fin 3, Complex.normSq (v i)) = (cNorm v) ^ 2 := by
              unfold cNorm; exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).symm
            rw [hnormSq_eq u, hnormSq_eq v, hu_sq, hv_sq]
            linarith [hprod_le]
        _ = (cNorm u + cNorm v) ^ 2 := by ring
    unfold cNorm
    calc Real.sqrt (∑ i : Fin 3, Complex.normSq (u i - v i))
        ≤ Real.sqrt ((cNorm u + cNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = cNorm u + cNorm v := Real.sqrt_sq (by linarith)
  have hpt_bounds : ∀ (m : ℤ) (k : Wave),
      2 * Real.pi * |(m : ℝ)| * omega * cNorm (U m k) ≤ cNorm (f m k) + cNorm (c m k) ∧
      nu * qNormSq k * cNorm (U m k) ≤ cNorm (f m k) + cNorm (c m k) := by
    intro m k
    set z : ℂ := ((nu * qNormSq k : ℝ) : ℂ) + ((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) * Complex.I
    have hz_scale : cNorm (fun i => z * U m k i) = ‖z‖ * cNorm (U m k) := by
      unfold cNorm
      have hrew : (∑ i : Fin 3, Complex.normSq (z * U m k i)) =
          Complex.normSq z * ∑ i : Fin 3, Complex.normSq (U m k i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Complex.normSq_mul z (U m k i)
      rw [hrew, Real.sqrt_mul (Complex.normSq_nonneg z), ← Complex.sq_norm,
        Real.sqrt_sq (norm_nonneg z)]
    have hrhs_le : ‖z‖ * cNorm (U m k) ≤ cNorm (f m k) + cNorm (c m k) := by
      have heq_fn : (fun i => z * U m k i) = (fun i => f m k i - lerayProj (c m) k i) :=
        funext (heq m k)
      rw [← hz_scale, heq_fn]
      exact le_trans (htri (f m k) (lerayProj (c m) k))
        (add_le_add le_rfl (cNorm_lerayProj_and_comp_le_exact (c m) k).1)
    have hre_le : nu * qNormSq k ≤ ‖z‖ := by
      have hre : z.re = nu * qNormSq k := by simp [z]
      have hnn : 0 ≤ nu * qNormSq k := mul_nonneg hnu.le (qNormSq_nonneg k)
      have := Complex.abs_re_le_norm z
      rwa [hre, abs_of_nonneg hnn] at this
    have him_le : 2 * Real.pi * |(m : ℝ)| * omega ≤ ‖z‖ := by
      have him : z.im = 2 * Real.pi * (m : ℝ) * omega := by simp [z]
      have habs : |2 * Real.pi * (m : ℝ) * omega| = 2 * Real.pi * |(m : ℝ)| * omega := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_of_pos homega]
      have := Complex.abs_im_le_norm z
      rwa [him, habs] at this
    exact ⟨le_trans (mul_le_mul_of_nonneg_right him_le (Real.sqrt_nonneg _)) hrhs_le,
      le_trans (mul_le_mul_of_nonneg_right hre_le (Real.sqrt_nonneg _)) hrhs_le⟩
  have hsum_fc : Summable (fun p : ℤ × Wave => cNorm (f p.1 p.2) + cNorm (c p.1 p.2)) :=
    hf.add hc
  have hsum_q2 : Summable (fun p : ℤ × Wave => qNormSq p.2 * cNorm (U p.1 p.2)) := by
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (qNormSq_nonneg p.2) (Real.sqrt_nonneg _))
      (fun p => ?_) (hsum_fc.mul_left (1 / nu))
    have h1 := (hpt_bounds p.1 p.2).2
    have h2 : qNormSq p.2 * cNorm (U p.1 p.2) =
        (nu * qNormSq p.2 * cNorm (U p.1 p.2)) / nu := by field_simp [hnu.ne']
    rw [h2, div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine ⟨hpt_bounds, ?_, hsum_q2, ?_, ?_, ?_⟩
  · have h2piw : 0 < 2 * Real.pi * omega := by positivity
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (fun p => ?_) (hsum_fc.mul_left (1 / (2 * Real.pi * omega)))
    have h1 := (hpt_bounds p.1 p.2).1
    have h2 : |(p.1 : ℝ)| * cNorm (U p.1 p.2) =
        (2 * Real.pi * |(p.1 : ℝ)| * omega * cNorm (U p.1 p.2)) / (2 * Real.pi * omega) := by
      field_simp [h2piw.ne']
    rw [h2, div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (le_of_lt (wWeight_pos 2 p.2)) (Real.sqrt_nonneg _))
      (fun p => ?_) hsum_q2
    by_cases hk : p.2 = 0
    · rw [hk, hmean p.1]
      have h0 : cNorm (0 : Fin 3 → ℂ) = 0 := by unfold cNorm; simp
      rw [h0, mul_zero, mul_zero]
    · have hq1 : 1 ≤ qNorm p.2 := by
        have hex : ∃ j : Fin 3, p.2 j ≠ 0 := by
          by_contra hall; push Not at hall; exact hk (funext hall)
        rcases hex with ⟨j, hj⟩
        have hj1 : (1 : ℝ) ≤ |(p.2 j : ℝ)| := by exact_mod_cast (Int.one_le_abs hj)
        have hqj : 2 * Real.pi ≤ |qVec p.2 j| := by
          unfold qVec; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          nlinarith [Real.pi_pos]
        have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        exact le_trans hpi (le_trans hqj (abs_qVec_le_qNorm p.2 j))
      have hw : wWeight 2 p.2 = qNormSq p.2 := by
        have hq1' : 1 ≤ Real.sqrt (qNormSq p.2) := hq1
        unfold wWeight qNorm
        rw [max_eq_right hq1', Real.sq_sqrt (qNormSq_nonneg p.2)]
      rw [hw]
  · refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _)
      (fun p => cNorm_pressureGrad_le_cNorm_conv (c p.1) p.2) hc
  · intro m t
    have harg : ((2 * Real.pi * (m : ℝ) * omega * (t + 1 / omega) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) : ℂ) * Complex.I +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      have hreal : 2 * Real.pi * (m : ℝ) * omega * (t + 1 / omega) =
          2 * Real.pi * (m : ℝ) * omega * t + (m : ℝ) * (2 * Real.pi) := by
        field_simp [homega.ne']
      rw [hreal]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Refutation H1-CE1 (Solenoidal `ℓ^∞` Vector Pair Violates Unit-Constant Dot Bound by `√3`):**
On strictly solenoidal real vectors `k_1 = (1, -1, 0), u_1 = (1, 1, 1)` (`k_1 · u_1 = 0`, `‖u_1‖_∞ = 1`)
and `k_2 = (1, 1, 1), u_2 = (1, -1, 0)` (`k_2 · u_2 = 0`, `‖u_2‖_∞ = 1`),
`|k_2 · u_1| = 3 = √3 * |k_2|_2 * ‖u_1‖_∞ > |k_2|_2 * ‖u_1‖_∞`, showing that a dot-product pairing
bound `|k_2 · u_1| ≤ C_dot * |k_2|_2 * ‖u_1‖_∞` cannot hold with `C_dot = 1` even on solenoidal modes. -/
theorem solenoidal_linfty_norm_breaks_unit_dot_bound :
    let k1 : Fin 3 → ℝ := ![1, -1, 0]
    let u1 : Fin 3 → ℝ := ![1, 1, 1]
    let k2 : Fin 3 → ℝ := ![1, 1, 1]
    let u2 : Fin 3 → ℝ := ![1, -1, 0]
    (∑ i : Fin 3, k1 i * u1 i = 0) ∧
    (∑ i : Fin 3, k2 i * u2 i = 0) ∧
    (max |u1 0| (max |u1 1| |u1 2|) = 1) ∧
    (max |u2 0| (max |u2 1| |u2 2|) = 1) ∧
    (|∑ i : Fin 3, k2 i * u1 i| = 3) ∧
    (Real.sqrt (∑ i : Fin 3, (k2 i) ^ 2) * 1 < |∑ i : Fin 3, k2 i * u1 i|) ∧
    (|∑ i : Fin 3, k2 i * u1 i| = Real.sqrt 3 * Real.sqrt (∑ i : Fin 3, (k2 i) ^ 2)) := by
  dsimp only
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hlt : Real.sqrt 3 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [hlt]
  · norm_num [hsq3]

/-- **Refutation H1-CE2 (Scalar Fourier-Weight Counterexamples for `ω = 0` Index-Moment Divergence &
Mixed Space-Time Wiener Summability):**
1. At `omega = 0` (where the `2*pi*i*m*omega` factor vanishes and the coefficient equation loses
   control of the `|m|`-weighted Fourier-index moment), the amplitude series `b_m = 1 / (m + 1)^2`
   has partial sums bounded by `2`, while its `|m|`-weighted partial sums `∑_{m < 2^k} m * b_m`
   grow at least as `k / 4 -> +∞`;
2. Counterexample to mixed space-time Wiener summability (purely on scalar weighted series, without
   constructing a PDE solution or deciding pointwise mixed differentiability): with spatial
   wavenumber `2^j`, temporal index `4^j`, and amplitude `2^(-3j) / j` (`j ≥ 1`), both the spatial
   `A_2` weight `(2^j)^2 * amp = 2^(-j) / j` and the temporal-index weight `4^j * amp = 2^(-j) / j`
   have partial sums bounded by `1`, YET the mixed `|k| * |m|` Wiener weight `2^j * 4^j * amp = 1 / j`
   has partial sums `≥ 1 + k / 2 -> +∞`. -/
theorem zero_frequency_and_mixed_uty_divergence_refutations (k : ℕ) :
    (∀ M : ℕ, (∑ m ∈ Finset.range M, (1 : ℝ) / ((m : ℝ) + 1) ^ 2) ≤ 2) ∧
    ((k : ℝ) / 4 ≤ ∑ m ∈ Finset.range (2 ^ k), (m : ℝ) * ((1 : ℝ) / ((m : ℝ) + 1) ^ 2)) ∧
    (∀ M : ℕ, (∑ j ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * j) * ((1 / 2 : ℝ) ^ (3 * j) / (j : ℝ))) ≤ 1) ∧
    (∀ M : ℕ, (∑ j ∈ Finset.Icc 1 M, (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ (3 * j) / (j : ℝ))) ≤ 1) ∧
    (1 + (k : ℝ) / 2 ≤
      ∑ m ∈ Finset.range (2 ^ k),
        (2 : ℝ) ^ (m + 1) * (4 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) ^ (3 * (m + 1)) / ((m : ℝ) + 1))) := by
  have hharm : ∀ n : ℕ, 1 + (n : ℝ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ n), (1 : ℝ) / ((m : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_two, Finset.sum_range_add]
      have htail : (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.range (2 ^ r), (1 : ℝ) / (((2 ^ r + m : ℕ) : ℝ) + 1) := by
        have hterm : ∀ m ∈ Finset.range (2 ^ r),
            (1 : ℝ) / (2 * ((2 ^ r : ℕ) : ℝ)) ≤ (1 : ℝ) / (((2 ^ r + m : ℕ) : ℝ) + 1) := by
          intro m hm
          have hmlt : m < 2 ^ r := Finset.mem_range.mp hm
          have hle : ((2 ^ r + m : ℕ) : ℝ) + 1 ≤ 2 * ((2 ^ r : ℕ) : ℝ) := by
            have : 2 ^ r + m + 1 ≤ 2 * 2 ^ r := by omega
            exact_mod_cast this
          exact one_div_le_one_div_of_le (by positivity) hle
        have hs := Finset.sum_le_sum hterm
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
        have h2rp : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos r
        have hcancel : ((2 ^ r : ℕ) : ℝ) * (1 / (2 * ((2 ^ r : ℕ) : ℝ))) = 1 / 2 := by
          field_simp [h2rp.ne']
        linarith
      push_cast at htail ⊢
      linarith
  have hgeom : ∀ M : ℕ, (∑ j ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ j) ≤ 1 := by
    intro M
    induction M with
    | zero => simp
    | succ r ih =>
      have hstrong : ∀ K : ℕ, 1 ≤ K →
          (∑ j ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ j) = 1 - (1 / 2 : ℝ) ^ K := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => simp; norm_num
        | succ n hn ihn =>
          rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp), ihn, pow_succ]
          ring
      rw [hstrong (r + 1) (by omega)]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) := by positivity
      linarith
  have hpow_eq : ∀ j : ℕ, (2 : ℝ) ^ (2 * j) * (1 / 2 : ℝ) ^ (3 * j) = (1 / 2 : ℝ) ^ j := by
    intro j
    rw [show (2 : ℝ) ^ (2 * j) = (2 ^ 2 : ℝ) ^ j by rw [pow_mul],
        show (1 / 2 : ℝ) ^ (3 * j) = ((1 / 2 : ℝ) ^ 3) ^ j by rw [pow_mul],
        ← mul_pow]
    norm_num
  have hpow4_eq : ∀ j : ℕ, (4 : ℝ) ^ j * (1 / 2 : ℝ) ^ (3 * j) = (1 / 2 : ℝ) ^ j := by
    intro j
    rw [show (1 / 2 : ℝ) ^ (3 * j) = ((1 / 2 : ℝ) ^ 3) ^ j by rw [pow_mul], ← mul_pow]
    norm_num
  have hpow_mix : ∀ j : ℕ, (2 : ℝ) ^ j * (4 : ℝ) ^ j * (1 / 2 : ℝ) ^ (3 * j) = 1 := by
    intro j
    rw [show (1 / 2 : ℝ) ^ (3 * j) = ((1 / 2 : ℝ) ^ 3) ^ j by rw [pow_mul], ← mul_pow, ← mul_pow]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M
    cases M with
    | zero => simp
    | succ N =>
      have htel : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ 2) ≤
          2 - 1 / ((n : ℝ) + 1) := by
        intro n
        induction n with
        | zero => simp; norm_num
        | succ r ih =>
          rw [Finset.sum_range_succ]
          have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
          have hstep : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
              1 / ((r : ℝ) + 1) - 1 / (((r + 1 : ℕ) : ℝ) + 1) := by
            push_cast
            have hdiff : (1 : ℝ) / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 1 + 1) =
                1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
              field_simp [hr1.ne', hr2.ne']; ring
            rw [hdiff, show ((r : ℝ) + 1 + 1) = (r : ℝ) + 2 by ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          push_cast at hstep ⊢
          linarith
      have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
      linarith [htel N]
  · have hterm_ge : ∀ m : ℕ,
        (if m = 0 then (0 : ℝ) else (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1))) ≤
          (m : ℝ) * ((1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
      intro m
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hr2 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) + 1 := by positivity
        push_cast at hr2 ⊢
        rw [show (1 / 2 : ℝ) * (1 / ((r : ℝ) + 1 + 1)) =
            ((r : ℝ) + 2) / (2 * ((r : ℝ) + 2) ^ 2) by field_simp [hr2.ne']; ring]
        rw [show ((r : ℝ) + 1) * (1 / ((r : ℝ) + 1 + 1) ^ 2) =
            (2 * ((r : ℝ) + 1)) / (2 * ((r : ℝ) + 2) ^ 2) by field_simp [hr2.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsum_ge := Finset.sum_le_sum (s := Finset.range (2 ^ k)) (fun m _ => hterm_ge m)
    have hsplit : (∑ m ∈ Finset.range (2 ^ k),
        if m = 0 then (0 : ℝ) else (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1))) =
        (1 / 2 : ℝ) * ((∑ m ∈ Finset.range (2 ^ k), (1 : ℝ) / ((m : ℝ) + 1)) - 1) := by
      have h0mem : (0 : ℕ) ∈ Finset.range (2 ^ k) := Finset.mem_range.mpr (Nat.two_pow_pos k)
      have hadd := Finset.add_sum_erase (Finset.range (2 ^ k))
        (fun m => (1 : ℝ) / ((m : ℝ) + 1)) h0mem
      have hadd2 := Finset.add_sum_erase (Finset.range (2 ^ k))
        (fun m => if m = 0 then (0 : ℝ) else (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1))) h0mem
      have herase : (∑ m ∈ (Finset.range (2 ^ k)).erase 0,
          if m = 0 then (0 : ℝ) else (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1))) =
          (1 / 2 : ℝ) * (∑ m ∈ (Finset.range (2 ^ k)).erase 0, (1 : ℝ) / ((m : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [if_neg (Finset.ne_of_mem_erase hm)]
      simp only [↓reduceIte, zero_add] at hadd2
      simp only [Nat.cast_zero, zero_add, div_one] at hadd
      linarith
    linarith [hharm k]
  · intro M
    calc (∑ j ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * j) * ((1 / 2 : ℝ) ^ (3 * j) / (j : ℝ)))
        ≤ ∑ j ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          rw [← mul_div_assoc, hpow_eq j]
          exact div_le_self (by positivity) hj1
      _ ≤ 1 := hgeom M
  · intro M
    calc (∑ j ∈ Finset.Icc 1 M, (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ (3 * j) / (j : ℝ)))
        ≤ ∑ j ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          rw [← mul_div_assoc, hpow4_eq j]
          exact div_le_self (by positivity) hj1
      _ ≤ 1 := hgeom M
  · have hrew : (∑ m ∈ Finset.range (2 ^ k),
        (2 : ℝ) ^ (m + 1) * (4 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) ^ (3 * (m + 1)) / ((m : ℝ) + 1))) =
        ∑ m ∈ Finset.range (2 ^ k), (1 : ℝ) / ((m : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_div_assoc, hpow_mix (m + 1)]
    rw [hrew]
    exact hharm k

/-! ## H2: Full Affine `O_24` Preservation of Equal-ABC, Leray Equivariance, `V_4`/`D_2` Splitting, & Refutations -/

/-- Canonical `1:1:1` equal-ABC velocity field on `T_1^3` (`q = 2 * pi`):
`V(x, y, z) = (sin(2*pi*z) + cos(2*pi*y), sin(2*pi*x) + cos(2*pi*z), sin(2*pi*y) + cos(2*pi*x))`. -/
noncomputable def abcField (x y z : ℝ) : Fin 3 → ℝ :=
  ![Real.sin (2 * Real.pi * z) + Real.cos (2 * Real.pi * y),
    Real.sin (2 * Real.pi * x) + Real.cos (2 * Real.pi * z),
    Real.sin (2 * Real.pi * y) + Real.cos (2 * Real.pi * x)]

/-- **Positive Bridge H2a (All Five Affine `O_24` Hopf Generators Preserve Equal-ABC Pointwise,
plus Exact Unshifted-`h` Refutation):**
For ALL `(x, y, z) : ℝ^3`:
1. `r(x, y, z) = (1/4 - y, 1/4 + x, z - 1/4)` satisfies `V(r(x,y,z)) = (-V_2, V_1, V_3)(x,y,z)`;
2. `c(x, y, z) = (y, z, x)` satisfies `V(c(x,y,z)) = (V_2, V_3, V_1)(x,y,z)`;
3. Corrected `h(x, y, z) = (1/2 - x, 1/2 + y, -z)` satisfies `V(h(x,y,z)) = (-V_1, V_2, -V_3)(x,y,z)`;
4. `b(x, y, z) = (3/4 - y, 3/4 - x, 3/4 - z)` satisfies `V(b(x,y,z)) = (-V_2, -V_1, -V_3)(x,y,z)`;
5. `d(x, y, z) = (1/4 + y, 3/4 + x, 1/4 - z)` satisfies `V(d(x,y,z)) = (V_2, V_1, -V_3)(x,y,z)`;
6. Unshifted `h_old(x, y, z) = (1/2 - x, y, -z)` FAILS at `(0, 0, 0)`:
   `abcField (1/2) 0 0 0 = 1 ≠ -1 = -(abcField 0 0 0 0)`. -/
theorem o24_affine_generators_preserve_abc_and_unshifted_h_fails :
    (∀ x y z : ℝ,
      abcField (1 / 4 - y) (1 / 4 + x) (z - 1 / 4) =
        ![-(abcField x y z 1), abcField x y z 0, abcField x y z 2]) ∧
    (∀ x y z : ℝ,
      abcField y z x = ![abcField x y z 1, abcField x y z 2, abcField x y z 0]) ∧
    (∀ x y z : ℝ,
      abcField (1 / 2 - x) (1 / 2 + y) (-z) =
        ![-(abcField x y z 0), abcField x y z 1, -(abcField x y z 2)]) ∧
    (∀ x y z : ℝ,
      abcField (3 / 4 - y) (3 / 4 - x) (3 / 4 - z) =
        ![-(abcField x y z 1), -(abcField x y z 0), -(abcField x y z 2)]) ∧
    (∀ x y z : ℝ,
      abcField (1 / 4 + y) (3 / 4 + x) (1 / 4 - z) =
        ![abcField x y z 1, abcField x y z 0, -(abcField x y z 2)]) ∧
    (abcField (1 / 2) 0 0 0 = 1 ∧ -(abcField 0 0 0 0) = -1 ∧
      abcField (1 / 2) 0 0 0 ≠ -(abcField 0 0 0 0)) := by
  have hsin_add_pi2 : ∀ u : ℝ, Real.sin (2 * Real.pi * (1 / 4 + u)) = Real.cos (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (1 / 4 + u) = 2 * Real.pi * u + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  have hcos_add_pi2 : ∀ u : ℝ, Real.cos (2 * Real.pi * (1 / 4 + u)) = -Real.sin (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (1 / 4 + u) = 2 * Real.pi * u + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hsin_sub_pi2 : ∀ u : ℝ, Real.sin (2 * Real.pi * (u - 1 / 4)) = -Real.cos (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (u - 1 / 4) = 2 * Real.pi * u - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
  have hcos_sub_pi2 : ∀ u : ℝ, Real.cos (2 * Real.pi * (u - 1 / 4)) = Real.sin (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (u - 1 / 4) = 2 * Real.pi * u - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have hsin_pi2_sub : ∀ u : ℝ, Real.sin (2 * Real.pi * (1 / 4 - u)) = Real.cos (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (1 / 4 - u) = Real.pi / 2 - 2 * Real.pi * u by ring, Real.sin_pi_div_two_sub]
  have hcos_pi2_sub : ∀ u : ℝ, Real.cos (2 * Real.pi * (1 / 4 - u)) = Real.sin (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (1 / 4 - u) = Real.pi / 2 - 2 * Real.pi * u by ring, Real.cos_pi_div_two_sub]
  have hsin_pi_sub : ∀ u : ℝ, Real.sin (2 * Real.pi * (1 / 2 - u)) = Real.sin (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (1 / 2 - u) = Real.pi - 2 * Real.pi * u by ring, Real.sin_pi_sub]
  have hcos_pi_sub : ∀ u : ℝ, Real.cos (2 * Real.pi * (1 / 2 - u)) = -Real.cos (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (1 / 2 - u) = Real.pi - 2 * Real.pi * u by ring, Real.cos_pi_sub]
  have hsin_add_pi : ∀ u : ℝ, Real.sin (2 * Real.pi * (1 / 2 + u)) = -Real.sin (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (1 / 2 + u) = 2 * Real.pi * u + Real.pi by ring, Real.sin_add_pi]
  have hcos_add_pi : ∀ u : ℝ, Real.cos (2 * Real.pi * (1 / 2 + u)) = -Real.cos (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (1 / 2 + u) = 2 * Real.pi * u + Real.pi by ring, Real.cos_add_pi]
  have hsin_3pi2_sub : ∀ u : ℝ, Real.sin (2 * Real.pi * (3 / 4 - u)) = -Real.cos (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (3 / 4 - u) = (Real.pi / 2 - 2 * Real.pi * u) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two_sub]
  have hcos_3pi2_sub : ∀ u : ℝ, Real.cos (2 * Real.pi * (3 / 4 - u)) = -Real.sin (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (3 / 4 - u) = (Real.pi / 2 - 2 * Real.pi * u) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two_sub]
  have hsin_add_3pi2 : ∀ u : ℝ, Real.sin (2 * Real.pi * (3 / 4 + u)) = -Real.cos (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (3 / 4 + u) = (2 * Real.pi * u + Real.pi / 2) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_add_pi_div_two]
  have hcos_add_3pi2 : ∀ u : ℝ, Real.cos (2 * Real.pi * (3 / 4 + u)) = Real.sin (2 * Real.pi * u) := by
    intro u
    rw [show 2 * Real.pi * (3 / 4 + u) = (2 * Real.pi * u + Real.pi / 2) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; ext i; fin_cases i
    · dsimp [abcField]; rw [hsin_sub_pi2, hcos_add_pi2]; ring
    · dsimp [abcField]; rw [hsin_pi2_sub, hcos_sub_pi2]; ring
    · dsimp [abcField]; rw [hsin_add_pi2, hcos_pi2_sub]; ring
  · intro x y z; ext i; fin_cases i <;> simp [abcField]
  · intro x y z; ext i; fin_cases i
    · dsimp [abcField]; rw [mul_neg, Real.sin_neg, hcos_add_pi]; ring
    · dsimp [abcField]; rw [hsin_pi_sub, mul_neg, Real.cos_neg]
    · dsimp [abcField]; rw [hsin_add_pi, hcos_pi_sub]; ring
  · intro x y z; ext i; fin_cases i
    · dsimp [abcField]; rw [hsin_3pi2_sub, hcos_3pi2_sub]; ring
    · dsimp [abcField]; rw [hsin_3pi2_sub, hcos_3pi2_sub]; ring
    · dsimp [abcField]; rw [hsin_3pi2_sub, hcos_3pi2_sub]; ring
  · intro x y z; ext i; fin_cases i
    · dsimp [abcField]; rw [hsin_pi2_sub, hcos_add_3pi2]; ring
    · dsimp [abcField]; rw [hsin_add_pi2, hcos_pi2_sub]; ring
    · dsimp [abcField]; rw [hsin_add_3pi2, hcos_add_pi2]; ring
  · simp [abcField]; norm_num

/-- **Positive Bridge H2b (Exact Orthogonal Fourier Leray Projector Equivariance `P_{R k} (R v) = R (P_k v)`):**
For ANY orthogonal real `3 x 3` matrix `R` (`Rᵀ * R = 1`), any `k : Fin 3 → ℝ` with `∑ j, k j ^ 2 ≠ 0`,
and any `v : Fin 3 → ℂ`, letting `Rk := R.mulVec k` and `Rv := (R.map Complex.ofReal).mulVec v`,
the Leray projection commutes identically with `R`: `P_{Rk} (Rv) = R (P_k v)`. -/
theorem leray_projector_orthogonal_equivariance
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    (k : Fin 3 → ℝ) (hk : (∑ j : Fin 3, (k j) ^ 2) ≠ 0) (v : Fin 3 → ℂ) :
    let Rk : Fin 3 → ℝ := R.mulVec k
    let RC : Matrix (Fin 3) (Fin 3) ℂ := R.map Complex.ofReal
    let Rv : Fin 3 → ℂ := RC.mulVec v
    let denom : ℝ := ∑ j : Fin 3, (k j) ^ 2
    let denomR : ℝ := ∑ j : Fin 3, (Rk j) ^ 2
    denomR = denom ∧ denomR ≠ 0 ∧
    (∀ i : Fin 3,
      Rv i - ((∑ j : Fin 3, (Rk j : ℂ) * Rv j) / (denomR : ℂ)) * (Rk i : ℂ) =
      RC.mulVec (fun j => v j - ((∑ l : Fin 3, (k l : ℂ) * v l) / (denom : ℂ)) * (k j : ℂ)) i) := by
  intro Rk RC Rv denom denomR
  have hcol : ∀ a b : Fin 3, (∑ i : Fin 3, R i a * R i b) = if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun hR a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hdenom : denomR = denom := by
    dsimp [denomR, denom, Rk]
    simp_rw [Matrix.mulVec, dotProduct, sq]
    calc (∑ i : Fin 3, (∑ a : Fin 3, R i a * k a) * (∑ b : Fin 3, R i b * k b))
        = ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 3, R i a * R i b) * (k a * k b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then 1 else 0) * (k a * k b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hcol a b]
      _ = ∑ a : Fin 3, k a * k a := by
          refine Finset.sum_congr rfl fun a _ => by simp
  have hdot : (∑ j : Fin 3, (Rk j : ℂ) * Rv j) = ∑ l : Fin 3, (k l : ℂ) * v l := by
    dsimp [Rk, Rv, RC]
    simp_rw [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    calc (∑ j : Fin 3, (∑ a : Fin 3, (R j a : ℂ) * (k a : ℂ)) * (∑ b : Fin 3, (R j b : ℂ) * v b))
        = ∑ a : Fin 3, ∑ b : Fin 3, (∑ j : Fin 3, (R j a : ℂ) * (R j b : ℂ)) * ((k a : ℂ) * v b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ a : Fin 3, ∑ b : Fin 3, ((if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) * ((k a : ℂ) * v b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hc : (∑ j : Fin 3, (R j a : ℂ) * (R j b : ℂ)) =
              ((if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) := by
            rw [← hcol a b, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun j _ => (Complex.ofReal_mul _ _).symm
          rw [hc]
      _ = ∑ a : Fin 3, (k a : ℂ) * v a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have h1 : (∑ b : Fin 3, ((if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) * ((k a : ℂ) * v b)) =
              ∑ b : Fin 3, if a = b then (k a : ℂ) * v b else 0 := by
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
          rw [h1, Finset.sum_ite_eq Finset.univ a (fun b => (k a : ℂ) * v b)]
          simp
  refine ⟨hdenom, by rwa [hdenom], fun i => ?_⟩
  rw [hdenom, hdot]
  dsimp [Rv, Rk, RC]
  simp_rw [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_sub, Finset.sum_sub_distrib,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Positive Calculation H2c (`T_1 = ℂ^3` Hopf-Center Character Calculation & Transverse Trace
Sign-Opposition) vs. Pure Spatial `D_4` Killing the `T_1` Center:**
Character calculation on the 3D `T_1 = ℂ^3` primary Hopf center under the four coordinate actions
`(actR, actH, actS, actD)` (yielding conditional Floquet block splittings whenever the Hill or
monodromy operator along the periodic orbit commutes with the corresponding subgroup):
1. Pure spatial `D_4 = ⟨R_r, R_h⟩` forces `z = (0, 0, 0)` (kills the entire `T_1` center);
2. Twisted standing `D_4` (`(r, 0), (h, 1/2)`) fixes `ℂ (0, 0, 1)`, while its Klein subgroup
   `V_4 = ⟨(r^2, 0), (h, 1/2)⟩` splits the 2D transverse plane `(z1, z2, 0)` into 1D characters
   `(-1, +1)` on `(z1, 0, 0)` and `(-1, -1)` on `(0, z2, 0)`;
3. Twisted standing `D_2` (`(d, 0), (s, 1/2)`) fixes `ℂ (1, 1, 0)` and puts the transverse mode
   `(1, -1, 0)` into the 1D character `(-1, +1)`;
4. Algebraic sign-opposition check for the normal-form transverse trace formulas
   `tr_trans(D_2) = -8 * c3` and `tr_trans(C_4) = +8 * c3`: for any `c3 ≠ 0`, they cannot both be
   `≤ 0` (`0 < -8 * c3 ∨ 0 < 8 * c3`). -/
theorem t1_center_splitting_and_generic_o24_instability :
    let actR : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun z => ![-z 1, z 0, z 2]
    let actH : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun z => ![-z 0, z 1, -z 2]
    let actS : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun z => ![-z 0, -z 1, z 2]
    let actD : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun z => ![z 1, z 0, -z 2]
    -- 1) Pure spatial D_4 kills T_1:
    (∀ z : Fin 3 → ℂ, actR z = z → actH z = z → z = 0) ∧
    -- 2) Twisted D_4 fixes (0, 0, 1) and V_4 splits (z1, 0, 0) / (0, z2, 0):
    (∀ w : ℂ, actR ![0, 0, w] = ![0, 0, w] ∧ -actH ![0, 0, w] = ![0, 0, w]) ∧
    (∀ z1 z2 : ℂ,
      actS ![z1, 0, 0] = -![z1, 0, 0] ∧ -actH ![z1, 0, 0] = ![z1, 0, 0] ∧
      actS ![0, z2, 0] = -![0, z2, 0] ∧ -actH ![0, z2, 0] = -![0, z2, 0]) ∧
    -- 3) Twisted D_2 fixes (w, w, 0) and splits (w, -w, 0) into (-1, +1):
    (∀ w : ℂ,
      actD ![w, w, 0] = ![w, w, 0] ∧ -actS ![w, w, 0] = ![w, w, 0] ∧
      actD ![w, -w, 0] = -![w, -w, 0] ∧ -actS ![w, -w, 0] = ![w, -w, 0]) ∧
    -- 4) Generic O_24 instability obstruction:
    (∀ c3 : ℝ, c3 ≠ 0 → 0 < -8 * c3 ∨ 0 < 8 * c3) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hr hh
    have h0 := congrFun hr 0; have h1 := congrFun hr 1; have h2 := congrFun hh 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hz0 : z 0 = 0 := by
      have : (2 : ℂ) * z 0 = 0 := by linear_combination -h0 + h1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hz1 : z 1 = 0 := by linear_combination -h1 + hz0
    have hz2 : z 2 = 0 := by
      have : (2 : ℂ) * z 2 = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    ext i; fin_cases i <;> simp [hz0, hz1, hz2]
  · intro w; constructor <;> (ext i; fin_cases i <;> simp)
  · intro z1 z2; refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)
  · intro w; refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)
  · intro c3 hc3
    rcases lt_or_gt_of_ne hc3 with hlt | hgt
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-! ## H3: Unified Shifted-Spherical Hill Tail, Coupled Floquet Radii (`F1`), & Neutral Border (`F4`) -/

/-- **Positive Bridge H3a (Unified Shifted / Spherical / Box / Antiperiodic Hill Tail Bound):**
For `nu > 0`, `kappa_star > 0`, `mu_star > 0`, `alpha0 ≥ 0`, and ANY `(q_k ≥ 0, mu : ℝ)` with
`q_k ≥ kappa_star ∨ |mu| ≥ mu_star` (covering spherical `q*√(K^2+1)`, box `q*(K+1)`, periodic
`m ∈ ℤ`, antiperiodic `m ∈ ℤ + 1/2`, and shifted Hill `λ = α_0 + i β_0`):
`q_k / ‖((nu * q_k^2 + alpha0 : ℝ) : ℂ) + (mu : ℂ) * I‖ ≤ max (1 / (nu * kappa_star)) (1 / √(2 * nu * mu_star))`. -/
theorem unified_shifted_spherical_hill_tail_bound
    {nu kappa_star mu_star alpha0 q_k mu : ℝ}
    (hnu : 0 < nu) (hkap : 0 < kappa_star) (hmu : 0 < mu_star) (halpha : 0 ≤ alpha0) (hq : 0 ≤ q_k)
    (htail : kappa_star ≤ q_k ∨ mu_star ≤ |mu|) :
    q_k / ‖(((nu * q_k ^ 2 + alpha0 : ℝ) : ℂ) + (mu : ℂ) * Complex.I)‖ ≤
      max (1 / (nu * kappa_star)) (1 / Real.sqrt (2 * nu * mu_star)) := by
  set z : ℂ := ((nu * q_k ^ 2 + alpha0 : ℝ) : ℂ) + (mu : ℂ) * Complex.I
  have hnorm_sq : ‖z‖ ^ 2 = (nu * q_k ^ 2 + alpha0) ^ 2 + mu ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, sq]
  rcases htail with hq_ge | hmu_ge
  · have hq_pos : 0 < q_k := lt_of_lt_of_le hkap hq_ge
    have hz_ge : nu * q_k ^ 2 ≤ ‖z‖ := by
      have hsq : (nu * q_k ^ 2) ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [hnorm_sq]
        have hcross : 0 ≤ nu * q_k ^ 2 * alpha0 := mul_nonneg (by positivity) halpha
        nlinarith [sq_nonneg mu, sq_nonneg alpha0]
      nlinarith [norm_nonneg z]
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_ge
    have h1 : q_k / ‖z‖ ≤ 1 / (nu * q_k) := by
      rw [div_le_div_iff₀ hz_pos (by positivity)]
      nlinarith
    have h2 : 1 / (nu * q_k) ≤ 1 / (nu * kappa_star) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hq_ge hnu.le)
    exact le_trans (le_trans h1 h2) (le_max_left _ _)
  · have hmu_pos : 0 < |mu| := lt_of_lt_of_le hmu hmu_ge
    have hnorm_ge : Real.sqrt (2 * nu * mu_star) * q_k ≤ ‖z‖ := by
      have hsq : (Real.sqrt (2 * nu * mu_star) * q_k) ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_sq]
        have h1 : 2 * nu * mu_star * q_k ^ 2 ≤ 2 * nu * |mu| * q_k ^ 2 := by
          have : 0 ≤ 2 * nu * q_k ^ 2 := by positivity
          nlinarith
        have h2 : 2 * (nu * q_k ^ 2) * |mu| ≤ (nu * q_k ^ 2) ^ 2 + |mu| ^ 2 := by
          nlinarith [sq_nonneg (nu * q_k ^ 2 - |mu|)]
        rw [sq_abs] at h2
        nlinarith [sq_nonneg alpha0]
      have hnn1 : 0 ≤ Real.sqrt (2 * nu * mu_star) * q_k := by positivity
      nlinarith [norm_nonneg z]
    have hz_pos : 0 < ‖z‖ := by
      have hsq : 0 < ‖z‖ ^ 2 := by
        rw [hnorm_sq]
        have : 0 < mu ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hmu_pos
        linarith [sq_nonneg (nu * q_k ^ 2 + alpha0)]
      nlinarith [norm_nonneg z]
    have h1 : q_k / ‖z‖ ≤ 1 / Real.sqrt (2 * nu * mu_star) := by
      rw [div_le_div_iff₀ hz_pos (Real.sqrt_pos.mpr (by positivity))]
      linarith
    exact le_trans h1 (le_max_right _ _)

/-- **Positive Bridge H3b (Scalar Coupled Radii-Polynomial Arithmetic Margin Reduction `F1`):**
Scalar arithmetic reduction propagating UPO enclosure errors `(r_u, r_omega)` into
`eps := 2 * C_P * S_0 * r_u + T_0 * r_omega` and `Z := Z_bar + a_norm * eps`:
if `Y + Z * rho + C_quad * rho^2 ≤ rho`, `Z + 2 * C_quad * rho < 1`, and `s_lam * rho < lam_bar_re`,
then `0 ≤ Z < 1`, the scalar radii polynomial maps `[0, rho]` into `[0, rho]`, `0 < lam_bar_re`,
and every `lam_re` within `s_lam * rho` of `lam_bar_re` satisfies `0 < lam_re` and
`1 < exp(T * lam_re)` for every `T > 0`. (The Banach fixed-point operator setup is upstream of
this scalar margin check.) -/
theorem coupled_true_orbit_floquet_radii_certificate
    {r_u r_omega C_P S_0 T_0 Z_bar a_norm Y C_quad rho s_lam lam_bar_re : ℝ}
    (hru : 0 ≤ r_u) (hrw : 0 ≤ r_omega) (hCP : 0 ≤ C_P) (hS0 : 0 ≤ S_0) (hT0 : 0 ≤ T_0)
    (hZb : 0 ≤ Z_bar) (ha : 0 ≤ a_norm) (hY : 0 ≤ Y) (hCq : 0 ≤ C_quad)
    (hrho : 0 < rho) (hs : 0 < s_lam)
    (hpoly : Y + (Z_bar + a_norm * (2 * C_P * S_0 * r_u + T_0 * r_omega)) * rho + C_quad * rho ^ 2 ≤ rho)
    (hcontr : (Z_bar + a_norm * (2 * C_P * S_0 * r_u + T_0 * r_omega)) + 2 * C_quad * rho < 1)
    (hpos : s_lam * rho < lam_bar_re) :
    let Z := Z_bar + a_norm * (2 * C_P * S_0 * r_u + T_0 * r_omega)
    0 ≤ Z ∧ Z < 1 ∧ Y ≤ rho ∧
    (∀ r ∈ Set.Icc (0 : ℝ) rho, 0 ≤ Y + Z * r + C_quad * r ^ 2 ∧ Y + Z * r + C_quad * r ^ 2 ≤ rho) ∧
    0 < lam_bar_re ∧
    (∀ lam_re T : ℝ, |lam_re - lam_bar_re| ≤ s_lam * rho → 0 < T →
      0 < lam_re ∧ 1 < Real.exp (T * lam_re)) := by
  intro Z
  have hZ_nn : 0 ≤ Z := by dsimp [Z]; positivity
  have hlam_bar_pos : 0 < lam_bar_re := lt_trans (mul_pos hs hrho) hpos
  refine ⟨hZ_nn, by nlinarith, by nlinarith [sq_nonneg rho], ?_, hlam_bar_pos, ?_⟩
  · intro r hr
    have hr_nn : 0 ≤ r := hr.1
    have hr_le : r ≤ rho := hr.2
    have hsq_le : r ^ 2 ≤ rho ^ 2 := by nlinarith
    exact ⟨by positivity, by nlinarith⟩
  · intro lam_re T hdist hT
    have hlo : lam_bar_re - s_lam * rho ≤ lam_re := by
      have := neg_abs_le (lam_re - lam_bar_re)
      linarith
    have hlam_pos : 0 < lam_re := by linarith
    exact ⟨hlam_pos, Real.one_lt_exp_iff.mpr (mul_pos hT hlam_pos)⟩

/-- **Positive Bridge H3c (Actual-Tangent Neutral Border Punctured-Disk & Jordan Exclusion `F4`):**
For linear maps `H0 R0 : E →ₗ[ℂ] E`, actual neutral tangent `v : E` (`H0 v = 0`), and functional
`ell : E →ₗ[ℂ] ℂ` with `ell v = 1`, define the bordered operator
`B lam (x, s) = (H0 x + lam • R0 x + s • R0 v, ell x)`. Then:
1. For EVERY `lam : ℂ`, `B lam (v, -lam) = (0, 1)`;
2. Whenever `B lam` is injective and `lam ≠ 0`, `H0 x + lam • R0 x = 0 → x = 0`;
3. Whenever `B 0` is injective, NO generalized neutral eigenvector `w` satisfies `H0 w = -R0 v`. -/
theorem neutral_tangent_border_punctured_disk_and_jordan_exclusion
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (H0 R0 : E →ₗ[ℂ] E) (ell : E →ₗ[ℂ] ℂ) (v : E)
    (hv : H0 v = 0) (hell : ell v = 1) :
    let B : ℂ → (E × ℂ) → (E × ℂ) := fun lam p => (H0 p.1 + lam • R0 p.1 + p.2 • R0 v, ell p.1)
    (∀ lam : ℂ, B lam (v, -lam) = (0, 1)) ∧
    (∀ lam : ℂ, lam ≠ 0 → Function.Injective (B lam) →
      ∀ x : E, H0 x + lam • R0 x = 0 → x = 0) ∧
    (Function.Injective (B 0) → ¬ ∃ w : E, H0 w = -(R0 v)) := by
  intro B
  have hBv : ∀ lam : ℂ, B lam (v, -lam) = (0, 1) := by
    intro lam
    ext
    · simp [B, hv, neg_smul]
    · simp [B, hell]
  refine ⟨hBv, ?_, ?_⟩
  · intro lam hlam hinj x hx
    have hB_scale : B lam (ell x • v, -(ell x * lam)) = (0, ell x) := by
      ext
      · simp only [B, map_smul, hv, smul_zero, zero_add, smul_smul, mul_comm, neg_smul,
          add_neg_cancel]
      · simp [B, map_smul, hell]
    have hBx : B lam (x, 0) = (0, ell x) := by
      simp [B, hx]
    have heq : (x, (0 : ℂ)) = (ell x • v, -(ell x * lam)) := hinj (hBx.trans hB_scale.symm)
    have h0 : (0 : ℂ) = -(ell x * lam) := congrArg Prod.snd heq
    have hellx : ell x = 0 := by
      have : ell x * lam = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).resolve_right hlam
    have hx_eq : x = ell x • v := congrArg Prod.fst heq
    rw [hx_eq, hellx, zero_smul]
  · intro hinj ⟨w, hw⟩
    have h1 : B 0 (w - ell w • v, 1) = (0, 0) := by
      ext
      · simp [B, map_sub, map_smul, hv, hw]
      · simp [B, map_sub, map_smul, hell]
    have h0 : B 0 (0, 0) = (0, 0) := by simp [B]
    have heq := hinj (h1.trans h0.symm)
    have h10 : (1 : ℂ) = 0 := congrArg Prod.snd heq
    exact one_ne_zero h10

/-- **Refutations H3-CE (Wrong-Sign Hill Pencil, Box-Tail vs. Spherical `K=13`, Scalar Error Sign
Flip, and Arbitrary Border Passing Nilpotent Jordan Chain):**
1. Wrong-sign Hill pencil `-nu * qNormSq k + lam` vanishes identically at `lam = nu * qNormSq k > 0`,
   whereas corrected plus-sign `nu * qNormSq k + lam > 0`;
2. Box tail lower bound `|k| ≥ K + 1` misses the spherical-tail mode `(13, 1, 0)` at `K = 13` because
   `13^2 = 169 < 13^2 + 1^2 + 0^2 = 170 < 196 = (13 + 1)^2`;
3. Scalar sign-flip check: an unpropagated perturbation `-1/4` flips `lam_bar = 1/8 > 0` to `-1/8 < 0`;
4. For nilpotent `H0(x1, x2) = (x2, 0)`, `v = (1, 0)`, `w = (0, -1)` (`H0 v = (0, 0)`, `H0 w = -v`),
   the arbitrary border `B_arb(x1, x2, s) = (x2, s, x1)` is injective despite the Jordan chain,
   while the actual tangent border `B_tan(x1, x2, s) = (H0 (x1, x2) + s * v, x1)` is NOT injective
   (`B_tan (0, -1, 1) = (0, 0, 0)`). -/
theorem hill_and_neutral_border_counterexamples :
    (∀ nu qsq : ℝ, 0 < nu → 0 < qsq →
      let lam := nu * qsq
      0 < lam ∧ (-nu * qsq + lam = 0) ∧ 0 < nu * qsq + lam) ∧
    (13 ^ 2 < 13 ^ 2 + 1 ^ 2 + 0 ^ 2 ∧ 13 ^ 2 + 1 ^ 2 + 0 ^ 2 < (13 + 1) ^ 2) ∧
    ((1 / 8 : ℝ) > 0 ∧ (1 / 8 : ℝ) - 1 / 4 < 0) ∧
    (let H0 : ℝ × ℝ → ℝ × ℝ := fun x => (x.2, 0)
     let v : ℝ × ℝ := (1, 0)
     let w : ℝ × ℝ := (0, -1)
     let B_arb : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => ((H0 (p.1, p.2.1)).1, p.2.2, p.1)
     let B_tan : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
       ((H0 (p.1, p.2.1)).1 + p.2.2 * v.1, (H0 (p.1, p.2.1)).2 + p.2.2 * v.2, p.1)
     H0 v = (0, 0) ∧ H0 w = (-v.1, -v.2) ∧ Function.Injective B_arb ∧ ¬ Function.Injective B_tan) := by
  refine ⟨fun nu qsq hnu hq => ⟨mul_pos hnu hq, by ring, by nlinarith⟩, by decide,
    by norm_num, ?_⟩
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2) h
    dsimp only at h1 h2 h3
    subst h1; subst h2; subst h3; rfl
  · intro hinj
    have h : ((0 : ℝ), (-1 : ℝ), (1 : ℝ)) = (0, 0, 0) := hinj (by norm_num)
    have : (-1 : ℝ) = 0 := congrArg (fun p => p.2.1) h
    norm_num at this

/-! ## H4: Scalar Periodic Lyapunov-Functional Exclusion (`F3` Support) & 1D Refutations -/

/-- **Positive Bridge H4 (Scalar Periodic Lyapunov-Functional Integral Exclusion Supporting `F3`)
vs. 1D Reversed-Sign and Neutral-Tangent Refutations:**
1. Scalar periodic integral exclusion lemma underlying `F3`: if a differentiable `V : ℝ → ℝ` satisfies
   `V(T) = V(0)` (`T > 0`) and `V'(t) ≤ -2 * kappa * g(t)` on `[0, T]` with `kappa > 0`, `g ≥ 0`
   continuous, then `∫ t in 0..T, g t = 0` (applied to `V(t) = ⟨P(t) z(t), z(t)⟩` on a unit-modulus
   Floquet mode);
2. 1D reversed-sign refutation: on `x' = -x` (`x(t) = x0 * exp(-t)` decaying to `0`), `P = -1` gives
   `V(t) = -(x t)^2 < 0` and `V'(t) = 2 * (x t)^2 > 0`;
3. 1D neutral-tangent `μ = 1` obstruction: for constant `w0 ≠ 0` (`L = 0`) and ANY `T`-periodic `C^1`
   scalar `P` (`P(T) = P(0)`), `∫ t in 0..T, P'(t) * w0^2 = 0` (so unshifted `P' + L^T P + P L`
   cannot be strictly positive or negative definite!). -/
theorem shifted_periodic_inertia_and_refutations :
    (∀ (T kappa : ℝ) (V V' g : ℝ → ℝ), 0 < T → 0 < kappa →
      V T = V 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt V (V' t) t) →
      ContinuousOn V' (Set.Icc (0 : ℝ) T) →
      ContinuousOn g (Set.Icc (0 : ℝ) T) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ g t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, V' t ≤ -2 * kappa * g t) →
      (∫ t in (0 : ℝ)..T, g t) = 0) ∧
    (∀ x0 t : ℝ, x0 ≠ 0 →
      let x := fun s => x0 * Real.exp (-s)
      let V := fun s => -(x s) ^ 2
      HasDerivAt x (-x t) t ∧ HasDerivAt V (2 * (x t) ^ 2) t ∧ V t < 0 ∧ 0 < 2 * (x t) ^ 2) ∧
    (∀ (T w0 : ℝ) (P P' : ℝ → ℝ), 0 ≤ T → P T = P 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt P (P' t) t) →
      ContinuousOn P' (Set.Icc (0 : ℝ) T) →
      (∫ t in (0 : ℝ)..T, P' t * w0 ^ 2) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T kappa V V' g hT hkap hper hderiv hV'c hgc hg_nn hdiss
    have hftc : (∫ t in (0 : ℝ)..T, V' t) = V T - V 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hderiv t (by rwa [Set.uIcc_of_le hT.le] at ht))
        (hV'c.intervalIntegrable_of_Icc hT.le)
    have hV0 : (∫ t in (0 : ℝ)..T, V' t) = 0 := by rw [hftc, hper, sub_self]
    have hle : (∫ t in (0 : ℝ)..T, V' t) ≤ ∫ t in (0 : ℝ)..T, (-2 * kappa * g t) :=
      intervalIntegral.integral_mono_on hT.le
        (hV'c.intervalIntegrable_of_Icc hT.le)
        ((continuousOn_const.mul hgc).intervalIntegrable_of_Icc hT.le)
        hdiss
    rw [hV0, intervalIntegral.integral_const_mul] at hle
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, g t :=
      intervalIntegral.integral_nonneg hT.le hg_nn
    nlinarith
  · intro x0 t hx0
    dsimp only
    have hx : HasDerivAt (fun s => x0 * Real.exp (-s)) (-(x0 * Real.exp (-t))) t := by
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
        simpa [Function.comp_def] using h
      have h := he.const_mul x0
      rw [show x0 * -Real.exp (-t) = -(x0 * Real.exp (-t)) by ring] at h
      exact h
    have hV : HasDerivAt (fun s => -(x0 * Real.exp (-s)) ^ 2) (2 * (x0 * Real.exp (-t)) ^ 2) t := by
      have hsq : HasDerivAt (fun s => (x0 * Real.exp (-s)) ^ 2)
          (2 * (x0 * Real.exp (-t)) * -(x0 * Real.exp (-t))) t := by
        have h := hx.pow 2
        simpa [Pi.pow_def, pow_one, mul_assoc] using h
      have hneg := hsq.neg
      have hval : -(2 * (x0 * Real.exp (-t)) * -(x0 * Real.exp (-t))) =
          2 * (x0 * Real.exp (-t)) ^ 2 := by ring
      rw [hval] at hneg
      simpa [Pi.neg_def] using hneg
    have hpos : 0 < (x0 * Real.exp (-t)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero hx0 (Real.exp_pos (-t)).ne')
    exact ⟨hx, hV, by linarith, by linarith⟩
  · intro T w0 P P' hT hper hderiv hP'c
    rw [intervalIntegral.integral_mul_const]
    have hftc : (∫ t in (0 : ℝ)..T, P' t) = P T - P 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hderiv t (by rwa [Set.uIcc_of_le hT] at ht))
        (hP'c.intervalIntegrable_of_Icc hT)
    rw [hftc, hper, sub_self, zero_mul]

/-! ## H5: Equal-ABC Wiener Diagonal-Tail Wall vs. Hilbert `K = 5` Coercivity & Weighted Schur Gate -/

/-- **Refutation H5a (Numerical Bounds for Equal-ABC `R = 13.044` Wiener Diagonal-Tail Formula vs.
Hilbert Coercivity Threshold at `K = 5`):**
Evaluates the scalar equal-ABC tail formulas at `R = 13044 / 1000`, spherical cutoff `K = 5`
(`|k| ≥ √26`), and base `A_0` norm value `3 * √2`:
1. The compact 6-mode stencil Wiener diagonal-tail advection term `(R / √26) * (3 * √2) * (1 + 1 / √26)^2`
   strictly exceeds `15` (and adding the strain term `(R / 26) * (3 * √2) * (1 + 1 / √26)^2` exceeds
   `18 >> 1`);
2. Meanwhile the Hilbert coercivity cutoff `√(√2 * R)` is strictly below `√26` already at `K = 5`. -/
theorem abc_wiener_diagonal_tail_wall_vs_hilbert_coercivity_at_k5 :
    let R : ℝ := 13044 / 1000
    let wienerAdv : ℝ := (R / Real.sqrt 26) * (3 * Real.sqrt 2) * (1 + 1 / Real.sqrt 26) ^ 2
    let wienerStrain : ℝ := (R / 26) * (3 * Real.sqrt 2) * (1 + 1 / Real.sqrt 26) ^ 2
    (15 < wienerAdv) ∧
    (18 < wienerAdv + wienerStrain) ∧
    (Real.sqrt (Real.sqrt 2 * R) < Real.sqrt 26) := by
  dsimp only
  have hsq2_lo : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq26_lo : (5.099 : ℝ) < Real.sqrt 26 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq26_hi : Real.sqrt 26 < 5.1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv_lo : (1 / 5.1 : ℝ) < 1 / Real.sqrt 26 :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hsq26_hi
  have hfac_lo : (1.196 : ℝ) < 1 + 1 / Real.sqrt 26 := by linarith
  have hfac2_lo : (1.43 : ℝ) < (1 + 1 / Real.sqrt 26) ^ 2 := by nlinarith
  have hR_div_sq26 : (2.557 : ℝ) < (13044 / 1000 : ℝ) / Real.sqrt 26 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
  have hprod1 : (10.84 : ℝ) < ((13044 / 1000 : ℝ) / Real.sqrt 26) * (3 * Real.sqrt 2) := by
    nlinarith
  have hadv : (15.5 : ℝ) <
      ((13044 / 1000 : ℝ) / Real.sqrt 26) * (3 * Real.sqrt 2) * (1 + 1 / Real.sqrt 26) ^ 2 := by
    nlinarith
  have hstr : (3.0 : ℝ) <
      ((13044 / 1000 : ℝ) / 26) * (3 * Real.sqrt 2) * (1 + 1 / Real.sqrt 26) ^ 2 := by
    have h1 : (2.12 : ℝ) < ((13044 / 1000 : ℝ) / 26) * (3 * Real.sqrt 2) := by nlinarith
    nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- **Positive Bridge H5b (Scalar Norm-Bound Reductions for Heterogeneous Generalized Block-LDU
Weighted-Sum Contraction & Max-Product Border Gate vs. Unweighted Concatenation Trap):**
1. Scalar norm-bound reduction for a 2-block generalized Schur defect with nonnegative block-norm
   bounds `e_s, e_d, q_f, h_c ≥ 0` and positive weight `eta > 0`: setting
   `theta := max ((1 + eta * q_f) * e_s) ((h_c / eta + 1 + q_f * h_c) * e_d)`, we have `0 ≤ theta`
   and `y1 + eta * y2 ≤ theta * (x1 + eta * x2)`;
2. Scalar norm-bound reduction for the max-product border gate: under
   `a := |a_0|`, `b_dual := max_j (|b_j| / w_j)`, `c_w := ∑_i w_i |c_i|`,
   `d_w := max_j (∑_i w_i |D_ij| / w_j)`,
   `max (a * s + b_dual * v_w) (c_w * s + d_w * v_w) ≤ max (a + b_dual) (c_w + d_w) * max s v_w`;
3. Two-sided unweighted concatenation trap:
   - `w = 4, b = 2` has raw `|b| = 2 > 1` while true dual norm `|b| / w = 1/2 < 1`;
   - `w = 1/4, b = 1/2` has raw `|b| = 1/2 < 1` while true dual norm `|b| / w = 2 > 1`. -/
theorem heterogeneous_generalized_schur_weighted_sum_and_border_gate :
    (∀ (e_s e_d q_f h_c eta x1 x2 y1 y2 : ℝ),
      0 ≤ e_s → 0 ≤ e_d → 0 ≤ q_f → 0 ≤ h_c → 0 < eta → 0 ≤ x1 → 0 ≤ x2 →
      y1 ≤ e_s * x1 + h_c * e_d * x2 →
      y2 ≤ q_f * e_s * x1 + (1 + q_f * h_c) * e_d * x2 →
      0 ≤ max ((1 + eta * q_f) * e_s) ((h_c / eta + 1 + q_f * h_c) * e_d) ∧
      y1 + eta * y2 ≤
        max ((1 + eta * q_f) * e_s) ((h_c / eta + 1 + q_f * h_c) * e_d) * (x1 + eta * x2)) ∧
    (∀ (a b_dual c_w d_w s v_w : ℝ),
      0 ≤ a → 0 ≤ b_dual → 0 ≤ c_w → 0 ≤ d_w → 0 ≤ s → 0 ≤ v_w →
      max (a * s + b_dual * v_w) (c_w * s + d_w * v_w) ≤
        max (a + b_dual) (c_w + d_w) * max s v_w) ∧
    (let w_large : ℝ := 4
     let b_large : ℝ := 2
     let w_small : ℝ := 1 / 4
     let b_small : ℝ := 1 / 2
     1 < b_large ∧ b_large / w_large < 1 ∧ b_small < 1 ∧ 1 < b_small / w_small) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro e_s e_d q_f h_c eta x1 x2 y1 y2 hes hed hqf hhc heta hx1 hx2 hy1 hy2
    set th := max ((1 + eta * q_f) * e_s) ((h_c / eta + 1 + q_f * h_c) * e_d)
    have h1 : (1 + eta * q_f) * e_s ≤ th := le_max_left _ _
    have h2 : (h_c / eta + 1 + q_f * h_c) * e_d ≤ th := le_max_right _ _
    have hth_nn : 0 ≤ th := le_trans (by positivity) h1
    have h2' : (h_c + eta * (1 + q_f * h_c)) * e_d ≤ th * eta := by
      have hmul := mul_le_mul_of_nonneg_right h2 heta.le
      have hlhs : (h_c / eta + 1 + q_f * h_c) * e_d * eta = (h_c + eta * (1 + q_f * h_c)) * e_d := by
        field_simp [heta.ne']; ring
      linarith
    have hcomb : y1 + eta * y2 ≤ (1 + eta * q_f) * e_s * x1 + (h_c + eta * (1 + q_f * h_c)) * e_d * x2 := by
      have hy2' := mul_le_mul_of_nonneg_left hy2 heta.le
      linarith
    have hstep1 : (1 + eta * q_f) * e_s * x1 ≤ th * x1 := mul_le_mul_of_nonneg_right h1 hx1
    have hstep2 : (h_c + eta * (1 + q_f * h_c)) * e_d * x2 ≤ th * eta * x2 :=
      mul_le_mul_of_nonneg_right h2' hx2
    exact ⟨hth_nn, by linarith⟩
  · intro a b_dual c_w d_w s v_w ha hb hc hd hs hv
    set M := max s v_w
    have hsM : s ≤ M := le_max_left _ _
    have hvM : v_w ≤ M := le_max_right _ _
    have hMnn : 0 ≤ M := le_trans hs hsM
    refine max_le ?_ ?_
    · calc a * s + b_dual * v_w ≤ a * M + b_dual * M :=
            add_le_add (mul_le_mul_of_nonneg_left hsM ha) (mul_le_mul_of_nonneg_left hvM hb)
        _ = (a + b_dual) * M := by ring
        _ ≤ max (a + b_dual) (c_w + d_w) * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hMnn
    · calc c_w * s + d_w * v_w ≤ c_w * M + d_w * M :=
            add_le_add (mul_le_mul_of_nonneg_left hsM hc) (mul_le_mul_of_nonneg_left hvM hd)
        _ = (c_w + d_w) * M := by ring
        _ ≤ max (a + b_dual) (c_w + d_w) * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hMnn

end PeriodicUpoEquivariantFloquet
end Navier
