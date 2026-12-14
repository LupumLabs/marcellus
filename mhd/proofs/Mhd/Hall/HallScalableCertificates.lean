import Mhd.Hall.HallMidpointContinuation
import Mhd.Hall.HallSpectralTail
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalable Hall Certificates and Spectral Tail Tiers: Hypotheses and Counterexamples

This module mechanizes the key analytical and algebraic theorems of together with exact counterexamples establishing their boundaries:

- **H6 (spectral tail tiers & positive-floor obstruction)**:
  1. From first physical differences (order-zero cap `C₀`) and lower current gap
     `σ₀ > 0` alone, the native cutoff yields the safe `K⁻¹` fallback
     `|Q(z) - Q(P z)| ≤ (2 / √3) (C₀ / (K σ₀)) ‖J z‖²`
     (`first_difference_k_inv_tail`) AND the strictly sharper quadratic-block
     bound `(C₀ / (2 K²)) (1 + √(1 + 4 K² / σ₀²)) ‖J z‖²`
     (`first_difference_quadratic_block_tail`).
  2. Splitting the retained sector at `K/2` into far low modes `U` and near
     modes `N` yields an inverse-square bound `(3 C₀ + B_far) ‖J z‖² / K²`
     directly from a verified far-block cap `B_far` without global second
     differences (`far_block_k_inv_sq_tail`).
  3. An explicit two-mode positive-floor operator with uniform `C₀ = 1`
     violates any `K⁻²` bound (`K² |Q(z) - Q(P_K z)| / ‖J z‖² = K / 2 → ∞`),
     confirming that order-zero bounds plus positivity cannot yield `K⁻²`
     (`counterexample_H6_order_zero_breaks_k_inv_sq`).
- **H7 (scalable inverse bounds, quadratic radii polynomials, & obstructions)**:
  1. Quadratic radii-polynomial contraction (`β - (1 - Z₀) ρ + (Z₁/2) ρ² ≤ 0`,
     `Z₀ + Z₁ ρ < 1`) implies existence, uniqueness, and sharpened a posteriori
     error bounds (`quadratic_radii_polynomial_fixedPoint`).
  2. Positive stabilization + Woodbury (Proposition 3): complement
     coercivity `⟨v, (A + U U*) v⟩ ≥ α ‖v‖²` plus a contractive small Schur
     core yields an explicit `‖A⁻¹‖` bound (`woodbury_inverse_norm_bound`).
  3. Two-block operator splitting `[[d_FF, d_FT], [d_TF, d_TT]]` contracts in a
     weighted product norm iff `d_FF < 1`, `d_TT < 1`, and
     `d_FT d_TF < (1 - d_FF)(1 - d_TT)` (`block_split_contraction_iff`).
  4. Ambient quotient invertibility: if `A` preserves `V` and satisfies
     `A v - v ∈ V` everywhere, an ambient inverse bound transfers unchanged to
     `A|_V` (`ambient_quotient_inverse_bound`).
  5. `‖L_g‖`-free guide-resolvent perturbation step (Eq. 10.1):
     `ρ_{n+1} ≤ ((1 + c) ρ_n + ‖d‖) / (1 - c)` (`guide_resolvent_perturbation_bound`).
  6. Exact counterexamples: staggered whistler symbol vanishes identically on
     both transverse and Nyquist modes (`counterexample_H7a_whistler_blind_modes`),
     off-diagonal coupling `d_FT d_TF = 1` destroys block-diagonal contraction
     (`counterexample_H7b_block_coupling_breaks_splitting`), and homothetic
     domain tiling forces extensive negative inertia `≥ m`
     (`counterexample_H7c_extensive_negative_inertia`).
-/

namespace Mhd.HallScalableCertificates

open Mhd.HallAdjoint (Triple)
open Mhd.HallMidpoint (abs_metricPair_le nativeSize_nonneg nativeSize_sq)
open Mhd.HallSpectralTail (CutoffWitness ExactSector RepresentsGuideForm currentSize
  omitted_rate_eq sharp_split_bound)
open Mhd.HallTerminalObservation (nativeGuideForm nativeGuideForm_apply nativeGuideForm_eq_rate
  nativeGuideRate nativeSize)
open Mhd.NativeHallGuide (Density Grid current metricPair metricPair_add_left metricPair_add_right
  metricPair_comm metricPair_sub_left metricPair_sub_right)
open Set Metric

/-! ## Section 1: Spectral Tail Tiers & Obstruction (Hypothesis H6) -/

section SpectralTiers

variable {Site : Type*} [Fintype Site]

private theorem omitted_size_le_full {grid : Grid Site} {K : ℝ}
    {P : ExactSector grid →ₗ[ℝ] ExactSector grid} (hP : CutoffWitness grid K P)
    (w : ExactSector grid) :
    nativeSize grid ((w - P w : ExactSector grid) : Density Site) ≤ nativeSize grid w := by
  have horth : metricPair grid ((w - P w : ExactSector grid) : Density Site) (P w) = 0 := by
    rw [Submodule.coe_sub, metricPair_sub_left, ← hP.selfAdjoint w w,
      ← hP.selfAdjoint (P w) w, hP.idempotent, sub_self]
  have hrev : metricPair grid (P w) ((w - P w : ExactSector grid) : Density Site) = 0 :=
    (metricPair_comm grid _ _).trans horth
  have hsplit : (w : Density Site) = ((w - P w : ExactSector grid) : Density Site) + (P w : Density Site) := by
    simp only [Submodule.coe_sub]; abel
  apply le_of_sq_le_sq _ (nativeSize_nonneg grid _)
  have hpyth : nativeSize grid w ^ 2 =
      nativeSize grid ((w - P w : ExactSector grid) : Density Site) ^ 2 +
        nativeSize grid (P w) ^ 2 := by
    conv_lhs => rw [nativeSize_sq, hsplit]
    rw [metricPair_add_left, metricPair_add_right, metricPair_add_right, horth, hrev]
    rw [← nativeSize_sq, ← nativeSize_sq]
    ring
  rw [hpyth]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem current_sq_split_local {grid : Grid Site} {K : ℝ}
    {P : ExactSector grid →ₗ[ℝ] ExactSector grid} (hP : CutoffWitness grid K P)
    (z : ExactSector grid) :
    currentSize grid z ^ 2 =
      currentSize grid ((z - P z : ExactSector grid) : Density Site) ^ 2 +
        currentSize grid (P z) ^ 2 ∧
    currentSize grid ((z + P z : ExactSector grid) : Density Site) ^ 2 =
      currentSize grid ((z - P z : ExactSector grid) : Density Site) ^ 2 +
        4 * currentSize grid (P z) ^ 2 := by
  have horth := hP.currentOrthogonal z
  have hrev : metricPair grid (current grid (P z))
      (current grid ((z - P z : ExactSector grid) : Density Site)) = 0 :=
    (metricPair_comm grid _ _).trans horth
  have hgeneral (t : ℝ) :
      currentSize grid ((z - P z + t • P z : ExactSector grid) : Density Site) ^ 2 =
        currentSize grid ((z - P z : ExactSector grid) : Density Site) ^ 2 +
          t ^ 2 * currentSize grid (P z) ^ 2 := by
    simp only [currentSize, nativeSize_sq, Submodule.coe_add, Submodule.coe_smul,
      map_add, map_smul, metricPair_add_left, metricPair_add_right,
      NativeHallGuide.metricPair_smul_left, NativeHallGuide.metricPair_smul_right, horth, hrev]
    ring
  constructor
  · have h1 : z - P z + (1 : ℝ) • P z = z := by module
    simpa only [h1, one_pow, one_mul] using hgeneral 1
  · have h2 : z - P z + (2 : ℝ) • P z = z + P z := by module
    simpa only [h2, show (2 : ℝ) ^ 2 = 4 by norm_num] using hgeneral 2

/-- **H6 (Safe `K⁻¹` first-difference fallback, §10)**:
From only an order-zero operator bound `C₀` and a lower current gap `σ₀ > 0` on exact curls,
the omitted rate is bounded by `(2 / √3) * (C₀ / (K * σ₀)) * ‖J z‖²` without any second
differences. -/
theorem first_difference_k_inv_tail {grid : Grid Site} {k : Site → ℝ} {guide : Triple}
    {K C₀ σ₀ : ℝ} (hK : 0 < K) (hC₀ : 0 ≤ C₀) (hσ₀ : 0 < σ₀)
    {P C : ExactSector grid →ₗ[ℝ] ExactSector grid}
    (hP : CutoffWitness grid K P) (hC : RepresentsGuideForm grid k guide C)
    (hZero : ∀ v : ExactSector grid, nativeSize grid (C v) ≤ C₀ * nativeSize grid v)
    (hGap : ∀ v : ExactSector grid, σ₀ * nativeSize grid v ≤ currentSize grid v)
    (z : ExactSector grid) :
    |nativeGuideRate grid k guide z - nativeGuideRate grid k guide (P z)| ≤
      (2 / Real.sqrt 3) * (C₀ / (K * σ₀)) * currentSize grid z ^ 2 := by
  let r : ExactSector grid := z - P z
  let s : ExactSector grid := z + P z
  have hr : nativeSize grid r ≤ currentSize grid r / K := hP.omitted z
  have hw : nativeSize grid ((C s - P (C s) : ExactSector grid) : Density Site) ≤
      (C₀ / σ₀) * currentSize grid s := by
    have h1 := omitted_size_le_full hP (C s)
    have h2 := hZero s
    have h3 : nativeSize grid s ≤ currentSize grid s / σ₀ :=
      (le_div_iff₀ hσ₀).mpr (by linarith [hGap s])
    calc
      nativeSize grid ((C s - P (C s) : ExactSector grid) : Density Site)
          ≤ nativeSize grid (C s) := h1
      _ ≤ C₀ * nativeSize grid s := h2
      _ ≤ C₀ * (currentSize grid s / σ₀) := mul_le_mul_of_nonneg_left h3 hC₀
      _ = (C₀ / σ₀) * currentSize grid s := by ring
  have hpair : |nativeGuideRate grid k guide z - nativeGuideRate grid k guide (P z)| ≤
      (C₀ / (K * σ₀)) * (currentSize grid r * currentSize grid s) := by
    rw [omitted_rate_eq hP hC z]
    calc
      |metricPair grid r ((C s - P (C s) : ExactSector grid) : Density Site)|
          ≤ nativeSize grid r *
            nativeSize grid ((C s - P (C s) : ExactSector grid) : Density Site) :=
        abs_metricPair_le grid _ _
      _ ≤ (currentSize grid r / K) * ((C₀ / σ₀) * currentSize grid s) :=
        mul_le_mul hr hw (nativeSize_nonneg grid _) (div_nonneg (nativeSize_nonneg grid _) hK.le)
      _ = (C₀ / (K * σ₀)) * (currentSize grid r * currentSize grid s) := by ring
  have hprod : currentSize grid r * currentSize grid s ≤
      (2 / Real.sqrt 3) * currentSize grid z ^ 2 := by
    have hsplit := current_sq_split_local hP z
    have hsqrt : currentSize grid r * currentSize grid s =
        Real.sqrt (currentSize grid r ^ 2 *
          (currentSize grid r ^ 2 + 4 * currentSize grid (P z) ^ 2)) := by
      rw [← hsplit.2, ← mul_pow, Real.sqrt_sq (mul_nonneg (nativeSize_nonneg grid _)
        (nativeSize_nonneg grid _))]
    rw [hsqrt, hsplit.1]
    exact sharp_split_bound (sq_nonneg _) (sq_nonneg _)
  calc
    |nativeGuideRate grid k guide z - nativeGuideRate grid k guide (P z)|
        ≤ (C₀ / (K * σ₀)) * (currentSize grid r * currentSize grid s) := hpair
    _ ≤ (C₀ / (K * σ₀)) * ((2 / Real.sqrt 3) * currentSize grid z ^ 2) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (2 / Real.sqrt 3) * (C₀ / (K * σ₀)) * currentSize grid z ^ 2 := by ring

/-- **H6 (Sharper quadratic-block `K⁻¹` bound, §8)**:
Splitting `Q(z) - Q(P z) = 2 ⟨r, C (P z)⟩ + ⟨r, C r⟩` directly improves the constant
at large `K / σ₀` from `2 / √3 ≈ 1.155` down to `1` via
`|Q(z) - Q(P z)| ≤ (C₀ / (2 K²)) (1 + √(1 + 4 K² / σ₀²)) ‖J z‖²`. -/
theorem first_difference_quadratic_block_tail {grid : Grid Site} {k : Site → ℝ} {guide : Triple}
    {K C₀ σ₀ : ℝ} (hK : 0 < K) (hC₀ : 0 ≤ C₀) (hσ₀ : 0 < σ₀)
    {P C : ExactSector grid →ₗ[ℝ] ExactSector grid}
    (hP : CutoffWitness grid K P) (hC : RepresentsGuideForm grid k guide C)
    (hZero : ∀ v : ExactSector grid, nativeSize grid (C v) ≤ C₀ * nativeSize grid v)
    (hGap : ∀ v : ExactSector grid, σ₀ * nativeSize grid v ≤ currentSize grid v)
    (z : ExactSector grid) :
    |nativeGuideRate grid k guide z - nativeGuideRate grid k guide (P z)| ≤
      (C₀ / (2 * K ^ 2)) * (1 + Real.sqrt (1 + 4 * K ^ 2 / σ₀ ^ 2)) *
        currentSize grid z ^ 2 := by
  let r : ExactSector grid := z - P z
  let p : ExactSector grid := P z
  have hsym : nativeGuideForm grid k guide p z = nativeGuideForm grid k guide z p := by
    rw [nativeGuideForm_apply, nativeGuideForm_apply, add_comm]
  have hdecomp : nativeGuideRate grid k guide z - nativeGuideRate grid k guide p =
      2 * metricPair grid r (C p) + metricPair grid r (C r) := by
    have hz : (z : Density Site) = (r : Density Site) + (p : Density Site) := by
      simp only [r, p, Submodule.coe_sub]; abel
    have h1 : nativeGuideRate grid k guide z - nativeGuideRate grid k guide p =
        2 * nativeGuideForm grid k guide r p + nativeGuideForm grid k guide r r := by
      rw [← nativeGuideForm_eq_rate, ← nativeGuideForm_eq_rate]
      conv_lhs => rw [hz]
      simp only [map_add, LinearMap.add_apply]
      have hpr : nativeGuideForm grid k guide p r = nativeGuideForm grid k guide r p := by
        rw [nativeGuideForm_apply, nativeGuideForm_apply, add_comm]
      linarith
    rw [h1, hC r p, hC r r]
  have hr : nativeSize grid r ≤ currentSize grid r / K := hP.omitted z
  have hp : nativeSize grid p ≤ currentSize grid p / σ₀ :=
    (le_div_iff₀ hσ₀).mpr (by linarith [hGap p])
  have h1 : |metricPair grid r (C p)| ≤ (C₀ / (K * σ₀)) * (currentSize grid r * currentSize grid p) := by
    calc
      |metricPair grid r (C p)|
          ≤ nativeSize grid r * nativeSize grid (C p) := abs_metricPair_le grid _ _
      _ ≤ (currentSize grid r / K) * (C₀ * (currentSize grid p / σ₀)) :=
        mul_le_mul hr ((hZero p).trans (mul_le_mul_of_nonneg_left hp hC₀))
          (nativeSize_nonneg grid _) (div_nonneg (nativeSize_nonneg grid _) hK.le)
      _ = (C₀ / (K * σ₀)) * (currentSize grid r * currentSize grid p) := by ring
  have h2 : |metricPair grid r (C r)| ≤ (C₀ / K ^ 2) * currentSize grid r ^ 2 := by
    calc
      |metricPair grid r (C r)|
          ≤ nativeSize grid r * nativeSize grid (C r) := abs_metricPair_le grid _ _
      _ ≤ (currentSize grid r / K) * (C₀ * (currentSize grid r / K)) :=
        mul_le_mul hr ((hZero r).trans (mul_le_mul_of_nonneg_left hr hC₀))
          (nativeSize_nonneg grid _) (div_nonneg (nativeSize_nonneg grid _) hK.le)
      _ = (C₀ / K ^ 2) * currentSize grid r ^ 2 := by ring
  have hquad :
      2 * (1 / (K * σ₀)) * (currentSize grid r * currentSize grid p) +
        (1 / K ^ 2) * currentSize grid r ^ 2 ≤
      (1 / (2 * K ^ 2)) * (1 + Real.sqrt (1 + 4 * K ^ 2 / σ₀ ^ 2)) *
        (currentSize grid r ^ 2 + currentSize grid p ^ 2) := by
    -- Elementary 2×2 symmetric eigenvalue bound:
    -- d*x^2 + 2*a*x*y <= ((d + sqrt(d^2 + 4*a^2))/2) * (x^2 + y^2).
    set x := currentSize grid r
    set y := currentSize grid p
    set R := Real.sqrt (1 + 4 * K ^ 2 / σ₀ ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_sq : R ^ 2 = 1 + 4 * K ^ 2 / σ₀ ^ 2 := Real.sq_sqrt (by positivity)
    have h1_lt_R : 1 ≤ R := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have hkey : ((R - 1) * x - (2 * K / σ₀) * y) ^ 2 ≥ 0 := sq_nonneg _
    have hR_id : (R - 1) * (R + 1) = 4 * K ^ 2 / σ₀ ^ 2 := by nlinarith [hR_sq]
    have hscale : 2 * (2 * K / σ₀) * (x * y) + 2 * x ^ 2 ≤ (1 + R) * (x ^ 2 + y ^ 2) := by
      -- Multiply the target gap `(1 + R)*(x^2 + y^2) - (2*(2K/σ₀)*x*y + 2*x^2)` by `(R + 1) > 0`:
      -- `(R + 1) * ((R - 1)*x^2 - 2*(2K/σ₀)*x*y + (R + 1)*y^2) = ((2K/σ₀)*x - (R + 1)*y)^2 ≥ 0`!
      have hpos : 0 < R + 1 := by linarith
      have hR_sq' : (R + 1) * (R - 1) = (2 * K / σ₀) ^ 2 := by
        have h1 : (R + 1) * (R - 1) = 4 * K ^ 2 / σ₀ ^ 2 := by nlinarith [hR_sq]
        have h2 : (2 * K / σ₀) ^ 2 = 4 * K ^ 2 / σ₀ ^ 2 := by ring
        linarith
      have hid : (R + 1) * ((R - 1) * x ^ 2 - 2 * (2 * K / σ₀) * x * y + (R + 1) * y ^ 2) =
          ((2 * K / σ₀) * x - (R + 1) * y) ^ 2 := by
        calc
          (R + 1) * ((R - 1) * x ^ 2 - 2 * (2 * K / σ₀) * x * y + (R + 1) * y ^ 2)
              = ((R + 1) * (R - 1)) * x ^ 2 - 2 * (2 * K / σ₀) * (R + 1) * x * y +
                (R + 1) ^ 2 * y ^ 2 := by ring
          _ = (2 * K / σ₀) ^ 2 * x ^ 2 - 2 * (2 * K / σ₀) * (R + 1) * x * y +
                (R + 1) ^ 2 * y ^ 2 := by rw [hR_sq']
          _ = ((2 * K / σ₀) * x - (R + 1) * y) ^ 2 := by ring
      have hnonneg : 0 ≤ (R - 1) * x ^ 2 - 2 * (2 * K / σ₀) * x * y + (R + 1) * y ^ 2 := by
        have hmul : 0 ≤ (R + 1) * ((R - 1) * x ^ 2 - 2 * (2 * K / σ₀) * x * y + (R + 1) * y ^ 2) := by
          rw [hid]; exact sq_nonneg _
        exact nonneg_of_mul_nonneg_right hmul hpos
      linarith
    have hdiv := div_le_div_of_nonneg_right hscale (by positivity : (0 : ℝ) ≤ 2 * K ^ 2)
    have hL : (2 * (2 * K / σ₀) * (x * y) + 2 * x ^ 2) / (2 * K ^ 2) =
        2 * (1 / (K * σ₀)) * (x * y) + (1 / K ^ 2) * x ^ 2 := by
      field_simp [hK.ne', hσ₀.ne']
    have hR' : ((1 + R) * (x ^ 2 + y ^ 2)) / (2 * K ^ 2) =
        (1 / (2 * K ^ 2)) * (1 + R) * (x ^ 2 + y ^ 2) := by ring
    linarith
  have hsplit := (current_sq_split_local hP z).1
  rw [hdecomp]
  calc
    |2 * metricPair grid r (C p) + metricPair grid r (C r)|
        ≤ |2 * metricPair grid r (C p)| + |metricPair grid r (C r)| := abs_add_le _ _
    _ = 2 * |metricPair grid r (C p)| + |metricPair grid r (C r)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * ((C₀ / (K * σ₀)) * (currentSize grid r * currentSize grid p)) +
        (C₀ / K ^ 2) * currentSize grid r ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
    _ = C₀ * (2 * (1 / (K * σ₀)) * (currentSize grid r * currentSize grid p) +
        (1 / K ^ 2) * currentSize grid r ^ 2) := by ring
    _ ≤ C₀ * ((1 / (2 * K ^ 2)) * (1 + Real.sqrt (1 + 4 * K ^ 2 / σ₀ ^ 2)) *
        (currentSize grid r ^ 2 + currentSize grid p ^ 2)) :=
      mul_le_mul_of_nonneg_left hquad hC₀
    _ = (C₀ / (2 * K ^ 2)) * (1 + Real.sqrt (1 + 4 * K ^ 2 / σ₀ ^ 2)) *
        currentSize grid z ^ 2 := by
      rw [← hsplit]; ring

/-- **H6 (Three-band far-block `K⁻²` certificate, §8)**:
Decomposing `z = u + n + r` (`u ∈ V_{≤ K/2}`, `n ∈ V_{(K/2, K]}`, `r ∈ V_{> K}`) with
current orthogonality `‖J z‖² = ‖J u‖² + ‖J n‖² + ‖J r‖²`, order-zero cap `C₀`, and a
verified far-block cap `B_far` (`K² |⟨r, C u⟩| ≤ B_far ‖J r‖ ‖J u‖`) gives the clean
inverse-square bound `|Q(z) - Q(u + n)| ≤ (3 C₀ + B_far) ‖J z‖² / K²` without global
second differences. -/
theorem far_block_k_inv_sq_tail {grid : Grid Site} {k : Site → ℝ} {guide : Triple}
    {K C₀ B_far : ℝ} (hK : 0 < K) (hC₀ : 0 ≤ C₀) (hBfar : 0 ≤ B_far)
    {C : ExactSector grid →ₗ[ℝ] ExactSector grid}
    (hC : RepresentsGuideForm grid k guide C)
    (hZero : ∀ v : ExactSector grid, nativeSize grid (C v) ≤ C₀ * nativeSize grid v)
    (u n r : ExactSector grid)
    (hn : nativeSize grid n ≤ 2 * currentSize grid n / K)
    (hr : nativeSize grid r ≤ currentSize grid r / K)
    (hfar : K ^ 2 * |metricPair grid r (C u)| ≤ B_far * currentSize grid r * currentSize grid u)
    (horth : currentSize grid (u + n + r) ^ 2 =
      currentSize grid u ^ 2 + currentSize grid n ^ 2 + currentSize grid r ^ 2) :
    |nativeGuideRate grid k guide (u + n + r) - nativeGuideRate grid k guide (u + n)| ≤
      (3 * C₀ + B_far) * currentSize grid (u + n + r) ^ 2 / K ^ 2 := by
  have hdecomp : nativeGuideRate grid k guide (u + n + r) - nativeGuideRate grid k guide (u + n) =
      2 * metricPair grid r (C u) + 2 * metricPair grid r (C n) + metricPair grid r (C r) := by
    rw [← nativeGuideForm_eq_rate, ← nativeGuideForm_eq_rate]
    have hsym : ∀ a b : ExactSector grid,
        nativeGuideForm grid k guide a b = nativeGuideForm grid k guide b a := by
      intro a b; rw [nativeGuideForm_apply, nativeGuideForm_apply, add_comm]
    simp only [map_add, LinearMap.add_apply]
    rw [hsym u r, hsym n r, hC r u, hC r n, hC r r]
    ring
  have hru : |metricPair grid r (C u)| ≤
      B_far * (currentSize grid r * currentSize grid u) / K ^ 2 := by
    rw [le_div_iff₀ (by positivity : 0 < K ^ 2)]
    linarith
  have hrn : |metricPair grid r (C n)| ≤
      2 * C₀ * (currentSize grid r * currentSize grid n) / K ^ 2 := by
    calc
      |metricPair grid r (C n)|
          ≤ nativeSize grid r * nativeSize grid (C n) := abs_metricPair_le grid _ _
      _ ≤ (currentSize grid r / K) * (C₀ * (2 * currentSize grid n / K)) :=
        mul_le_mul hr ((hZero n).trans (mul_le_mul_of_nonneg_left hn hC₀))
          (nativeSize_nonneg grid _) (div_nonneg (nativeSize_nonneg grid _) hK.le)
      _ = 2 * C₀ * (currentSize grid r * currentSize grid n) / K ^ 2 := by ring
  have hrr : |metricPair grid r (C r)| ≤ C₀ * currentSize grid r ^ 2 / K ^ 2 := by
    calc
      |metricPair grid r (C r)|
          ≤ nativeSize grid r * nativeSize grid (C r) := abs_metricPair_le grid _ _
      _ ≤ (currentSize grid r / K) * (C₀ * (currentSize grid r / K)) :=
        mul_le_mul hr ((hZero r).trans (mul_le_mul_of_nonneg_left hr hC₀))
          (nativeSize_nonneg grid _) (div_nonneg (nativeSize_nonneg grid _) hK.le)
      _ = C₀ * currentSize grid r ^ 2 / K ^ 2 := by ring
  have ham_rn : 2 * (currentSize grid r * currentSize grid n) ≤
      currentSize grid r ^ 2 + currentSize grid n ^ 2 := by
    nlinarith [sq_nonneg (currentSize grid r - currentSize grid n)]
  have ham_ru : 2 * (currentSize grid r * currentSize grid u) ≤
      currentSize grid r ^ 2 + currentSize grid u ^ 2 := by
    nlinarith [sq_nonneg (currentSize grid r - currentSize grid u)]
  rw [hdecomp]
  calc
    |2 * metricPair grid r (C u) + 2 * metricPair grid r (C n) + metricPair grid r (C r)|
        ≤ |2 * metricPair grid r (C u) + 2 * metricPair grid r (C n)| + |metricPair grid r (C r)| :=
      abs_add_le _ _
    _ ≤ |2 * metricPair grid r (C u)| + |2 * metricPair grid r (C n)| + |metricPair grid r (C r)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = 2 * |metricPair grid r (C u)| + 2 * |metricPair grid r (C n)| + |metricPair grid r (C r)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * (B_far * (currentSize grid r * currentSize grid u) / K ^ 2) +
        2 * (2 * C₀ * (currentSize grid r * currentSize grid n) / K ^ 2) +
        C₀ * currentSize grid r ^ 2 / K ^ 2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hru (by norm_num))
        (mul_le_mul_of_nonneg_left hrn (by norm_num))) hrr
    _ = (B_far * (2 * (currentSize grid r * currentSize grid u)) +
        2 * C₀ * (2 * (currentSize grid r * currentSize grid n)) +
        C₀ * currentSize grid r ^ 2) / K ^ 2 := by ring
    _ ≤ (B_far * (currentSize grid r ^ 2 + currentSize grid u ^ 2) +
        2 * C₀ * (currentSize grid r ^ 2 + currentSize grid n ^ 2) +
        C₀ * currentSize grid r ^ 2) / K ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 := mul_le_mul_of_nonneg_left ham_ru hBfar
      have h2 := mul_le_mul_of_nonneg_left ham_rn (by positivity : 0 ≤ 2 * C₀)
      linarith
    _ ≤ (3 * C₀ + B_far) *
        (currentSize grid u ^ 2 + currentSize grid n ^ 2 + currentSize grid r ^ 2) / K ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hcu : 0 ≤ currentSize grid u ^ 2 := sq_nonneg _
      have hcn : 0 ≤ currentSize grid n ^ 2 := sq_nonneg _
      have hcr : 0 ≤ currentSize grid r ^ 2 := sq_nonneg _
      nlinarith
    _ = (3 * C₀ + B_far) * currentSize grid (u + n + r) ^ 2 / K ^ 2 := by rw [horth]

/-- **Counterexample H6 (Order-zero bound alone cannot yield `K⁻²`, §1)**:
On the 2-mode real inner product space `ℝ²` with low mode frequency `σ₁ = 1`, high mode
frequency `σ₂ = K > 1`, sharp projector `P_K(x, y) = (x, 0)`, and symmetric order-zero
operator `C(x, y) = (y, x)` (`‖C v‖ = ‖v‖`, so `C₀ = 1` uniformly in `K`), the state
`z = (1, 1 / K)` has current energy `‖Λ z‖² = 1² + (K · 1/K)² = 2`, while
`Q(z) - Q(P_K z) = 2 / K`, so `K² |Q(z) - Q(P_K z)| / ‖Λ z‖² = K → ∞`. -/
theorem counterexample_H6_order_zero_breaks_k_inv_sq (K : ℝ) (hK : 1 < K) :
    let Q : ℝ × ℝ → ℝ := fun z ↦ 2 * z.1 * z.2
    let PK : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, 0)
    let curSq : ℝ × ℝ → ℝ := fun z ↦ z.1 ^ 2 + (K * z.2) ^ 2
    let z : ℝ × ℝ := (1, 1 / K)
    curSq z = 2 ∧
    |Q z - Q (PK z)| = 2 / K ∧
    K ^ 2 * |Q z - Q (PK z)| / curSq z = K := by
  intro Q PK curSq z
  have hKpos : 0 < K := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [curSq, z]; field_simp [hKpos.ne']; ring
  · dsimp only [Q, PK, z]
    have hval : 2 * (1 : ℝ) * (1 / K) - 2 * 1 * 0 = 2 / K := by ring
    rw [hval, abs_of_pos (by positivity)]
  · dsimp only [Q, PK, curSq, z]
    have hval : 2 * (1 : ℝ) * (1 / K) - 2 * 1 * 0 = 2 / K := by ring
    rw [hval, abs_of_pos (by positivity)]
    field_simp [hKpos.ne']
    ring

end SpectralTiers

/-! ## Section 2: Scalable Inverse Reducers, Quadratic Radii Polynomials, & Obstructions (H7) -/

section ScalableInverse

/-- **H7 (Quadratic radii-polynomial contraction theorem)**:
On any Banach space `E`, if a quadratic map `f(c + e) = f(c) + A e + Q(e)` satisfies
`‖Y (f c)‖ ≤ β`, `‖I - Y A‖ ≤ Z₀`, `‖Y (Q(e₁) - Q(e₂))‖ ≤ Z₁ · max(‖e₁‖, ‖e₂‖) · ‖e₁ - e₂‖`,
and `‖Y (Q e)‖ ≤ (Z₁ / 2) ‖e‖²` with `p(ρ) := β - (1 - Z₀) ρ + (Z₁ / 2) ρ² ≤ 0` and
`γ := Z₀ + Z₁ ρ < 1`, then `T(x) = x - Y(f(x))` maps `closedBall c ρ` into itself and is a
`γ`-contraction there, giving a unique fixed point `x_*` with sharpened error
`‖x - x_*‖ ≤ ‖Y (f x)‖ / (1 - γ)`. -/
theorem quadratic_radii_polynomial_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (Y A : E →L[ℝ] E) (Q : E → E) (c : E)
    {ρ β Z₀ Z₁ : ℝ} (hρ : 0 < ρ) (hZ₀ : 0 ≤ Z₀) (hZ₁ : 0 ≤ Z₁)
    (hγ : Z₀ + Z₁ * ρ < 1)
    (hp : β - (1 - Z₀) * ρ + (Z₁ / 2) * ρ ^ 2 ≤ 0)
    (hdecomp : ∀ e : E, f (c + e) = f c + A e + Q e)
    (hres : ‖Y (f c)‖ ≤ β)
    (hlin : ∀ e : E, ‖e - Y (A e)‖ ≤ Z₀ * ‖e‖)
    (hquad_self : ∀ e : E, ‖Y (Q e)‖ ≤ (Z₁ / 2) * ‖e‖ ^ 2)
    (hquad_lip : ∀ e₁ e₂ : E, ‖e₁‖ ≤ ρ → ‖e₂‖ ≤ ρ →
      ‖Y (Q e₁) - Y (Q e₂)‖ ≤ Z₁ * ρ * ‖e₁ - e₂‖) :
    let T : E → E := fun x ↦ x - Y (f x)
    (∃! xStar, xStar ∈ closedBall c ρ ∧ T xStar = xStar) ∧
    (∀ x xStar, x ∈ closedBall c ρ → xStar ∈ closedBall c ρ → T xStar = xStar →
      ‖x - xStar‖ ≤ ‖Y (f x)‖ / (1 - (Z₀ + Z₁ * ρ))) := by
  intro T
  set γ := Z₀ + Z₁ * ρ
  have hγ₀ : 0 ≤ γ := by positivity
  have hmaps : MapsTo T (closedBall c ρ) (closedBall c ρ) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    set e := x - c
    have hx_eq : x = c + e := by simp [e]
    have hsplit : T x - c = -Y (f c) + (e - Y (A e)) - Y (Q e) := by
      dsimp only [T]
      conv_lhs => rw [hx_eq, hdecomp e]
      simp only [map_add]
      abel
    calc
      ‖T x - c‖ = ‖-Y (f c) + (e - Y (A e)) - Y (Q e)‖ := by rw [hsplit]
      _ ≤ ‖-Y (f c) + (e - Y (A e))‖ + ‖Y (Q e)‖ := norm_sub_le _ _
      _ ≤ ‖-Y (f c)‖ + ‖e - Y (A e)‖ + ‖Y (Q e)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖Y (f c)‖ + ‖e - Y (A e)‖ + ‖Y (Q e)‖ := by rw [norm_neg]
      _ ≤ β + Z₀ * ‖e‖ + (Z₁ / 2) * ‖e‖ ^ 2 :=
        add_le_add (add_le_add hres (hlin e)) (hquad_self e)
      _ ≤ β + Z₀ * ρ + (Z₁ / 2) * ρ ^ 2 := by
        have h1 : Z₀ * ‖e‖ ≤ Z₀ * ρ := mul_le_mul_of_nonneg_left hx hZ₀
        have h2 : (Z₁ / 2) * ‖e‖ ^ 2 ≤ (Z₁ / 2) * ρ ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg e]) hx) (by positivity)
        linarith
      _ ≤ ρ := by linarith
  have hlip : ∀ x ∈ closedBall c ρ, ∀ y ∈ closedBall c ρ, ‖T x - T y‖ ≤ γ * ‖x - y‖ := by
    intro x hx y hy
    rw [mem_closedBall, dist_eq_norm] at hx hy
    set e₁ := x - c
    set e₂ := y - c
    have hx_eq : x = c + e₁ := by simp [e₁]
    have hy_eq : y = c + e₂ := by simp [e₂]
    have hdiff : T x - T y = ((e₁ - e₂) - Y (A (e₁ - e₂))) - (Y (Q e₁) - Y (Q e₂)) := by
      dsimp only [T]
      conv_lhs => rw [hx_eq, hy_eq, hdecomp e₁, hdecomp e₂]
      simp only [map_add, map_sub]
      abel
    have he_sub : e₁ - e₂ = x - y := by simp [e₁, e₂]
    calc
      ‖T x - T y‖
          = ‖((e₁ - e₂) - Y (A (e₁ - e₂))) - (Y (Q e₁) - Y (Q e₂))‖ := by rw [hdiff]
      _ ≤ ‖(e₁ - e₂) - Y (A (e₁ - e₂))‖ + ‖Y (Q e₁) - Y (Q e₂)‖ := norm_sub_le _ _
      _ ≤ Z₀ * ‖e₁ - e₂‖ + Z₁ * ρ * ‖e₁ - e₂‖ :=
        add_le_add (hlin (e₁ - e₂)) (hquad_lip e₁ e₂ hx hy)
      _ = γ * ‖x - y‖ := by rw [he_sub]; ring
  let S : Set E := closedBall c ρ
  have hS_closed : IsClosed S := isClosed_closedBall
  have hS_complete : IsComplete S := hS_closed.isComplete
  let Knn : NNReal := ⟨γ, hγ₀⟩
  have hKlt : Knn < 1 := by exact_mod_cast hγ
  let fSub : S → S := fun x ↦ ⟨T x.1, hmaps x.2⟩
  have hcontract : ContractingWith Knn fSub := by
    refine ⟨hKlt, ?_⟩
    intro x y
    change edist (T x.1) (T y.1) ≤ (Knn : ENNReal) * edist x.1 y.1
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hle := hlip x.1 x.2 y.1 y.2
    have hKnn_eq : (Knn : ENNReal) = ENNReal.ofReal γ := (ENNReal.ofReal_coe_nnreal).symm
    rw [hKnn_eq, ← ENNReal.ofReal_mul hγ₀]
    exact ENNReal.ofReal_le_ofReal hle
  haveI : CompleteSpace S := hS_complete.completeSpace_coe
  haveI : Nonempty S := ⟨⟨c, mem_closedBall_self hρ.le⟩⟩
  let fp := ContractingWith.fixedPoint fSub hcontract
  have hfp_eq : T fp.1 = fp.1 := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hcontract)
  constructor
  · refine ⟨fp.1, ⟨fp.2, hfp_eq⟩, ?_⟩
    intro y ⟨hy_ball, hy_fix⟩
    have hy_sub : Function.IsFixedPt fSub ⟨y, hy_ball⟩ := Subtype.ext hy_fix
    exact congrArg Subtype.val (hcontract.fixedPoint_unique hy_sub)
  · intro x xStar hx hxStar hfix
    have htri : ‖x - xStar‖ ≤ ‖Y (f x)‖ + γ * ‖x - xStar‖ := by
      have hsplit : x - xStar = Y (f x) + (T x - T xStar) := by
        rw [hfix]; dsimp only [T]; abel
      calc
        ‖x - xStar‖ = ‖Y (f x) + (T x - T xStar)‖ := by rw [hsplit]
        _ ≤ ‖Y (f x)‖ + ‖T x - T xStar‖ := norm_add_le _ _
        _ ≤ ‖Y (f x)‖ + γ * ‖x - xStar‖ := add_le_add le_rfl (hlip x hx xStar hxStar)
    have h1mg : 0 < 1 - γ := by linarith
    rw [le_div_iff₀ h1mg]
    linarith

/-- **H7 (Stabilized-skew Woodbury inverse bound, Proposition 3)**:
On real inner product spaces `V` and `W` (core space of dimension `r`), let `D = A + U ∘ U^*`
satisfy complement coercivity `⟨v, D v⟩ ≥ α ‖v‖²` (`α > 0`), let `V₀ : W →L[ℝ] V` satisfy
`‖U - D ∘ V₀‖ ≤ ε`, let `H₀ = I - U^* ∘ V₀`, and let `R : W →L[ℝ] W` satisfy
`‖I - R ∘ H₀‖ + ‖R‖ * ‖U‖ * (ε / α) ≤ q < 1` (with `‖U^*‖ ≤ ‖U‖`).
Then `A` satisfies the exact a priori lower bound `‖v‖ ≤ μ_A ‖A v‖` for all `v : V`, with
`μ_A = (1 + (‖V₀‖ + ε / α) * (‖R‖ / (1 - q)) * ‖U‖) / α`!
In finite dimensions, injectivity implies `A` is invertible with `‖A⁻¹‖ ≤ μ_A`. -/
theorem woodbury_inverse_norm_bound
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : V →L[ℝ] V) (U : W →L[ℝ] V) (Ustar : V →L[ℝ] W)
    (V₀ : W →L[ℝ] V) (R : W →L[ℝ] W)
    {α ε q : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) (hq : q < 1)
    -- Complement coercivity: ⟨v, (A + U U^*) v⟩ ≥ α ‖v‖²
    (hcoerc : ∀ v : V, α * ‖v‖ ^ 2 ≤ inner ℝ v (A v + U (Ustar v)))
    -- Adjoint norm bound ‖U^*‖ ≤ ‖U‖ (exact when Ustar = U†)
    (hUstar : ∀ v : V, ‖Ustar v‖ ≤ ‖U‖ * ‖v‖)
    -- Stabilized solve residual ‖U w - (A + U U^*) (V₀ w)‖ ≤ ε ‖w‖
    (hres : ∀ w : W, ‖U w - (A (V₀ w) + U (Ustar (V₀ w)))‖ ≤ ε * ‖w‖)
    -- Small Schur core defect ‖w - R (w - U^* (V₀ w))‖ + ‖R‖ * ‖U‖ * (ε / α) * ‖w‖ ≤ q ‖w‖
    (hcore : ∀ w : W, ‖w - R (w - Ustar (V₀ w))‖ + ‖R‖ * ‖U‖ * (ε / α) * ‖w‖ ≤ q * ‖w‖) :
    ∀ v : V,
      ‖v‖ ≤ ((1 + (‖V₀‖ + ε / α) * (‖R‖ / (1 - q)) * ‖U‖) / α) * ‖A v‖ := by
  intro v
  set D : V →L[ℝ] V := A + U.comp Ustar
  -- Step 1: Coercivity gives ‖x‖ ≤ (1 / α) ‖D x‖ for all x : V.
  have hD_lb : ∀ x : V, α * ‖x‖ ≤ ‖D x‖ := by
    intro x
    by_cases hx : ‖x‖ = 0
    · rw [hx, mul_zero]; exact norm_nonneg _
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have h1 : α * ‖x‖ ^ 2 ≤ ‖x‖ * ‖D x‖ :=
        (hcoerc x).trans (real_inner_le_norm x (D x))
      nlinarith
  have hD_inv : ∀ x : V, ‖x‖ ≤ ‖D x‖ / α := fun x ↦ (le_div_iff₀ hα).mpr (by linarith [hD_lb x])
  -- Step 2: Set w = U^* v and decompose D (v - V₀ w) = A v + (U w - D (V₀ w)).
  set w : W := Ustar v
  have hdiff_D : D (v - V₀ w) = A v + (U w - D (V₀ w)) := by
    simp only [D, ContinuousLinearMap.comp_apply, map_sub, add_apply]
    abel
  have hdiff_norm : ‖v - V₀ w‖ ≤ (‖A v‖ + ε * ‖w‖) / α := by
    calc
      ‖v - V₀ w‖ ≤ ‖D (v - V₀ w)‖ / α := hD_inv (v - V₀ w)
      _ = ‖A v + (U w - D (V₀ w))‖ / α := by rw [hdiff_D]
      _ ≤ (‖A v‖ + ‖U w - D (V₀ w)‖) / α := div_le_div_of_nonneg_right (norm_add_le _ _) hα.le
      _ ≤ (‖A v‖ + ε * ‖w‖) / α :=
        div_le_div_of_nonneg_right (add_le_add le_rfl (hres w)) hα.le
  -- Step 3: Bound ‖w‖ using w - U^* V₀ w = U^* (v - V₀ w) and the small core inverse R.
  have hHw : w - Ustar (V₀ w) = Ustar (v - V₀ w) := by simp [w, map_sub]
  have hRw : ‖R (w - Ustar (V₀ w))‖ ≤ ‖R‖ * ‖U‖ * ((‖A v‖ + ε * ‖w‖) / α) := by
    calc
      ‖R (w - Ustar (V₀ w))‖ ≤ ‖R‖ * ‖w - Ustar (V₀ w)‖ := R.le_opNorm _
      _ = ‖R‖ * ‖Ustar (v - V₀ w)‖ := by rw [hHw]
      _ ≤ ‖R‖ * (‖U‖ * ‖v - V₀ w‖) :=
        mul_le_mul_of_nonneg_left (hUstar (v - V₀ w)) (norm_nonneg R)
      _ ≤ ‖R‖ * (‖U‖ * ((‖A v‖ + ε * ‖w‖) / α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg U))
          (norm_nonneg R)
      _ = ‖R‖ * ‖U‖ * ((‖A v‖ + ε * ‖w‖) / α) := by ring
  have hw_tri : ‖w‖ ≤ ‖w - R (w - Ustar (V₀ w))‖ + ‖R (w - Ustar (V₀ w))‖ := by
    have : w = (w - R (w - Ustar (V₀ w))) + R (w - Ustar (V₀ w)) := by abel
    conv_lhs => rw [this]
    exact norm_add_le _ _
  have h1mq : 0 < 1 - q := by linarith
  have hw_bound : ‖w‖ ≤ (‖R‖ / (1 - q)) * ‖U‖ * (‖A v‖ / α) := by
    have hsplit : ‖R‖ * ‖U‖ * ((‖A v‖ + ε * ‖w‖) / α) =
        ‖R‖ * ‖U‖ * (‖A v‖ / α) + ‖R‖ * ‖U‖ * (ε / α) * ‖w‖ := by ring
    have hcomb : (1 - q) * ‖w‖ ≤ ‖R‖ * ‖U‖ * (‖A v‖ / α) := by
      linarith [hw_tri, hRw, hcore w, hsplit]
    have hdiv : ‖w‖ ≤ ‖R‖ * ‖U‖ * (‖A v‖ / α) / (1 - q) :=
      (le_div_iff₀ h1mq).mpr (by linarith)
    calc
      ‖w‖ ≤ ‖R‖ * ‖U‖ * (‖A v‖ / α) / (1 - q) := hdiv
      _ = (‖R‖ / (1 - q)) * ‖U‖ * (‖A v‖ / α) := by ring
  -- Step 4: Recombine v = (v - V₀ w) + V₀ w.
  have hv_tri : ‖v‖ ≤ ‖v - V₀ w‖ + ‖V₀ w‖ := by
    have : v = (v - V₀ w) + V₀ w := by abel
    conv_lhs => rw [this]
    exact norm_add_le _ _
  have hV0w : ‖V₀ w‖ ≤ ‖V₀‖ * ‖w‖ := V₀.le_opNorm w
  have hv_mid : ‖v‖ ≤ ‖A v‖ / α + (‖V₀‖ + ε / α) * ‖w‖ := by
    have : (‖A v‖ + ε * ‖w‖) / α = ‖A v‖ / α + (ε / α) * ‖w‖ := by ring
    linarith [hv_tri, hdiff_norm, hV0w, this]
  have hfac_nonneg : 0 ≤ ‖V₀‖ + ε / α := by positivity
  calc
    ‖v‖ ≤ ‖A v‖ / α + (‖V₀‖ + ε / α) * ‖w‖ := hv_mid
    _ ≤ ‖A v‖ / α + (‖V₀‖ + ε / α) * ((‖R‖ / (1 - q)) * ‖U‖ * (‖A v‖ / α)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hw_bound hfac_nonneg)
    _ = ((1 + (‖V₀‖ + ε / α) * (‖R‖ / (1 - q)) * ‖U‖) / α) * ‖A v‖ := by ring

/-- **H7 (Exact 2×2 block-splitting contraction criterion, §5.1)**:
For nonnegative block defect norms `d_FF, d_FT, d_TF, d_TT ≥ 0`, there exists a positive
product-norm weight `w > 0` such that `d_FF + w * d_FT < 1` and `d_TF / w + d_TT < 1`
if and only if `d_FF < 1`, `d_TT < 1`, and `d_FT * d_TF < (1 - d_FF) * (1 - d_TT)`. -/
theorem block_split_contraction_iff {d_FF d_FT d_TF d_TT : ℝ}
    (_hFF : 0 ≤ d_FF) (hFT : 0 ≤ d_FT) (hTF : 0 ≤ d_TF) (_hTT : 0 ≤ d_TT) :
    (∃ w : ℝ, 0 < w ∧ d_FF + w * d_FT < 1 ∧ d_TF / w + d_TT < 1) ↔
      (d_FF < 1 ∧ d_TT < 1 ∧ d_FT * d_TF < (1 - d_FF) * (1 - d_TT)) := by
  constructor
  · rintro ⟨w, hw, h1, h2⟩
    have h1' : d_FF < 1 := by nlinarith
    have h2' : d_TT < 1 := by
      have : 0 ≤ d_TF / w := div_nonneg hTF hw.le
      linarith
    have hm1 : w * d_FT < 1 - d_FF := by linarith
    have hm2 : d_TF < (1 - d_TT) * w := by
      have : d_TF / w < 1 - d_TT := by linarith
      exact (div_lt_iff₀ hw).mp this
    have hprod : (w * d_FT) * d_TF < (1 - d_FF) * ((1 - d_TT) * w) := by
      by_cases hFT0 : d_FT = 0
      · rw [hFT0, mul_zero, zero_mul]
        have : 0 < 1 - d_FF := by linarith
        have : 0 < 1 - d_TT := by linarith
        positivity
      · have hFT_pos : 0 < d_FT := lt_of_le_of_ne hFT (Ne.symm hFT0)
        have h1_pos : 0 < 1 - d_FF := by linarith
        have hwFT_pos : 0 < w * d_FT := mul_pos hw hFT_pos
        calc
          (w * d_FT) * d_TF < (w * d_FT) * ((1 - d_TT) * w) :=
            mul_lt_mul_of_pos_left hm2 hwFT_pos
          _ ≤ (1 - d_FF) * ((1 - d_TT) * w) := by
            have : 0 ≤ (1 - d_TT) * w := mul_nonneg (by linarith) hw.le
            exact mul_le_mul_of_nonneg_right hm1.le this
    have hfinal : d_FT * d_TF < (1 - d_FF) * (1 - d_TT) := by nlinarith
    exact ⟨h1', h2', hfinal⟩
  · rintro ⟨h1, h2, hprod⟩
    have hm1 : 0 < 1 - d_FF := by linarith
    have hm2 : 0 < 1 - d_TT := by linarith
    by_cases hFT0 : d_FT = 0
    · refine ⟨d_TF / (1 - d_TT) + 1, by positivity, ?_, ?_⟩
      · rw [hFT0, mul_zero, add_zero]; exact h1
      · have hw_gt : d_TF / (1 - d_TT) < d_TF / (1 - d_TT) + 1 := by linarith
        have hpos : 0 < d_TF / (1 - d_TT) + 1 := by positivity
        rw [← lt_sub_iff_add_lt, div_lt_iff₀ hpos]
        have : d_TF = (1 - d_TT) * (d_TF / (1 - d_TT)) := by field_simp [hm2.ne']
        nlinarith
    · have hFT_pos : 0 < d_FT := lt_of_le_of_ne hFT (Ne.symm hFT0)
      -- Pick the midpoint between the lower bound d_TF / (1 - d_TT) and upper bound (1 - d_FF) / d_FT.
      let lo := d_TF / (1 - d_TT)
      let hi := (1 - d_FF) / d_FT
      have hlo_lt_hi : lo < hi := by
        dsimp only [lo, hi]
        rw [div_lt_div_iff₀ hm2 hFT_pos]
        linarith
      let w := (lo + hi) / 2
      have hw_pos : 0 < w := by
        have hlo_nonneg : 0 ≤ lo := div_nonneg hTF hm2.le
        have hhi_pos : 0 < hi := div_pos hm1 hFT_pos
        dsimp only [w]; linarith
      have hw_gt_lo : lo < w := by dsimp only [w]; linarith
      have hw_lt_hi : w < hi := by dsimp only [w]; linarith
      refine ⟨w, hw_pos, ?_, ?_⟩
      · have : w * d_FT < 1 - d_FF := (lt_div_iff₀ hFT_pos).mp hw_lt_hi
        linarith
      · have : d_TF < (1 - d_TT) * w := by
          have := (div_lt_iff₀ hm2).mp hw_gt_lo
          linarith
        have : d_TF / w < 1 - d_TT := (div_lt_iff₀ hw_pos).mpr this
        linarith

/-- **H7 (Ambient quotient invertibility, §2.2)**:
If `A : E →ₗ[ℝ] E` has the Hall ambient structure `A v - v ∈ V` for all `v : E`
(e.g. `A = I - t R` with `range R ⊆ V`), then `A` preserves `V`, every ambient solution of
`A v = y` with `y ∈ V` automatically lies in `V`, and any ambient lower bound
`‖v‖ ≤ μ ‖A v‖` transfers identically to `V` without requiring approximate inverses to
preserve `V`. -/
theorem ambient_quotient_inverse_bound
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) (A : E →ₗ[ℝ] E)
    (hquot : ∀ v : E, A v - v ∈ V)
    {μ : ℝ} (hbound : ∀ v : E, ‖v‖ ≤ μ * ‖A v‖) :
    (∀ v ∈ V, A v ∈ V) ∧
    (∀ v : E, A v ∈ V → v ∈ V) ∧
    (∀ v ∈ V, ‖v‖ ≤ μ * ‖A v‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have h1 : A v - v + v ∈ V := V.add_mem (hquot v) hv
    simpa only [sub_add_cancel] using h1
  · intro v hAv
    have h1 : A v - (A v - v) ∈ V := V.sub_mem hAv (hquot v)
    simpa only [sub_sub_cancel] using h1
  · intro v _
    exact hbound v

/-- **H7 (Guide-resolvent exact-branch perturbation bound, Eq. 10.1)**:
For a skew-adjoint linear guide `L` (so `‖(I - (h/2) L)⁻¹‖ ≤ 1` and the Cayley transform is
unitary), an inexact midpoint step `b - a - h (L m + Q(m)) = d` compared against an exact
step `b_* - a_* - h (L m_* + Q(m_*)) = 0` with `‖a - a_*‖ ≤ ρ_in` and nonlinear Lipschitz
factor `(h/2) * ‖Q(m) - Q(m_*)‖ ≤ c * ‖m - m_*‖` (`c < 1`) satisfies
`‖b - b_*‖ ≤ ((1 + c) * ρ_in + ‖d‖) / (1 - c)` with **zero dependence on `‖L‖`**! -/
theorem guide_resolvent_perturbation_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →ₗ[ℝ] E) (hskew : ∀ x : E, inner ℝ x (L x) = 0)
    (a b aStar bStar qm qmStar d : E) {h c ρ_in : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hstep_hat : b - a = h • (L ((1 / 2 : ℝ) • (a + b)) + qm) + d)
    (hstep_star : bStar - aStar = h • (L ((1 / 2 : ℝ) • (aStar + bStar)) + qmStar))
    (ha_err : ‖a - aStar‖ ≤ ρ_in)
    (hQ_lip : ‖h • (qm - qmStar)‖ ≤ 2 * c * ‖((1 / 2 : ℝ) • (a + b)) - ((1 / 2 : ℝ) • (aStar + bStar))‖) :
    ‖b - bStar‖ ≤ ((1 + c) * ρ_in + ‖d‖) / (1 - c) := by
  set eb := b - bStar
  set ea := a - aStar
  set em := (1 / 2 : ℝ) • (ea + eb)
  have hem_eq : ((1 / 2 : ℝ) • (a + b)) - ((1 / 2 : ℝ) • (aStar + bStar)) = em := by
    dsimp only [em, ea, eb]; module
  -- Subtract the two midpoint equations:
  -- eb - ea - (h/2) L(ea + eb) = h (qm - qmStar) + d
  have hsub : eb - ea - h • L em = h • (qm - qmStar) + d := by
    have h1 : (b - a) - (bStar - aStar) = eb - ea := by dsimp only [eb, ea]; abel
    have h2 : L ((1 / 2 : ℝ) • (a + b)) - L ((1 / 2 : ℝ) • (aStar + bStar)) = L em := by
      rw [← map_sub, hem_eq]
    rw [← h1, hstep_hat, hstep_star]
    have h3 : h • (L ((1 / 2 : ℝ) • (a + b)) + qm) + d -
        h • (L ((1 / 2 : ℝ) • (aStar + bStar)) + qmStar) - h • L em =
        h • (qm - qmStar) + d := by
      rw [← h2]
      simp only [smul_add, smul_sub]
      module
    exact h3
  -- Direct skew pairing with `em = (ea + eb)/2` cancels `L em` and leaves `(‖eb‖² - ‖ea‖²)/2`.
  -- Factoring `‖eb‖² - ‖ea‖² = (‖eb‖ - ‖ea‖)(‖eb‖ + ‖ea‖)` against `2 ‖em‖ ≤ ‖ea‖ + ‖eb‖`
  -- recovers `(1 - c) ‖eb‖ ≤ (1 + c) ‖ea‖ + ‖d‖` without explicit Cayley inversion.
  have hinner_em : inner ℝ em (eb - ea - h • L em) = (‖eb‖ ^ 2 - ‖ea‖ ^ 2) / 2 := by
    rw [inner_sub_right, inner_smul_right, hskew em, mul_zero, sub_zero]
    dsimp only [em]
    rw [inner_smul_left]
    simp only [conj_trivial, inner_add_left, inner_sub_right, real_inner_comm ea eb,
      real_inner_self_eq_norm_sq]
    ring
  have hsum_ineq : (‖eb‖ ^ 2 - ‖ea‖ ^ 2) / 2 ≤
      ((‖ea‖ + ‖eb‖) / 2) * (c * (‖ea‖ + ‖eb‖) + ‖d‖) := by
    have hem_le : ‖em‖ ≤ (‖ea‖ + ‖eb‖) / 2 := by
      dsimp only [em]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have := norm_add_le ea eb
      linarith
    have hrhs_le : ‖h • (qm - qmStar) + d‖ ≤ c * (‖ea‖ + ‖eb‖) + ‖d‖ := by
      calc
        ‖h • (qm - qmStar) + d‖ ≤ ‖h • (qm - qmStar)‖ + ‖d‖ := norm_add_le _ _
        _ ≤ 2 * c * ‖em‖ + ‖d‖ := by rw [← hem_eq]; exact add_le_add hQ_lip le_rfl
        _ ≤ 2 * c * ((‖ea‖ + ‖eb‖) / 2) + ‖d‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hem_le (by positivity)) le_rfl
        _ = c * (‖ea‖ + ‖eb‖) + ‖d‖ := by ring
    calc
      (‖eb‖ ^ 2 - ‖ea‖ ^ 2) / 2 = inner ℝ em (eb - ea - h • L em) := hinner_em.symm
      _ = inner ℝ em (h • (qm - qmStar) + d) := by rw [hsub]
      _ ≤ ‖em‖ * ‖h • (qm - qmStar) + d‖ := real_inner_le_norm _ _
      _ ≤ ((‖ea‖ + ‖eb‖) / 2) * (c * (‖ea‖ + ‖eb‖) + ‖d‖) :=
        mul_le_mul hem_le hrhs_le (norm_nonneg _) (by positivity)
  have h1mc : 0 < 1 - c := by linarith
  by_cases hzero : ‖ea‖ + ‖eb‖ = 0
  · have heb0 : ‖eb‖ = 0 := by linarith [norm_nonneg ea, norm_nonneg eb]
    have hρ0 : 0 ≤ ρ_in := (norm_nonneg ea).trans ha_err
    rw [heb0]
    exact div_nonneg (by positivity) h1mc.le
  · have hsum_pos : 0 < ‖ea‖ + ‖eb‖ :=
      lt_of_le_of_ne (add_nonneg (norm_nonneg ea) (norm_nonneg eb)) (Ne.symm hzero)
    have hlin : ‖eb‖ - ‖ea‖ ≤ c * (‖ea‖ + ‖eb‖) + ‖d‖ := by
      nlinarith [hsum_ineq]
    rw [le_div_iff₀ h1mc]
    have h1 : (1 - c) * ‖eb‖ ≤ (1 + c) * ‖ea‖ + ‖d‖ := by linarith
    have h2 : (1 + c) * ‖ea‖ ≤ (1 + c) * ρ_in :=
      mul_le_mul_of_nonneg_left ha_err (by linarith)
    linarith

/-- **Counterexample H7a (Staggered whistler blind modes, §5)**:
The exact native staggered whistler frequency magnitude
`|ω(ν)| = |k̄| σ(ν) |∏ cos(θ_i/2)| |∑ g_i sin(θ_i)/Δ_i|` vanishes identically both:
1. on every discrete transverse mode `∑ g_i sin(θ_i)/Δ_i = 0` (regardless of how large `σ(ν)` is), and
2. on every even-grid Nyquist plane where some `θ_i = π` (so `cos(θ_i/2) = 0`),
so `(I - t L_{g, k̄})⁻¹` equals the identity `I` on the entire blind set and supplies zero high-frequency
smoothing. -/
theorem counterexample_H7a_whistler_blind_modes (kbar σ Δ₁ Δ₂ Δ₃ : ℝ)
    (g₁ g₂ g₃ θ₁ θ₂ θ₃ : ℝ) :
    let ω : ℝ := |kbar| * σ * |Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2) * Real.cos (θ₃ / 2)| *
      |g₁ * Real.sin θ₁ / Δ₁ + g₂ * Real.sin θ₂ / Δ₂ + g₃ * Real.sin θ₃ / Δ₃|
    -- Transverse zero-frequency cone:
    (g₁ * Real.sin θ₁ / Δ₁ + g₂ * Real.sin θ₂ / Δ₂ + g₃ * Real.sin θ₃ / Δ₃ = 0 → ω = 0) ∧
    -- Even-grid Nyquist plane (θ₁ = π):
    (θ₁ = Real.pi → ω = 0) ∧
    -- Even-grid Nyquist plane (θ₂ = π):
    (θ₂ = Real.pi → ω = 0) := by
  intro ω
  refine ⟨?_, ?_, ?_⟩
  · intro htrans; dsimp only [ω]; rw [htrans, abs_zero, mul_zero]
  · intro hpi; dsimp only [ω]; rw [hpi, Real.cos_pi_div_two, zero_mul, zero_mul, abs_zero, mul_zero, zero_mul]
  · intro hpi; dsimp only [ω]; rw [hpi, Real.cos_pi_div_two, mul_zero, zero_mul, abs_zero, mul_zero, zero_mul]

/-- **Counterexample H7b (Off-diagonal coupling `d_FT d_TF = 1` breaks block-diagonal splitting)**:
Even with exact block inverses on both core and tail (`d_FF = 0`, `d_TT = 0`), coupling
`d_FT = 1, d_TF = 1` fails `block_split_contraction_iff`, witnessed by `A = [[1, 1], [1, 1]]`
and `Y = I` where `I - Y A` has `d_FF = d_TT = 0`, `d_FT = d_TF = 1`, yet `A (1, -1) = (0, 0)`. -/
theorem counterexample_H7b_block_coupling_breaks_splitting :
    (¬ ∃ w : ℝ, 0 < w ∧ (0 : ℝ) + w * 1 < 1 ∧ (1 : ℝ) / w + 0 < 1) ∧
    let A : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, p.1 + p.2)
    A (1, -1) = (0, 0) ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [block_split_contraction_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · norm_num

/-- **Counterexample H7c (Extensive negative inertia under domain tiling, Prop. 4)**:
If a single-cell symmetric block `S₀ : V₀ →ₗ[ℝ] V₀` has a vector `v₀` with strictly negative
Rayleigh quotient `⟨v₀, S₀ v₀⟩ < 0`, then on the `m`-fold direct sum `Fin m → V₀` with
block-diagonal operator `(S_m v) i = S₀ (v i)`, the `m`-dimensional subspace spanned by the
`m` single-copy embeddings `e_k(v₀)` satisfies `∑_i ⟨w i, S₀ (w i)⟩ < 0` for every nonzero
combination `w = ∑_k c_k e_k(v₀)` (`c ≠ 0`), obstructing any `m`-independent fixed-rank deflation. -/
theorem counterexample_H7c_extensive_negative_inertia
    {V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    (S₀ : V₀ →ₗ[ℝ] V₀) (v₀ : V₀) (hneg : inner ℝ v₀ (S₀ v₀) < 0)
    (m : ℕ) (c : Fin m → ℝ) (hc : c ≠ 0) :
    let w : Fin m → V₀ := fun i ↦ c i • v₀
    (∑ i : Fin m, inner ℝ (w i) (S₀ (w i))) < 0 := by
  intro w
  have hterm : ∀ i : Fin m, inner ℝ (w i) (S₀ (w i)) = (c i) ^ 2 * inner ℝ v₀ (S₀ v₀) := by
    intro i
    dsimp only [w]
    rw [map_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hex : ∃ i : Fin m, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hsum_pos : 0 < ∑ i : Fin m, (c i) ^ 2 := by
    have hle : (c i₀) ^ 2 ≤ ∑ i : Fin m, (c i) ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ i₀)
    have hpos : 0 < (c i₀) ^ 2 := sq_pos_of_ne_zero hi₀
    linarith
  exact mul_neg_of_pos_of_neg hsum_pos hneg

end ScalableInverse

end Mhd.HallScalableCertificates
