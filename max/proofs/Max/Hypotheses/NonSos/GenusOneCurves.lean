import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Genus-1 Affine Curves: Non-SOS Obstructions and Adaptive Quadratic Multipliers

Mechanizes smooth genus-1 affine curve positivity obstructions and repairs
:
1. Smooth quartic `E(x, y) = y^2 - ((x - 3)^2 - 1) * ((x - 3)^2 - 4)`:
   left unbounded-branch counterexample `(0, √40)`, smoothness Bezout identity,
   and degree-4 certificates `(C1)` and `(C2)`.
2. Noncompact cubic `D(x, y) = y^2 - x^3 + x`: all-degree non-SOS theorem `(C3)`
   for every `x + c`, repaired in degree 3 by `(1 + x^2)` in `(C4)`–`(C6)`.
3. Uniform adaptive quadratic multiplier `h_t = x^2 - t^2 x + t^4 > 0` certifying
   `x + t^2 + t^3 > 0` on `y^2 - x^3 - t^6 = 0` for all `t > 0` over any ordered field.
-/

namespace Max.Hypotheses.NonSos.GenusOneCurves

set_option autoImplicit false

/-- Smooth genus-1 affine quartic curve `E(x, y) = y^2 - ((x - 3)^2 - 1) * ((x - 3)^2 - 4)`.
Its real locus consists of a bounded oval on `x ∈ [2, 4]` together with two unbounded
branches on `x ≤ 1` and `x ≥ 5`. -/
def ellipticE (x y : ℝ) : ℝ :=
  y ^ 2 - ((x - 3) ^ 2 - 1) * ((x - 3) ^ 2 - 4)

/-- H2a (Counterexample on the full affine real locus): the claim `E(x, y) = 0 → 1 ≤ x`
is FALSE on the full affine zero locus because `(0, √40)` lies on the left unbounded branch
`x ≤ 1` (outside the bounded oval `x ∈ [2, 4]`). -/
theorem ellipticE_not_implies_x_ge_one :
    ∃ x y : ℝ, ellipticE x y = 0 ∧ x < 1 := by
  refine ⟨0, Real.sqrt 40, ?_, by norm_num⟩
  unfold ellipticE
  have hsq : Real.sqrt 40 ^ 2 = 40 := Real.sq_sqrt (by norm_num)
  linarith

/-- H2a (Smoothness Bezout identity): `E`, `E_t`, and `E_y` generate the unit ideal (`= 72`),
so the real curve `E(x, y) = 0` has no singular points. -/
theorem ellipticE_smoothness_bezout (x y : ℝ) :
    let t := x - 3
    let Et := -4 * t ^ 3 + 10 * t
    let Ey := 2 * y
    (20 * t ^ 2 - 18) * ellipticE x y + (17 * t - 5 * t ^ 3) * Et +
      (9 - 10 * t ^ 2) * y * Ey = 72 := by
  dsimp only [ellipticE]
  ring

/-- H2a (Positive degree-4 certificate C1): `E(x, y) = 0 → (x - 3)^2 + y^2 ≥ 1`. -/
theorem ellipticE_cert_C1 (x y : ℝ) :
    3 * ((x - 3) ^ 2 + y ^ 2 - 1) =
      ((x - 3) ^ 2 - 1) ^ 2 + 2 * y ^ 2 + ellipticE x y := by
  unfold ellipticE
  ring

theorem ellipticE_implies_C1 {x y : ℝ} (hE : ellipticE x y = 0) :
    1 ≤ (x - 3) ^ 2 + y ^ 2 := by
  have h := ellipticE_cert_C1 x y
  rw [hE, add_zero] at h
  nlinarith [sq_nonneg ((x - 3) ^ 2 - 1), sq_nonneg y]

/-- H2a (Positive degree-4 certificate C2): `E(x, y) = 0 → y^4 - y^2 + 3 * (x - 3)^2 ≥ 2`. -/
theorem ellipticE_cert_C2 (x y : ℝ) :
    y ^ 4 - y ^ 2 + 3 * (x - 3) ^ 2 - 2 =
      ((x - 3) ^ 2 - 1) ^ 2 + (y ^ 2 - 1) ^ 2 + ellipticE x y := by
  unfold ellipticE
  ring

/-- Noncompact smooth genus-1 curve `D(x, y) = y^2 - x^3 + x`. -/
def genusOneD (x y : ℝ) : ℝ :=
  y ^ 2 - x ^ 3 + x

/-- On the real curve `y^2 = x^3 - x`, we always have `-1 ≤ x` (hence `x + 2 ≥ 1 > 0`). -/
theorem genusOneD_implies_x_ge_neg_one {x y : ℝ} (hD : genusOneD x y = 0) :
    -1 ≤ x := by
  have h : x ^ 3 - x = y ^ 2 := by unfold genusOneD at hD; linarith
  have hnn : 0 ≤ x * (x - 1) * (x + 1) := by nlinarith [sq_nonneg y]
  by_contra hlt
  push Not at hlt
  have hneg : x * (x - 1) * (x + 1) < 0 := by
    have h1 : x < 0 := by linarith
    have h2 : x - 1 < 0 := by linarith
    have h3 : x + 1 < 0 := by linarith
    have h12 : 0 < x * (x - 1) := mul_pos_of_neg_of_neg h1 h2
    exact mul_neg_of_pos_of_neg h12 h3
  linarith

private lemma sos_poly_natDegree_even_and_lc_pos (ps : List (Polynomial ℝ))
    (hne : (ps.map (fun p => p ^ 2)).sum ≠ 0) :
    Even ((ps.map (fun p => p ^ 2)).sum).natDegree ∧
      0 < ((ps.map (fun p => p ^ 2)).sum).leadingCoeff := by
  induction ps with
  | nil => simp at hne
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons] at hne ⊢
    by_cases hp : p = 0
    · subst hp
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add] at hne ⊢
      exact ih hne
    · by_cases hps : (ps.map (fun q => q ^ 2)).sum = 0
      · rw [hps, add_zero]
        refine ⟨?_, ?_⟩
        · rw [Polynomial.natDegree_pow]; exact ⟨p.natDegree, by ring⟩
        · rw [sq, Polynomial.leadingCoeff_mul]
          exact mul_self_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
      · obtain ⟨heven_rest, hlc_rest⟩ := ih hps
        have heven_p : Even (p ^ 2).natDegree := by
          rw [Polynomial.natDegree_pow]; exact ⟨p.natDegree, by ring⟩
        have hlc_p : 0 < (p ^ 2).leadingCoeff := by
          rw [sq, Polynomial.leadingCoeff_mul]
          exact mul_self_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
        rcases lt_trichotomy (p ^ 2).natDegree ((ps.map (fun q => q ^ 2)).sum).natDegree with
          hlt | heq | hgt
        · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
              Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt)]
          exact ⟨heven_rest, hlc_rest⟩
        · have hsum_pos : 0 < (p ^ 2).leadingCoeff + ((ps.map (fun q => q ^ 2)).sum).leadingCoeff :=
            add_pos hlc_p hlc_rest
          have hcoeff_top :
              (p ^ 2 + (ps.map (fun q => q ^ 2)).sum).coeff (p ^ 2).natDegree =
                (p ^ 2).leadingCoeff + ((ps.map (fun q => q ^ 2)).sum).leadingCoeff := by
            rw [Polynomial.coeff_add, Polynomial.coeff_natDegree, heq, Polynomial.coeff_natDegree]
          have hnat_le :
              (p ^ 2 + (ps.map (fun q => q ^ 2)).sum).natDegree ≤ (p ^ 2).natDegree := by
            calc (p ^ 2 + (ps.map (fun q => q ^ 2)).sum).natDegree
                ≤ max (p ^ 2).natDegree ((ps.map (fun q => q ^ 2)).sum).natDegree :=
                  Polynomial.natDegree_add_le _ _
              _ = (p ^ 2).natDegree := by rw [heq, max_self]
          have hnat_ge :
              (p ^ 2).natDegree ≤ (p ^ 2 + (ps.map (fun q => q ^ 2)).sum).natDegree :=
            Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact ne_of_gt hsum_pos)
          have hnat_eq : (p ^ 2 + (ps.map (fun q => q ^ 2)).sum).natDegree = (p ^ 2).natDegree :=
            le_antisymm hnat_le hnat_ge
          refine ⟨by rw [hnat_eq]; exact heven_p, ?_⟩
          rw [Polynomial.leadingCoeff, hnat_eq, hcoeff_top]
          exact hsum_pos
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hgt,
              Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hgt)]
          exact ⟨heven_p, hlc_p⟩

/-- H2b (All-degree non-SOS theorem C3): on the noncompact smooth genus-1 curve
`y^2 = x^3 - x`, NO polynomial `x + c` (including boundary-zero `x + 1` and strictly
positive `x + 2 ≥ 1`) is a sum of squares of ANY degree in `ℝ[x, y] / (y^2 - x^3 + x)`. -/
theorem genusOneD_not_sos_any_degree (c : ℝ) (as bs : List (Polynomial ℝ)) :
    Polynomial.X + Polynomial.C c ≠
      (as.map (fun p => p ^ 2)).sum +
        (Polynomial.X ^ 3 - Polynomial.X) * (bs.map (fun q => q ^ 2)).sum := by
  intro heq
  let S := (as.map (fun p => p ^ 2)).sum
  let T := (bs.map (fun q => q ^ 2)).sum
  let g : Polynomial ℝ := Polynomial.X ^ 3 - Polynomial.X
  have hg_deg : g.natDegree = 3 := by
    have hlt : (-Polynomial.X : Polynomial ℝ).natDegree < (Polynomial.X ^ 3 : Polynomial ℝ).natDegree := by
      simp
    have hsub : g = Polynomial.X ^ 3 + (-Polynomial.X) := by simp [g, sub_eq_add_neg]
    rw [hsub, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
    simp
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hg_deg
    omega
  have hlhs_deg : (Polynomial.X + Polynomial.C c).natDegree = 1 := by
    have hlt : (Polynomial.C c).natDegree < (Polynomial.X : Polynomial ℝ).natDegree := by simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X]
  have hrhs_deg : (S + g * T).natDegree = 1 := by
    simpa [S, T, g] using (congrArg Polynomial.natDegree heq).symm.trans hlhs_deg
  by_cases hS : S = 0
  · by_cases hT : T = 0
    · rw [hS, hT, mul_zero, add_zero, Polynomial.natDegree_zero] at hrhs_deg
      omega
    · rw [hS, zero_add, Polynomial.natDegree_mul hg_ne hT, hg_deg] at hrhs_deg
      omega
  · obtain ⟨⟨kS, hkS⟩, _⟩ := sos_poly_natDegree_even_and_lc_pos as hS
    change S.natDegree = kS + kS at hkS
    by_cases hT : T = 0
    · rw [hT, mul_zero, add_zero] at hrhs_deg
      omega
    · obtain ⟨⟨kT, hkT⟩, _⟩ := sos_poly_natDegree_even_and_lc_pos bs hT
      change T.natDegree = kT + kT at hkT
      have hgT_deg : (g * T).natDegree = 3 + (kT + kT) := by
        rw [Polynomial.natDegree_mul hg_ne hT, hg_deg, hkT]
      rcases lt_or_gt_of_ne (show S.natDegree ≠ (g * T).natDegree by omega) with hlt | hgt
      · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hgT_deg] at hrhs_deg
        omega
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hgt] at hrhs_deg
        omega

/-- H2b (Positive degree-3 SOS-denominator repair C4): `(1 + x^2) * (x + 1)` IS SOS mod `D`. -/
theorem genusOneD_repair_C4 (x y : ℝ) :
    (1 + x ^ 2) * (x + 1) = y ^ 2 + (x + 1) ^ 2 - genusOneD x y := by
  unfold genusOneD
  ring

/-- H2b (Positive degree-3 SOS-denominator repair C5): `(1 + x^2) * (x + 2)` IS SOS mod `D`. -/
theorem genusOneD_repair_C5 (x y : ℝ) :
    (1 + x ^ 2) * (x + 2) = y ^ 2 + (x + 1) ^ 2 + 1 + x ^ 2 - genusOneD x y := by
  unfold genusOneD
  ring

/-- H2b (Projective homogenization C6): clears the point at infinity via `Z`. -/
theorem genusOneD_projective_C6 (X Y Z : ℝ) :
    (X ^ 2 + Z ^ 2) * Z * (X + Z) =
      (Y * Z) ^ 2 + (Z * (X + Z)) ^ 2 - Z * (Y ^ 2 * Z - X ^ 3 + X * Z ^ 2) := by
  ring

/-- **Uniform Adaptive Quadratic Multiplier Identity on `D_t = y^2 - x^3 - t^6`:**
For every `t ≠ 0`, `h_t = x^2 - t^2 x + t^4` is strictly positive everywhere and
satisfies the exact algebraic identity `h_t f_t = y^2 + t^3 h_t - D_t`. -/
theorem genus1_adaptive_multiplier_identity
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y t : K) (ht : t ≠ 0) :
    let h := x ^ 2 - t ^ 2 * x + t ^ 4
    let f := x + t ^ 2 + t ^ 3
    let D := y ^ 2 - x ^ 3 - t ^ 6
    0 < h ∧ h * f = y ^ 2 + t ^ 3 * h - D := by
  refine ⟨?_, by ring⟩
  have h4 : 4 * (x ^ 2 - t ^ 2 * x + t ^ 4) = (2 * x - t ^ 2) ^ 2 + 3 * t ^ 4 := by ring
  have ht4 : 0 < t ^ 4 := by
    have : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [this]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 ht)
  have hsq : 0 ≤ (2 * x - t ^ 2) ^ 2 := sq_nonneg _
  linarith

/-- **Strict Positivity Corollary on `D_t = 0` for `t > 0`:**
For every `t > 0` and every point `(x, y)` on `y^2 - x^3 - t^6 = 0`, the adaptive
multiplier identity implies `0 < x + t^2 + t^3`. (Note `t > 0` is essential: at
`t = -1, x = -1, y = 0`, `D = 0` and `h = 3 > 0` while `f = -1 < 0`.) -/
theorem genus1_adaptive_multiplier_pos_on_curve
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y t : K) (ht : 0 < t) (hcurve : y ^ 2 - x ^ 3 - t ^ 6 = 0) :
    0 < x + t ^ 2 + t ^ 3 := by
  have ⟨hh, hid⟩ := genus1_adaptive_multiplier_identity x y t (ne_of_gt ht)
  rw [hcurve, sub_zero] at hid
  have ht3 : 0 < t ^ 3 := pow_pos ht 3
  have hrhs : 0 < y ^ 2 + t ^ 3 * (x ^ 2 - t ^ 2 * x + t ^ 4) := by
    have hy : 0 ≤ y ^ 2 := sq_nonneg y
    have hprod : 0 < t ^ 3 * (x ^ 2 - t ^ 2 * x + t ^ 4) := mul_pos ht3 hh
    linarith
  have hmul : 0 < (x ^ 2 - t ^ 2 * x + t ^ 4) * (x + t ^ 2 + t ^ 3) := by
    rw [hid]
    exact hrhs
  exact pos_of_mul_pos_right hmul (le_of_lt hh)

end Max.Hypotheses.NonSos.GenusOneCurves
