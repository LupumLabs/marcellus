import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conducting-Box Coercivity (`585/64` Unconditional FTC, Conditional `9617/1000` Quarter-Circle),
# 4-Sign Majority Cubic Cap, Uniform Star-Mean Contraction vs Fixed-Tie Counterexample, and Fast-Step Helmholtz Matching

Mechanizes three theorem families with zero `sorry` and standard axioms only:

1. **Conducting-Box Reflection Symmetry, Unconditional Bilinear `585/64` FTC Floor, Conditional
   Quarter-Circle `(135 π + 45 √2 - 180) / 32` Floor, and 4-Sign Majority Cubic Cap**:
   - Exact 1D reflection identities (`boxPhi (1 - t) (1 - F) i = boxPhi t F i.rev`,
     `boxPsi (1 - t) w j = boxPsi t w j.rev`, derivative sign flips) and 4-sign `ℓ¹` norm
     invariance of the full 36-entry conducting-box tensor `boxTensor` under coordinate reflection.
   - Direct 36-entry midpoint pairing (`s_Φ = (-1, 1, 1, -1)`, `f = (-1, 1, -1)`) proving
     `(5/4)(|w'(y)| w(z) + w(y) |w'(z)|) ≤ R` for every mask (no symmetry assumed).
   - Direct `intervalIntegral` / FTC proof (`conducting_box_bilinear_ftc_floor_585_64`) using a
     globally `C¹` piecewise-polynomial antiderivative `H(w)` that EVERY `C¹` unit-integral mask
     with `w(0) = w(1) = 0`, `0 ≤ w ≤ M`, `w(t_*) = M > 1` obeys
     `R ≥ (65/48) M^3 / (M - 1) ≥ 585/64 = 9.140625` (zero symmetry or monotonicity assumed).
   - Exact closed-form quarter-circle 2-term Cauchy-Schwarz integral bound
     (`conducting_box_quarter_circle_cs_floor`) and conditional `R`-bound corollary
     (`conducting_box_quarter_circle_implies_R_bound`): conditional on a positive integrable slope
     profile `S` satisfying `S(x) y + x S(y) ≤ 1` on `(0, 1)` and the ramp-integral hypothesis
     `∫_0^(π/2) (...) ≤ 4 R (M - 1) / (5 M^3)` for `M > 1` (not derived here from an admissible
     mask, unlike the unconditional `585/64` FTC theorem), the symmetrized quarter-circle integral
     is at least `π/2 + √2 / 6 - 2/3` and yields `R ≥ (135 π + 45 √2 - 180) / 32 > 9617 / 1000`.
   - Direct 36-entry 4-sign corner-majority pairing (`conducting_box_four_sign_majority_cubic_bound`)
     proving `R ≥ (7/4) M^3 + (1/2) M^2 + (1/4) M - 1/2 + (1/2)(M - 1) x (1 - x)` (strictly
     sharpening `2 M^3` for every `M ∈ (1, 2)` and `x ∈ [0, 1]`), and tightened sublevel box
     `12548/10000 < M < 17306/10000`, `L < 6694/1000` at `R ≤ 10499/1000`.
2. **Uniform-Mesh Volume-Weighted Star-Mean Exact Contraction (`C_R ≤ 1`) vs Fixed Coherent
   Largest-Cell Counterexample (`C_R^2 > 4/3`) & Octree Fortin Budget**:
   - Exact discrete `L²` contraction (`uniform_star_mean_l2_contraction`) and continuum `C¹`
     zero-boundary contraction (`uniform_star_mean_h1_contraction_exact`:
     `∑ (u_{j+1} - u_j)^2 ≤ ∫_0^N (v')^2` for every `N ≥ 2` and every `C¹` function `v` on `[0, N]`
     with `v(0) = v(N) = 0`, proved via FTC integration by parts and exact partition-of-unity
     Cauchy-Schwarz).
   - Exact glued continuous piecewise-quadratic zero-boundary `N = 40` witness
     (`fixed_lex_plus_refutes_four_thirds_exact`) refuting `C_R^2 ≤ 4/3` even for a fixed,
     translation-coherent lexicographic largest-cell rule (`u_i = m_i` on every interior node,
     zero alternation), proving cell means, cellwise derivatives, continuity on `[0, 40]`,
     and exact energy ratio `321469 / 240540 > 4/3`.
   - Exact Fortin acceptance polynomial `r + √(536 a^2 + 67 (1 + r)^2) ≤ 150 ↔ 536 a^2 ≤ 22433 - 434 r - 66 r^2`
     and margins `217` (at `140`) and `2917` (at `150`) at `(r, a) = (10, 4)`.
3. **2T Plasma Fast-Step Helmholtz Kernel, Exact-Base Radii Contraction, & Slow-Matching Degeneracy**:
   - Exact `C¹` whole-line piecewise-exponential solution solving `Q - ℓ^2 Q'' = q_L` on `x < 0`
     and `Q - ℓ^2 Q'' = q_R` on `x > 0` (`Q(0) = (q_L + q_R)/2`, `Q'(0) = (q_R - q_L)/(2 ℓ)`,
     `det !![1, -1; 1, 1] = 2`, one-sided pointwise deviation bounds
     `|Q x - q_L| ≤ |q_R - q_L| / 2` on `x ≤ 0` and `|Q x - q_R| ≤ |q_R - q_L| / 2` on `x ≥ 0`
     with both one-sided trace errors at `x = 0` equal to `|q_R - q_L| / 2`, and exact
     finite-window `L¹` and `L²` integrals).
   - Unconditional exact-base radii contraction (`two_temp_exact_base_radii_contraction`) proving
     both `Y + (Z_1 - 1) r + Z_2 r^2 < 0` and `Z_1 + 2 Z_2 r < 1`.
   - Exact 3-term integral bracket on `Real.log (9 / 7)` certifying the slow trace-matching
     degeneracy `∃ A_crit ∈ (15/4, 19/5), A_crit * K - log (9/7) = 0` at a strictly positive,
     sonically separated, ion-entropy-admissible jump (`s = 3/2, u_L = 9/10, u_R = 7/10`).
-/

namespace Mhd.Frontiers.BoxCoercivityStarContractionFastStep

open scoped BigOperators
open Matrix

/-! ## Section 1: Conducting-Box Reflection, Bilinear `585/64`, Quarter-Circle, & 4-Sign Cap -/

/-- Normal 1D conducting-box basis vector `Φ(t, F)`. -/
noncomputable def boxPhi (t F : ℝ) : Fin 4 → ℝ :=
  ![(-2 * t + t ^ 2 + F) / 4, (4 - t ^ 2 - 3 * F) / 4,
    (2 * t - t ^ 2 + 3 * F) / 4, (t ^ 2 - F) / 4]

/-- Derivative `Φ'(t, w)` of `Φ(t, F(t))` where `F' = w`. -/
noncomputable def boxPhiDeriv (t w : ℝ) : Fin 4 → ℝ :=
  ![(-2 + 2 * t + w) / 4, (-2 * t - 3 * w) / 4,
    (2 - 2 * t + 3 * w) / 4, (2 * t - w) / 4]

/-- Tangential 1D conducting-box basis vector `Ψ(t, w)`. -/
noncomputable def boxPsi (t w : ℝ) : Fin 3 → ℝ :=
  ![(2 - 2 * t - w) / 4, (2 + 2 * w) / 4, (2 * t - w) / 4]

/-- Derivative `Ψ'(dw)` of `Ψ(t, w(t))` where `w' = dw`. -/
noncomputable def boxPsiDeriv (dw : ℝ) : Fin 3 → ℝ :=
  ![(-2 - dw) / 4, (2 * dw) / 4, (2 - dw) / 4]

/-- Full 36-entry conducting-box tensor `A + sy B + sz C` on `Fin 4 × Fin 3 × Fin 3`. -/
noncomputable def boxTensor (sy sz x y z Fx wx wy wz dwy dwz : ℝ) (p : Fin 4 × Fin 3 × Fin 3) : ℝ :=
  boxPhiDeriv x wx p.1 * boxPsi y wy p.2.1 * boxPsi z wz p.2.2 +
    sy * (boxPhi x Fx p.1 * boxPsiDeriv dwy p.2.1 * boxPsi z wz p.2.2) +
    sz * (boxPhi x Fx p.1 * boxPsi y wy p.2.1 * boxPsiDeriv dwz p.2.2)

/-- Exact 1D reflection identities for `Φ, Φ', Ψ, Ψ'` under `t ↦ 1 - t, F ↦ 1 - F, dw ↦ -dw`. -/
theorem conducting_box_reflection_identities (t F w dw : ℝ) :
    (∀ i : Fin 4, boxPhi (1 - t) (1 - F) i = boxPhi t F i.rev) ∧
    (∀ i : Fin 4, boxPhiDeriv (1 - t) w i = -boxPhiDeriv t w i.rev) ∧
    (∀ j : Fin 3, boxPsi (1 - t) w j = boxPsi t w j.rev) ∧
    (∀ j : Fin 3, boxPsiDeriv (-dw) j = -boxPsiDeriv dw j.rev) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [boxPhi, Fin.rev] <;> ring
  · intro i; fin_cases i <;> simp [boxPhiDeriv, Fin.rev] <;> ring
  · intro j; fin_cases j <;> simp [boxPsi, Fin.rev] <;> ring
  · intro j; fin_cases j <;> simp [boxPsiDeriv, Fin.rev] <;> ring

/-- Exact 36-entry `ℓ¹` reflection invariance under `x ↦ 1 - x` (`(sy, sz) ↦ (-sy, -sz)`),
`y ↦ 1 - y` (`(sy, sz) ↦ (-sy, sz)`), and `z ↦ 1 - z` (`(sy, sz) ↦ (sy, -sz)`). -/
theorem conducting_box_tensor_l1_reflections
    (sy sz x y z Fx wx wy wz dwy dwz : ℝ) :
    (∑ p : Fin 4 × Fin 3 × Fin 3,
        |boxTensor sy sz (1 - x) y z (1 - Fx) wx wy wz dwy dwz p| =
      ∑ p : Fin 4 × Fin 3 × Fin 3,
        |boxTensor (-sy) (-sz) x y z Fx wx wy wz dwy dwz p|) ∧
    (∑ p : Fin 4 × Fin 3 × Fin 3,
        |boxTensor sy sz x (1 - y) z Fx wx wy wz (-dwy) dwz p| =
      ∑ p : Fin 4 × Fin 3 × Fin 3,
        |boxTensor (-sy) sz x y z Fx wx wy wz dwy dwz p|) ∧
    (∑ p : Fin 4 × Fin 3 × Fin 3,
        |boxTensor sy sz x y (1 - z) Fx wx wy wz dwy (-dwz) p| =
      ∑ p : Fin 4 × Fin 3 × Fin 3,
        |boxTensor sy (-sz) x y z Fx wx wy wz dwy dwz p|) := by
  have h_refl := conducting_box_reflection_identities
  refine ⟨?_, ?_, ?_⟩
  · let e : (Fin 4 × Fin 3 × Fin 3) ≃ (Fin 4 × Fin 3 × Fin 3) :=
      Equiv.prodCongr (Fin.revPerm) (Equiv.refl _)
    refine Fintype.sum_equiv e _ _ fun p => ?_
    change |boxTensor sy sz (1 - x) y z (1 - Fx) wx wy wz dwy dwz p| =
      |boxTensor (-sy) (-sz) x y z Fx wx wy wz dwy dwz (p.1.rev, p.2.1, p.2.2)|
    have h1 := (h_refl x Fx wx 0).1 p.1
    have h2 := (h_refl x Fx wx 0).2.1 p.1
    dsimp [boxTensor]
    rw [h1, h2]
    have hneg :
        -(boxPhiDeriv x wx p.1.rev * boxPsi y wy p.2.1 * boxPsi z wz p.2.2 +
          -sy * (boxPhi x Fx p.1.rev * boxPsiDeriv dwy p.2.1 * boxPsi z wz p.2.2) +
          -sz * (boxPhi x Fx p.1.rev * boxPsi y wy p.2.1 * boxPsiDeriv dwz p.2.2)) =
        -boxPhiDeriv x wx p.1.rev * boxPsi y wy p.2.1 * boxPsi z wz p.2.2 +
          sy * (boxPhi x Fx p.1.rev * boxPsiDeriv dwy p.2.1 * boxPsi z wz p.2.2) +
          sz * (boxPhi x Fx p.1.rev * boxPsi y wy p.2.1 * boxPsiDeriv dwz p.2.2) := by ring
    rw [← hneg, abs_neg]
  · let e : (Fin 4 × Fin 3 × Fin 3) ≃ (Fin 4 × Fin 3 × Fin 3) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr Fin.revPerm (Equiv.refl _))
    refine Fintype.sum_equiv e _ _ fun p => ?_
    change |boxTensor sy sz x (1 - y) z Fx wx wy wz (-dwy) dwz p| =
      |boxTensor (-sy) sz x y z Fx wx wy wz dwy dwz (p.1, p.2.1.rev, p.2.2)|
    have h3 := (h_refl y 0 wy dwy).2.2.1 p.2.1
    have h4 := (h_refl y 0 wy dwy).2.2.2 p.2.1
    dsimp [boxTensor]
    rw [h3, h4]
    congr 1; ring
  · let e : (Fin 4 × Fin 3 × Fin 3) ≃ (Fin 4 × Fin 3 × Fin 3) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) Fin.revPerm)
    refine Fintype.sum_equiv e _ _ fun p => ?_
    change |boxTensor sy sz x y (1 - z) Fx wx wy wz dwy (-dwz) p| =
      |boxTensor sy (-sz) x y z Fx wx wy wz dwy dwz (p.1, p.2.1, p.2.2.rev)|
    have h3 := (h_refl z 0 wz dwz).2.2.1 p.2.2
    have h4 := (h_refl z 0 wz dwz).2.2.2 p.2.2
    dsimp [boxTensor]
    rw [h3, h4]
    congr 1; ring

/-- Direct 36-entry midpoint bilinear lower bound (no symmetry assumed): pairing `boxTensor` at
`x = 1/2` with the unit `ℓ∞` tensor `s_Φ ⊗ f ⊗ f` (`s_Φ = (-1, 1, 1, -1)`, `f = (-1, 1, -1)`)
cancels `F(1/2)` and `w(1/2)` identically and proves
`(5/4)(|dwy| * wz + wy * |dwz|) ≤ R` whenever `wy, wz ≥ 0`. -/
theorem conducting_box_midpoint_bilinear_lower_bound
    (F_half w_half y z wy wz dwy dwz R : ℝ)
    (hwy : 0 ≤ wy) (hwz : 0 ≤ wz)
    (hR : ∀ sy : ℝ, sy = 1 ∨ sy = -1 → ∀ sz : ℝ, sz = 1 ∨ sz = -1 →
      ∑ p : Fin 4 × Fin 3 × Fin 3,
        |boxTensor sy sz ((1 : ℝ) / 2) y z F_half w_half wy wz dwy dwz p| ≤ R) :
    (5 : ℝ) / 4 * (|dwy| * wz + wy * |dwz|) ≤ R := by
  let sy : ℝ := if 0 ≤ dwy then 1 else -1
  let sz : ℝ := if 0 ≤ dwz then 1 else -1
  have hsy_mem : sy = 1 ∨ sy = -1 := by dsimp [sy]; split_ifs <;> simp
  have hsz_mem : sz = 1 ∨ sz = -1 := by dsimp [sz]; split_ifs <;> simp
  have hsy_mul : sy * dwy = |dwy| := by
    dsimp [sy]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hsz_mul : sz * dwz = |dwz| := by
    dsimp [sz]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  let sPhi : Fin 4 → ℝ := ![-1, 1, 1, -1]
  let f : Fin 3 → ℝ := ![-1, 1, -1]
  have h_pair_le :
      ∑ p : Fin 4 × Fin 3 × Fin 3,
          (sPhi p.1 * f p.2.1 * f p.2.2) *
            boxTensor sy sz ((1 : ℝ) / 2) y z F_half w_half wy wz dwy dwz p ≤
        ∑ p : Fin 4 × Fin 3 × Fin 3,
          |boxTensor sy sz ((1 : ℝ) / 2) y z F_half w_half wy wz dwy dwz p| := by
    refine Finset.sum_le_sum fun p _ => ?_
    have hs_abs : |sPhi p.1 * f p.2.1 * f p.2.2| = 1 := by
      rcases p with ⟨a, b, c⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [sPhi, f]
    calc (sPhi p.1 * f p.2.1 * f p.2.2) *
            boxTensor sy sz ((1 : ℝ) / 2) y z F_half w_half wy wz dwy dwz p
        ≤ |(sPhi p.1 * f p.2.1 * f p.2.2) *
            boxTensor sy sz ((1 : ℝ) / 2) y z F_half w_half wy wz dwy dwz p| := le_abs_self _
      _ = |sPhi p.1 * f p.2.1 * f p.2.2| *
            |boxTensor sy sz ((1 : ℝ) / 2) y z F_half w_half wy wz dwy dwz p| := abs_mul _ _
      _ = |boxTensor sy sz ((1 : ℝ) / 2) y z F_half w_half wy wz dwy dwz p| := by
            rw [hs_abs, one_mul]
  have h_eval :
      ∑ p : Fin 4 × Fin 3 × Fin 3,
          (sPhi p.1 * f p.2.1 * f p.2.2) *
            boxTensor sy sz ((1 : ℝ) / 2) y z F_half w_half wy wz dwy dwz p =
        (5 : ℝ) / 4 * (sy * dwy * wz + wy * (sz * dwz)) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three,
      boxTensor, boxPhi, boxPhiDeriv, boxPsi, boxPsiDeriv, sPhi, f,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h_le_R := hR sy hsy_mem sz hsz_mem
  have _ := hwy; have _ := hwz
  rw [h_eval, hsy_mul, hsz_mul] at h_pair_le
  linarith only [h_pair_le, h_le_R]

/-- Zero-computer elementary FTC coercivity theorem (`R ≥ (65/48) M^3 / (M - 1) ≥ 585/64`):
for EVERY `C¹` mask `w : ℝ → ℝ` on `[0, 1]` with `w(0) = w(1) = 0`, `0 ≤ w ≤ M`, `w(t_*) = M > 1`,
`∫_0^1 w = 1`, and the bilinear bound `(5/4)(|w'(y)| w(z) + w(y) |w'(z)|) ≤ R` (no symmetry or
monotonicity assumed), integrating the globally `C¹` antiderivative `H(w(t))` over `[0, t_*]` and
`[t_*, 1]` proves `(65/48) M^3 / (M - 1) ≤ R` and `585 / 64 ≤ R`. -/
theorem conducting_box_bilinear_ftc_floor_585_64
    (w w' : ℝ → ℝ) (M R tStar : ℝ)
    (hM : 1 < M) (hR : 0 < R)
    (ht0 : 0 ≤ tStar) (ht1 : tStar ≤ 1)
    (hw_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w (w' t) (Set.Icc (0 : ℝ) 1) t)
    (hw'_cont : ContinuousOn w' (Set.Icc (0 : ℝ) 1))
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hw_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ≤ M)
    (hw_max : w tStar = M)
    (hw_int : ∫ t in (0 : ℝ)..1, w t = 1)
    (h_bilin : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (5 : ℝ) / 4 * (|w' y| * w z + w y * |w' z|) ≤ R) :
    (65 : ℝ) / 48 * M ^ 3 / (M - 1) ≤ R ∧ (585 : ℝ) / 64 ≤ R := by
  have hM_pos : 0 < M := by linarith only [hM]
  -- Globally C¹ piecewise-polynomial antiderivative H(u) matching at u = M / 2
  let H_left : ℝ → ℝ := fun u => (5 * M / (4 * R)) * (M * u - u ^ 2 / 2)
  let H_right : ℝ → ℝ := fun u =>
    (5 / (4 * R)) * (3 * M ^ 3 / 8 + M * (u ^ 2 - M ^ 2 / 4) - (2 : ℝ) / 3 * (u ^ 3 - M ^ 3 / 8))
  let H : ℝ → ℝ := fun u => if u ≤ M / 2 then H_left u else H_right u
  let H' : ℝ → ℝ := fun u =>
    if u ≤ M / 2 then (5 * M / (4 * R)) * (M - u) else (5 / (2 * R)) * (M - u) * u
  have h_join : H_left (M / 2) = H_right (M / 2) := by
    dsimp [H_left, H_right]; field_simp [hR.ne']; ring
  have h_left_deriv : ∀ u, HasDerivAt H_left ((5 * M / (4 * R)) * (M - u)) u := by
    intro u
    have h1 : HasDerivAt (fun x => M * x - x ^ 2 / 2) (M * 1 - (2 * u ^ 1) / 2) u :=
      ((hasDerivAt_id u).const_mul M).sub ((hasDerivAt_pow 2 u).div_const 2)
    have h2 := h1.const_mul (5 * M / (4 * R))
    have hv : (5 * M / (4 * R)) * (M * 1 - (2 * u ^ 1) / 2) = (5 * M / (4 * R)) * (M - u) := by
      ring
    rwa [hv] at h2
  have h_right_deriv : ∀ u, HasDerivAt H_right ((5 / (2 * R)) * (M - u) * u) u := by
    intro u
    have h1 : HasDerivAt (fun x => M * (x ^ 2 - M ^ 2 / 4)) (M * (2 * u ^ 1 - 0)) u :=
      ((hasDerivAt_pow 2 u).sub (hasDerivAt_const u (M ^ 2 / 4))).const_mul M
    have h2 : HasDerivAt (fun x => (2 : ℝ) / 3 * (x ^ 3 - M ^ 3 / 8))
        ((2 : ℝ) / 3 * (3 * u ^ 2 - 0)) u :=
      ((hasDerivAt_pow 3 u).sub (hasDerivAt_const u (M ^ 3 / 8))).const_mul ((2 : ℝ) / 3)
    have h3 := ((hasDerivAt_const u (3 * M ^ 3 / 8)).add h1).sub h2
    have h4 := h3.const_mul (5 / (4 * R))
    have hv : (5 / (4 * R)) * (0 + M * (2 * u ^ 1 - 0) - (2 : ℝ) / 3 * (3 * u ^ 2 - 0)) =
        (5 / (2 * R)) * (M - u) * u := by field_simp [hR.ne']; ring
    rwa [hv] at h4
  have hH_deriv : ∀ u : ℝ, HasDerivAt H (H' u) u := by
    intro u
    rcases lt_trichotomy u (M / 2) with hlt | heq | hgt
    · have hev : H =ᶠ[nhds u] H_left := by
        filter_upwards [gt_mem_nhds hlt] with x hx
        simp [H, hx.le]
      have h_at : H' u = (5 * M / (4 * R)) * (M - u) := by simp [H', hlt.le]
      rw [h_at]
      exact (h_left_deriv u).congr_of_eventuallyEq hev
    · subst heq
      have hd_eq : (5 * M / (4 * R)) * (M - M / 2) = (5 / (2 * R)) * (M - M / 2) * (M / 2) := by
        field_simp [hR.ne']; ring
      have hL : HasDerivWithinAt H ((5 * M / (4 * R)) * (M - M / 2)) (Set.Iic (M / 2)) (M / 2) := by
        refine (h_left_deriv (M / 2)).hasDerivWithinAt.congr (fun x hx => ?_) (by simp [H])
        simp [H, Set.mem_Iic.mp hx]
      have hR_w : HasDerivWithinAt H ((5 * M / (4 * R)) * (M - M / 2)) (Set.Ici (M / 2)) (M / 2) := by
        rw [hd_eq]
        refine (h_right_deriv (M / 2)).hasDerivWithinAt.congr (fun x hx => ?_) ?_
        · by_cases hle : x ≤ M / 2
          · have hx_eq : x = M / 2 := le_antisymm hle (Set.mem_Ici.mp hx)
            subst hx_eq; simp [H, h_join]
          · simp [H, hle]
        · simp [H, h_join]
      have hunion := hL.union hR_w
      rw [Set.Iic_union_Ici] at hunion
      have h_at : H' (M / 2) = (5 * M / (4 * R)) * (M - M / 2) := by simp [H']
      rw [h_at]
      exact hasDerivWithinAt_univ.mp hunion
    · have hev : H =ᶠ[nhds u] H_right := by
        filter_upwards [lt_mem_nhds hgt] with x hx
        simp [H, not_le.mpr hx]
      have h_at : H' u = (5 / (2 * R)) * (M - u) * u := by simp [H', not_le.mpr hgt]
      rw [h_at]
      exact (h_right_deriv u).congr_of_eventuallyEq hev
  -- Pointwise bound `|H'(w t) * w' t| ≤ M - w t` on `[0, 1]`
  have h_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, |H' (w t) * w' t| ≤ M - w t := by
    intro t ht
    have hwt0 : 0 ≤ w t := hw_nn t ht
    have hwtM : w t ≤ M := hw_le t ht
    have hMu : 0 ≤ M - w t := by linarith only [hwtM]
    by_cases hle : w t ≤ M / 2
    · have h1 := h_bilin t ht tStar ⟨ht0, ht1⟩
      rw [hw_max] at h1
      have h_w'_le : (5 : ℝ) / 4 * |w' t| * M ≤ R := by
        have h_nn : 0 ≤ w t * |w' tStar| := mul_nonneg hwt0 (abs_nonneg _)
        nlinarith only [h1, h_nn]
      have h_eq : H' (w t) * w' t = (5 * M / (4 * R)) * (M - w t) * w' t := by simp [H', hle]
      rw [h_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 5 * M / (4 * R)),
        abs_of_nonneg hMu]
      have h_scaled : (5 * M / (4 * R)) * |w' t| ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity : 0 < 4 * R)]
        linarith only [h_w'_le]
      nlinarith only [h_scaled, hMu]
    · have h1 := h_bilin t ht t ht
      have h_ww'_le : (5 : ℝ) / 2 * (w t * |w' t|) ≤ R := by linarith only [h1]
      have h_eq : H' (w t) * w' t = (5 / (2 * R)) * (M - w t) * w t * w' t := by simp [H', hle]
      rw [h_eq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 5 / (2 * R)),
        abs_of_nonneg hMu, abs_of_nonneg hwt0]
      have h_scaled : (5 / (2 * R)) * (w t * |w' t|) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity : 0 < 2 * R)]
        linarith only [h_ww'_le]
      nlinarith only [h_scaled, hMu]
  -- Continuity of `(H ∘ w)` and `(H ∘ w)'` on `[0, 1]`
  have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (hw_deriv t ht).continuousWithinAt
  have hH_cont : Continuous H :=
    continuous_iff_continuousAt.mpr fun u => (hH_deriv u).continuousAt
  have hHw_cont : ContinuousOn (fun x => H (w x)) (Set.Icc (0 : ℝ) 1) :=
    hH_cont.comp_continuousOn hw_cont
  have hH'_cont : Continuous H' := by
    have h_eq_c : H' = fun u => (5 / (4 * R)) * (M - u) * max M (2 * u) := by
      ext u
      dsimp [H']
      by_cases hle : u ≤ M / 2
      · rw [if_pos hle, max_eq_left (by linarith only [hle])]
        field_simp [hR.ne']
      · rw [if_neg hle, max_eq_right (by linarith only [hle])]
        field_simp [hR.ne']; ring
    rw [h_eq_c]
    fun_prop
  have hcomp_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun x => H (w x)) (H' (w t) * w' t) t :=
    fun t ht => (hH_deriv (w t)).comp t
      ((hw_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hcomp_cont : ContinuousOn (fun t => H' (w t) * w' t) (Set.Icc (0 : ℝ) 1) :=
    (hH'_cont.comp_continuousOn hw_cont).mul hw'_cont
  -- FTC on `[0, tStar]` and `[tStar, 1]`
  have h_int_L : ∫ t in (0 : ℝ)..tStar, H' (w t) * w' t = H M := by
    have hsub : Set.uIcc (0 : ℝ) tStar ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht0]; exact Set.Icc_subset_Icc_right ht1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0
      (hHw_cont.mono (Set.Icc_subset_Icc_right ht1))
      (fun t ht => hcomp_deriv t ⟨ht.1, lt_of_lt_of_le ht.2 ht1⟩)
      ((hcomp_cont.mono hsub).intervalIntegrable)
    have hH0 : H (w 0) = 0 := by
      have h0le : (0 : ℝ) ≤ M / 2 := by linarith only [hM_pos]
      rw [hw0]; simp [H, H_left, h0le]
    rw [hw_max, hH0, sub_zero] at hftc
    exact hftc
  have h_int_R : ∫ t in tStar..1, H' (w t) * w' t = -H M := by
    have hsub : Set.uIcc tStar 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht1]; exact Set.Icc_subset_Icc_left ht0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht1
      (hHw_cont.mono (Set.Icc_subset_Icc_left ht0))
      (fun t ht => hcomp_deriv t ⟨lt_of_le_of_lt ht0 ht.1, ht.2⟩)
      ((hcomp_cont.mono hsub).intervalIntegrable)
    have hH1 : H (w 1) = 0 := by
      have h0le : (0 : ℝ) ≤ M / 2 := by linarith only [hM_pos]
      rw [hw1]; simp [H, H_left, h0le]
    rw [hw_max, hH1, zero_sub] at hftc
    exact hftc
  have h_Mw_int_L : IntervalIntegrable (fun t => M - w t) MeasureTheory.volume 0 tStar :=
    ((continuousOn_const.sub hw_cont).mono (by rw [Set.uIcc_of_le ht0]; exact Set.Icc_subset_Icc_right ht1)).intervalIntegrable
  have h_Mw_int_R : IntervalIntegrable (fun t => M - w t) MeasureTheory.volume tStar 1 :=
    ((continuousOn_const.sub hw_cont).mono (by rw [Set.uIcc_of_le ht1]; exact Set.Icc_subset_Icc_left ht0)).intervalIntegrable
  have h_HM_le_L : H M ≤ ∫ t in (0 : ℝ)..tStar, (M - w t) := by
    rw [← h_int_L]
    refine intervalIntegral.integral_mono_on ht0
      ((hcomp_cont.mono (by rw [Set.uIcc_of_le ht0]; exact Set.Icc_subset_Icc_right ht1)).intervalIntegrable)
      h_Mw_int_L fun t ht => ?_
    exact le_trans (le_abs_self _) (h_pt t ⟨ht.1, le_trans ht.2 ht1⟩)
  have h_HM_le_R : H M ≤ ∫ t in tStar..1, (M - w t) := by
    have hneg_eq : H M = ∫ t in tStar..1, -(H' (w t) * w' t) := by
      rw [intervalIntegral.integral_neg, h_int_R, neg_neg]
    rw [hneg_eq]
    refine intervalIntegral.integral_mono_on ht1
      (((hcomp_cont.mono (by rw [Set.uIcc_of_le ht1]; exact Set.Icc_subset_Icc_left ht0)).intervalIntegrable).neg)
      h_Mw_int_R fun t ht => ?_
    exact le_trans (neg_le_abs _) (h_pt t ⟨le_trans ht0 ht.1, ht.2⟩)
  have h_sum_int : (∫ t in (0 : ℝ)..tStar, (M - w t)) + (∫ t in tStar..1, (M - w t)) = M - 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals h_Mw_int_L h_Mw_int_R,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((hw_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable),
      intervalIntegral.integral_const, smul_eq_mul, hw_int]
    ring
  have h_HM_val : 2 * H M = (65 : ℝ) / 48 * M ^ 3 / R := by
    have hnot : ¬(M ≤ M / 2) := by linarith only [hM_pos]
    simp only [H, hnot, ite_false, H_right]
    field_simp [hR.ne']
    ring
  have h_ineq : (65 : ℝ) / 48 * M ^ 3 / R ≤ M - 1 := by
    linarith only [h_HM_le_L, h_HM_le_R, h_sum_int, h_HM_val]
  have hMm1 : 0 < M - 1 := by linarith only [hM]
  have h_main : (65 : ℝ) / 48 * M ^ 3 / (M - 1) ≤ R := by
    rw [div_le_iff₀ hMm1]
    have h1 := (div_le_iff₀ hR).mp h_ineq
    linarith only [h1]
  have h_floor : (585 : ℝ) / 64 ≤ R := by
    have h1 := (div_le_iff₀ hMm1).mp h_main
    have h_id : (65 : ℝ) / 48 * M ^ 3 - 585 / 64 * (M - 1) =
        (65 : ℝ) / 48 * (M - 3 / 2) ^ 2 * (M + 3) := by ring
    have h_nn : 0 ≤ (65 : ℝ) / 48 * (M - 3 / 2) ^ 2 * (M + 3) := by positivity
    nlinarith only [h1, h_id, h_nn, hMm1]
  exact ⟨h_main, h_floor⟩

/-- Exact closed-form quarter-circle 2-term Cauchy-Schwarz intermediate integral bound:
for any positive slope profile `S` satisfying `S x * y + x * S y ≤ 1` on `(0, 1)`, the symmetrized
quarter-circle integral is at least `π/2 + √2 / 6 - 2/3`. See
`conducting_box_quarter_circle_implies_R_bound` for the resulting bound on `R`. -/
theorem conducting_box_quarter_circle_cs_floor
    (S : ℝ → ℝ) (hS_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < S x)
    (hS_bilin : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, S x * y + x * S y ≤ 1)
    (h_int_S : IntervalIntegrable
      (fun θ => (1 - Real.sin θ) * Real.cos θ / S (Real.sin θ) +
        (1 - Real.cos θ) * Real.sin θ / S (Real.cos θ))
      MeasureTheory.volume 0 (Real.pi / 2)) :
    Real.pi / 2 + Real.sqrt 2 / 6 - 2 / 3 ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((1 - Real.sin θ) * Real.cos θ / S (Real.sin θ) +
          (1 - Real.cos θ) * Real.sin θ / S (Real.cos θ)) ∧
    (9617 : ℝ) / 1000 < (135 * Real.pi + 45 * Real.sqrt 2 - 180) / 32 := by
  let g : ℝ → ℝ := fun θ =>
    (Real.cos θ * (Real.cos (θ / 2) - Real.sin (θ / 2)) +
      Real.sin θ * (Real.sqrt 2 * Real.sin (θ / 2))) ^ 2
  have h_pt : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      g θ ≤ (1 - Real.sin θ) * Real.cos θ / S (Real.sin θ) +
        (1 - Real.cos θ) * Real.sin θ / S (Real.cos θ) := by
    intro θ hθ
    have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hs_lt1 : Real.sin θ < 1 := by
      have h1 := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_pos_of_pos hc_pos, hs_pos]
    have hc_lt1 : Real.cos θ < 1 := by
      have h1 := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_pos_of_pos hs_pos, hc_pos]
    have hSs : 0 < S (Real.sin θ) := hS_pos (Real.sin θ) ⟨hs_pos, hs_lt1⟩
    have hSc : 0 < S (Real.cos θ) := hS_pos (Real.cos θ) ⟨hc_pos, hc_lt1⟩
    have hp_pos : 0 < S (Real.sin θ) * Real.cos θ := mul_pos hSs hc_pos
    have hq_pos : 0 < S (Real.cos θ) * Real.sin θ := mul_pos hSc hs_pos
    have hpq_le : S (Real.sin θ) * Real.cos θ + Real.sin θ * S (Real.cos θ) ≤ 1 :=
      hS_bilin (Real.sin θ) ⟨hs_pos, hs_lt1⟩ (Real.cos θ) ⟨hc_pos, hc_lt1⟩
    have h_sin_half : (Real.cos (θ / 2) - Real.sin (θ / 2)) ^ 2 = 1 - Real.sin θ := by
      have h2 := Real.sin_two_mul (θ / 2)
      have hsq := Real.sin_sq_add_cos_sq (θ / 2)
      have harg : 2 * (θ / 2) = θ := by ring
      rw [harg] at h2
      nlinarith only [h2, hsq]
    have h_cos_half : (Real.sqrt 2 * Real.sin (θ / 2)) ^ 2 = 1 - Real.cos θ := by
      have h2 := Real.cos_two_mul' (θ / 2)
      have hsq := Real.sin_sq_add_cos_sq (θ / 2)
      have harg : 2 * (θ / 2) = θ := by ring
      rw [harg] at h2
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [h2, hsq, hs2]
    -- Elementary 2-term Cauchy-Schwarz: `(A + B)^2 ≤ (A^2 / p + B^2 / q) * (p + q)`
    set A : ℝ := Real.cos θ * (Real.cos (θ / 2) - Real.sin (θ / 2))
    set B : ℝ := Real.sin θ * (Real.sqrt 2 * Real.sin (θ / 2))
    set p : ℝ := S (Real.sin θ) * Real.cos θ
    set q : ℝ := S (Real.cos θ) * Real.sin θ
    have h_cs_alg : (A + B) ^ 2 ≤ (A ^ 2 / p + B ^ 2 / q) * (p + q) := by
      have h_id : (A ^ 2 / p + B ^ 2 / q) * (p + q) - (A + B) ^ 2 =
          (A * q - B * p) ^ 2 / (p * q) := by
        field_simp [hp_pos.ne', hq_pos.ne']; ring
      have h_nn : 0 ≤ (A * q - B * p) ^ 2 / (p * q) := div_nonneg (sq_nonneg _) (mul_pos hp_pos hq_pos).le
      linarith only [h_id, h_nn]
    have h_rhs_eq : A ^ 2 / p + B ^ 2 / q =
        (1 - Real.sin θ) * Real.cos θ / S (Real.sin θ) +
          (1 - Real.cos θ) * Real.sin θ / S (Real.cos θ) := by
      dsimp [A, B, p, q]
      rw [mul_pow, mul_pow, h_sin_half, h_cos_half]
      field_simp [hc_pos.ne', hs_pos.ne', hSs.ne', hSc.ne']
    have h_rhs_nn : 0 ≤ A ^ 2 / p + B ^ 2 / q := by
      rw [h_rhs_eq]
      have h1 : 0 ≤ (1 - Real.sin θ) * Real.cos θ / S (Real.sin θ) := by
        exact div_nonneg (mul_nonneg (by linarith only [hs_lt1]) hc_pos.le) hSs.le
      have h2 : 0 ≤ (1 - Real.cos θ) * Real.sin θ / S (Real.cos θ) := by
        exact div_nonneg (mul_nonneg (by linarith only [hc_lt1]) hs_pos.le) hSc.le
      linarith only [h1, h2]
    have h_le1 : p + q ≤ 1 := by dsimp [p, q]; linarith only [hpq_le]
    nlinarith only [h_cs_alg, h_rhs_eq, h_rhs_nn, h_le1]
  -- Exact antiderivative of `g θ` in `u = θ / 2`
  let F : ℝ → ℝ := fun θ =>
    let u := θ / 2
    let s := Real.sin u
    let c := Real.cos u
    let k := Real.sqrt 2 - 1
    2 * u + (8 * k / 3) * s ^ 6 - (8 * k / 3) * (s ^ 5 * c) +
      (4 - 2 * Real.sqrt 2) * s ^ 4 + (8 * k / 3) * (s ^ 3 * c) - 2 * s ^ 2
  have hF_deriv : ∀ θ : ℝ, HasDerivAt F (g θ) θ := by
    intro θ
    have hu : HasDerivAt (fun x : ℝ => x / 2) ((1 : ℝ) / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
    have hs : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
      hu.sin
    have hc : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ :=
      hu.cos
    set k : ℝ := Real.sqrt 2 - 1
    set s : ℝ := Real.sin (θ / 2)
    set c : ℝ := Real.cos (θ / 2)
    have h1 : HasDerivAt (fun x => 2 * (x / 2)) (2 * (1 / 2)) θ := hu.const_mul 2
    have h2 : HasDerivAt (fun x => (8 * k / 3) * Real.sin (x / 2) ^ 6)
        ((8 * k / 3) * (6 * s ^ 5 * (c * (1 / 2)))) θ := (hs.pow 6).const_mul (8 * k / 3)
    have h3 : HasDerivAt (fun x => (8 * k / 3) * (Real.sin (x / 2) ^ 5 * Real.cos (x / 2)))
        ((8 * k / 3) * (5 * s ^ 4 * (c * (1 / 2)) * c + s ^ 5 * (-s * (1 / 2)))) θ :=
      ((hs.pow 5).mul hc).const_mul (8 * k / 3)
    have h4 : HasDerivAt (fun x => (4 - 2 * Real.sqrt 2) * Real.sin (x / 2) ^ 4)
        ((4 - 2 * Real.sqrt 2) * (4 * s ^ 3 * (c * (1 / 2)))) θ :=
      (hs.pow 4).const_mul (4 - 2 * Real.sqrt 2)
    have h5 : HasDerivAt (fun x => (8 * k / 3) * (Real.sin (x / 2) ^ 3 * Real.cos (x / 2)))
        ((8 * k / 3) * (3 * s ^ 2 * (c * (1 / 2)) * c + s ^ 3 * (-s * (1 / 2)))) θ :=
      ((hs.pow 3).mul hc).const_mul (8 * k / 3)
    have h6 : HasDerivAt (fun x => 2 * Real.sin (x / 2) ^ 2)
        (2 * (2 * s ^ 1 * (c * (1 / 2)))) θ := (hs.pow 2).const_mul 2
    have hsum := ((((h1.add h2).sub h3).add h4).add h5).sub h6
    have h_sin2 : Real.sin θ = 2 * s * c := by
      have h := Real.sin_two_mul (θ / 2)
      have ha : 2 * (θ / 2) = θ := by ring
      rw [ha] at h; exact h
    have h_sc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
    have h_cos2 : Real.cos θ = 1 - 2 * s ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have ha : 2 * (θ / 2) = θ := by ring
      rw [ha] at h; linarith only [h, h_sc]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h_val :
        2 * (1 / 2) + 8 * k / 3 * (6 * s ^ 5 * (c * (1 / 2))) -
          8 * k / 3 * (5 * s ^ 4 * (c * (1 / 2)) * c + s ^ 5 * (-s * (1 / 2))) +
          (4 - 2 * Real.sqrt 2) * (4 * s ^ 3 * (c * (1 / 2))) +
          8 * k / 3 * (3 * s ^ 2 * (c * (1 / 2)) * c + s ^ 3 * (-s * (1 / 2))) -
          2 * (2 * s ^ 1 * (c * (1 / 2))) = g θ := by
      dsimp [g]
      rw [h_sin2, h_cos2]
      dsimp [k]
      linear_combination
        (-(12 * Real.sqrt 2 ^ 2 * s ^ 4 - 4 * Real.sqrt 2 * s ^ 4 - 8 * s ^ 4 + 3) / 3) * h_sc +
        (4 * s ^ 4 * (s - 1) * (s + 1)) * hs2
    rwa [h_val] at hsum
  have hg_int : ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ = Real.pi / 2 + Real.sqrt 2 / 6 - 2 / 3 := by
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hF_deriv θ) (hg_cont.intervalIntegrable 0 (Real.pi / 2))
    have hF0 : F 0 = 0 := by simp [F]
    have hFpi : F (Real.pi / 2) = Real.pi / 2 + Real.sqrt 2 / 6 - 2 / 3 := by
      have ha : Real.pi / 2 / 2 = Real.pi / 4 := by ring
      simp only [F, ha, Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs4 : Real.sqrt 2 ^ 4 = 4 := by
        calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
          _ = 4 := by rw [hs2]; norm_num
      have hs5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hs4]
      ring_nf
      rw [hs2, hs4, hs5]
      ring
    rw [hftc, hFpi, hF0, sub_zero]
  constructor
  · rw [← hg_int]
    refine intervalIntegral.integral_mono_ae_restrict (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      ((by dsimp [g]; fun_prop : Continuous g).intervalIntegrable 0 (Real.pi / 2)) h_int_S ?_
    have h_ae : ∀ᵐ θ ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2)),
        θ ∉ ({0, Real.pi / 2} : Set ℝ) := by
      have h_zero : MeasureTheory.volume ({0, Real.pi / 2} : Set ℝ) = 0 :=
        Set.Finite.measure_zero (by simp) _
      exact (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.mono (MeasureTheory.compl_mem_ae_iff.mpr h_zero) fun θ hθ _ => hθ)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, h_ae] with θ hθ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact h_pt θ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hne.1), lt_of_le_of_ne hθ.2 hne.2⟩
  · have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hrt2 : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith only [hpi, hrt2]

/-- Conditional conducting-box `R` bound implied by `conducting_box_quarter_circle_cs_floor`:
conditional on a mask peak `M > 1`, row-sum bound `R`, and positive integrable slope profile `S`
satisfying the bilinear hypothesis `S x * y + x * S y ≤ 1` on `(0, 1)` together with the
quarter-circle ramp integral hypothesis
`∫_0^(π/2) ((1 - sin θ) cos θ / S(sin θ) + (1 - cos θ) sin θ / S(cos θ)) ≤ 4 R (M - 1) / (5 M^3)`
(these hypotheses are assumed rather than derived here from an arbitrary admissible mask, unlike
the unconditional `585/64` FTC theorem `conducting_box_bilinear_ftc_floor_585_64`), it follows
that `(135 π + 45 √2 - 180) / 32 ≤ R` and `9617 / 1000 < R`. -/
theorem conducting_box_quarter_circle_implies_R_bound
    (M R : ℝ) (hM : 1 < M)
    (S : ℝ → ℝ) (hS_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < S x)
    (hS_bilin : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, S x * y + x * S y ≤ 1)
    (h_int_S : IntervalIntegrable
      (fun θ => (1 - Real.sin θ) * Real.cos θ / S (Real.sin θ) +
        (1 - Real.cos θ) * Real.sin θ / S (Real.cos θ))
      MeasureTheory.volume 0 (Real.pi / 2))
    (hR_int :
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((1 - Real.sin θ) * Real.cos θ / S (Real.sin θ) +
          (1 - Real.cos θ) * Real.sin θ / S (Real.cos θ)) ≤
        4 * R * (M - 1) / (5 * M ^ 3)) :
    (135 * Real.pi + 45 * Real.sqrt 2 - 180) / 32 ≤ R ∧ (9617 : ℝ) / 1000 < R := by
  have ⟨h_int_lo, h_num⟩ := conducting_box_quarter_circle_cs_floor S hS_pos hS_bilin h_int_S
  have hMm1 : 0 < M - 1 := by linarith only [hM]
  have hM_pos : 0 < M := by linarith only [hM]
  have hc0_pos : 0 < Real.pi / 2 + Real.sqrt 2 / 6 - 2 / 3 := by
    have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hrt2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith only [hpi, hrt2]
  have h_le : Real.pi / 2 + Real.sqrt 2 / 6 - 2 / 3 ≤ 4 * R * (M - 1) / (5 * M ^ 3) :=
    le_trans h_int_lo hR_int
  have h_mul : (Real.pi / 2 + Real.sqrt 2 / 6 - 2 / 3) * (5 * M ^ 3) ≤ 4 * R * (M - 1) :=
    (le_div_iff₀ (by positivity : 0 < 5 * M ^ 3)).mp h_le
  have hM_cubic : (27 : ℝ) / 4 * (M - 1) ≤ M ^ 3 := by
    have h_id : M ^ 3 - (27 : ℝ) / 4 * (M - 1) = (M - 3 / 2) ^ 2 * (M + 3) := by ring
    have h_nn : 0 ≤ (M - 3 / 2) ^ 2 * (M + 3) := by positivity
    linarith only [h_id, h_nn]
  have h_step :
      (Real.pi / 2 + Real.sqrt 2 / 6 - 2 / 3) * (5 * ((27 : ℝ) / 4 * (M - 1))) ≤
        4 * R * (M - 1) := by
    have h1 : 5 * ((27 : ℝ) / 4 * (M - 1)) ≤ 5 * M ^ 3 := by linarith only [hM_cubic]
    have h2 : (Real.pi / 2 + Real.sqrt 2 / 6 - 2 / 3) * (5 * ((27 : ℝ) / 4 * (M - 1))) ≤
        (Real.pi / 2 + Real.sqrt 2 / 6 - 2 / 3) * (5 * M ^ 3) :=
      mul_le_mul_of_nonneg_left h1 hc0_pos.le
    linarith only [h2, h_mul]
  have hR_ge : (135 * Real.pi + 45 * Real.sqrt 2 - 180) / 32 ≤ R := by
    have h_eq :
        (Real.pi / 2 + Real.sqrt 2 / 6 - 2 / 3) * (5 * ((27 : ℝ) / 4 * (M - 1))) =
          4 * ((135 * Real.pi + 45 * Real.sqrt 2 - 180) / 32) * (M - 1) := by ring
    rw [h_eq] at h_step
    nlinarith only [h_step, hMm1]
  exact ⟨hR_ge, lt_of_lt_of_le h_num hR_ge⟩

/-- Direct 36-entry 4-sign corner-majority cubic bound (no symmetry assumed):
averaging over `(sy, sz) ∈ {-1, 1}^2` with the 3-sign majority on the 16 corner entries cancels
`F, wy, wz` identically and proves
`(7/4) M^3 + (1/2) M^2 + (1/4) M - 1/2 + (1/2)(M - 1) x (1 - x) ≤ R`, which strictly beats `2 M^3`
for every `M ∈ (1, 2)` and `x ∈ [0, 1]`. -/
theorem conducting_box_four_sign_majority_cubic_bound
    (x F M wy wz R : ℝ)
    (hR : ∀ sy : ℝ, sy = 1 ∨ sy = -1 → ∀ sz : ℝ, sz = 1 ∨ sz = -1 →
      ∑ p : Fin 4 × Fin 3 × Fin 3, |boxTensor sy sz x x x F M M M wy wz p| ≤ R) :
    (7 : ℝ) / 4 * M ^ 3 + (1 : ℝ) / 2 * M ^ 2 + (1 : ℝ) / 4 * M - (1 : ℝ) / 2 +
      (1 : ℝ) / 2 * (M - 1) * x * (1 - x) ≤ R ∧
    (7 : ℝ) / 4 * M ^ 3 + (1 : ℝ) / 2 * M ^ 2 + (1 : ℝ) / 4 * M - (1 : ℝ) / 2 - 2 * M ^ 3 =
      (1 : ℝ) / 4 * (2 - M) * (M ^ 2 - 1) := by
  let e : Fin 4 → ℝ := ![1, -1, 1, -1]
  let et : Fin 4 → ℝ := ![-1, 1, 1, -1]
  let f : Fin 3 → ℝ := ![-1, 1, -1]
  let g : Fin 3 → ℝ := ![-1, 0, 1]
  let maj : ℝ → ℝ → ℝ → ℝ := fun u v t => if 0 < u + v + t then 1 else -1
  let sgn : ℝ → ℝ → Fin 4 × Fin 3 × Fin 3 → ℝ := fun sy sz p =>
    if p.2.1 = 1 ∨ p.2.2 = 1 then e p.1 * f p.2.1 * f p.2.2
    else maj (e p.1) (-sy * et p.1 * g p.2.1) (-sz * et p.1 * g p.2.2)
  have hsgn_abs : ∀ sy sz p, |sgn sy sz p| = 1 := by
    intro sy sz p
    dsimp [sgn]
    split_ifs with h
    · rcases p with ⟨a, b, c⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [e, f]
    · dsimp [maj]; split_ifs <;> norm_num
  have h_le_each : ∀ sy sz, sy = 1 ∨ sy = -1 → sz = 1 ∨ sz = -1 →
      ∑ p : Fin 4 × Fin 3 × Fin 3, sgn sy sz p * boxTensor sy sz x x x F M M M wy wz p ≤ R := by
    intro sy sz hsy hsz
    have h1 : ∑ p : Fin 4 × Fin 3 × Fin 3, sgn sy sz p * boxTensor sy sz x x x F M M M wy wz p ≤
        ∑ p : Fin 4 × Fin 3 × Fin 3, |boxTensor sy sz x x x F M M M wy wz p| := by
      refine Finset.sum_le_sum fun p _ => ?_
      calc sgn sy sz p * boxTensor sy sz x x x F M M M wy wz p
          ≤ |sgn sy sz p * boxTensor sy sz x x x F M M M wy wz p| := le_abs_self _
        _ = |sgn sy sz p| * |boxTensor sy sz x x x F M M M wy wz p| := abs_mul _ _
        _ = |boxTensor sy sz x x x F M M M wy wz p| := by rw [hsgn_abs sy sz p, one_mul]
    exact le_trans h1 (hR sy hsy sz hsz)
  have hpp := h_le_each 1 1 (Or.inl rfl) (Or.inl rfl)
  have hpm := h_le_each 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hmp := h_le_each (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have hmm := h_le_each (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have h_avg :
      ((∑ p : Fin 4 × Fin 3 × Fin 3, sgn 1 1 p * boxTensor 1 1 x x x F M M M wy wz p) +
        (∑ p : Fin 4 × Fin 3 × Fin 3, sgn 1 (-1) p * boxTensor 1 (-1) x x x F M M M wy wz p) +
        (∑ p : Fin 4 × Fin 3 × Fin 3, sgn (-1) 1 p * boxTensor (-1) 1 x x x F M M M wy wz p) +
        (∑ p : Fin 4 × Fin 3 × Fin 3, sgn (-1) (-1) p * boxTensor (-1) (-1) x x x F M M M wy wz p)) / 4 =
      (7 : ℝ) / 4 * M ^ 3 + (1 : ℝ) / 2 * M ^ 2 + (1 : ℝ) / 4 * M - (1 : ℝ) / 2 +
        (1 : ℝ) / 2 * (M - 1) * x * (1 - x) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three,
      sgn, maj, e, et, f, g, boxTensor, boxPhi, boxPhiDeriv, boxPsi, boxPsiDeriv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, or_self, or_true, true_or, ite_true, ite_false]
    norm_num
    ring
  refine ⟨?_, by ring⟩
  linarith only [hpp, hpm, hmp, hmm, h_avg]

/-- Tightened conducting-box sublevel box at the new certified upper bound `R ≤ 10499 / 1000`:
combining `(65/48) M^3 / (M - 1) ≤ R`, `(7/4) M^3 + (1/2) M^2 + (1/4) M - 1/2 ≤ R`, and
`(5/4) L M ≤ R` certifies `12548 / 10000 < M < 17306 / 10000` and `L < 6694 / 1000`. -/
theorem conducting_box_10499_tightened_sublevel_box
    (R L M : ℝ) (hM : 1 < M) (hL : 0 < L)
    (h_R_le : R ≤ (10499 : ℝ) / 1000)
    (h_65 : (65 : ℝ) / 48 * M ^ 3 / (M - 1) ≤ R)
    (h_maj : (7 : ℝ) / 4 * M ^ 3 + (1 : ℝ) / 2 * M ^ 2 + (1 : ℝ) / 4 * M - (1 : ℝ) / 2 ≤ R)
    (h_LM : (5 : ℝ) / 4 * L * M ≤ R) :
    (12548 : ℝ) / 10000 < M ∧ M < (17306 : ℝ) / 10000 ∧ L < (6694 : ℝ) / 1000 := by
  have hMm1 : 0 < M - 1 := by linarith only [hM]
  have h_poly65 : 65 * M ^ 3 - 48 * ((10499 : ℝ) / 1000) * (M - 1) ≤ 0 := by
    have h1 := (div_le_iff₀ hMm1).mp h_65
    nlinarith only [h1, h_R_le, hMm1]
  have hM_lo : (12548 : ℝ) / 10000 < M := by
    by_contra hle
    have hle' : M ≤ (12548 : ℝ) / 10000 := not_lt.mp hle
    set m0 : ℝ := (12548 : ℝ) / 10000
    have h_diff :
        (65 * M ^ 3 - 48 * ((10499 : ℝ) / 1000) * (M - 1)) -
          (65 * m0 ^ 3 - 48 * ((10499 : ℝ) / 1000) * (m0 - 1)) =
        (m0 - M) * (48 * ((10499 : ℝ) / 1000) - 65 * (M ^ 2 + M * m0 + m0 ^ 2)) := by ring
    have h_f1 : 0 ≤ m0 - M := by linarith only [hle']
    have h_f2 : 0 ≤ 48 * ((10499 : ℝ) / 1000) - 65 * (M ^ 2 + M * m0 + m0 ^ 2) := by
      have hle_num : M ≤ (12548 : ℝ) / 10000 := hle'
      dsimp [m0]; nlinarith only [hM, hle_num]
    have h_val : 0 < 65 * m0 ^ 3 - 48 * ((10499 : ℝ) / 1000) * (m0 - 1) := by
      dsimp [m0]; norm_num
    have hprod : 0 ≤ (m0 - M) * (48 * ((10499 : ℝ) / 1000) - 65 * (M ^ 2 + M * m0 + m0 ^ 2)) :=
      mul_nonneg h_f1 h_f2
    linarith only [h_poly65, h_diff, hprod, h_val]
  have hM_hi : M < (17306 : ℝ) / 10000 := by
    by_contra hge
    have hge' : (17306 : ℝ) / 10000 ≤ M := not_lt.mp hge
    set m1 : ℝ := (17306 : ℝ) / 10000
    have h_mono :
        ((7 : ℝ) / 4 * m1 ^ 3 + (1 : ℝ) / 2 * m1 ^ 2 + (1 : ℝ) / 4 * m1 - (1 : ℝ) / 2) ≤
        ((7 : ℝ) / 4 * M ^ 3 + (1 : ℝ) / 2 * M ^ 2 + (1 : ℝ) / 4 * M - (1 : ℝ) / 2) := by
      have h_id :
          ((7 : ℝ) / 4 * M ^ 3 + (1 : ℝ) / 2 * M ^ 2 + (1 : ℝ) / 4 * M - (1 : ℝ) / 2) -
            ((7 : ℝ) / 4 * m1 ^ 3 + (1 : ℝ) / 2 * m1 ^ 2 + (1 : ℝ) / 4 * m1 - (1 : ℝ) / 2) =
          (M - m1) * ((7 : ℝ) / 4 * (M ^ 2 + M * m1 + m1 ^ 2) + (1 : ℝ) / 2 * (M + m1) + 1 / 4) := by
        ring
      have h1 : 0 ≤ M - m1 := by linarith only [hge']
      have h2 : 0 ≤ (7 : ℝ) / 4 * (M ^ 2 + M * m1 + m1 ^ 2) + (1 : ℝ) / 2 * (M + m1) + 1 / 4 := by
        have hge_num : (17306 : ℝ) / 10000 ≤ M := hge'
        dsimp [m1]; nlinarith only [hge_num]
      have hprod := mul_nonneg h1 h2
      linarith only [h_id, hprod]
    have h_val : (10499 : ℝ) / 1000 <
        (7 : ℝ) / 4 * m1 ^ 3 + (1 : ℝ) / 2 * m1 ^ 2 + (1 : ℝ) / 4 * m1 - (1 : ℝ) / 2 := by
      dsimp [m1]; norm_num
    linarith only [h_maj, h_R_le, h_mono, h_val]
  have hL_hi : L < (6694 : ℝ) / 1000 := by
    have h1 : (5 : ℝ) / 4 * L * ((12548 : ℝ) / 10000) < (5 : ℝ) / 4 * L * M := by
      nlinarith only [hL, hM_lo]
    linarith only [h1, h_LM, h_R_le]
  exact ⟨hM_lo, hM_hi, hL_hi⟩

/-! ## Section 2: Uniform Star-Mean Contraction vs Fixed-Tie Counterexample & Fortin Budget -/

/-- Exact discrete `L²` contraction of the 1D uniform-mesh volume-weighted star mean
`u_0 = u_N = 0`, `u_i = (m_{i-1} + m_i) / 2` (`1 ≤ i ≤ N - 1`):
`∑_{j=0}^{N-1} (u_j^2 + u_j u_{j+1} + u_{j+1}^2) / 3 ≤ ∑_{j=0}^{N-1} m_j^2`. -/
theorem uniform_star_mean_l2_contraction
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ → ℝ) :
    let u : ℕ → ℝ := fun i => if i = 0 ∨ i = N then 0 else (m (i - 1) + m i) / 2
    ∑ j ∈ Finset.range N, (u j ^ 2 + u j * u (j + 1) + u (j + 1) ^ 2) / 3 ≤
      ∑ j ∈ Finset.range N, m j ^ 2 := by
  intro u
  have h_cell : ∀ j ∈ Finset.range N,
      (u j ^ 2 + u j * u (j + 1) + u (j + 1) ^ 2) / 3 ≤ (u j ^ 2 + u (j + 1) ^ 2) / 2 := by
    intro j _
    nlinarith [sq_nonneg (u j - u (j + 1))]
  have h_step1 := Finset.sum_le_sum h_cell
  have h_shift :
      ∑ j ∈ Finset.range N, (u j ^ 2 + u (j + 1) ^ 2) / 2 =
        ∑ j ∈ Finset.range N, u j ^ 2 := by
    have h1 : ∑ j ∈ Finset.range N, u (j + 1) ^ 2 = ∑ j ∈ Finset.range N, u j ^ 2 := by
      have h_range := Finset.sum_range_succ' (fun k => u k ^ 2) N
      have h_end := Finset.sum_range_succ (fun k => u k ^ 2) N
      have hu0 : u 0 = 0 := by simp [u]
      have huN : u N = 0 := by simp [u]
      rw [hu0, zero_pow two_ne_zero, add_zero] at h_range
      rw [huN, zero_pow two_ne_zero, add_zero] at h_end
      linarith only [h_range, h_end]
    have h_split : ∑ j ∈ Finset.range N, (u j ^ 2 + u (j + 1) ^ 2) / 2 =
        (∑ j ∈ Finset.range N, u j ^ 2) / 2 + (∑ j ∈ Finset.range N, u (j + 1) ^ 2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, add_div]
    rw [h_split, h1]; ring
  have h_u_le : ∀ j ∈ Finset.range N,
      u j ^ 2 ≤ if j = 0 then 0 else (m (j - 1) ^ 2 + m j ^ 2) / 2 := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · simp [u, hj0]
    · simp only [u, hj0, ne_of_lt hjN, or_self, ite_false]
      nlinarith [sq_nonneg (m (j - 1) - m j)]
  have h_step2 := Finset.sum_le_sum h_u_le
  have h_sum_m :
      ∑ j ∈ Finset.range N, (if j = 0 then (0 : ℝ) else (m (j - 1) ^ 2 + m j ^ 2) / 2) ≤
        ∑ j ∈ Finset.range N, m j ^ 2 := by
    have hN_pos : 0 < N := by omega
    have h_split :
        ∑ j ∈ Finset.range N, (if j = 0 then (0 : ℝ) else (m (j - 1) ^ 2 + m j ^ 2) / 2) =
          ∑ k ∈ Finset.range (N - 1), (m k ^ 2 + m (k + 1) ^ 2) / 2 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_one, ite_true, Nat.succ_ne_zero, ite_false, add_zero]
    rw [h_split]
    have h_rhs :
        ∑ k ∈ Finset.range (N - 1), (m k ^ 2 + m (k + 1) ^ 2) / 2 +
          (m 0 ^ 2 + m (N - 1) ^ 2) / 2 = ∑ j ∈ Finset.range N, m j ^ 2 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      simp only [Nat.succ_sub_one]
      have h_s1 := Finset.sum_range_succ (fun k => m k ^ 2) r
      have h_s2 := Finset.sum_range_succ' (fun k => m k ^ 2) r
      have h_add : ∑ k ∈ Finset.range r, (m k ^ 2 + m (k + 1) ^ 2) / 2 =
          (∑ k ∈ Finset.range r, m k ^ 2) / 2 + (∑ k ∈ Finset.range r, m (k + 1) ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, add_div]
      rw [h_add]
      linarith only [h_s1, h_s2]
    have h_nn : 0 ≤ (m 0 ^ 2 + m (N - 1) ^ 2) / 2 := by positivity
    linarith only [h_rhs, h_nn]
  linarith only [h_step1, h_shift, h_step2, h_sum_m]

/-- Helper: FTC integration by parts for a unit cell `[a, a + 1]` using interval-relative
derivatives `HasDerivWithinAt` on `[a, a + 1]`. -/
private lemma cell_mean_ibp (v v' : ℝ → ℝ) (a : ℝ)
    (hv : ∀ t ∈ Set.Icc a (a + 1), HasDerivWithinAt v (v' t) (Set.Icc a (a + 1)) t)
    (hv' : ContinuousOn v' (Set.Icc a (a + 1))) :
    (∫ t in a..(a + 1), v t) - v a = ∫ s in a..(a + 1), (a + 1 - s) * v' s ∧
    v (a + 1) - (∫ t in a..(a + 1), v t) = ∫ s in a..(a + 1), (s - a) * v' s := by
  have hle : a ≤ a + 1 := by linarith
  have hv_cont : ContinuousOn v (Set.Icc a (a + 1)) := fun t ht =>
    (hv t ht).continuousWithinAt
  have hv_int : IntervalIntegrable v MeasureTheory.volume a (a + 1) :=
    (hv_cont.mono (by rw [Set.uIcc_of_le hle])).intervalIntegrable
  have h_w1_int : IntervalIntegrable (fun s => (a + 1 - s) * v' s) MeasureTheory.volume a (a + 1) :=
    (((continuousOn_const.sub continuousOn_id).mul hv').mono (by rw [Set.uIcc_of_le hle])).intervalIntegrable
  have h_w2_int : IntervalIntegrable (fun s => (s - a) * v' s) MeasureTheory.volume a (a + 1) :=
    (((continuousOn_id.sub continuousOn_const).mul hv').mono (by rw [Set.uIcc_of_le hle])).intervalIntegrable
  constructor
  · have hf_cont : ContinuousOn (fun x => -(a + 1 - x) * v x) (Set.Icc a (a + 1)) :=
      ((continuousOn_const.sub continuousOn_id).neg).mul hv_cont
    have hd : ∀ s ∈ Set.Ioo a (a + 1),
        HasDerivAt (fun x => -(a + 1 - x) * v x) (v s - (a + 1 - s) * v' s) s := by
      intro s hs
      have h1 : HasDerivAt (fun x => -(a + 1 - x)) (-(0 - 1)) s :=
        ((hasDerivAt_const s (a + 1)).sub (hasDerivAt_id s)).neg
      have hvs : HasDerivAt v (v' s) s :=
        (hv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have hprod := h1.mul hvs
      have hval : -(0 - 1) * v s + -(a + 1 - s) * v' s = v s - (a + 1 - s) * v' s := by ring
      rwa [hval] at hprod
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hf_cont hd (hv_int.sub h_w1_int)
    rw [intervalIntegral.integral_sub hv_int h_w1_int] at hftc
    have h_end : -(a + 1 - (a + 1)) * v (a + 1) - -(a + 1 - a) * v a = v a := by ring
    linarith only [hftc, h_end]
  · have hf_cont : ContinuousOn (fun x => (x - a) * v x) (Set.Icc a (a + 1)) :=
      (continuousOn_id.sub continuousOn_const).mul hv_cont
    have hd : ∀ s ∈ Set.Ioo a (a + 1),
        HasDerivAt (fun x => (x - a) * v x) (v s + (s - a) * v' s) s := by
      intro s hs
      have h1 : HasDerivAt (fun x => x - a) (1 - 0) s :=
        (hasDerivAt_id s).sub (hasDerivAt_const s a)
      have hvs : HasDerivAt v (v' s) s :=
        (hv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have hprod := h1.mul hvs
      have hval : (1 - 0) * v s + (s - a) * v' s = v s + (s - a) * v' s := by ring
      rwa [hval] at hprod
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hf_cont hd (hv_int.add h_w2_int)
    rw [intervalIntegral.integral_add hv_int h_w2_int] at hftc
    have h_end : (a + 1 - a) * v (a + 1) - (a - a) * v a = v (a + 1) := by ring
    linarith only [hftc, h_end]

/-- Helper: 1-line weighted Cauchy-Schwarz on `[a, b]` for a nonnegative probability weight `W`. -/
private lemma weighted_cs_on_unit_mass (a b : ℝ) (hab : a ≤ b) (W f : ℝ → ℝ)
    (hW_nn : ∀ s ∈ Set.Icc a b, 0 ≤ W s)
    (hW_int : IntervalIntegrable W MeasureTheory.volume a b)
    (hWf_int : IntervalIntegrable (fun s => W s * f s) MeasureTheory.volume a b)
    (hWf2_int : IntervalIntegrable (fun s => W s * f s ^ 2) MeasureTheory.volume a b)
    (hW_mass : ∫ s in a..b, W s = 1) :
    (∫ s in a..b, W s * f s) ^ 2 ≤ ∫ s in a..b, W s * f s ^ 2 := by
  set c : ℝ := ∫ s in a..b, W s * f s
  have h_nn : 0 ≤ ∫ s in a..b, W s * (f s - c) ^ 2 := by
    refine intervalIntegral.integral_nonneg hab fun s hs =>
      mul_nonneg (hW_nn s hs) (sq_nonneg _)
  have h_eq : (fun s => W s * (f s - c) ^ 2) =
      fun s => W s * f s ^ 2 - (2 * c) * (W s * f s) + c ^ 2 * W s := by
    ext s; ring
  rw [h_eq,
    intervalIntegral.integral_add (hWf2_int.sub (hWf_int.const_mul (2 * c))) (hW_int.const_mul (c ^ 2)),
    intervalIntegral.integral_sub hWf2_int (hWf_int.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hW_mass] at h_nn
  dsimp [c] at h_nn
  nlinarith only [h_nn]

/-- Exact continuum `C¹[0, N]` zero-boundary contraction (`C_R ≤ 1`) of the uniform-mesh
volume-weighted star mean (`u_0 = u_N = 0`, `u_i = (m_{i-1} + m_i) / 2` for `m_j = ∫_j^{j+1} v`)
for EVERY `N ≥ 2` and EVERY `C¹` function `v` on `[0, N]` (with interval-relative derivative
`HasDerivWithinAt` on `[0, N]`, covering `C¹`-compatible cell bubbles and functions such as
`t (N - t)` extended by zero outside `[0, N]`) with `v(0) = v(N) = 0`. -/
theorem uniform_star_mean_h1_contraction_exact
    (N : ℕ) (hN : 2 ≤ N) (v v' : ℝ → ℝ)
    (hv_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (N : ℝ), HasDerivWithinAt v (v' t) (Set.Icc (0 : ℝ) (N : ℝ)) t)
    (hv'_cont : ContinuousOn v' (Set.Icc (0 : ℝ) (N : ℝ)))
    (hv0 : v 0 = 0) (hvN : v (N : ℝ) = 0) :
    let m : ℕ → ℝ := fun j => ∫ t in (j : ℝ)..((j : ℝ) + 1), v t
    let u : ℕ → ℝ := fun i => if i = 0 ∨ i = N then 0 else (m (i - 1) + m i) / 2
    ∑ j ∈ Finset.range N, (u (j + 1) - u j) ^ 2 ≤ ∫ s in (0 : ℝ)..(N : ℝ), v' s ^ 2 := by
  intro m u
  have hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) (N : ℝ)) := fun t ht =>
    (hv_deriv t ht).continuousWithinAt
  have h_sub_cell : ∀ k : ℕ, k < N → Set.Icc (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Icc (0 : ℝ) (N : ℝ) := by
    intro k hk t ht
    refine ⟨le_trans (Nat.cast_nonneg k) ht.1, le_trans ht.2 ?_⟩
    exact_mod_cast (by omega : k + 1 ≤ N)
  have h_ibp : ∀ k : ℕ, k < N →
      (m k - v (k : ℝ) = ∫ s in (k : ℝ)..((k : ℝ) + 1), ((k : ℝ) + 1 - s) * v' s) ∧
      (v ((k : ℝ) + 1) - m k = ∫ s in (k : ℝ)..((k : ℝ) + 1), (s - (k : ℝ)) * v' s) := fun k hk =>
    cell_mean_ibp v v' (k : ℝ)
      (fun t ht => (hv_deriv t (h_sub_cell k hk ht)).mono (h_sub_cell k hk))
      (hv'_cont.mono (h_sub_cell k hk))
  have h_ftc_cell : ∀ k : ℕ, k < N →
      v ((k : ℝ) + 1) - v (k : ℝ) = ∫ s in (k : ℝ)..((k : ℝ) + 1), v' s := by
    intro k hk
    have hle : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (hv_cont.mono (h_sub_cell k hk))
      (fun t ht => ((hv_deriv t (h_sub_cell k hk ⟨ht.1.le, ht.2.le⟩)).mono (h_sub_cell k hk)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
      ((hv'_cont.mono (h_sub_cell k hk)).mono (by rw [Set.uIcc_of_le hle])).intervalIntegrable).symm
  -- Three canonical nonnegative weights on each cell `[k, k + 1]`
  let E_all : ℕ → ℝ := fun k => ∫ s in (k : ℝ)..((k : ℝ) + 1), v' s ^ 2
  let E_up : ℕ → ℝ := fun k => ∫ s in (k : ℝ)..((k : ℝ) + 1), ((s - (k : ℝ)) / 2) * v' s ^ 2
  let E_dn : ℕ → ℝ := fun k => ∫ s in (k : ℝ)..((k : ℝ) + 1), (((k : ℝ) + 1 - s) / 2) * v' s ^ 2
  have h_cell_part : ∀ k : ℕ, k < N → E_dn k + E_all k / 2 + E_up k = E_all k := by
    intro k hk
    have hle : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hv'2_cont : ContinuousOn (fun s => v' s ^ 2) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
      (hv'_cont.mono (h_sub_cell k hk)).pow 2
    have hI_all : IntervalIntegrable (fun s => v' s ^ 2) MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1) :=
      (hv'2_cont.mono (by rw [Set.uIcc_of_le hle])).intervalIntegrable
    have hI_dn : IntervalIntegrable (fun s => (((k : ℝ) + 1 - s) / 2) * v' s ^ 2)
        MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1) :=
      ((((continuousOn_const.sub continuousOn_id).div_const 2).mul hv'2_cont).mono
        (by rw [Set.uIcc_of_le hle])).intervalIntegrable
    have hI_up : IntervalIntegrable (fun s => ((s - (k : ℝ)) / 2) * v' s ^ 2)
        MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1) :=
      ((((continuousOn_id.sub continuousOn_const).div_const 2).mul hv'2_cont).mono
        (by rw [Set.uIcc_of_le hle])).intervalIntegrable
    dsimp [E_dn, E_all, E_up]
    rw [show (∫ s in (k : ℝ)..((k : ℝ) + 1), v' s ^ 2) / 2 =
        ∫ s in (k : ℝ)..((k : ℝ) + 1), ((1 : ℝ) / 2) * v' s ^ 2 by
      rw [intervalIntegral.integral_const_mul]; ring]
    rw [← intervalIntegral.integral_add hI_dn (hI_all.const_mul (1 / 2)),
      ← intervalIntegral.integral_add (hI_dn.add (hI_all.const_mul (1 / 2))) hI_up]
    refine intervalIntegral.integral_congr fun s _ => by ring
  -- Boundary edge `j = 0`: `u 1 ^ 2 ≤ (E_all 0 - E_up 0) + E_dn 1`
  have h_edge0 : (u 1 - u 0) ^ 2 ≤ (E_all 0 - E_up 0) + E_dn 1 := by
    have hu0 : u 0 = 0 := by simp [u]
    have h1N : (1 : ℕ) ≠ N := by omega
    have hu1 : u 1 = (m 0 + m 1) / 2 := by simp [u, h1N]
    rw [hu0, sub_zero, hu1]
    have h0a := (h_ibp 0 (by omega)).1
    have h1a := (h_ibp 1 (by omega)).1
    have h0f := h_ftc_cell 0 (by omega)
    simp only [Nat.cast_zero, zero_add, Nat.cast_one] at h0a h1a h0f
    rw [hv0, sub_zero] at h0a h0f
    have hsub01 : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc_right (by exact_mod_cast (by omega : 1 ≤ N))
    have h_m01 : (m 0 + m 1) / 2 =
        (∫ s in (0 : ℝ)..1, (1 - s / 2) * v' s) + (∫ s in (1 : ℝ)..2, ((2 - s) / 2) * v' s) := by
      have hm1 : m 1 = (∫ s in (0 : ℝ)..1, v' s) + ∫ s in (1 : ℝ)..2, (2 - s) * v' s := by
        have h1_1 : (1 : ℝ) + 1 = 2 := by norm_num
        rw [h1_1] at h1a
        linarith only [h1a, h0f]
      have hI0 : IntervalIntegrable (fun s => (1 - s) * v' s) MeasureTheory.volume 0 1 :=
        (((continuousOn_const.sub continuousOn_id).mul (hv'_cont.mono hsub01)).mono
          (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      have hIv0 : IntervalIntegrable v' MeasureTheory.volume 0 1 :=
        ((hv'_cont.mono hsub01).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      have h_comb0 : (∫ s in (0 : ℝ)..1, (1 - s) * v' s) + (∫ s in (0 : ℝ)..1, v' s) =
          ∫ s in (0 : ℝ)..1, (2 - s) * v' s := by
        rw [← intervalIntegral.integral_add hI0 hIv0]
        refine intervalIntegral.integral_congr fun s _ => by ring
      have h_half0 : (∫ s in (0 : ℝ)..1, (2 - s) * v' s) / 2 =
          ∫ s in (0 : ℝ)..1, (1 - s / 2) * v' s := by
        rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun s _ => by ring
      have h_half1 : (∫ s in (1 : ℝ)..2, (2 - s) * v' s) / 2 =
          ∫ s in (1 : ℝ)..2, ((2 - s) / 2) * v' s := by
        rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun s _ => by ring
      linarith only [h0a, hm1, h_comb0, h_half0, h_half1]
    -- Apply Cauchy-Schwarz on `[0, 2]` with `W(s) = 1 - s / 2` (mass `= 1`)
    let W : ℝ → ℝ := fun s => 1 - s / 2
    have hsub02 : Set.Icc (0 : ℝ) 2 ⊆ Set.Icc (0 : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc_right (by exact_mod_cast hN)
    have hW_int : IntervalIntegrable W MeasureTheory.volume 0 2 :=
      (by dsimp [W]; fun_prop : Continuous W).intervalIntegrable 0 2
    have hWf_int : IntervalIntegrable (fun s => W s * v' s) MeasureTheory.volume 0 2 :=
      (((by dsimp [W]; fun_prop : Continuous W).continuousOn.mul (hv'_cont.mono hsub02)).mono
        (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
    have hWf2_int : IntervalIntegrable (fun s => W s * v' s ^ 2) MeasureTheory.volume 0 2 :=
      (((by dsimp [W]; fun_prop : Continuous W).continuousOn.mul ((hv'_cont.mono hsub02).pow 2)).mono
        (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
    have hW_mass : ∫ s in (0 : ℝ)..2, W s = 1 := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun x => x - x ^ 2 / 4) (W s) s := by
        intro s _
        have h := (hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 4)
        have hv : 1 - (2 : ℕ) * s ^ (2 - 1) / 4 = W s := by dsimp [W]; norm_num; ring
        rw [hv] at h
        exact h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hW_int]
      norm_num
    have h_cs := weighted_cs_on_unit_mass 0 2 (by norm_num) W v'
      (fun s hs => by dsimp [W]; linarith [hs.2]) hW_int hWf_int hWf2_int hW_mass
    have h_split_Wf : ∫ s in (0 : ℝ)..2, W s * v' s =
        (∫ s in (0 : ℝ)..1, (1 - s / 2) * v' s) + (∫ s in (1 : ℝ)..2, ((2 - s) / 2) * v' s) := by
      have h1 : IntervalIntegrable (fun s => W s * v' s) MeasureTheory.volume 0 1 :=
        hWf_int.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_right (by norm_num))
      have h2 : IntervalIntegrable (fun s => W s * v' s) MeasureTheory.volume 1 2 :=
        hWf_int.mono_set (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_left zero_le_one)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => by dsimp [W]; ring
    have h_split_Wf2 : ∫ s in (0 : ℝ)..2, W s * v' s ^ 2 = (E_all 0 - E_up 0) + E_dn 1 := by
      have h1 : IntervalIntegrable (fun s => W s * v' s ^ 2) MeasureTheory.volume 0 1 :=
        hWf2_int.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_right (by norm_num))
      have h2 : IntervalIntegrable (fun s => W s * v' s ^ 2) MeasureTheory.volume 1 2 :=
        hWf2_int.mono_set (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_left zero_le_one)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hI_all0 : IntervalIntegrable (fun s => v' s ^ 2) MeasureTheory.volume 0 1 :=
        (((hv'_cont.mono hsub01).pow 2).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      have hI_up0 : IntervalIntegrable (fun s => (s / 2) * v' s ^ 2) MeasureTheory.volume 0 1 :=
        ((((continuousOn_id.div_const 2).mul ((hv'_cont.mono hsub01).pow 2))).mono
          (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      have h_part1 : ∫ s in (0 : ℝ)..1, W s * v' s ^ 2 = E_all 0 - E_up 0 := by
        dsimp [E_all, E_up]
        simp only [Nat.cast_zero, zero_add, sub_zero]
        rw [← intervalIntegral.integral_sub hI_all0 hI_up0]
        refine intervalIntegral.integral_congr fun s _ => by dsimp [W]; ring
      have h_part2 : ∫ s in (1 : ℝ)..2, W s * v' s ^ 2 = E_dn 1 := by
        dsimp [E_dn]
        have h11 : (1 : ℝ) + 1 = 2 := by norm_num
        simp only [Nat.cast_one, h11]
        refine intervalIntegral.integral_congr fun s _ => by dsimp [W]; ring
      rw [h_part1, h_part2]
    rw [h_m01, ← h_split_Wf, ← h_split_Wf2]
    exact h_cs
  -- Right boundary edge `j = N - 1`: `(u N - u (N - 1)) ^ 2 ≤ E_up (N - 2) + (E_all (N - 1) - E_dn (N - 1))`
  have h_edgeN : (u N - u (N - 1)) ^ 2 ≤ E_up (N - 2) + (E_all (N - 1) - E_dn (N - 1)) := by
    have huN : u N = 0 := by simp [u]
    have huNm1 : u (N - 1) = (m (N - 2) + m (N - 1)) / 2 := by
      have hne0 : N - 1 ≠ 0 := by omega
      have hneN : N - 1 ≠ N := by omega
      have hsub : N - 1 - 1 = N - 2 := by omega
      simp [u, hne0, hneN, hsub]
    rw [huN, zero_sub, neg_sq, huNm1]
    have h_a := (h_ibp (N - 2) (by omega)).2
    have h_b := (h_ibp (N - 1) (by omega)).2
    have h_f := h_ftc_cell (N - 1) (by omega)
    have hN1_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
    have hN2_cast : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 1 ≤ N)]; norm_num; ring
    rw [hN1_cast, hvN, zero_sub] at h_b h_f
    rw [hN2_cast] at h_a
    set a0 : ℝ := ((N - 2 : ℕ) : ℝ)
    set a1 : ℝ := ((N - 1 : ℕ) : ℝ)
    have ha1_eq : a0 + 1 = a1 := hN2_cast
    have ha2_eq : a0 + 2 = (N : ℝ) := by linarith only [hN2_cast, hN1_cast]
    have h_neg_sum : -((m (N - 2) + m (N - 1)) / 2) =
        (∫ s in a0..a1, ((s - a0) / 2) * v' s) + (∫ s in a1..(N : ℝ), ((s - a0) / 2) * v' s) := by
      have hm2 : -m (N - 2) = (∫ s in a0..a1, (s - a0) * v' s) + ∫ s in a1..(N : ℝ), v' s := by
        linarith only [h_a, h_f]
      have h_comb1 : (∫ s in a1..(N : ℝ), (s - a1) * v' s) + (∫ s in a1..(N : ℝ), v' s) =
          ∫ s in a1..(N : ℝ), (s - a0) * v' s := by
        have hI1 : IntervalIntegrable (fun s => (s - a1) * v' s) MeasureTheory.volume a1 (N : ℝ) := by
          have hsub : Set.uIcc a1 (N : ℝ) ⊆ Set.Icc (0 : ℝ) (N : ℝ) := by
            rw [Set.uIcc_of_le (by linarith only [hN1_cast])]; exact Set.Icc_subset_Icc_left (Nat.cast_nonneg _)
          exact ((continuousOn_id.sub continuousOn_const).mul (hv'_cont.mono hsub)).intervalIntegrable
        have hIv1 : IntervalIntegrable v' MeasureTheory.volume a1 (N : ℝ) := by
          have hsub : Set.uIcc a1 (N : ℝ) ⊆ Set.Icc (0 : ℝ) (N : ℝ) := by
            rw [Set.uIcc_of_le (by linarith only [hN1_cast])]; exact Set.Icc_subset_Icc_left (Nat.cast_nonneg _)
          exact (hv'_cont.mono hsub).intervalIntegrable
        rw [← intervalIntegral.integral_add hI1 hIv1]
        refine intervalIntegral.integral_congr fun s _ => by rw [← ha1_eq]; ring
      have h_h0 : (∫ s in a0..a1, (s - a0) * v' s) / 2 = ∫ s in a0..a1, ((s - a0) / 2) * v' s := by
        rw [← intervalIntegral.integral_div]; refine intervalIntegral.integral_congr fun s _ => by ring
      have h_h1 : (∫ s in a1..(N : ℝ), (s - a0) * v' s) / 2 =
          ∫ s in a1..(N : ℝ), ((s - a0) / 2) * v' s := by
        rw [← intervalIntegral.integral_div]; refine intervalIntegral.integral_congr fun s _ => by ring
      linarith only [h_b, hm2, h_comb1, h_h0, h_h1]
    let W : ℝ → ℝ := fun s => (s - a0) / 2
    have hsubN : Set.Icc a0 (N : ℝ) ⊆ Set.Icc (0 : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc_left (Nat.cast_nonneg _)
    have hleN : a0 ≤ (N : ℝ) := by linarith only [ha2_eq]
    have hW_int : IntervalIntegrable W MeasureTheory.volume a0 (N : ℝ) :=
      (by dsimp [W]; fun_prop : Continuous W).intervalIntegrable a0 (N : ℝ)
    have hWf_int : IntervalIntegrable (fun s => W s * v' s) MeasureTheory.volume a0 (N : ℝ) :=
      (((by dsimp [W]; fun_prop : Continuous W).continuousOn.mul (hv'_cont.mono hsubN)).mono
        (by rw [Set.uIcc_of_le hleN])).intervalIntegrable
    have hWf2_int : IntervalIntegrable (fun s => W s * v' s ^ 2) MeasureTheory.volume a0 (N : ℝ) :=
      (((by dsimp [W]; fun_prop : Continuous W).continuousOn.mul ((hv'_cont.mono hsubN).pow 2)).mono
        (by rw [Set.uIcc_of_le hleN])).intervalIntegrable
    have hW_mass : ∫ s in a0..(N : ℝ), W s = 1 := by
      have hd : ∀ s ∈ Set.uIcc a0 (N : ℝ), HasDerivAt (fun x => (x - a0) ^ 2 / 4) (W s) s := by
        intro s _
        have h := (((hasDerivAt_id s).sub (hasDerivAt_const s a0)).pow 2).div_const 4
        have hv : (2 : ℕ) * (s - a0) ^ (2 - 1) * (1 - 0) / 4 = W s := by dsimp [W]; norm_num; ring
        simpa only [Pi.sub_apply, id_eq] using hv ▸ h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hW_int, ← ha2_eq]
      ring
    have h_cs := weighted_cs_on_unit_mass a0 (N : ℝ) hleN W v'
      (fun s hs => by dsimp [W]; linarith [hs.1]) hW_int hWf_int hWf2_int hW_mass
    have h_split_Wf : ∫ s in a0..(N : ℝ), W s * v' s =
        (∫ s in a0..a1, ((s - a0) / 2) * v' s) + (∫ s in a1..(N : ℝ), ((s - a0) / 2) * v' s) := by
      have h1 : IntervalIntegrable (fun s => W s * v' s) MeasureTheory.volume a0 a1 :=
        hWf_int.mono_set (by rw [Set.uIcc_of_le (by linarith only [ha1_eq]), Set.uIcc_of_le hleN]; exact Set.Icc_subset_Icc_right (by linarith only [hN1_cast]))
      have h2 : IntervalIntegrable (fun s => W s * v' s) MeasureTheory.volume a1 (N : ℝ) :=
        hWf_int.mono_set (by rw [Set.uIcc_of_le (by linarith only [hN1_cast]), Set.uIcc_of_le hleN]; exact Set.Icc_subset_Icc_left (by linarith only [ha1_eq]))
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have h_split_Wf2 : ∫ s in a0..(N : ℝ), W s * v' s ^ 2 =
        E_up (N - 2) + (E_all (N - 1) - E_dn (N - 1)) := by
      have h1 : IntervalIntegrable (fun s => W s * v' s ^ 2) MeasureTheory.volume a0 a1 :=
        hWf2_int.mono_set (by rw [Set.uIcc_of_le (by linarith only [ha1_eq]), Set.uIcc_of_le hleN]; exact Set.Icc_subset_Icc_right (by linarith only [hN1_cast]))
      have h2 : IntervalIntegrable (fun s => W s * v' s ^ 2) MeasureTheory.volume a1 (N : ℝ) :=
        hWf2_int.mono_set (by rw [Set.uIcc_of_le (by linarith only [hN1_cast]), Set.uIcc_of_le hleN]; exact Set.Icc_subset_Icc_left (by linarith only [ha1_eq]))
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have h_p1 : ∫ s in a0..a1, W s * v' s ^ 2 = E_up (N - 2) := by
        dsimp [E_up, W]; rw [← ha1_eq]
      have h_p2 : ∫ s in a1..(N : ℝ), W s * v' s ^ 2 = E_all (N - 1) - E_dn (N - 1) := by
        have hI_all : IntervalIntegrable (fun s => v' s ^ 2) MeasureTheory.volume a1 (N : ℝ) := by
          have hsub : Set.uIcc a1 (N : ℝ) ⊆ Set.Icc (0 : ℝ) (N : ℝ) := by
            rw [Set.uIcc_of_le (by linarith only [hN1_cast])]; exact Set.Icc_subset_Icc_left (Nat.cast_nonneg _)
          exact ((hv'_cont.mono hsub).pow 2).intervalIntegrable
        have hI_dn : IntervalIntegrable (fun s => (((N : ℝ) - s) / 2) * v' s ^ 2) MeasureTheory.volume a1 (N : ℝ) := by
          have hsub : Set.uIcc a1 (N : ℝ) ⊆ Set.Icc (0 : ℝ) (N : ℝ) := by
            rw [Set.uIcc_of_le (by linarith only [hN1_cast])]; exact Set.Icc_subset_Icc_left (Nat.cast_nonneg _)
          exact (((continuousOn_const.sub continuousOn_id).div_const 2).mul ((hv'_cont.mono hsub).pow 2)).intervalIntegrable
        dsimp [E_all, E_dn]
        rw [hN1_cast, ← intervalIntegral.integral_sub hI_all hI_dn]
        refine intervalIntegral.integral_congr fun s _ => ?_
        dsimp [W]
        have h_w : (s - a0) / 2 = 1 - ((N : ℝ) - s) / 2 := by linarith only [ha2_eq]
        rw [h_w]; ring
      rw [h_p1, h_p2]
    rw [← neg_sq ((m (N - 2) + m (N - 1)) / 2), h_neg_sum, ← h_split_Wf, ← h_split_Wf2]
    exact h_cs
  -- Interior edges `1 ≤ j ≤ N - 2`: `(u (j + 1) - u j) ^ 2 ≤ E_up (j - 1) + E_all j / 2 + E_dn (j + 1)`
  have h_edge_int : ∀ j : ℕ, 1 ≤ j → j + 1 < N →
      (u (j + 1) - u j) ^ 2 ≤ E_up (j - 1) + E_all j / 2 + E_dn (j + 1) := by
    intro j hj1 hjN
    have hj0 : j ≠ 0 := by omega
    have hjN' : j ≠ N := by omega
    have huj : u j = (m (j - 1) + m j) / 2 := by simp [u, hj0, hjN']
    have hneN : j + 1 ≠ N := by omega
    have huj1 : u (j + 1) = (m j + m (j + 1)) / 2 := by simp [u, hneN]
    rw [huj, huj1]
    have h_diff_eq : (m j + m (j + 1)) / 2 - (m (j - 1) + m j) / 2 = (m (j + 1) - m (j - 1)) / 2 := by ring
    rw [h_diff_eq]
    have h_l := (h_ibp (j - 1) (by omega)).2
    have h_c := h_ftc_cell j (by omega)
    have h_r := (h_ibp (j + 1) (by omega)).1
    set a0 : ℝ := ((j - 1 : ℕ) : ℝ)
    set a1 : ℝ := (j : ℝ)
    set a2 : ℝ := (j : ℝ) + 1
    set a3 : ℝ := (j : ℝ) + 2
    have ha01 : a0 + 1 = a1 := by
      dsimp [a0, a1]; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
    have ha12 : a1 + 1 = a2 := rfl
    have ha23 : a2 + 1 = a3 := by dsimp [a2, a3]; ring
    have hj1_cast : ((j + 1 : ℕ) : ℝ) = a2 := by dsimp [a2]; push_cast; ring
    rw [ha01] at h_l
    rw [hj1_cast, ha23] at h_r
    -- Tent probability weight W on `[a0, a3]`
    let W : ℝ → ℝ := fun s =>
      if s ≤ a1 then (s - a0) / 2
      else if s ≤ a2 then (1 : ℝ) / 2
      else (a3 - s) / 2
    have hW_cont : Continuous W := by
      have h_eq : W = fun s => min ((s - a0) / 2) (min ((1 : ℝ) / 2) ((a3 - s) / 2)) := by
        ext s; dsimp [W]
        by_cases h1 : s ≤ a1
        · rw [if_pos h1, min_eq_left]
          exact le_min (by linarith only [h1, ha01]) (by linarith only [h1, ha01, ha12, ha23, hj1_cast])
        · rw [if_neg h1]
          by_cases h2 : s ≤ a2
          · rw [if_pos h2, min_eq_right (le_trans (min_le_left _ _) (by linarith only [h1, ha01])),
              min_eq_left (by linarith only [h2, ha12, ha23])]
          · rw [if_neg h2, min_eq_right (le_trans (min_le_left _ _) (by linarith only [h1, ha01])),
              min_eq_right (by linarith only [h2, ha12, ha23])]
      rw [h_eq]; fun_prop
    have hsub : Set.Icc a0 a3 ⊆ Set.Icc (0 : ℝ) (N : ℝ) := by
      intro x hx
      refine ⟨le_trans (Nat.cast_nonneg _) hx.1, le_trans hx.2 ?_⟩
      dsimp [a3]; exact_mod_cast (by omega : j + 2 ≤ N)
    have hle03 : a0 ≤ a3 := by linarith only [ha01, ha12, ha23, hj1_cast]
    have hW_int : IntervalIntegrable W MeasureTheory.volume a0 a3 := hW_cont.intervalIntegrable a0 a3
    have hWf_int : IntervalIntegrable (fun s => W s * v' s) MeasureTheory.volume a0 a3 :=
      ((hW_cont.continuousOn.mul (hv'_cont.mono hsub)).mono (by rw [Set.uIcc_of_le hle03])).intervalIntegrable
    have hWf2_int : IntervalIntegrable (fun s => W s * v' s ^ 2) MeasureTheory.volume a0 a3 :=
      ((hW_cont.continuousOn.mul ((hv'_cont.mono hsub).pow 2)).mono (by rw [Set.uIcc_of_le hle03])).intervalIntegrable
    have hW_mass : ∫ s in a0..a3, W s = 1 := by
      have h12 : IntervalIntegrable W MeasureTheory.volume a0 a1 := hW_cont.intervalIntegrable a0 a1
      have h23 : IntervalIntegrable W MeasureTheory.volume a1 a2 := hW_cont.intervalIntegrable a1 a2
      have h34 : IntervalIntegrable W MeasureTheory.volume a2 a3 := hW_cont.intervalIntegrable a2 a3
      rw [← intervalIntegral.integral_add_adjacent_intervals (h12.trans h23) h34,
        ← intervalIntegral.integral_add_adjacent_intervals h12 h23]
      have hI1 : ∫ s in a0..a1, W s = 1 / 4 := by
        have hcongr : ∫ s in a0..a1, W s = ∫ s in a0..a1, (s - a0) / 2 := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le (by linarith only [ha01])] at hs
          simp [W, hs.2]
        rw [hcongr]
        have hd : ∀ s ∈ Set.uIcc a0 a1, HasDerivAt (fun x => (x - a0) ^ 2 / 4) ((s - a0) / 2) s := by
          intro s _
          have h := (((hasDerivAt_id s).sub (hasDerivAt_const s a0)).pow 2).div_const 4
          have hv : (2 : ℕ) * (s - a0) ^ (2 - 1) * (1 - 0) / 4 = (s - a0) / 2 := by norm_num; ring
          simpa only [Pi.sub_apply, id_eq] using hv ▸ h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun x => (x - a0) / 2).intervalIntegrable a0 a1),
          ← ha01]
        ring
      have hI2 : ∫ s in a1..a2, W s = 1 / 2 := by
        have hcongr : ∫ s in a1..a2, W s = ∫ s in a1..a2, (1 : ℝ) / 2 := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le (by linarith only [ha12])] at hs
          by_cases h1 : s ≤ a1
          · have hse : s = a1 := le_antisymm h1 hs.1
            subst hse; simp [W]; linarith only [ha01]
          · simp [W, h1, hs.2]
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, ← ha12]; ring
      have hI3 : ∫ s in a2..a3, W s = 1 / 4 := by
        have hcongr : ∫ s in a2..a3, W s = ∫ s in a2..a3, (a3 - s) / 2 := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le (by linarith only [ha23, hj1_cast])] at hs
          have h1 : ¬s ≤ a1 := by linarith only [hs.1, ha12]
          by_cases h2 : s ≤ a2
          · have hse : s = a2 := le_antisymm h2 hs.1
            subst hse; simp [W, h1]; linarith only [ha23, hj1_cast]
          · simp [W, h1, h2]
        rw [hcongr]
        have hd : ∀ s ∈ Set.uIcc a2 a3, HasDerivAt (fun x => -((a3 - x) ^ 2 / 4)) ((a3 - s) / 2) s := by
          intro s _
          have h := ((((hasDerivAt_const s a3).sub (hasDerivAt_id s)).pow 2).div_const 4).neg
          have hv : -((2 : ℕ) * (a3 - s) ^ (2 - 1) * (0 - 1) / 4) = (a3 - s) / 2 := by norm_num; ring
          simpa only [Pi.sub_apply, id_eq] using hv ▸ h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun x => (a3 - x) / 2).intervalIntegrable a2 a3)]
        have hlen : a3 - a2 = 1 := by linarith only [ha23, hj1_cast]
        rw [sub_self, hlen]; ring
      linarith only [hI1, hI2, hI3]
    have h_cs := weighted_cs_on_unit_mass a0 a3 hle03 W v'
      (fun s hs => by
        dsimp [W]; split_ifs with h1 h2 <;> linarith [hs.1, hs.2])
      hW_int hWf_int hWf2_int hW_mass
    have h_Wf_eq : ∫ s in a0..a3, W s * v' s = (m (j + 1) - m (j - 1)) / 2 := by
      have h1 : IntervalIntegrable (fun s => W s * v' s) MeasureTheory.volume a0 a1 :=
        hWf_int.mono_set (by rw [Set.uIcc_of_le (by linarith only [ha01]), Set.uIcc_of_le hle03]; exact Set.Icc_subset_Icc_right (by linarith only [ha12, ha23, hj1_cast]))
      have h2 : IntervalIntegrable (fun s => W s * v' s) MeasureTheory.volume a1 a2 :=
        hWf_int.mono_set (by rw [Set.uIcc_of_le (by linarith only [ha12]), Set.uIcc_of_le hle03]; exact Set.Icc_subset_Icc (by linarith only [ha01]) (by linarith only [ha23, hj1_cast]))
      have h3 : IntervalIntegrable (fun s => W s * v' s) MeasureTheory.volume a2 a3 :=
        hWf_int.mono_set (by rw [Set.uIcc_of_le (by linarith only [ha23, hj1_cast]), Set.uIcc_of_le hle03]; exact Set.Icc_subset_Icc_left (by linarith only [ha01, ha12]))
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hp1 : ∫ s in a0..a1, W s * v' s = (v a1 - m (j - 1)) / 2 := by
        rw [h_l, ← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by linarith only [ha01])] at hs
        simp [W, hs.2]; ring
      have hp2 : ∫ s in a1..a2, W s * v' s = (v a2 - v a1) / 2 := by
        rw [h_c, ← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by linarith only [ha12])] at hs
        by_cases h1 : s ≤ a1
        · have hse : s = a1 := le_antisymm h1 hs.1
          subst hse; simp [W]; have : (a1 - a0) / 2 = 1 / 2 := by linarith only [ha01]
          rw [this]; ring
        · simp [W, h1, hs.2]; ring
      have hp3 : ∫ s in a2..a3, W s * v' s = (m (j + 1) - v a2) / 2 := by
        rw [h_r, ← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by linarith only [ha23, hj1_cast])] at hs
        have h1 : ¬s ≤ a1 := by linarith only [hs.1, ha12]
        by_cases h2 : s ≤ a2
        · have hse : s = a2 := le_antisymm h2 hs.1
          subst hse; simp [W, h1]; have : a3 - a2 = 1 := by linarith only [ha23]
          rw [this]; ring
        · simp [W, h1, h2]; ring
      linarith only [hp1, hp2, hp3]
    have h_Wf2_eq : ∫ s in a0..a3, W s * v' s ^ 2 = E_up (j - 1) + E_all j / 2 + E_dn (j + 1) := by
      have h1 : IntervalIntegrable (fun s => W s * v' s ^ 2) MeasureTheory.volume a0 a1 :=
        hWf2_int.mono_set (by rw [Set.uIcc_of_le (by linarith only [ha01]), Set.uIcc_of_le hle03]; exact Set.Icc_subset_Icc_right (by linarith only [ha12, ha23, hj1_cast]))
      have h2 : IntervalIntegrable (fun s => W s * v' s ^ 2) MeasureTheory.volume a1 a2 :=
        hWf2_int.mono_set (by rw [Set.uIcc_of_le (by linarith only [ha12]), Set.uIcc_of_le hle03]; exact Set.Icc_subset_Icc (by linarith only [ha01]) (by linarith only [ha23, hj1_cast]))
      have h3 : IntervalIntegrable (fun s => W s * v' s ^ 2) MeasureTheory.volume a2 a3 :=
        hWf2_int.mono_set (by rw [Set.uIcc_of_le (by linarith only [ha23, hj1_cast]), Set.uIcc_of_le hle03]; exact Set.Icc_subset_Icc_left (by linarith only [ha01, ha12]))
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hp1 : ∫ s in a0..a1, W s * v' s ^ 2 = E_up (j - 1) := by
        dsimp [E_up]; rw [ha01]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by linarith only [ha01])] at hs
        simp only [W, hs.2, ite_true]; rfl
      have hp2 : ∫ s in a1..a2, W s * v' s ^ 2 = E_all j / 2 := by
        dsimp [E_all]; rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by linarith only [ha12])] at hs
        by_cases h1 : s ≤ a1
        · have hse : s = a1 := le_antisymm h1 hs.1
          subst hse; simp [W]; have : (a1 - a0) / 2 = 1 / 2 := by linarith only [ha01]
          rw [this]; ring
        · simp [W, h1, hs.2]; ring
      have hp3 : ∫ s in a2..a3, W s * v' s ^ 2 = E_dn (j + 1) := by
        dsimp [E_dn]; rw [hj1_cast, ha23]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by linarith only [ha23, hj1_cast])] at hs
        have h1 : ¬s ≤ a1 := by linarith only [hs.1, ha12]
        by_cases h2 : s ≤ a2
        · have hse : s = a2 := le_antisymm h2 hs.1
          subst hse; simp only [W, h1, h2, ite_false, ite_true]
          have : a3 - a2 = 1 := by linarith only [ha23]
          rw [this]
        · simp [W, h1, h2]
      rw [hp1, hp2, hp3]
    rw [← h_Wf_eq, ← h_Wf2_eq]
    exact h_cs
  -- Sum edge bounds and recombine into `∑_{k=0}^{N-1} E_all k = ∫_0^N (v')^2`
  have h_sum_edges :
      ∑ j ∈ Finset.range N, (u (j + 1) - u j) ^ 2 ≤ ∑ k ∈ Finset.range N, E_all k := by
    have h_decomp_lhs :
        ∑ j ∈ Finset.range N, (u (j + 1) - u j) ^ 2 =
          (u 1 - u 0) ^ 2 +
            (∑ j ∈ Finset.Ico 1 (N - 1), (u (j + 1) - u j) ^ 2) +
            (u N - u (N - 1)) ^ 2 := by
      have h_last : ∑ j ∈ Finset.range N, (u (j + 1) - u j) ^ 2 =
          (∑ j ∈ Finset.range (N - 1), (u (j + 1) - u j) ^ 2) + (u N - u (N - 1)) ^ 2 := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
        simp [Finset.sum_range_succ]
      rw [h_last]
      have h_first : ∑ j ∈ Finset.range (N - 1), (u (j + 1) - u j) ^ 2 =
          (u 1 - u 0) ^ 2 + ∑ j ∈ Finset.Ico 1 (N - 1), (u (j + 1) - u j) ^ 2 := by
        have h0_mem : (0 : ℕ) ∈ Finset.range (N - 1) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0_mem]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      rw [h_first]
    have h_mid_le :
        ∑ j ∈ Finset.Ico 1 (N - 1), (u (j + 1) - u j) ^ 2 ≤
          ∑ j ∈ Finset.Ico 1 (N - 1), (E_up (j - 1) + E_all j / 2 + E_dn (j + 1)) :=
      Finset.sum_le_sum fun j hj =>
        h_edge_int j (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega)
    have h_recombine :
        ((E_all 0 - E_up 0) + E_dn 1) +
          (∑ j ∈ Finset.Ico 1 (N - 1), (E_up (j - 1) + E_all j / 2 + E_dn (j + 1))) +
          (E_up (N - 2) + (E_all (N - 1) - E_dn (N - 1))) =
        ∑ k ∈ Finset.range N, E_all k := by
      -- Prove by direct index shifts on `Finset.Ico 1 (N - 1)`
      have h_sum_split :
          ∑ j ∈ Finset.Ico 1 (N - 1), (E_up (j - 1) + E_all j / 2 + E_dn (j + 1)) =
            (∑ j ∈ Finset.Ico 1 (N - 1), E_up (j - 1)) +
              (∑ j ∈ Finset.Ico 1 (N - 1), E_all j / 2) +
              (∑ j ∈ Finset.Ico 1 (N - 1), E_dn (j + 1)) := by
        simp only [Finset.sum_add_distrib]
      have h_shift_up :
          ∑ j ∈ Finset.Ico 1 (N - 1), E_up (j - 1) =
            E_up 0 + (∑ k ∈ Finset.Ico 1 (N - 1), E_up k) - E_up (N - 2) := by
        have hbij : ∑ j ∈ Finset.Ico 1 (N - 1), E_up (j - 1) =
            ∑ k ∈ Finset.range (N - 2), E_up k := by
          refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j hj; simp only [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb h
            have ha' := Finset.mem_Ico.mp (Finset.mem_coe.mp ha)
            have hb' := Finset.mem_Ico.mp (Finset.mem_coe.mp hb)
            dsimp at h; omega
          · intro k hk
            have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
            exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), rfl⟩
        rw [hbij]
        have h_add_end : (∑ k ∈ Finset.range (N - 2), E_up k) + E_up (N - 2) =
            E_up 0 + ∑ k ∈ Finset.Ico 1 (N - 1), E_up k := by
          have h1 : (∑ k ∈ Finset.range (N - 2), E_up k) + E_up (N - 2) =
              ∑ k ∈ Finset.range (N - 1), E_up k := by
            have hne : N - 1 ≠ 0 := by omega
            obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hne
            have h2 : N - 2 = r := by omega
            rw [hr, h2, Finset.sum_range_succ]
          rw [h1]
          have h0_mem : (0 : ℕ) ∈ Finset.range (N - 1) := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ h0_mem]
          congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
        linarith only [h_add_end]
      have h_shift_dn :
          ∑ j ∈ Finset.Ico 1 (N - 1), E_dn (j + 1) =
            (∑ k ∈ Finset.Ico 1 (N - 1), E_dn k) - E_dn 1 + E_dn (N - 1) := by
        have hbij : ∑ j ∈ Finset.Ico 1 (N - 1), E_dn (j + 1) =
            ∑ k ∈ Finset.Ico 2 N, E_dn k := by
          refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j hj; simp only [Finset.mem_Ico] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro a _ b _ h; dsimp at h; omega
          · intro k hk
            have hk' := Finset.mem_Ico.mp (Finset.mem_coe.mp hk)
            exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
        rw [hbij]
        by_cases hN2 : N = 2
        · subst hN2; simp
        · have h_add_start : E_dn 1 + ∑ k ∈ Finset.Ico 2 N, E_dn k =
              (∑ k ∈ Finset.Ico 1 (N - 1), E_dn k) + E_dn (N - 1) := by
            have hL : E_dn 1 + ∑ k ∈ Finset.Ico 2 N, E_dn k = ∑ k ∈ Finset.Ico 1 N, E_dn k := by
              have h1m : (1 : ℕ) ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
              rw [← Finset.add_sum_erase _ _ h1m]
              congr 1
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
            have hR : (∑ k ∈ Finset.Ico 1 (N - 1), E_dn k) + E_dn (N - 1) =
                ∑ k ∈ Finset.Ico 1 N, E_dn k := by
              have hNm : N - 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              rw [add_comm, ← Finset.add_sum_erase _ _ hNm]
              congr 1
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
            rw [hL, hR]
          linarith only [h_add_start]
      have h_mid_total :
          ∑ k ∈ Finset.Ico 1 (N - 1), (E_dn k + E_all k / 2 + E_up k) =
            ∑ k ∈ Finset.Ico 1 (N - 1), E_all k :=
        Finset.sum_congr rfl fun k hk => h_cell_part k (by have := (Finset.mem_Ico.mp hk).2; omega)
      have h_rhs_decomp :
          ∑ k ∈ Finset.range N, E_all k =
            E_all 0 + (∑ k ∈ Finset.Ico 1 (N - 1), E_all k) + E_all (N - 1) := by
        have h_last : ∑ k ∈ Finset.range N, E_all k =
            (∑ k ∈ Finset.range (N - 1), E_all k) + E_all (N - 1) := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
          simp [Finset.sum_range_succ]
        rw [h_last]
        have h0_mem : (0 : ℕ) ∈ Finset.range (N - 1) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0_mem]
        congr 1; congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      simp only [Finset.sum_add_distrib] at h_mid_total
      rw [h_sum_split, h_shift_up, h_shift_dn, h_rhs_decomp]
      linarith only [h_mid_total]
    rw [h_decomp_lhs]
    linarith only [h_edge0, h_mid_le, h_edgeN, h_recombine]
  -- Glue cell integrals `∑_{k=0}^{N-1} ∫_k^{k+1} (v')^2 = ∫_0^N (v')^2`
  have h_glue : ∀ M : ℕ, M ≤ N →
      ∑ k ∈ Finset.range M, E_all k = ∫ s in (0 : ℝ)..(M : ℝ), v' s ^ 2 := by
    intro M hMN
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hI1 : IntervalIntegrable (fun s => v' s ^ 2) MeasureTheory.volume 0 (M : ℝ) := by
        have hsub : Set.uIcc (0 : ℝ) (M : ℝ) ⊆ Set.Icc (0 : ℝ) (N : ℝ) := by
          rw [Set.uIcc_of_le (Nat.cast_nonneg M)]
          exact Set.Icc_subset_Icc_right (by exact_mod_cast (by omega : M ≤ N))
        exact ((hv'_cont.mono hsub).pow 2).intervalIntegrable
      have hI2 : IntervalIntegrable (fun s => v' s ^ 2) MeasureTheory.volume (M : ℝ) ((M : ℝ) + 1) :=
        (((hv'_cont.mono (h_sub_cell M (by omega))).pow 2).mono
          (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
      dsimp [E_all]
      rw [intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
      push_cast; rfl
  rw [← h_glue N le_rfl]
  exact h_sum_edges

/-- Exact glued continuous zero-boundary `N = 40` piecewise-quadratic counterexample proving that
even a fixed translation-coherent lexicographic largest-cell tie rule (`u_i = m_i` on every
interior node `1 ≤ i ≤ 39`, `u_0 = u_40 = 0`, zero alternation) violates `C_R^2 ≤ 4 / 3`:
1. The glued function `f` is continuous on `[0, 40]` with `f 0 = f 40 = 0`, affine on every cell
   `[j, j + 1]` (`j ≠ 1`), and carries the zero-boundary quadratic bubble
   `b(t) = (2/5)(t - 1)(2 - t)` on `[1, 2]`.
2. Its exact cell means are `∫_j^(j+1) f = (v_j + v_{j+1})/2 + δ_{j,1} (1/15)`.
3. Its exact glued `H^1` derivative energy is `∑_{j=0}^{39} ∫_j^(j+1) (f'_j)^2 = 240540 / 162450`.
4. The resulting `lex_plus` interpolant energy ratio is exactly `321469 / 240540 > 4 / 3`. -/
theorem fixed_lex_plus_refutes_four_thirds_exact :
    let N : ℕ := 40
    let b : ℝ → ℝ := fun t => (2 : ℝ) / 5 * (t - 1) * (2 - t)
    let b' : ℝ → ℝ := fun t => (2 : ℝ) / 5 * (3 - 2 * t)
    let v : ℕ → ℝ := fun j =>
      if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 8 / 5
      else (8 : ℝ) / 5 * ((N - j : ℕ) : ℝ) / ((N - 2 : ℕ) : ℝ)
    let cellFn : ℕ → ℝ → ℝ := fun j t =>
      v j + (v (j + 1) - v j) * (t - j) + if j = 1 then b t else 0
    let cellDeriv : ℕ → ℝ → ℝ := fun j t =>
      (v (j + 1) - v j) + if j = 1 then b' t else 0
    let f : ℝ → ℝ := fun t =>
      if t ≤ 0 then 0
      else if 40 ≤ t then 0
      else cellFn (Nat.floor t) t
    let m : ℕ → ℝ := fun j => ∫ t in (j : ℝ)..((j : ℝ) + 1), f t
    let u : ℕ → ℝ := fun i => if i = 0 ∨ i = N then 0 else m i
    let e_in : ℝ := ∑ j ∈ Finset.range N, ∫ t in (j : ℝ)..((j : ℝ) + 1), cellDeriv j t ^ 2
    let e_out : ℝ := ∑ j ∈ Finset.range N, (u (j + 1) - u j) ^ 2
    (f 0 = 0 ∧ f 40 = 0) ∧
    ContinuousOn f (Set.Icc (0 : ℝ) 40) ∧
    (∀ j < N, ∀ t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), f t = cellFn j t) ∧
    (∀ j < N, ∀ t : ℝ, HasDerivAt (cellFn j) (cellDeriv j t) t) ∧
    (∀ j < N, m j = (v j + v (j + 1)) / 2 + if j = 1 then 1 / 15 else 0) ∧
    (e_out / e_in = 321469 / 240540 ∧ (4 : ℝ) / 3 < e_out / e_in) := by
  intro N b b' v cellFn cellDeriv f m u e_in e_out
  have hb_end : b 1 = 0 ∧ b 2 = 0 := ⟨by dsimp [b]; norm_num, by dsimp [b]; norm_num⟩
  have hb_int : ∫ t in (1 : ℝ)..2, b t = 1 / 15 := by
    have hd : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun x => (2 : ℝ) / 5 * (-(x ^ 3 / 3) + 3 / 2 * x ^ 2 - 2 * x))
          (b t) t := by
      intro t _
      have h1 : HasDerivAt (fun x => -(x ^ 3 / 3) + 3 / 2 * x ^ 2 - 2 * x)
          (-(3 * t ^ 2 / 3) + 3 / 2 * (2 * t ^ 1) - 2 * 1) t :=
        (((hasDerivAt_pow 3 t).div_const 3).neg.add ((hasDerivAt_pow 2 t).const_mul (3 / 2))).sub
          ((hasDerivAt_id t).const_mul 2)
      have h2 := h1.const_mul ((2 : ℝ) / 5)
      have hv : (2 : ℝ) / 5 * (-(3 * t ^ 2 / 3) + 3 / 2 * (2 * t ^ 1) - 2 * 1) = b t := by
        dsimp [b]; ring
      rwa [hv] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by dsimp [b]; fun_prop : Continuous b).intervalIntegrable 1 2)]
    norm_num
  have hb_deriv : ∀ t : ℝ, HasDerivAt b (b' t) t := by
    intro t
    have hbeq : b = fun x : ℝ => (2 : ℝ) / 5 * (-(x ^ 2) + 3 * x - 2) := by
      ext x; dsimp [b]; ring
    rw [hbeq]
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) + 3 * x - 2) (-(2 * t ^ 1) + 3 * 1 - 0) t :=
      (((hasDerivAt_pow 2 t).neg).add ((hasDerivAt_id t).const_mul 3)).sub (hasDerivAt_const t (2 : ℝ))
    have h2 := h1.const_mul ((2 : ℝ) / 5)
    have hv : (2 : ℝ) / 5 * (-(2 * t ^ 1) + 3 * 1 - 0) = b' t := by dsimp [b']; ring
    rwa [hv] at h2
  have hb'_int : ∫ t in (1 : ℝ)..2, b' t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hb_deriv t)
      ((by dsimp [b']; fun_prop : Continuous b').intervalIntegrable 1 2), hb_end.1, hb_end.2,
      sub_self]
  have hb'2_int : ∫ t in (1 : ℝ)..2, b' t ^ 2 = 4 / 75 := by
    have hd : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun x => (4 : ℝ) / 25 * (9 * x - 6 * x ^ 2 + 4 / 3 * x ^ 3))
          (b' t ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x => 9 * x - 6 * x ^ 2 + 4 / 3 * x ^ 3)
          (9 * 1 - 6 * (2 * t ^ 1) + 4 / 3 * (3 * t ^ 2)) t :=
        (((hasDerivAt_id t).const_mul 9).sub ((hasDerivAt_pow 2 t).const_mul 6)).add
          ((hasDerivAt_pow 3 t).const_mul (4 / 3))
      have h2 := h1.const_mul ((4 : ℝ) / 25)
      have hv : (4 : ℝ) / 25 * (9 * 1 - 6 * (2 * t ^ 1) + 4 / 3 * (3 * t ^ 2)) = b' t ^ 2 := by
        dsimp [b']; ring
      rwa [hv] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by dsimp [b']; fun_prop : Continuous fun x : ℝ => b' x ^ 2).intervalIntegrable 1 2)]
    norm_num
  have hcell_end : ∀ j < N, cellFn j (j : ℝ) = v j ∧ cellFn j ((j : ℝ) + 1) = v (j + 1) := by
    intro j _
    constructor
    · dsimp [cellFn]
      split_ifs with h1
      · subst h1; simp only [Nat.cast_one, hb_end.1]; ring
      · ring
    · dsimp [cellFn]
      split_ifs with h1
      · subst h1
        have h2 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
        rw [h2, hb_end.2]; ring
      · ring
  have hcell_deriv : ∀ j < N, ∀ t : ℝ, HasDerivAt (cellFn j) (cellDeriv j t) t := by
    intro j _ t
    have hlin : HasDerivAt (fun x : ℝ => v j + (v (j + 1) - v j) * (x - j)) (v (j + 1) - v j) t := by
      have h1 := (((hasDerivAt_id t).sub_const (j : ℝ)).const_mul (v (j + 1) - v j)).const_add (v j)
      simpa only [id_eq, mul_one] using h1
    dsimp [cellFn, cellDeriv]
    split_ifs with h1
    · exact hlin.add (hb_deriv t)
    · simpa only [add_zero] using hlin
  have hf_agree : ∀ j < N, ∀ t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), f t = cellFn j t := by
    intro j hj t ht
    by_cases ht0 : t ≤ 0
    · have hj0 : j = 0 := by
        have : (j : ℝ) ≤ 0 := le_trans ht.1 ht0
        exact_mod_cast le_antisymm this (Nat.cast_nonneg j)
      have hteq : t = 0 := le_antisymm ht0 (by rw [hj0] at ht; simpa using ht.1)
      subst hj0 hteq
      simp only [f, le_refl, ite_true]
      have h0 := (hcell_end 0 hj).1
      simp only [Nat.cast_zero] at h0
      rw [h0]; simp [v]
    · by_cases ht40 : 40 ≤ t
      · have hj39 : j = 39 := by
          have h1 : (40 : ℝ) ≤ (j : ℝ) + 1 := le_trans ht40 ht.2
          have h2 : 39 ≤ j := by
            have : (39 : ℝ) ≤ (j : ℝ) := by linarith only [h1]
            exact_mod_cast this
          omega
        have hteq : t = 40 := by
          have h391 : ((39 : ℕ) : ℝ) + 1 = 40 := by norm_num
          rw [hj39, h391] at ht
          exact le_antisymm ht.2 ht40
        subst hj39 hteq
        simp only [f, ht0, ite_false, le_refl, ite_true]
        have h391 : ((39 : ℕ) : ℝ) + 1 = 40 := by norm_num
        rw [← h391, (hcell_end 39 hj).2]
        simp [v]
      · simp only [f, ht0, ht40, ite_false]
        by_cases hrt : t = (j : ℝ) + 1
        · subst hrt
          have hfl : Nat.floor ((j : ℝ) + 1) = j + 1 := by
            have : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
            rw [← this, Nat.floor_natCast]
          rw [hfl]
          have hj1lt : j + 1 < N := by
            have : (j : ℝ) + 1 < 40 := not_le.mp ht40
            have : j + 1 < 40 := by exact_mod_cast this
            exact this
          have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          rw [← hcast, (hcell_end (j + 1) hj1lt).1, hcast, (hcell_end j hj).2]
        · have hlt : t < (j : ℝ) + 1 := lt_of_le_of_ne ht.2 hrt
          have hfl : Nat.floor t = j := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) ht.1)).mpr ⟨ht.1, hlt⟩
          rw [hfl]
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 40) := by
    have h_ind : ∀ k ≤ N, ContinuousOn f (Set.Icc (0 : ℝ) (k : ℝ)) := by
      intro k hk
      induction k with
      | zero =>
        have hsub : Set.Icc (0 : ℝ) ((0 : ℕ) : ℝ) = {0} := by simp
        rw [hsub]; exact continuousOn_singleton f 0
      | succ r ih =>
        have hcell_cont : ContinuousOn f (Set.Icc (r : ℝ) ((r : ℝ) + 1)) := by
          have hc : Continuous (cellFn r) :=
            continuous_iff_continuousAt.mpr fun t => (hcell_deriv r (by omega) t).continuousAt
          exact hc.continuousOn.congr (hf_agree r (by omega))
        have hunion : Set.Icc (0 : ℝ) ((r + 1 : ℕ) : ℝ) =
            Set.Icc (0 : ℝ) (r : ℝ) ∪ Set.Icc (r : ℝ) ((r : ℝ) + 1) := by
          ext t; simp only [Set.mem_Icc, Set.mem_union, Nat.cast_add, Nat.cast_one]
          constructor
          · intro ⟨h0, h1⟩
            by_cases hr : t ≤ (r : ℝ)
            · exact Or.inl ⟨h0, hr⟩
            · exact Or.inr ⟨le_of_not_ge hr, h1⟩
          · rintro (⟨h0, hr⟩ | ⟨hr, h1⟩)
            · exact ⟨h0, by linarith only [hr]⟩
            · exact ⟨le_trans (Nat.cast_nonneg r) hr, h1⟩
        rw [hunion]
        exact (ih (by omega)).union_of_isClosed hcell_cont isClosed_Icc isClosed_Icc
    simpa [N] using h_ind N le_rfl
  have hm_eq : ∀ j < N, m j = (v j + v (j + 1)) / 2 + if j = 1 then 1 / 15 else 0 := by
    intro j hj
    dsimp [m]
    have hcongr : ∫ t in (j : ℝ)..((j : ℝ) + 1), f t =
        ∫ t in (j : ℝ)..((j : ℝ) + 1), cellFn j t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith only [] : (j : ℝ) ≤ (j : ℝ) + 1)] at ht
      exact hf_agree j hj t ht
    rw [hcongr]
    have haff : ∫ t in (j : ℝ)..((j : ℝ) + 1), (v j + (v (j + 1) - v j) * (t - j)) =
        (v j + v (j + 1)) / 2 := by
      have hd : ∀ t ∈ Set.uIcc (j : ℝ) ((j : ℝ) + 1),
          HasDerivAt (fun x : ℝ => v j * (x - j) + (v (j + 1) - v j) * (x - j) ^ 2 / 2)
            (v j + (v (j + 1) - v j) * (t - j)) t := by
        intro t _
        have h1 := ((hasDerivAt_id t).sub (hasDerivAt_const t (j : ℝ))).const_mul (v j)
        have h2 := ((((hasDerivAt_id t).sub (hasDerivAt_const t (j : ℝ))).pow 2).const_mul (v (j + 1) - v j)).div_const 2
        have hv : v j * (1 - 0) + (v (j + 1) - v j) * ((2 : ℕ) * (t - j) ^ (2 - 1) * (1 - 0)) / 2 =
            v j + (v (j + 1) - v j) * (t - j) := by norm_num; ring
        simpa only [Pi.sub_apply, id_eq] using hv ▸ (h1.add h2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ => v j + (v (j + 1) - v j) * (x - j)).intervalIntegrable _ _)]
      ring
    dsimp [cellFn]
    split_ifs with h1
    · subst h1
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ => v 1 + (v 2 - v 1) * (x - (1 : ℕ))).intervalIntegrable _ _)
        ((by dsimp [b]; fun_prop : Continuous b).intervalIntegrable _ _), haff]
      rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, hb_int]
    · simp only [add_zero]; exact haff
  have he_cell : ∀ j < N,
      ∫ t in (j : ℝ)..((j : ℝ) + 1), cellDeriv j t ^ 2 =
        (v (j + 1) - v j) ^ 2 + if j = 1 then 4 / 75 else 0 := by
    intro j _
    dsimp [cellDeriv]
    split_ifs with h1
    · subst h1
      rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num]
      have hexp : ∀ t : ℝ, ((v (1 + 1) - v 1) + b' t) ^ 2 =
          (v (1 + 1) - v 1) ^ 2 + 2 * (v (1 + 1) - v 1) * b' t + b' t ^ 2 := fun t => by ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_add
        ((by dsimp [b']; fun_prop : Continuous fun t : ℝ => (v (1 + 1) - v 1) ^ 2 + 2 * (v (1 + 1) - v 1) * b' t).intervalIntegrable 1 2)
        ((by dsimp [b']; fun_prop : Continuous fun t : ℝ => b' t ^ 2).intervalIntegrable 1 2),
        intervalIntegral.integral_add
        (intervalIntegrable_const)
        ((by dsimp [b']; fun_prop : Continuous fun t : ℝ => 2 * (v (1 + 1) - v 1) * b' t).intervalIntegrable 1 2),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hb'_int, hb'2_int]
      simp only [smul_eq_mul]; ring
    · simp only [add_zero, intervalIntegral.integral_const, smul_eq_mul]; ring
  have he_in_eq : e_in = (∑ j ∈ Finset.range 40, (v (j + 1) - v j) ^ 2) + 4 / 75 := by
    dsimp [e_in, N]
    rw [Finset.sum_congr rfl fun j hj => he_cell j (Finset.mem_range.mp hj),
      Finset.sum_add_distrib]
    congr 1
    simp [Finset.sum_ite_eq', N]
  have hv_tail : ∀ j : ℕ, 2 ≤ j → j ≤ 40 → v j = (8 : ℝ) / 5 * ((40 - j : ℕ) : ℝ) / 38 := by
    intro j hj2 hj40
    by_cases h2 : j = 2
    · subst h2; simp [v]
    · have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      simp [v, hj0, hj1, h2, N]
  have h_vdiff_tail : ∀ j ∈ Finset.Ico 2 40, v (j + 1) - v j = -(4 : ℝ) / 95 := by
    intro j hj
    have hj2 := (Finset.mem_Ico.mp hj).1
    have hj40 := (Finset.mem_Ico.mp hj).2
    rw [hv_tail (j + 1) (by omega) (by omega), hv_tail j hj2 (by omega)]
    have hsub : ((40 - j : ℕ) : ℝ) = ((40 - (j + 1) : ℕ) : ℝ) + 1 := by
      have : 40 - j = (40 - (j + 1)) + 1 := by omega
      exact_mod_cast this
    rw [hsub]; ring
  have h_ein_val : e_in = 240540 / 162450 := by
    rw [he_in_eq]
    have hsplit : ∑ j ∈ Finset.range 40, (v (j + 1) - v j) ^ 2 =
        (v 1 - v 0) ^ 2 + (v 2 - v 1) ^ 2 + ∑ j ∈ Finset.Ico 2 40, (v (j + 1) - v j) ^ 2 := by
      have h0 : (0 : ℕ) ∈ Finset.range 40 := by decide
      rw [← Finset.add_sum_erase _ _ h0]
      have h1 : (1 : ℕ) ∈ (Finset.range 40).erase 0 := by decide
      rw [← Finset.add_sum_erase _ _ h1, ← add_assoc]
      congr 1
    rw [hsplit]
    have h_tail : ∑ j ∈ Finset.Ico 2 40, (v (j + 1) - v j) ^ 2 = 38 * (-(4 : ℝ) / 95) ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj => by rw [h_vdiff_tail j hj],
        Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      norm_num
    rw [h_tail]
    simp only [v]
    norm_num
  have h_udiff_tail : ∀ j ∈ Finset.Ico 2 39, u (j + 1) - u j = -(4 : ℝ) / 95 := by
    intro j hj
    have hj2 := (Finset.mem_Ico.mp hj).1
    have hj39 := (Finset.mem_Ico.mp hj).2
    have hu1 : u (j + 1) = (v (j + 1) + v (j + 2)) / 2 := by
      dsimp [u, N]
      rw [if_neg (by omega), hm_eq (j + 1) (by omega), if_neg (by omega), add_zero]
    have hu0 : u j = (v j + v (j + 1)) / 2 := by
      dsimp [u, N]
      rw [if_neg (by omega), hm_eq j (by omega), if_neg (by omega), add_zero]
    rw [hu1, hu0]
    have h1 := h_vdiff_tail (j + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have h2 := h_vdiff_tail j (Finset.mem_Ico.mpr ⟨hj2, by omega⟩)
    linarith only [h1, h2]
  have h_eout_val : e_out = 321469 / 162450 := by
    dsimp [e_out, N]
    have hsplit : ∑ j ∈ Finset.range 40, (u (j + 1) - u j) ^ 2 =
        (u 1 - u 0) ^ 2 + (u 2 - u 1) ^ 2 +
          (∑ j ∈ Finset.Ico 2 39, (u (j + 1) - u j) ^ 2) + (u 40 - u 39) ^ 2 := by
      have hlast : ∑ j ∈ Finset.range 40, (u (j + 1) - u j) ^ 2 =
          (∑ j ∈ Finset.range 39, (u (j + 1) - u j) ^ 2) + (u 40 - u 39) ^ 2 := by
        rw [Finset.sum_range_succ]
      rw [hlast]
      congr 1
      have h0 : (0 : ℕ) ∈ Finset.range 39 := by decide
      rw [← Finset.add_sum_erase _ _ h0]
      have h1 : (1 : ℕ) ∈ (Finset.range 39).erase 0 := by decide
      rw [← Finset.add_sum_erase _ _ h1, ← add_assoc]
      congr 1
    rw [hsplit]
    have h_tail : ∑ j ∈ Finset.Ico 2 39, (u (j + 1) - u j) ^ 2 = 37 * (-(4 : ℝ) / 95) ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj => by rw [h_udiff_tail j hj],
        Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      norm_num
    rw [h_tail]
    have hu0 : u 0 = 0 := by simp [u]
    have hu1 : u 1 = 41 / 30 := by
      dsimp [u, N]; rw [hm_eq 1 (by decide)]; simp [v]; norm_num
    have hu2 : u 2 = (v 2 + v 3) / 2 := by
      dsimp [u, N]; rw [hm_eq 2 (by decide)]; simp
    have hu39 : u 39 = (v 39 + v 40) / 2 := by
      dsimp [u, N]; rw [hm_eq 39 (by decide)]; simp
    have hu40 : u 40 = 0 := by simp [u, N]
    rw [hu0, hu1, hu2, hu39, hu40]
    simp only [v]
    norm_num
  refine ⟨⟨by simp [f], by simp [f]⟩, hf_cont, hf_agree, hcell_deriv, hm_eq, ?_⟩
  rw [h_ein_val, h_eout_val]
  constructor <;> norm_num

/-- Exact octree Fortin budget acceptance equivalence and `(r, a) = (10, 4)` margins at `140` and
`150`: `r + √(536 a^2 + 67 (1 + r)^2) ≤ 150 ↔ r ≤ 150 ∧ 536 a^2 ≤ 22433 - 434 r - 66 r^2`,
and at `(10, 4)`, `10 + √16683 < 140 < 150` with squared margins `217` and `2917`. -/
theorem octree_fortin_budget_140_and_150_margins (r a : ℝ) :
    (r + Real.sqrt (536 * a ^ 2 + 67 * (1 + r) ^ 2) ≤ 150 ↔
      r ≤ 150 ∧ 536 * a ^ 2 ≤ 22433 - 434 * r - 66 * r ^ 2) ∧
    (10 + Real.sqrt (536 * (4 : ℝ) ^ 2 + 67 * (1 + 10) ^ 2) < 140 ∧
      (140 - 10 : ℝ) ^ 2 - (536 * 4 ^ 2 + 67 * (1 + 10) ^ 2) = 217 ∧
      (150 - 10 : ℝ) ^ 2 - (536 * 4 ^ 2 + 67 * (1 + 10) ^ 2) = 2917) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · have hrad : 0 ≤ 536 * a ^ 2 + 67 * (1 + r) ^ 2 := by positivity
    constructor
    · intro h
      have hsq_nn : 0 ≤ Real.sqrt (536 * a ^ 2 + 67 * (1 + r) ^ 2) := Real.sqrt_nonneg _
      have hr : r ≤ 150 := by linarith only [h, hsq_nn]
      have hsub : Real.sqrt (536 * a ^ 2 + 67 * (1 + r) ^ 2) ≤ 150 - r := by linarith only [h]
      have hsq := (Real.sqrt_le_left (by linarith only [hr] : 0 ≤ 150 - r)).mp hsub
      refine ⟨hr, ?_⟩; linarith only [hsq]
    · rintro ⟨hr, hpoly⟩
      have hsq : 536 * a ^ 2 + 67 * (1 + r) ^ 2 ≤ (150 - r) ^ 2 := by linarith only [hpoly]
      have hrt := Real.sqrt_le_iff.mpr ⟨by linarith only [hr], hsq⟩
      linarith only [hrt]
  · have hlt : Real.sqrt (536 * (4 : ℝ) ^ 2 + 67 * (1 + 10) ^ 2) < 130 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith only [hlt]

/-! ## Section 3: 2T Fast-Step Helmholtz Kernel, Exact-Base Radii, & Slow-Matching Degeneracy -/

/-- Exact `C¹` whole-line fast-step Helmholtz solution solving `Q - ℓ^2 Q'' = q_L` on `x < 0` and
`Q - ℓ^2 Q'' = q_R` on `x > 0` (i.e., with one-sided step `step(x) = if x ≤ 0 then q_L else q_R`):
proves exact midpoint value `(q_L + q_R)/2`, global `C¹` derivative `HasDerivAt Q (P x) x`
everywhere with `Continuous P` and `P 0 = (q_R - q_L)/(2 ℓ)`, exact `2 × 2` fast matching
determinant `2`, exact ODE satisfaction on `x < 0` and `x > 0`, one-sided pointwise deviation
bounds `|Q x - q_L| ≤ |q_R - q_L| / 2` for `x ≤ 0` and `|Q x - q_R| ≤ |q_R - q_L| / 2` for
`x ≥ 0` with both one-sided trace deviations at `x = 0` equal to `|q_R - q_L| / 2`, and exact
finite-window `L¹` and `L²` integrals `ℓ |q_R - q_L| (1 - e^{-R/ℓ})` and
`(ℓ / 4) (q_R - q_L)^2 (1 - e^{-2 R / ℓ})`. -/
theorem fast_step_helmholtz_exact_c1_and_norms
    (qL qR ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R) :
    let Q : ℝ → ℝ := fun x =>
      if x ≤ 0 then qL + (qR - qL) / 2 * Real.exp (x / ell)
      else qR - (qR - qL) / 2 * Real.exp (-x / ell)
    let P : ℝ → ℝ := fun x =>
      if x ≤ 0 then (qR - qL) / (2 * ell) * Real.exp (x / ell)
      else (qR - qL) / (2 * ell) * Real.exp (-x / ell)
    Q 0 = (qL + qR) / 2 ∧
    Continuous P ∧
    (∀ x, HasDerivAt Q (P x) x) ∧
    (∀ x, x < 0 → HasDerivAt P ((Q x - qL) / ell ^ 2) x) ∧
    (∀ x, 0 < x → HasDerivAt P ((Q x - qR) / ell ^ 2) x) ∧
    ((1 : ℝ) * 1 - (-1) * 1 = 2) ∧
    ((∀ x ≤ 0, |Q x - qL| ≤ |qR - qL| / 2) ∧ (∀ x ≥ 0, |Q x - qR| ≤ |qR - qL| / 2) ∧
      |Q 0 - qL| = |qR - qL| / 2 ∧ |Q 0 - qR| = |qR - qL| / 2) ∧
    ((∫ x in (-R)..0, |Q x - qL|) + (∫ x in (0 : ℝ)..R, |Q x - qR|) =
      ell * |qR - qL| * (1 - Real.exp (-R / ell))) ∧
    ((∫ x in (-R)..0, (Q x - qL) ^ 2) + (∫ x in (0 : ℝ)..R, (Q x - qR) ^ 2) =
      ell / 4 * (qR - qL) ^ 2 * (1 - Real.exp (-2 * R / ell))) := by
  intro Q P
  let QL : ℝ → ℝ := fun x => qL + (qR - qL) / 2 * Real.exp (x / ell)
  let QR : ℝ → ℝ := fun x => qR - (qR - qL) / 2 * Real.exp (-x / ell)
  let PL : ℝ → ℝ := fun x => (qR - qL) / (2 * ell) * Real.exp (x / ell)
  let PR : ℝ → ℝ := fun x => (qR - qL) / (2 * ell) * Real.exp (-x / ell)
  have hQL_d : ∀ x, HasDerivAt QL (PL x) x := by
    intro x
    have h1 := ((hasDerivAt_id x).div_const ell).exp.const_mul ((qR - qL) / 2)
    have h2 := (hasDerivAt_const x qL).add h1
    have hv : 0 + (qR - qL) / 2 * (Real.exp (x / ell) * (1 / ell)) = PL x := by
      dsimp [PL]; field_simp [hell.ne']; ring
    simpa only [id_eq] using hv ▸ h2
  have hQR_d : ∀ x, HasDerivAt QR (PR x) x := by
    intro x
    have h1 := (((hasDerivAt_id x).neg).div_const ell).exp.const_mul ((qR - qL) / 2)
    have h2 := (hasDerivAt_const x qR).sub h1
    have hv : 0 - (qR - qL) / 2 * (Real.exp (-x / ell) * (-1 / ell)) = PR x := by
      dsimp [PR]; field_simp [hell.ne']; ring
    simpa only [Pi.neg_apply, id_eq] using hv ▸ h2
  have hPL_d : ∀ x, HasDerivAt PL ((QL x - qL) / ell ^ 2) x := by
    intro x
    have h1 := ((hasDerivAt_id x).div_const ell).exp.const_mul ((qR - qL) / (2 * ell))
    have hv : (qR - qL) / (2 * ell) * (Real.exp (x / ell) * (1 / ell)) = (QL x - qL) / ell ^ 2 := by
      dsimp [QL]; field_simp [hell.ne']; ring
    simpa only [id_eq] using hv ▸ h1
  have hPR_d : ∀ x, HasDerivAt PR ((QR x - qR) / ell ^ 2) x := by
    intro x
    have h1 := (((hasDerivAt_id x).neg).div_const ell).exp.const_mul ((qR - qL) / (2 * ell))
    have hv : (qR - qL) / (2 * ell) * (Real.exp (-x / ell) * (-1 / ell)) = (QR x - qR) / ell ^ 2 := by
      dsimp [QR]; field_simp [hell.ne']; ring
    simpa only [Pi.neg_apply, id_eq] using hv ▸ h1
  have hQ0 : Q 0 = (qL + qR) / 2 := by simp [Q]; ring
  have hP_cont : Continuous P := by
    have h_eq : P = fun x => (qR - qL) / (2 * ell) * Real.exp (-|x| / ell) := by
      ext x; dsimp [P]
      by_cases hx : x ≤ 0
      · rw [if_pos hx, abs_of_nonpos hx, neg_neg]
      · rw [if_neg hx, abs_of_pos (not_le.mp hx)]
    rw [h_eq]; fun_prop
  have hQ_d0 : HasDerivAt Q (P 0) 0 := by
    have hP0 : P 0 = (qR - qL) / (2 * ell) := by simp [P]
    rw [hP0]
    have hL : HasDerivWithinAt Q ((qR - qL) / (2 * ell)) (Set.Iic 0) 0 := by
      have h0 : PL 0 = (qR - qL) / (2 * ell) := by simp [PL]
      rw [← h0]
      refine (hQL_d 0).hasDerivWithinAt.congr (fun x hx => by simp [Q, QL, Set.mem_Iic.mp hx]) (by simp [Q, QL])
    have hR_w : HasDerivWithinAt Q ((qR - qL) / (2 * ell)) (Set.Ici 0) 0 := by
      have h0 : PR 0 = (qR - qL) / (2 * ell) := by simp [PR]
      rw [← h0]
      refine (hQR_d 0).hasDerivWithinAt.congr (fun x hx => ?_) (by simp [Q, QR]; ring)
      by_cases hle : x ≤ 0
      · have hxe : x = 0 := le_antisymm hle (Set.mem_Ici.mp hx)
        subst hxe; simp [Q, QR]; ring
      · simp [Q, QR, hle]
    have hu := hL.union hR_w
    rw [Set.Iic_union_Ici] at hu
    exact hasDerivWithinAt_univ.mp hu
  refine ⟨hQ0, hP_cont, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hQev : Q =ᶠ[nhds x] QL := by
        filter_upwards [gt_mem_nhds hx] with y hy; simp [Q, QL, hy.le]
      have hPx : P x = PL x := by simp [P, PL, hx.le]
      rw [hPx]; exact (hQL_d x).congr_of_eventuallyEq hQev
    · exact hQ_d0
    · have hQev : Q =ᶠ[nhds x] QR := by
        filter_upwards [lt_mem_nhds hx] with y hy; simp [Q, QR, not_le.mpr hy]
      have hPx : P x = PR x := by simp [P, PR, not_le.mpr hx]
      rw [hPx]; exact (hQR_d x).congr_of_eventuallyEq hQev
  · intro x hx
    have hPev : P =ᶠ[nhds x] PL := by
      filter_upwards [gt_mem_nhds hx] with y hy; simp [P, PL, hy.le]
    have hQx : Q x = QL x := by simp [Q, QL, hx.le]
    rw [hQx]; exact (hPL_d x).congr_of_eventuallyEq hPev
  · intro x hx
    have hPev : P =ᶠ[nhds x] PR := by
      filter_upwards [lt_mem_nhds hx] with y hy; simp [P, PR, not_le.mpr hy]
    have hQx : Q x = QR x := by simp [Q, QR, not_le.mpr hx]
    rw [hQx]; exact (hPR_d x).congr_of_eventuallyEq hPev
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      have hQx : Q x - qL = (qR - qL) / 2 * Real.exp (x / ell) := by simp [Q, hx]
      rw [hQx, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (x / ell) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hx hell.le)
      have hnn : 0 ≤ |qR - qL| / 2 := by positivity
      nlinarith only [hexp, hnn]
    · intro x hx
      by_cases hx0 : x = 0
      · subst hx0; rw [hQ0]
        have : (qL + qR) / 2 - qR = -((qR - qL) / 2) := by ring
        rw [this, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      · have hgt : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hQx : Q x - qR = -((qR - qL) / 2 * Real.exp (-x / ell)) := by
          simp [Q, not_le.mpr hgt]
        rw [hQx, abs_neg, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-x / ell) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith only [hgt]) hell.le)
        have hnn : 0 ≤ |qR - qL| / 2 := by positivity
        nlinarith only [hexp, hnn]
    · rw [hQ0]
      have : (qL + qR) / 2 - qL = (qR - qL) / 2 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · rw [hQ0]
      have : (qL + qR) / 2 - qR = -((qR - qL) / 2) := by ring
      rw [this, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · -- Exact L¹ integral over `[-R, R]`
    have hIL : ∫ x in (-R)..0, |Q x - qL| = ell * |qR - qL| / 2 * (1 - Real.exp (-R / ell)) := by
      have hcongr : ∫ x in (-R)..0, |Q x - qL| =
          ∫ x in (-R)..0, |qR - qL| / 2 * Real.exp (x / ell) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by linarith only [hR])] at hx
        simp only [Q, hx.2, ite_true, add_sub_cancel_left, abs_mul, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
      rw [hcongr]
      have hd : ∀ x ∈ Set.uIcc (-R) 0,
          HasDerivAt (fun y => ell * |qR - qL| / 2 * Real.exp (y / ell))
            (|qR - qL| / 2 * Real.exp (x / ell)) x := by
        intro x _
        have h := ((hasDerivAt_id x).div_const ell).exp.const_mul (ell * |qR - qL| / 2)
        have hv : ell * |qR - qL| / 2 * (Real.exp (x / ell) * (1 / ell)) =
            |qR - qL| / 2 * Real.exp (x / ell) := by field_simp [hell.ne']
        simpa only [id_eq] using hv ▸ h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun y => |qR - qL| / 2 * Real.exp (y / ell)).intervalIntegrable (-R) 0)]
      simp only [zero_div, Real.exp_zero, mul_one]; ring
    have hIR : ∫ x in (0 : ℝ)..R, |Q x - qR| = ell * |qR - qL| / 2 * (1 - Real.exp (-R / ell)) := by
      have hcongr : ∫ x in (0 : ℝ)..R, |Q x - qR| =
          ∫ x in (0 : ℝ)..R, |qR - qL| / 2 * Real.exp (-x / ell) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hR] at hx
        by_cases hx0 : x ≤ 0
        · have hxe : x = 0 := le_antisymm hx0 hx.1
          subst hxe
          simp only [Q, le_refl, ite_true, zero_div, neg_zero, Real.exp_zero, mul_one]
          have h1 : qL + (qR - qL) / 2 - qR = -((qR - qL) / 2) := by ring
          rw [h1, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        · simp only [Q, hx0, ite_false, sub_sub_cancel_left, abs_neg, abs_mul, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
      rw [hcongr]
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun y => -(ell * |qR - qL| / 2 * Real.exp (-y / ell)))
            (|qR - qL| / 2 * Real.exp (-x / ell)) x := by
        intro x _
        have h := (((hasDerivAt_id x).neg).div_const ell).exp.const_mul (ell * |qR - qL| / 2) |>.neg
        have hv : -(ell * |qR - qL| / 2 * (Real.exp (-x / ell) * (-1 / ell))) =
            |qR - qL| / 2 * Real.exp (-x / ell) := by field_simp [hell.ne']
        simpa only [Pi.neg_apply, id_eq] using hv ▸ h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun y => |qR - qL| / 2 * Real.exp (-y / ell)).intervalIntegrable 0 R)]
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; ring
    linarith only [hIL, hIR]
  · -- Exact L² integral over `[-R, R]`
    have hIL2 : ∫ x in (-R)..0, (Q x - qL) ^ 2 =
        ell / 8 * (qR - qL) ^ 2 * (1 - Real.exp (-2 * R / ell)) := by
      have hcongr : ∫ x in (-R)..0, (Q x - qL) ^ 2 =
          ∫ x in (-R)..0, (qR - qL) ^ 2 / 4 * Real.exp (2 * x / ell) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by linarith only [hR])] at hx
        simp only [Q, hx.2, ite_true, add_sub_cancel_left]
        rw [mul_pow, ← Real.exp_nat_mul]
        have harg : (2 : ℕ) * (x / ell) = 2 * x / ell := by push_cast; ring
        rw [harg]; ring
      rw [hcongr]
      have hd : ∀ x ∈ Set.uIcc (-R) 0,
          HasDerivAt (fun y => ell / 8 * (qR - qL) ^ 2 * Real.exp (2 * y / ell))
            ((qR - qL) ^ 2 / 4 * Real.exp (2 * x / ell)) x := by
        intro x _
        have h := (((hasDerivAt_id x).const_mul 2).div_const ell).exp.const_mul (ell / 8 * (qR - qL) ^ 2)
        have hv : ell / 8 * (qR - qL) ^ 2 * (Real.exp (2 * x / ell) * (2 * 1 / ell)) =
            (qR - qL) ^ 2 / 4 * Real.exp (2 * x / ell) := by field_simp [hell.ne']; ring
        simpa only [id_eq] using hv ▸ h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun y => (qR - qL) ^ 2 / 4 * Real.exp (2 * y / ell)).intervalIntegrable (-R) 0)]
      have harg : 2 * (-R) / ell = -2 * R / ell := by ring
      rw [harg]; simp only [mul_zero, zero_div, Real.exp_zero, mul_one]; ring
    have hIR2 : ∫ x in (0 : ℝ)..R, (Q x - qR) ^ 2 =
        ell / 8 * (qR - qL) ^ 2 * (1 - Real.exp (-2 * R / ell)) := by
      have hcongr : ∫ x in (0 : ℝ)..R, (Q x - qR) ^ 2 =
          ∫ x in (0 : ℝ)..R, (qR - qL) ^ 2 / 4 * Real.exp (-2 * x / ell) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hR] at hx
        by_cases hx0 : x ≤ 0
        · have hxe : x = 0 := le_antisymm hx0 hx.1
          subst hxe
          simp only [Q, le_refl, ite_true, zero_div, mul_zero, zero_div, Real.exp_zero, mul_one]
          ring
        · simp only [Q, hx0, ite_false, sub_sub_cancel_left, neg_sq]
          rw [mul_pow, ← Real.exp_nat_mul]
          have harg : (2 : ℕ) * (-x / ell) = -2 * x / ell := by push_cast; ring
          rw [harg]; ring
      rw [hcongr]
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun y => -(ell / 8 * (qR - qL) ^ 2 * Real.exp (-2 * y / ell)))
            ((qR - qL) ^ 2 / 4 * Real.exp (-2 * x / ell)) x := by
        intro x _
        have h := (((hasDerivAt_id x).const_mul (-2)).div_const ell).exp.const_mul (ell / 8 * (qR - qL) ^ 2) |>.neg
        have hv : -(ell / 8 * (qR - qL) ^ 2 * (Real.exp (-2 * x / ell) * (-2 * 1 / ell))) =
            (qR - qL) ^ 2 / 4 * Real.exp (-2 * x / ell) := by field_simp [hell.ne']; ring
        simpa only [Pi.neg_apply, id_eq] using hv ▸ h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun y => (qR - qL) ^ 2 / 4 * Real.exp (-2 * y / ell)).intervalIntegrable 0 R)]
      simp only [mul_zero, zero_div, Real.exp_zero, mul_one]; ring
    linarith only [hIL2, hIR2]

/-- Positive-denominator clearing preserves both strict exact-base contraction tests. -/
theorem exact_base_radii_cleared_checks
    (bn bd m2n m2d cyn cyd cnn cnd rn rd ln ld : ℝ)
    (hb : 0 < bd) (hm : 0 < m2d) (hy : 0 < cyd) (hn : 0 < cnd)
    (hr : 0 < rd) (hl : 0 < ld) :
    let B := bn / bd
    let M₂ := m2n / m2d
    let C_Y := cyn / cyd
    let C_N := cnn / cnd
    let r := rn / rd
    let lam := ln / ld
    let polyPos := 2 * bn * cyn * ln * m2d * cnd * rd ^ 2 +
      2 * bn * cnn * ln * rn * m2d * cyd * rd +
      bn * m2n * rn ^ 2 * cyd * cnd * ld
    let polyNeg := 2 * rn * bd * m2d * cyd * cnd * ld * rd
    let derivPos := bn * cnn * ln * m2d * rd + bn * m2n * rn * cnd * ld
    let derivDen := bd * cnd * ld * m2d * rd
    (polyPos < polyNeg ↔ B * C_Y * lam + (B * C_N * lam - 1) * r + B * M₂ * r ^ 2 / 2 < 0) ∧
    (derivPos < derivDen ↔ B * C_N * lam + B * M₂ * r < 1) := by
  intro B M₂ C_Y C_N r lam polyPos polyNeg derivPos derivDen
  let polyDen := bd * m2d * cyd * cnd * ld * rd ^ 2
  have hp : 0 < polyDen := by dsimp [polyDen]; positivity
  have hd : 0 < derivDen := by dsimp [derivDen]; positivity
  have hpoly :
      (B * C_Y * lam + (B * C_N * lam - 1) * r + B * M₂ * r ^ 2 / 2) *
        (2 * polyDen) = polyPos - polyNeg := by
    dsimp [B, M₂, C_Y, C_N, r, lam, polyDen, polyPos, polyNeg]
    field_simp [hb.ne', hm.ne', hy.ne', hn.ne', hr.ne', hl.ne']
    ring
  have hderiv : (B * C_N * lam + B * M₂ * r) * derivDen = derivPos := by
    dsimp [B, M₂, C_N, r, lam, derivDen, derivPos]
    field_simp [hb.ne', hm.ne', hn.ne', hr.ne', hl.ne']
  constructor
  · rw [← sub_neg, ← hpoly]
    have h := mul_lt_mul_iff_left₀ (show 0 < 2 * polyDen by positivity)
      (c := (0 : ℝ)) (b := B * C_Y * lam + (B * C_N * lam - 1) * r + B * M₂ * r ^ 2 / 2)
    simpa only [zero_mul] using h
  · rw [← hderiv]
    simpa only [one_mul] using
      (mul_lt_mul_iff_left₀ (b := B * C_N * lam + B * M₂ * r) (c := 1) hd)

/-- Unconditional exact-base radii-polynomial contraction: for any positive `(B, M2, CY, CN, r_max)`,
choosing `r = min (r_max / 2) (1 / (2 B M2))` and
`lam = min (1/2) (min (3 r / (8 B (CY + CN r))) (1 / (4 B CN)))` strictly satisfies BOTH
`B * CY * lam + (B * CN * lam - 1) * r + B * M2 * r^2 / 2 < 0` and
`B * CN * lam + B * M2 * r < 1`. -/
theorem two_temp_exact_base_radii_contraction
    (B M2 CY CN r_max : ℝ)
    (hB : 0 < B) (hM2 : 0 < M2) (hCY : 0 < CY) (hCN : 0 < CN) (hrmax : 0 < r_max) :
    let r : ℝ := min (r_max / 2) (1 / (2 * B * M2))
    let lam : ℝ := min ((1 : ℝ) / 2) (min (3 * r / (8 * B * (CY + CN * r))) (1 / (4 * B * CN)))
    0 < r ∧ 0 < lam ∧
    B * CY * lam + (B * CN * lam - 1) * r + B * M2 * r ^ 2 / 2 < 0 ∧
    B * CN * lam + B * M2 * r < 1 := by
  intro r lam
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hlam_pos : 0 < lam := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr_le : r ≤ 1 / (2 * B * M2) := min_le_right _ _
  have hBM2r : B * M2 * r ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hr_le (mul_pos hB hM2).le
    have h2 : B * M2 * (1 / (2 * B * M2)) = 1 / 2 := by field_simp [hB.ne', hM2.ne']
    linarith only [h1, h2]
  have hlam_1 : lam ≤ 3 * r / (8 * B * (CY + CN * r)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hlam_2 : lam ≤ 1 / (4 * B * CN) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hBCNlam : B * CN * lam ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hlam_2 (mul_pos hB hCN).le
    have h2 : B * CN * (1 / (4 * B * CN)) = 1 / 4 := by field_simp [hB.ne', hCN.ne']
    linarith only [h1, h2]
  have h_quad_term : B * (CY + CN * r) * lam ≤ 3 * r / 8 := by
    have hpos : 0 < B * (CY + CN * r) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hlam_1 hpos.le
    have h2 : B * (CY + CN * r) * (3 * r / (8 * B * (CY + CN * r))) = 3 * r / 8 := by
      field_simp [hB.ne', (by positivity : (0 : ℝ) < CY + CN * r).ne']
    linarith only [h1, h2]
  refine ⟨hr_pos, hlam_pos, ?_, ?_⟩
  · have h_r2 : B * M2 * r ^ 2 / 2 ≤ r / 4 := by
      have h1 := mul_le_mul_of_nonneg_right hBM2r hr_pos.le
      nlinarith only [h1]
    have h_expand : B * CY * lam + (B * CN * lam - 1) * r + B * M2 * r ^ 2 / 2 =
        B * (CY + CN * r) * lam - r + B * M2 * r ^ 2 / 2 := by ring
    linarith only [h_expand, h_quad_term, h_r2, hr_pos]
  · linarith only [hBCNlam, hBM2r]

/-- Exact 3-term integral bracket on `Real.log (9 / 7)` certifying the slow trace-matching
degeneracy `∃ A_crit ∈ (15/4, 19/5), A_crit * K - log (9/7) = 0` at the strictly positive,
sonically separated, ion-entropy-admissible jump `(s = 3/2, u_L = 9/10, u_R = 7/10)`. -/
theorem two_temp_slow_matching_degeneracy_sign_change :
    let L : ℝ := Real.log (9 / 7)
    let T : ℝ := (3 : ℝ) / 50 / L
    let J : ℝ := 7 / 5
    let uL : ℝ := 9 / 10
    let uR : ℝ := 7 / 10
    let qL : ℝ := -(3 : ℝ) / 100
    let qR : ℝ := 3 / 100
    let K : ℝ := T * ((uL * (J - uL) - 2 * T) / (uL ^ 2 * qL) -
      (uR * (J - uR) - 2 * T) / (uR ^ 2 * qR))
    (61763 : ℝ) / 245760 < L ∧ L < 4539583 / 18063360 ∧
    0 < (8 * uL ^ 2 - 5 * J * uL + 2 * T) / 3 ∧
    (8 * uR ^ 2 - 5 * J * uR + 2 * T) / 3 < 0 ∧
    0 < uL * (J - uL) - T ∧ 0 < uR * (J - uR) - T ∧
    (uL * (J - uL) - T) ^ 3 * uL ^ 2 < (uR * (J - uR) - T) ^ 3 * uR ^ 2 ∧
    ((15 : ℝ) / 4 * K - L < 0 ∧ 0 < (19 : ℝ) / 5 * K - L) := by
  intro L T J uL uR qL qR K
  -- Express `log (9/7) = ∫_0^{1/8} 2 / (1 - t^2) dt` via FTC on `log ((1 + t) / (1 - t))`
  have h_log_int : L = ∫ t in (0 : ℝ)..((1 : ℝ) / 8), 2 / (1 - t ^ 2) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) ((1 : ℝ) / 8),
        HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      have hq : HasDerivAt (fun x => (1 + x) / (1 - x))
          ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := by
        have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        exact ha.div hb h1mt.ne'
      have hlog := (Real.hasDerivAt_log (div_pos h1pt h1mt).ne').comp t hq
      have hv : ((1 + t) / (1 - t))⁻¹ * ((1 * (1 - t) - (1 + t) * -1) / (1 - t) ^ 2) =
          2 / (1 - t ^ 2) := by
        have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith only [h1mt, h1pt]
        field_simp [h1mt.ne', h1pt.ne', h1mt2]; ring
      rwa [hv] at hlog
    have hcont : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (Set.uIcc 0 (1 / 8)) := by
      refine continuousOn_const.div (continuousOn_const.sub (continuousOn_pow 2)) fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      nlinarith [ht.1, ht.2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    have h_end : Real.log ((1 + (1 : ℝ) / 8) / (1 - 1 / 8)) - Real.log ((1 + 0) / (1 - 0)) = L := by
      dsimp [L]
      have h97 : (1 + (1 : ℝ) / 8) / (1 - 1 / 8) = 9 / 7 := by norm_num
      rw [h97]; simp
    linarith only [hftc, h_end]
  have hI_lo : ∫ t in (0 : ℝ)..((1 : ℝ) / 8), 2 * (1 + t ^ 2 + t ^ 4) = 61763 / 245760 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) ((1 : ℝ) / 8),
        HasDerivAt (fun x => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)) (2 * (1 + t ^ 2 + t ^ 4)) t := by
      intro t _
      have h := (((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).const_mul 2
      have hv : 2 * (1 + (3 : ℕ) * t ^ (3 - 1) / 3 + (5 : ℕ) * t ^ (5 - 1) / 5) =
          2 * (1 + t ^ 2 + t ^ 4) := by norm_num
      simpa only [Pi.add_apply, id_eq] using hv ▸ h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ => 2 * (1 + x ^ 2 + x ^ 4)).intervalIntegrable 0 (1 / 8))]
    norm_num
  have hI_hi : ∫ t in (0 : ℝ)..((1 : ℝ) / 8), 2 * (1 + t ^ 2 + t ^ 4 + (64 : ℝ) / 63 * t ^ 6) =
      4539583 / 18063360 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) ((1 : ℝ) / 8),
        HasDerivAt (fun x => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + (64 : ℝ) / 63 * (x ^ 7 / 7)))
          (2 * (1 + t ^ 2 + t ^ 4 + (64 : ℝ) / 63 * t ^ 6)) t := by
      intro t _
      have h := ((((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).add
        (((hasDerivAt_pow 7 t).div_const 7).const_mul ((64 : ℝ) / 63))).const_mul 2
      have hv : 2 * (1 + (3 : ℕ) * t ^ (3 - 1) / 3 + (5 : ℕ) * t ^ (5 - 1) / 5 +
          (64 : ℝ) / 63 * ((7 : ℕ) * t ^ (7 - 1) / 7)) =
          2 * (1 + t ^ 2 + t ^ 4 + (64 : ℝ) / 63 * t ^ 6) := by norm_num
      simpa only [Pi.add_apply, id_eq] using hv ▸ h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ => 2 * (1 + x ^ 2 + x ^ 4 + (64 : ℝ) / 63 * x ^ 6)).intervalIntegrable 0 (1 / 8))]
    norm_num
  have hcont_mid : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (Set.Icc 0 (1 / 8)) := by
    refine continuousOn_const.div (continuousOn_const.sub (continuousOn_pow 2)) fun t ht => ?_
    nlinarith [ht.1, ht.2]
  have hL_gt : (61763 : ℝ) / 245760 < L := by
    rw [h_log_int, ← hI_lo]
    have hdiff : 0 < ∫ t in (0 : ℝ)..((1 : ℝ) / 8), (2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4)) := by
      refine intervalIntegral.integral_pos (by norm_num)
        (hcont_mid.sub (by fun_prop : Continuous fun x : ℝ => 2 * (1 + x ^ 2 + x ^ 4)).continuousOn)
        (fun t ht => ?_) ⟨1 / 16, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h_id : 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4) = 2 * t ^ 6 / (1 - t ^ 2) := by
        field_simp [hden.ne']; ring
      rw [h_id]; positivity
    rw [intervalIntegral.integral_sub (hcont_mid.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
      ((by fun_prop : Continuous fun x : ℝ => 2 * (1 + x ^ 2 + x ^ 4)).intervalIntegrable 0 (1 / 8))] at hdiff
    linarith only [hdiff]
  have hL_lt : L < 4539583 / 18063360 := by
    rw [h_log_int, ← hI_hi]
    have hdiff : 0 < ∫ t in (0 : ℝ)..((1 : ℝ) / 8),
        (2 * (1 + t ^ 2 + t ^ 4 + (64 : ℝ) / 63 * t ^ 6) - 2 / (1 - t ^ 2)) := by
      refine intervalIntegral.integral_pos (by norm_num)
        ((by fun_prop : Continuous fun x : ℝ => 2 * (1 + x ^ 2 + x ^ 4 + (64 : ℝ) / 63 * x ^ 6)).continuousOn.sub hcont_mid)
        (fun t ht => ?_) ⟨1 / 16, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h_id : 2 * (1 + t ^ 2 + t ^ 4 + (64 : ℝ) / 63 * t ^ 6) - 2 / (1 - t ^ 2) =
          2 * t ^ 6 * (1 - 64 * t ^ 2) / (63 * (1 - t ^ 2)) := by
        field_simp [hden.ne']; ring
      rw [h_id]
      have hnum : 0 ≤ 1 - 64 * t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_nonneg (mul_nonneg (by positivity) hnum) (by positivity)
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ => 2 * (1 + x ^ 2 + x ^ 4 + (64 : ℝ) / 63 * x ^ 6)).intervalIntegrable 0 (1 / 8))
      (hcont_mid.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable] at hdiff
    linarith only [hdiff]
  -- Bound `T = (3/50) / L` and evaluate all signs algebraically
  have hL_pos : 0 < L := by linarith only [hL_gt]
  have hT_gt : (3 : ℝ) / 50 / (4539583 / 18063360) < T :=
    div_lt_div_of_pos_left (by norm_num) hL_pos hL_lt
  have hT_lt : T < (3 : ℝ) / 50 / (61763 / 245760) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hL_gt
  have hK_eq : K = (2600000 : ℝ) / 11907 * T ^ 2 - 1400 / 27 * T := by
    dsimp [K, J, uL, uR, qL, qR]; ring
  have hK_lo : (2600000 : ℝ) / 11907 * ((3 : ℝ) / 50 / (4539583 / 18063360)) ^ 2 -
      1400 / 27 * ((3 : ℝ) / 50 / (4539583 / 18063360)) < K := by
    rw [hK_eq]
    set t0 : ℝ := (3 : ℝ) / 50 / (4539583 / 18063360)
    have h_id : ((2600000 : ℝ) / 11907 * T ^ 2 - 1400 / 27 * T) -
        ((2600000 : ℝ) / 11907 * t0 ^ 2 - 1400 / 27 * t0) =
        (T - t0) * ((2600000 : ℝ) / 11907 * (T + t0) - 1400 / 27) := by ring
    have h1 : 0 < T - t0 := by linarith only [hT_gt]
    have h2 : 0 < (2600000 : ℝ) / 11907 * (T + t0) - 1400 / 27 := by
      have hgt : (3 : ℝ) / 50 / (4539583 / 18063360) < T := hT_gt
      dsimp [t0]; linarith only [hgt]
    have hprod := mul_pos h1 h2
    linarith only [h_id, hprod]
  have hK_hi : K < (2600000 : ℝ) / 11907 * ((3 : ℝ) / 50 / (61763 / 245760)) ^ 2 -
      1400 / 27 * ((3 : ℝ) / 50 / (61763 / 245760)) := by
    rw [hK_eq]
    set t1 : ℝ := (3 : ℝ) / 50 / (61763 / 245760)
    have h_id : ((2600000 : ℝ) / 11907 * t1 ^ 2 - 1400 / 27 * t1) -
        ((2600000 : ℝ) / 11907 * T ^ 2 - 1400 / 27 * T) =
        (t1 - T) * ((2600000 : ℝ) / 11907 * (t1 + T) - 1400 / 27) := by ring
    have h1 : 0 < t1 - T := by linarith only [hT_lt]
    have h2 : 0 < (2600000 : ℝ) / 11907 * (t1 + T) - 1400 / 27 := by
      have hgt : (3 : ℝ) / 50 / (4539583 / 18063360) < T := hT_gt
      dsimp [t1]; linarith only [hgt]
    have hprod := mul_pos h1 h2
    linarith only [h_id, hprod]
  refine ⟨hL_gt, hL_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [J, uL]; linarith only [hT_gt]
  · dsimp [J, uR]; linarith only [hT_lt]
  · dsimp [J, uL]; linarith only [hT_lt]
  · dsimp [J, uR]; linarith only [hT_lt]
  · dsimp [J, uL, uR]
    have hIL_pos : 0 < (9 : ℝ) / 10 * (7 / 5 - 9 / 10) - T := by linarith only [hT_lt]
    have h_lo_R : (251 : ℝ) / 1000 < (7 : ℝ) / 10 * (7 / 5 - 7 / 10) - T := by linarith only [hT_lt]
    have h_hi_L : (9 : ℝ) / 10 * (7 / 5 - 9 / 10) - T < 2113 / 10000 := by linarith only [hT_gt]
    have hL3 : ((9 : ℝ) / 10 * (7 / 5 - 9 / 10) - T) ^ 3 < (2113 / 10000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h_hi_L hIL_pos.le (by norm_num)
    have hR3 : ((251 : ℝ) / 1000) ^ 3 < ((7 : ℝ) / 10 * (7 / 5 - 7 / 10) - T) ^ 3 :=
      pow_lt_pow_left₀ h_lo_R (by norm_num) (by norm_num)
    linarith only [hL3, hR3]
  · linarith only [hK_hi, hL_gt]
  · linarith only [hK_lo, hL_lt]

end Mhd.Frontiers.BoxCoercivityStarContractionFastStep
