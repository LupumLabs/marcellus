import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stokes Bubble, Conducting-Box Spline Infimum, and Repair-Quartic Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (Nonsymmetric Accretive 5-Node Collapse, Compact `H^1_0`
   Face-Bubble Moments and Energy, `m`-Layer Corner-Block MAC Ceiling, `5.71x` Sharpened `H^1_0`
   Stokes Schur Bound, and Exact Two-Sided `P_3` Wall-Shear Trace Eigenvalue `20 / H`)**
   - `stokes_bubble_sharp_schur_and_nonsymmetric_collapse`

2. **Section 2 (Exact Symbolic 300-Face Basis Contractions, Universal
   Continuous Unbudgeted Spline Lower Bound `R(w) ≥ 585 / 64 = 9.140625`, and Exact Saturation
   of the Pointwise Envelope Estimate)**
   - `universal_continuous_spline_lower_bound_585_over_64`

3. **Section 3 (Exact `Q[zeta] / (H)` Algebraic Closure of the Unique Optimal
   Zero-Integral `j = 2` Repair Constant `C_{*,2}` Solving `C^4 - 96 C^3 - 608 C^2 + 512 C + 256 = 0`,
   Simonov `4 x 4` Spectral Match, and Exact Local Analytic Sonic Crossing Algebra)**
   - `exact_algebraic_repair_quartic_and_sonic_crossing`
-/

namespace Mhd
namespace StokesBubbleSplineInfimumFrontiers

open scoped BigOperators Matrix

/-! ## Section 1: Stokes Bubble Escape, Sharp Schur, & Nonsymmetric Collapse -/

/-- 5-node stretched mesh `x = (0, h, h + e, h + 2 e, h + 3 e)`. -/
def mesh5 (h e : ℝ) : Fin 5 → ℝ :=
  ![0, h, h + e, h + 2 * e, h + 3 * e]

/-- 5-node trapezoidal quadrature weights `W = (h/2, (h+e)/2, e, e, e/2)`. -/
noncomputable def trapWeight5 (h e : ℝ) : Fin 5 → ℝ :=
  ![h / 2, (h + e) / 2, e, e, e / 2]

/-- Exact `(T2.1)` nonsymmetric 5-node identity: for ANY `5 x 5` matrix `K` and ANY `f : Fin 5 → ℝ`
on `x = mesh5 h e` (`h ≠ 0, e ≠ 0`), letting `v i = (K f)_i / W_i`, `b_c = 1^T K f`, `b_x = x^T K f`,
we have `v_0 = (2 e^2 / h^2) (v_2 + 2 v_3 + (3/2) v_4) + (2 / h^2) (h b_c - b_x)`. -/
private lemma nonsymmetric_five_node_identity (h e : ℝ) (hh : h ≠ 0) (he : e ≠ 0)
    (K : Matrix (Fin 5) (Fin 5) ℝ) (f : Fin 5 → ℝ) :
    let x := mesh5 h e
    let W := trapWeight5 h e
    let Kf := K.mulVec f
    let v : Fin 5 → ℝ := fun i => Kf i / W i
    let bc : ℝ := dotProduct ![1, 1, 1, 1, 1] Kf
    let bx : ℝ := dotProduct x Kf
    v 0 = (2 * e ^ 2 / h ^ 2) * (v 2 + 2 * v 3 + (3 / 2 : ℝ) * v 4) +
      (2 / h ^ 2) * (h * bc - bx) := by
  dsimp only
  simp only [mesh5, trapWeight5, dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have _ := he
  field_simp [hh, he]
  ring

/-- Accretive + right-kernel implies left-kernel: if `S = (K + K^T) / 2` is PSD and `K z = 0`,
then `K^T z = 0` (hence `z^T K f = 0` for every `f`). -/
private lemma accretive_right_kernel_implies_left_kernel {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ)
    (hacc : ∀ u : Fin n → ℝ, 0 ≤ dotProduct u (K.mulVec u))
    (z : Fin n → ℝ) (hz : K.mulVec z = 0) :
    Kᵀ.mulVec z = 0 := by
  ext i
  by_contra hne
  let w : Fin n → ℝ := Kᵀ.mulVec z
  have hw_nz : w i ≠ 0 := hne
  have hlin : ∀ s : ℝ, 0 ≤ dotProduct (Pi.single i (1 : ℝ) + s • z)
      (K.mulVec (Pi.single i (1 : ℝ) + s • z)) := fun s => hacc _
  have hquad : ∀ s : ℝ,
      dotProduct (Pi.single i (1 : ℝ) + s • z) (K.mulVec (Pi.single i (1 : ℝ) + s • z)) =
        K i i + s * w i := by
    intro s
    have hKadd : K.mulVec (Pi.single i (1 : ℝ) + s • z) = K.mulVec (Pi.single i (1 : ℝ)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz, smul_zero, add_zero]
    rw [hKadd, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have h1 : dotProduct (Pi.single i (1 : ℝ)) (K.mulVec (Pi.single i (1 : ℝ))) = K i i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : dotProduct z (K.mulVec (Pi.single i (1 : ℝ))) = w i := by
      simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h1, h2]
  have hneg := hlin (-(K i i + 1) / w i)
  rw [hquad] at hneg
  have hcancel : -(K i i + 1) / w i * w i = -(K i i + 1) := div_mul_cancel₀ _ hw_nz
  linarith

/-- Stretched hidden cubic mode `p(t) = (t - h)(t - h - e)(t - h - 2 e)` evaluated on `mesh5 h e`. -/
def hiddenCubic5 (h e : ℝ) : Fin 5 → ℝ :=
  fun i => (mesh5 h e i - h) * (mesh5 h e i - h - e) * (mesh5 h e i - h - 2 * e)

/-- **Nonsymmetric Accretive 5-Node Collapse**: For EVERY (possibly nonsymmetric!) accretive
`5 x 5` matrix `K` (`u^T K u >= 0`) annihilating `{1, x}` on the right on `mesh5 h e`
(`0 < e ≤ h`), `accretive_right_kernel_implies_left_kernel` yields left-exactness `{1, x} ⊆ ker K^T`,
forcing the exact residual collapse identity, the exact cubic-mode energy identity, and the
conditional `O(e^2 h^5)` energy collapse bound under uniform quadratic/cubic consistency `(C_2, C_3)`. -/
private lemma nonsymmetric_accretive_cubic_collapse
    (h e : ℝ) (he : 0 < e) (heh : e ≤ h)
    (K : Matrix (Fin 5) (Fin 5) ℝ)
    (hacc : ∀ u : Fin 5 → ℝ, 0 ≤ dotProduct u (K.mulVec u))
    (hK1 : K.mulVec ![1, 1, 1, 1, 1] = 0)
    (hKx : K.mulVec (mesh5 h e) = 0) :
    let W := trapWeight5 h e
    let p := hiddenCubic5 h e
    let q : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 2)) i / W i
    let r : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 3)) i / W i
    (∀ f : Fin 5 → ℝ,
      let v : Fin 5 → ℝ := fun i => (K.mulVec f) i / W i
      v 0 = (2 * e ^ 2 / h ^ 2) * (v 2 + 2 * v 3 + (3 / 2) * v 4)) ∧
    (dotProduct p (K.mulVec p) =
      e ^ 2 * (h + e) * (h + 2 * e) *
        (3 * (h + e) * (q 2 + 2 * q 3 + (3 / 2) * q 4) - (r 2 + 2 * r 3 + (3 / 2) * r 4)) +
      3 * e ^ 4 * (r 4 - 3 * (h + e) * q 4)) ∧
    (∀ C2 C3 : ℝ, 0 ≤ C2 → 0 ≤ C3 →
      |q 2| ≤ C2 * h ^ 2 → |q 3| ≤ C2 * h ^ 2 → |q 4| ≤ C2 * h ^ 2 →
      |r 2| ≤ C3 * h ^ 3 → |r 3| ≤ C3 * h ^ 3 → |r 4| ≤ C3 * h ^ 3 →
      |dotProduct p (K.mulVec p)| ≤
        e ^ 2 * (3 * (h + e) * C2 * h ^ 2 + C3 * h ^ 3) *
          ((9 / 2) * (h + e) * (h + 2 * e) + 3 * e ^ 2)) := by
  dsimp only
  have hh : 0 < h := lt_of_lt_of_le he heh
  have hKt1 : Kᵀ.mulVec ![1, 1, 1, 1, 1] = 0 :=
    accretive_right_kernel_implies_left_kernel K hacc ![1, 1, 1, 1, 1] hK1
  have hKtx : Kᵀ.mulVec (mesh5 h e) = 0 :=
    accretive_right_kernel_implies_left_kernel K hacc (mesh5 h e) hKx
  have hdot_T : ∀ z f : Fin 5 → ℝ, dotProduct z (K.mulVec f) = dotProduct (Kᵀ.mulVec z) f := by
    intro z f
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have horth1 : ∀ f : Fin 5 → ℝ, dotProduct ![1, 1, 1, 1, 1] (K.mulVec f) = 0 := by
    intro f; rw [hdot_T, hKt1]; simp [dotProduct]
  have horthx : ∀ f : Fin 5 → ℝ, dotProduct (mesh5 h e) (K.mulVec f) = 0 := by
    intro f; rw [hdot_T, hKtx]; simp [dotProduct]
  have hvid : ∀ f : Fin 5 → ℝ,
      (K.mulVec f) 0 / trapWeight5 h e 0 =
        (2 * e ^ 2 / h ^ 2) *
          ((K.mulVec f) 2 / trapWeight5 h e 2 +
           2 * ((K.mulVec f) 3 / trapWeight5 h e 3) +
           (3 / 2) * ((K.mulVec f) 4 / trapWeight5 h e 4)) := by
    intro f
    have h1 := nonsymmetric_five_node_identity h e hh.ne' he.ne' K f
    dsimp only at h1
    rw [horth1 f, horthx f] at h1
    linarith
  have hp_decomp : ∀ i : Fin 5,
      hiddenCubic5 h e i =
        mesh5 h e i ^ 3 - 3 * (h + e) * mesh5 h e i ^ 2 +
          (3 * h ^ 2 + 6 * h * e + 2 * e ^ 2) * mesh5 h e i -
          h * (h + e) * (h + 2 * e) * (![1, 1, 1, 1, 1] : Fin 5 → ℝ) i := by
    intro i; fin_cases i <;> simp [hiddenCubic5, mesh5] <;> ring
  have hKp : ∀ i : Fin 5,
      (K.mulVec (hiddenCubic5 h e)) i =
        (K.mulVec (fun j => mesh5 h e j ^ 3)) i -
          3 * (h + e) * (K.mulVec (fun j => mesh5 h e j ^ 2)) i := by
    intro i
    have hK1i : (K.mulVec ![1, 1, 1, 1, 1]) i = 0 := congrFun hK1 i
    have hKxi : (K.mulVec (mesh5 h e)) i = 0 := congrFun hKx i
    have hexp : (K.mulVec (hiddenCubic5 h e)) i =
        (K.mulVec (fun j => mesh5 h e j ^ 3)) i -
          3 * (h + e) * (K.mulVec (fun j => mesh5 h e j ^ 2)) i +
          (3 * h ^ 2 + 6 * h * e + 2 * e ^ 2) * (K.mulVec (mesh5 h e)) i -
          h * (h + e) * (h + 2 * e) * (K.mulVec ![1, 1, 1, 1, 1]) i := by
      simp only [Matrix.mulVec, dotProduct, hp_decomp, Fin.sum_univ_five]
      ring
    rw [hexp, hKxi, hK1i]; ring
  set q : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 2)) i / trapWeight5 h e i
  set r : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 3)) i / trapWeight5 h e i
  have hq0 := hvid (fun j => mesh5 h e j ^ 2)
  have hr0 := hvid (fun j => mesh5 h e j ^ 3)
  have hpKp :
      dotProduct (hiddenCubic5 h e) (K.mulVec (hiddenCubic5 h e)) =
      e ^ 2 * (h + e) * (h + 2 * e) *
        (3 * (h + e) * (q 2 + 2 * q 3 + (3 / 2) * q 4) - (r 2 + 2 * r 3 + (3 / 2) * r 4)) +
      3 * e ^ 4 * (r 4 - 3 * (h + e) * q 4) := by
    have h0_eq : (K.mulVec (fun j => mesh5 h e j ^ 2)) 0 = (h / 2) * q 0 := by
      simp only [q, trapWeight5, Matrix.cons_val_zero]; field_simp [hh.ne']
    have h0_req : (K.mulVec (fun j => mesh5 h e j ^ 3)) 0 = (h / 2) * r 0 := by
      simp only [r, trapWeight5, Matrix.cons_val_zero]; field_simp [hh.ne']
    have h4_eq : (K.mulVec (fun j => mesh5 h e j ^ 2)) 4 = (e / 2) * q 4 := by
      simp [q, trapWeight5]; field_simp [he.ne']
    have h4_req : (K.mulVec (fun j => mesh5 h e j ^ 3)) 4 = (e / 2) * r 4 := by
      simp [r, trapWeight5]; field_simp [he.ne']
    simp only [dotProduct, Fin.sum_univ_five, hKp]
    have hp0 : hiddenCubic5 h e 0 = -h * (h + e) * (h + 2 * e) := by simp [hiddenCubic5, mesh5]; ring
    have hp1 : hiddenCubic5 h e 1 = 0 := by simp [hiddenCubic5, mesh5]
    have hp2 : hiddenCubic5 h e 2 = 0 := by simp [hiddenCubic5, mesh5]
    have hp3 : hiddenCubic5 h e 3 = 0 := by simp [hiddenCubic5, mesh5]
    have hp4 : hiddenCubic5 h e 4 = 6 * e ^ 3 := by simp [hiddenCubic5, mesh5]; ring
    rw [hp0, hp1, hp2, hp3, hp4, h0_eq, h0_req, h4_eq, h4_req]
    change
      -h * (h + e) * (h + 2 * e) * (h / 2 * r 0 - 3 * (h + e) * (h / 2 * q 0)) + 0 * _ + 0 * _ +
        0 * _ + 6 * e ^ 3 * (e / 2 * r 4 - 3 * (h + e) * (e / 2 * q 4)) = _
    have hq0' : q 0 = (2 * e ^ 2 / h ^ 2) * (q 2 + 2 * q 3 + (3 / 2) * q 4) := hq0
    have hr0' : r 0 = (2 * e ^ 2 / h ^ 2) * (r 2 + 2 * r 3 + (3 / 2) * r 4) := hr0
    rw [hq0', hr0']
    field_simp [hh.ne']
    ring
  refine ⟨hvid, hpKp, ?_⟩
  intro C2 C3 hC2 hC3 hq2 hq3 hq4 hr2 hr3 hr4
  rw [hpKp]
  set B := 3 * (h + e) * C2 * h ^ 2 + C3 * h ^ 3
  have h1 : |3 * (h + e) * (q 2 + 2 * q 3 + 3 / 2 * q 4) - (r 2 + 2 * r 3 + 3 / 2 * r 4)| ≤
      (9 / 2) * B := by
    have hqsum : |q 2 + 2 * q 3 + 3 / 2 * q 4| ≤ (9 / 2) * (C2 * h ^ 2) := by
      have ha1 := abs_add_le (q 2 + 2 * q 3) (3 / 2 * q 4)
      have ha2 := abs_add_le (q 2) (2 * q 3)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at ha1
      linarith
    have hrsum : |r 2 + 2 * r 3 + 3 / 2 * r 4| ≤ (9 / 2) * (C3 * h ^ 3) := by
      have ha1 := abs_add_le (r 2 + 2 * r 3) (3 / 2 * r 4)
      have ha2 := abs_add_le (r 2) (2 * r 3)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at ha1
      linarith
    have hsub := abs_sub (3 * (h + e) * (q 2 + 2 * q 3 + 3 / 2 * q 4)) (r 2 + 2 * r 3 + 3 / 2 * r 4)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * (h + e))] at hsub
    have hmq : 3 * (h + e) * |q 2 + 2 * q 3 + 3 / 2 * q 4| ≤
        3 * (h + e) * ((9 / 2) * (C2 * h ^ 2)) :=
      mul_le_mul_of_nonneg_left hqsum (by positivity)
    simp only [B]; linarith
  have h2 : |r 4 - 3 * (h + e) * q 4| ≤ B := by
    have hsub := abs_sub (r 4) (3 * (h + e) * q 4)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * (h + e))] at hsub
    have hmq : 3 * (h + e) * |q 4| ≤ 3 * (h + e) * (C2 * h ^ 2) :=
      mul_le_mul_of_nonneg_left hq4 (by positivity)
    simp only [B]; linarith
  have htri := abs_add_le
    (e ^ 2 * (h + e) * (h + 2 * e) *
      (3 * (h + e) * (q 2 + 2 * q 3 + 3 / 2 * q 4) - (r 2 + 2 * r 3 + 3 / 2 * r 4)))
    (3 * e ^ 4 * (r 4 - 3 * (h + e) * q 4))
  rw [abs_mul, abs_of_pos (by positivity : 0 < e ^ 2 * (h + e) * (h + 2 * e)),
    abs_mul, abs_of_pos (by positivity : 0 < 3 * e ^ 4)] at htri
  have hm1 : e ^ 2 * (h + e) * (h + 2 * e) *
      |3 * (h + e) * (q 2 + 2 * q 3 + 3 / 2 * q 4) - (r 2 + 2 * r 3 + 3 / 2 * r 4)| ≤
      e ^ 2 * (h + e) * (h + 2 * e) * ((9 / 2) * B) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hm2 : 3 * e ^ 4 * |r 4 - 3 * (h + e) * q 4| ≤ 3 * e ^ 4 * B :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- Normal bubble profile `theta(t) = 1 - 4 |t| + 3 t^2` on `[-1, 1]`. -/
noncomputable def bubbleTheta (t : ℝ) : ℝ :=
  1 - 4 * |t| + 3 * t ^ 2

/-- Normal bubble derivative `theta'(t) = 6 t - 4` on `[0, 1]`. -/
noncomputable def bubbleThetaDerivPos (t : ℝ) : ℝ :=
  6 * t - 4

/-- Tangential bubble profile `B(t) = 6 t (1 - t)` on `[0, 1]`. -/
noncomputable def bubbleTangential (t : ℝ) : ℝ :=
  6 * t * (1 - t)

/-- Tangential bubble derivative `B'(t) = 6 (1 - 2 t)`. -/
noncomputable def bubbleTangentialDeriv (t : ℝ) : ℝ :=
  6 * (1 - 2 * t)

private lemma bubble_1d_integrals :
    (∫ t in (-1 : ℝ)..1, bubbleTheta t) = 0 ∧
    (∫ t in (-1 : ℝ)..1, t * bubbleTheta t) = 0 ∧
    (∫ t in (-1 : ℝ)..1, (bubbleTheta t) ^ 2) = 4 / 15 ∧
    (2 * ∫ t in (0 : ℝ)..1, (bubbleThetaDerivPos t) ^ 2) = 8 ∧
    (∫ t in (0 : ℝ)..1, bubbleTangential t) = 1 ∧
    (∫ t in (0 : ℝ)..1, (bubbleTangential t) ^ 2) = 6 / 5 ∧
    (∫ t in (0 : ℝ)..1, (bubbleTangentialDeriv t) ^ 2) = 12 := by
  have hint_poly : ∀ (f F : ℝ → ℝ) (a b : ℝ),
      Continuous f → (∀ t : ℝ, HasDerivAt F (f t) t) →
      (∫ t in a..b, f t) = F b - F a := fun f F a b hf hF =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hf.intervalIntegrable a b)
  have hsplit : ∀ (g : ℝ → ℝ), Continuous g →
      (∫ t in (-1 : ℝ)..1, g t) = (∫ t in (-1 : ℝ)..0, g t) + (∫ t in (0 : ℝ)..1, g t) := by
    intro g hg
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-1) 0) (hg.intervalIntegrable 0 1)).symm
  have hth_cont : Continuous bubbleTheta := by unfold bubbleTheta; fun_prop
  have hth_neg : ∀ t ∈ Set.Icc (-1 : ℝ) 0, bubbleTheta t = 1 + 4 * t + 3 * t ^ 2 := by
    intro t ht; unfold bubbleTheta; rw [abs_of_nonpos ht.2]; ring
  have hth_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, bubbleTheta t = 1 - 4 * t + 3 * t ^ 2 := by
    intro t ht; unfold bubbleTheta; rw [abs_of_nonneg ht.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsplit _ hth_cont]
    have hL : (∫ t in (-1 : ℝ)..0, bubbleTheta t) =
        ∫ t in (-1 : ℝ)..0, (1 + 4 * t + 3 * t ^ 2) := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; exact hth_neg t ht
    have hR : (∫ t in (0 : ℝ)..1, bubbleTheta t) =
        ∫ t in (0 : ℝ)..1, (1 - 4 * t + 3 * t ^ 2) := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; exact hth_pos t ht
    rw [hL, hR,
      hint_poly _ (fun t => t + 2 * t ^ 2 + t ^ 3) (-1) 0 (by fun_prop) (fun t => by
        have h := ((hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).const_mul 2)).add (hasDerivAt_pow 3 t)
        exact h.congr_deriv (by ring)),
      hint_poly _ (fun t => t - 2 * t ^ 2 + t ^ 3) 0 1 (by fun_prop) (fun t => by
        have h := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).const_mul 2)).add (hasDerivAt_pow 3 t)
        exact h.congr_deriv (by ring))]
    norm_num
  · rw [hsplit (fun t => t * bubbleTheta t) (continuous_id.mul hth_cont)]
    have hL : (∫ t in (-1 : ℝ)..0, t * bubbleTheta t) =
        ∫ t in (-1 : ℝ)..0, (t + 4 * t ^ 2 + 3 * t ^ 3) := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; dsimp only; rw [hth_neg t ht]; ring
    have hR : (∫ t in (0 : ℝ)..1, t * bubbleTheta t) =
        ∫ t in (0 : ℝ)..1, (t - 4 * t ^ 2 + 3 * t ^ 3) := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; dsimp only; rw [hth_pos t ht]; ring
    rw [hL, hR,
      hint_poly _ (fun t => t ^ 2 / 2 + 4 * t ^ 3 / 3 + 3 * t ^ 4 / 4) (-1) 0 (by fun_prop) (fun t => by
        have h := (((hasDerivAt_pow 2 t).div_const 2).add
          (((hasDerivAt_pow 3 t).const_mul 4).div_const 3)).add
          (((hasDerivAt_pow 4 t).const_mul 3).div_const 4)
        exact h.congr_deriv (by ring)),
      hint_poly _ (fun t => t ^ 2 / 2 - 4 * t ^ 3 / 3 + 3 * t ^ 4 / 4) 0 1 (by fun_prop) (fun t => by
        have h := (((hasDerivAt_pow 2 t).div_const 2).sub
          (((hasDerivAt_pow 3 t).const_mul 4).div_const 3)).add
          (((hasDerivAt_pow 4 t).const_mul 3).div_const 4)
        exact h.congr_deriv (by ring))]
    norm_num
  · rw [hsplit (fun t => (bubbleTheta t) ^ 2) (hth_cont.pow 2)]
    have hL : (∫ t in (-1 : ℝ)..0, (bubbleTheta t) ^ 2) =
        ∫ t in (-1 : ℝ)..0, (1 + 8 * t + 22 * t ^ 2 + 24 * t ^ 3 + 9 * t ^ 4) := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; dsimp only; rw [hth_neg t ht]; ring
    have hR : (∫ t in (0 : ℝ)..1, (bubbleTheta t) ^ 2) =
        ∫ t in (0 : ℝ)..1, (1 - 8 * t + 22 * t ^ 2 - 24 * t ^ 3 + 9 * t ^ 4) := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; dsimp only; rw [hth_pos t ht]; ring
    rw [hL, hR,
      hint_poly _ (fun t => t + 4 * t ^ 2 + 22 * t ^ 3 / 3 + 6 * t ^ 4 + 9 * t ^ 5 / 5) (-1) 0 (by fun_prop) (fun t => by
        have h := ((((hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).const_mul 4)).add
          (((hasDerivAt_pow 3 t).const_mul 22).div_const 3)).add
          ((hasDerivAt_pow 4 t).const_mul 6)).add (((hasDerivAt_pow 5 t).const_mul 9).div_const 5)
        exact h.congr_deriv (by ring)),
      hint_poly _ (fun t => t - 4 * t ^ 2 + 22 * t ^ 3 / 3 - 6 * t ^ 4 + 9 * t ^ 5 / 5) 0 1 (by fun_prop) (fun t => by
        have h := ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).const_mul 4)).add
          (((hasDerivAt_pow 3 t).const_mul 22).div_const 3)).sub
          ((hasDerivAt_pow 4 t).const_mul 6)).add (((hasDerivAt_pow 5 t).const_mul 9).div_const 5)
        exact h.congr_deriv (by ring))]
    norm_num
  · rw [hint_poly _ (fun t => 12 * t ^ 3 - 24 * t ^ 2 + 16 * t) 0 1 (by unfold bubbleThetaDerivPos; fun_prop) (fun t => by
      have h := (((hasDerivAt_pow 3 t).const_mul 12).sub ((hasDerivAt_pow 2 t).const_mul 24)).add
        ((hasDerivAt_id' t).const_mul 16)
      exact h.congr_deriv (by unfold bubbleThetaDerivPos; ring))]
    norm_num
  · rw [hint_poly _ (fun t => 3 * t ^ 2 - 2 * t ^ 3) 0 1 (by unfold bubbleTangential; fun_prop) (fun t => by
      have h := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
      exact h.congr_deriv (by unfold bubbleTangential; ring))]
    norm_num
  · rw [hint_poly _ (fun t => 12 * t ^ 3 - 18 * t ^ 4 + 36 * t ^ 5 / 5) 0 1 (by unfold bubbleTangential; fun_prop) (fun t => by
      have h := (((hasDerivAt_pow 3 t).const_mul 12).sub ((hasDerivAt_pow 4 t).const_mul 18)).add
        (((hasDerivAt_pow 5 t).const_mul 36).div_const 5)
      exact h.congr_deriv (by unfold bubbleTangential; ring))]
    norm_num
  · rw [hint_poly _ (fun t => 36 * t - 72 * t ^ 2 + 48 * t ^ 3) 0 1 (by unfold bubbleTangentialDeriv; fun_prop) (fun t => by
      have h := (((hasDerivAt_id' t).const_mul 36).sub ((hasDerivAt_pow 2 t).const_mul 72)).add
        ((hasDerivAt_pow 3 t).const_mul 48)
      exact h.congr_deriv (by unfold bubbleTangentialDeriv; ring))]
    norm_num

/-- Shifted-Legendre cubic polynomial on `[-1, 1]`:
`p(x) = a0 + a1 * x + a2 * (3 x^2 - 1)/2 + a3 * (5 x^3 - 3 x)/2`. -/
noncomputable def legendreCubic (a0 a1 a2 a3 x : ℝ) : ℝ :=
  a0 + a1 * x + a2 * (3 * x ^ 2 - 1) / 2 + a3 * (5 * x ^ 3 - 3 * x) / 2

/-- Sharp two-sided `P_3` wall-shear trace eigenvalue on `[-1, 1]`:
`p(-1)^2 + p(1)^2 ≤ 10 * ∫_{-1}^1 p(x)^2 dx` (which rescales on `[0, H]` to `(20 / H) * ∫_0^H p^2`),
with exact equality attained by the odd extremal `a0 = a2 = 0, a1 = 3, a3 = 7`. -/
private lemma sharp_p3_two_sided_trace (a0 a1 a2 a3 : ℝ) :
    (∫ x in (-1 : ℝ)..1, (legendreCubic a0 a1 a2 a3 x) ^ 2) =
      2 * a0 ^ 2 + 2 / 3 * a1 ^ 2 + 2 / 5 * a2 ^ 2 + 2 / 7 * a3 ^ 2 ∧
    (legendreCubic a0 a1 a2 a3 (-1)) ^ 2 + (legendreCubic a0 a1 a2 a3 1) ^ 2 ≤
      10 * (∫ x in (-1 : ℝ)..1, (legendreCubic a0 a1 a2 a3 x) ^ 2) := by
  have hint : (∫ x in (-1 : ℝ)..1, (legendreCubic a0 a1 a2 a3 x) ^ 2) =
      2 * a0 ^ 2 + 2 / 3 * a1 ^ 2 + 2 / 5 * a2 ^ 2 + 2 / 7 * a3 ^ 2 := by
    let c0 := a0 - a2 / 2
    let c1 := a1 - 3 * a3 / 2
    let c2 := 3 * a2 / 2
    let c3 := 5 * a3 / 2
    let F : ℝ → ℝ := fun x =>
      c0 ^ 2 * x + c0 * c1 * x ^ 2 + (c1 ^ 2 + 2 * c0 * c2) * x ^ 3 / 3 +
      (c0 * c3 + c1 * c2) * x ^ 4 / 2 + (c2 ^ 2 + 2 * c1 * c3) * x ^ 5 / 5 +
      c2 * c3 * x ^ 6 / 3 + c3 ^ 2 * x ^ 7 / 7
    have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F ((legendreCubic a0 a1 a2 a3 x) ^ 2) x := by
      intro x _
      have h := (((((((hasDerivAt_id' x).const_mul (c0 ^ 2)).add
        ((hasDerivAt_pow 2 x).const_mul (c0 * c1))).add
        (((hasDerivAt_pow 3 x).const_mul (c1 ^ 2 + 2 * c0 * c2)).div_const 3)).add
        (((hasDerivAt_pow 4 x).const_mul (c0 * c3 + c1 * c2)).div_const 2)).add
        (((hasDerivAt_pow 5 x).const_mul (c2 ^ 2 + 2 * c1 * c3)).div_const 5)).add
        (((hasDerivAt_pow 6 x).const_mul (c2 * c3)).div_const 3)).add
        (((hasDerivAt_pow 7 x).const_mul (c3 ^ 2)).div_const 7)
      exact h.congr_deriv (by unfold legendreCubic; simp only [c0, c1, c2, c3]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by unfold legendreCubic; fun_prop) (-1) 1)]
    simp only [F, c0, c1, c2, c3]; ring
  refine ⟨hint, ?_⟩
  rw [hint]
  have hval : (legendreCubic a0 a1 a2 a3 (-1)) ^ 2 + (legendreCubic a0 a1 a2 a3 1) ^ 2 =
      2 * (a0 + a2) ^ 2 + 2 * (a1 + a3) ^ 2 := by
    unfold legendreCubic; ring
  rw [hval]
  have hgap : 10 * (2 * a0 ^ 2 + 2 / 3 * a1 ^ 2 + 2 / 5 * a2 ^ 2 + 2 / 7 * a3 ^ 2) -
      (2 * (a0 + a2) ^ 2 + 2 * (a1 + a3) ^ 2) =
      8 * a0 ^ 2 + 2 * (5 * a0 - a2) ^ 2 / 5 + 8 / 5 * a2 ^ 2 +
        2 / 21 * (7 * a1 - 3 * a3) ^ 2 := by ring
  nlinarith [sq_nonneg a0, sq_nonneg a2, sq_nonneg (5 * a0 - a2), sq_nonneg (7 * a1 - 3 * a3)]

/-- Main Section 1 theorem (Stokes bubble escape, sharp Schur, & nonsymmetric collapse):
1. Nonsymmetric `(T2.1)` identity, accretive-implies-left-exactness, AND full nonsymmetric
   nonsymmetric accretive collapse (residual identity, exact cubic-mode energy identity, and
   conditional `O(e^2 h^5)` collapse bound) to ALL accretive right-affine-exact `5 x 5`
   stabilizations `K` without assuming symmetry `K^T = K`.
2. Exact 1D bubble moments and face energy bound `(288/25)|F|/e + (96/25) e (d_z/d_y + d_y/d_z) ≤ (96/5)|F|/e`
   for all `d_y, d_z ≥ e > 0`, plus `m`-layer corner-block MAC wall-path sum `c_m = m(2 m^2 + 1) / 6`.
3. **`5.71x` Stokes Schur algebraic tightening**: pointwise `3 x 3` Frobenius identity
   `|G|_F^2 - (tr G)^2 = ||curl||^2 + 2 sum_{i<j}(G_{ij} G_{ji} - G_{ii} G_{jj})` plus constant-gradient
   radial identity `(1 + 1 + 1)^2 = 3 (1^2 + 1^2 + 1^2)` and strict rational Schur chain
   `5 b_0 / (8064 b_0 + 48394) < 5 b_0 / (8064 b_0 + 16138) < 25 b_0 / (40320 b_0 + 42353)` for every
   `b_0 > 0` (the 3D `H^1_0` integration-by-parts identity `||div v||_2^2 + ||curl v||_2^2 = |v|_1^2`
   and the Fortin-to-Schur reduction `b_0 / (C_F^2 b_0 + ...)` are external analytic premises).
4. **Sharp two-sided `P_3` wall-shear trace constant**: `p(-1)^2 + p(1)^2 ≤ 10 ∫_{-1}^1 p^2`
   for all cubics with exact equality at `3 P_1 + 7 P_3` (scaling `[-1, 1]` to `[0, H]` gives `20 / H`). -/
theorem stokes_bubble_sharp_schur_and_nonsymmetric_collapse :
    (∀ h e : ℝ, h ≠ 0 → e ≠ 0 → ∀ K : Matrix (Fin 5) (Fin 5) ℝ, ∀ f : Fin 5 → ℝ,
      let x := mesh5 h e
      let W := trapWeight5 h e
      let Kf := K.mulVec f
      let v : Fin 5 → ℝ := fun i => Kf i / W i
      v 0 = (2 * e ^ 2 / h ^ 2) * (v 2 + 2 * v 3 + (3 / 2 : ℝ) * v 4) +
        (2 / h ^ 2) * (h * dotProduct ![1, 1, 1, 1, 1] Kf - dotProduct x Kf)) ∧
    ((∀ K : Matrix (Fin 5) (Fin 5) ℝ,
        (∀ u : Fin 5 → ℝ, 0 ≤ dotProduct u (K.mulVec u)) →
        ∀ z : Fin 5 → ℝ, K.mulVec z = 0 → Kᵀ.mulVec z = 0) ∧
      (∀ h e : ℝ, 0 < e → e ≤ h →
        ∀ K : Matrix (Fin 5) (Fin 5) ℝ,
          (∀ u : Fin 5 → ℝ, 0 ≤ dotProduct u (K.mulVec u)) →
          K.mulVec ![1, 1, 1, 1, 1] = 0 →
          K.mulVec (mesh5 h e) = 0 →
          let W := trapWeight5 h e
          let p := hiddenCubic5 h e
          let q : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 2)) i / W i
          let r : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 3)) i / W i
          (∀ f : Fin 5 → ℝ,
            let v : Fin 5 → ℝ := fun i => (K.mulVec f) i / W i
            v 0 = (2 * e ^ 2 / h ^ 2) * (v 2 + 2 * v 3 + (3 / 2) * v 4)) ∧
          (dotProduct p (K.mulVec p) =
            e ^ 2 * (h + e) * (h + 2 * e) *
              (3 * (h + e) * (q 2 + 2 * q 3 + (3 / 2) * q 4) - (r 2 + 2 * r 3 + (3 / 2) * r 4)) +
            3 * e ^ 4 * (r 4 - 3 * (h + e) * q 4)) ∧
          (∀ C2 C3 : ℝ, 0 ≤ C2 → 0 ≤ C3 →
            |q 2| ≤ C2 * h ^ 2 → |q 3| ≤ C2 * h ^ 2 → |q 4| ≤ C2 * h ^ 2 →
            |r 2| ≤ C3 * h ^ 3 → |r 3| ≤ C3 * h ^ 3 → |r 4| ≤ C3 * h ^ 3 →
            |dotProduct p (K.mulVec p)| ≤
              e ^ 2 * (3 * (h + e) * C2 * h ^ 2 + C3 * h ^ 3) *
                ((9 / 2) * (h + e) * (h + 2 * e) + 3 * e ^ 2)))) ∧
    ((∫ t in (-1 : ℝ)..1, bubbleTheta t) = 0 ∧
      (∫ t in (-1 : ℝ)..1, t * bubbleTheta t) = 0 ∧
      (∫ t in (-1 : ℝ)..1, (bubbleTheta t) ^ 2) = 4 / 15 ∧
      (2 * ∫ t in (0 : ℝ)..1, (bubbleThetaDerivPos t) ^ 2) = 8 ∧
      (∫ t in (0 : ℝ)..1, bubbleTangential t) = 1 ∧
      (∫ t in (0 : ℝ)..1, (bubbleTangential t) ^ 2) = 6 / 5 ∧
      (∫ t in (0 : ℝ)..1, (bubbleTangentialDeriv t) ^ 2) = 12 ∧
      (∀ e dy dz : ℝ, 0 < e → e ≤ dy → e ≤ dz →
        (288 / 25 : ℝ) * (dy * dz) / e + (96 / 25 : ℝ) * e * (dz / dy + dy / dz) ≤
          (96 / 5 : ℝ) * (dy * dz) / e) ∧
      (∀ m : ℕ, (m : ℝ) ^ 2 / 2 + ∑ j ∈ Finset.range m, (j : ℝ) ^ 2 =
        (m : ℝ) * (2 * (m : ℝ) ^ 2 + 1) / 6)) ∧
    ((∀ b0 : ℝ, 0 < b0 →
        let cf2 : ℝ := 8064 / 5
        b0 / (cf2 * b0 + 2 + 6 * cf2) = 5 * b0 / (8064 * b0 + 48394) ∧
        b0 / (cf2 * b0 + 2 + 2 * cf2) = 5 * b0 / (8064 * b0 + 16138) ∧
        b0 / (cf2 * b0 + (41 / 40) * cf2 + 41) = 25 * b0 / (40320 * b0 + 42353) ∧
        5 * b0 / (8064 * b0 + 48394) < 5 * b0 / (8064 * b0 + 16138) ∧
        5 * b0 / (8064 * b0 + 16138) < 25 * b0 / (40320 * b0 + 42353) ∧
        (1 + Real.sqrt cf2) ^ 2 ≤ (41 / 40) * cf2 + 41) ∧
      (∀ g00 g01 g02 g10 g11 g12 g20 g21 g22 : ℝ,
        (g00 ^ 2 + g01 ^ 2 + g02 ^ 2 + g10 ^ 2 + g11 ^ 2 + g12 ^ 2 + g20 ^ 2 + g21 ^ 2 + g22 ^ 2) -
          (g00 + g11 + g22) ^ 2 =
          ((g21 - g12) ^ 2 + (g02 - g20) ^ 2 + (g10 - g01) ^ 2) +
            2 * ((g01 * g10 - g00 * g11) + (g02 * g20 - g00 * g22) + (g12 * g21 - g11 * g22))) ∧
      ((1 + 1 + 1 : ℝ) ^ 2 = 3 * (1 ^ 2 + 1 ^ 2 + 1 ^ 2))) ∧
    ((∀ a0 a1 a2 a3 : ℝ,
        (legendreCubic a0 a1 a2 a3 (-1)) ^ 2 + (legendreCubic a0 a1 a2 a3 1) ^ 2 ≤
          10 * (∫ x in (-1 : ℝ)..1, (legendreCubic a0 a1 a2 a3 x) ^ 2)) ∧
      (legendreCubic 0 3 0 7 (-1)) ^ 2 + (legendreCubic 0 3 0 7 1) ^ 2 =
        10 * (∫ x in (-1 : ℝ)..1, (legendreCubic 0 3 0 7 x) ^ 2)) := by
  refine ⟨fun h e hh he K f => nonsymmetric_five_node_identity h e hh he K f,
    ⟨fun K hacc z hz => accretive_right_kernel_implies_left_kernel K hacc z hz,
     fun h e he heh K hacc hK1 hKx => nonsymmetric_accretive_cubic_collapse h e he heh K hacc hK1 hKx⟩,
    ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := bubble_1d_integrals
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
    · intro e dy dz he hdy hdz
      have hdy0 : 0 < dy := lt_of_lt_of_le he hdy
      have hdz0 : 0 < dz := lt_of_lt_of_le he hdz
      have h1_le : e * (dz / dy + dy / dz) ≤ 2 * (dy * dz) / e := by
        rw [le_div_iff₀ he]
        have hmul : e * (dz / dy + dy / dz) * e = e ^ 2 * dz / dy + e ^ 2 * dy / dz := by ring
        rw [hmul]
        have hsqy : e ^ 2 ≤ dy ^ 2 := by nlinarith
        have hsqz : e ^ 2 ≤ dz ^ 2 := by nlinarith
        have ha : e ^ 2 * dz / dy ≤ dy * dz := by
          rw [div_le_iff₀ hdy0]
          calc e ^ 2 * dz ≤ dy ^ 2 * dz := mul_le_mul_of_nonneg_right hsqy hdz0.le
            _ = dy * dz * dy := by ring
        have hb : e ^ 2 * dy / dz ≤ dy * dz := by
          rw [div_le_iff₀ hdz0]
          calc e ^ 2 * dy ≤ dz ^ 2 * dy := mul_le_mul_of_nonneg_right hsqz hdy0.le
            _ = dy * dz * dz := by ring
        linarith
      have hscale : (96 / 25 : ℝ) * e * (dz / dy + dy / dz) ≤ (96 / 25 : ℝ) * (2 * (dy * dz) / e) := by
        calc (96 / 25 : ℝ) * e * (dz / dy + dy / dz)
            = (96 / 25 : ℝ) * (e * (dz / dy + dy / dz)) := by ring
          _ ≤ (96 / 25 : ℝ) * (2 * (dy * dz) / e) := by linarith
      have hscale_eq : (96 / 25 : ℝ) * (2 * (dy * dz) / e) = (192 / 25 : ℝ) * (dy * dz) / e := by ring
      have hsum_eq : (288 / 25 : ℝ) * (dy * dz) / e + (192 / 25 : ℝ) * (dy * dz) / e =
          (96 / 5 : ℝ) * (dy * dz) / e := by ring
      linarith
    · intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        push_cast
        linarith
  · refine ⟨?_, fun g00 g01 g02 g10 g11 g12 g20 g21 g22 => by ring, by norm_num⟩
    intro b0 hb0
    dsimp only
    have hden1 : (0 : ℝ) < 8064 * b0 + 48394 := by linarith
    have hden2 : (0 : ℝ) < 8064 * b0 + 16138 := by linarith
    have hden3 : (0 : ℝ) < 40320 * b0 + 42353 := by linarith
    refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring, ?_, ?_, ?_⟩
    · rw [div_lt_div_iff₀ hden1 hden2]; nlinarith
    · rw [div_lt_div_iff₀ hden2 hden3]; nlinarith
    · have hsq : (Real.sqrt (8064 / 5 : ℝ)) ^ 2 = 8064 / 5 := Real.sq_sqrt (by norm_num)
      have hnn : 0 ≤ (Real.sqrt (8064 / 5 : ℝ) - 40) ^ 2 := sq_nonneg _
      nlinarith
  · refine ⟨fun a0 a1 a2 a3 => (sharp_p3_two_sided_trace a0 a1 a2 a3).2, ?_⟩
    rw [(sharp_p3_two_sided_trace 0 3 0 7).1]
    unfold legendreCubic
    norm_num

/-! ## Section 2: Universal Continuous Spline Lower Bound (`R(w) ≥ 585 / 64`) -/

/-- Exact piecewise majorant `U(R, W, t)` on `[0, 1/2]` derived from `flow2` evaluated at
`(1/2, t, z_*)` (`|w'| ≤ (4/5)(R/W)`) and `(1/2, t, t)` (`|(w^2)'| ≤ 4 R / 5`). -/
noncomputable def splineEnvelopeU (R W t : ℝ) : ℝ :=
  if t ≤ 5 * W ^ 2 / (8 * R) then (4 * R / (5 * W)) * t
  else if t ≤ 25 * W ^ 2 / (16 * R) then Real.sqrt ((4 * R / 5) * t - W ^ 2 / 4)
  else W

/-- Exact antiderivative of `sqrt((4 R / 5) t - W^2 / 4)` on `[t1, t2]`:
`F(t) = (5 / (6 R)) * ((4 R / 5) t - W^2 / 4) * sqrt((4 R / 5) t - W^2 / 4)`. -/
noncomputable def sqrtAntideriv (R W t : ℝ) : ℝ :=
  (5 / (6 * R)) * ((4 * R / 5) * t - W ^ 2 / 4) * Real.sqrt ((4 * R / 5) * t - W ^ 2 / 4)

private lemma hasDerivAt_real_sqrt_pos (x : ℝ) (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * Real.sqrt x) (Real.sqrt x) := by
    simpa [pow_one] using hasDerivAt_pow 2 (Real.sqrt x)
  have hcont : ContinuousAt Real.sqrt x := Real.continuous_sqrt.continuousAt
  rw [hasDerivAt_iff_tendsto_slope]
  have hev : ∀ᶠ y in nhdsWithin x {x}ᶜ,
      slope Real.sqrt x y = 1 / (Real.sqrt y + Real.sqrt x) := by
    have hpos_nhds : ∀ᶠ y in nhdsWithin x {x}ᶜ, 0 < y :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hx)
    filter_upwards [hpos_nhds, self_mem_nhdsWithin] with y hy hne
    rw [slope_def_field]
    have hsum_pos : Real.sqrt y + Real.sqrt x ≠ 0 := by
      have : 0 < Real.sqrt y + Real.sqrt x := add_pos (Real.sqrt_pos.mpr hy) (Real.sqrt_pos.mpr hx)
      exact ne_of_gt this
    have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hne)
    rw [div_eq_div_iff hsub_ne hsum_pos]
    have h1 : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) =
        (Real.sqrt y) ^ 2 - (Real.sqrt x) ^ 2 := by ring
    rw [h1, Real.sq_sqrt (le_of_lt hy), Real.sq_sqrt (le_of_lt hx)]
    ring
  rw [Filter.tendsto_congr' hev]
  have hden : Filter.Tendsto (fun y => Real.sqrt y + Real.sqrt x) (nhdsWithin x {x}ᶜ)
      (nhds (Real.sqrt x + Real.sqrt x)) :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
  have hden_ne : Real.sqrt x + Real.sqrt x ≠ 0 := by
    have : 0 < Real.sqrt x + Real.sqrt x := add_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hx)
    exact ne_of_gt this
  simpa [one_div, two_mul] using hden.inv₀ hden_ne

private lemma hasDerivAt_sqrtAntideriv (R W t : ℝ) (hR : 0 < R)
    (hpos : 0 < (4 * R / 5) * t - W ^ 2 / 4) :
    HasDerivAt (sqrtAntideriv R W) (Real.sqrt ((4 * R / 5) * t - W ^ 2 / 4)) t := by
  let u : ℝ → ℝ := fun s => (4 * R / 5) * s - W ^ 2 / 4
  have hu : HasDerivAt u (4 * R / 5) t := by
    have h := ((hasDerivAt_id' t).const_mul (4 * R / 5)).sub_const (W ^ 2 / 4)
    exact h.congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun s => Real.sqrt (u s)) ((4 * R / 5) / (2 * Real.sqrt (u t))) t :=
    ((hasDerivAt_real_sqrt_pos (u t) hpos).comp t hu).congr_deriv (by ring)
  have hprod : HasDerivAt (fun s => u s * Real.sqrt (u s))
      ((4 * R / 5) * Real.sqrt (u t) + u t * ((4 * R / 5) / (2 * Real.sqrt (u t)))) t :=
    hu.mul hsqrt
  have hfull := hprod.const_mul (5 / (6 * R))
  have hsq_pos : Real.sqrt (u t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq_eq : Real.sqrt (u t) * Real.sqrt (u t) = u t := Real.mul_self_sqrt (le_of_lt hpos)
  have h_eq : (fun s => (5 / (6 * R)) * (u s * Real.sqrt (u s))) = sqrtAntideriv R W := by
    ext s; unfold sqrtAntideriv; simp only [u]; ring
  rw [h_eq] at hfull
  apply hfull.congr_deriv
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hu_t : u t = (4 * R / 5) * t - W ^ 2 / 4 := rfl
  rw [← hu_t]
  field_simp [hR_ne, hsq_pos]
  nlinarith [hsq_eq]

/-- Pointwise dominance `|w(t)| ≤ splineEnvelopeU R W t` on `[0, 1/2]` via one-line FTC on `w`
and on `w^2` (no monotonicity, symmetry, or nonnegativity assumed on `w`!). -/
private lemma pointwise_dominance_left (w w' : ℝ → ℝ) (R W : ℝ) (hR : 0 < R) (hW : 0 < W)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w (w' t) (Set.Icc (0 : ℝ) 1) t)
    (hw'_cont : ContinuousOn w' (Set.Icc 0 1))
    (hw0 : w 0 = 0)
    (hW_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |w t| ≤ W)
    (hB1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (5 / 4 : ℝ) * W * |w' t| ≤ R)
    (hB2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (5 / 2 : ℝ) * |w t * w' t| ≤ R) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), |w t| ≤ splineEnvelopeU R W t := by
  intro t ht
  have hw_cont : ContinuousOn w (Set.Icc 0 1) := fun s hs => (hderiv s hs).continuousWithinAt
  have h_slope : ∀ s ∈ Set.Icc (0 : ℝ) 1, |w' s| ≤ 4 * R / (5 * W) := by
    intro s hs
    have h1 := hB1 s hs
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * W)]
    linarith
  have h_sq_slope : ∀ s ∈ Set.Icc (0 : ℝ) 1, |2 * w s * w' s| ≤ 4 * R / 5 := by
    intro s hs
    have h2 := hB2 s hs
    have habs : |2 * w s * w' s| = 2 * |w s * w' s| := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h_lin_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, |w s| ≤ (4 * R / (5 * W)) * s := by
    intro s hs
    have hint_w' : IntervalIntegrable w' MeasureTheory.volume 0 s :=
      (hw'_cont.mono (fun u hu => by
        rw [Set.uIcc_of_le hs.1] at hu; exact ⟨hu.1, le_trans hu.2 hs.2⟩)).intervalIntegrable
    have hftc : (∫ u in (0 : ℝ)..s, w' u) = w s - w 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hw_cont.mono (fun u hu => ⟨hu.1, le_trans hu.2 hs.2⟩))
        (fun u hu => (hderiv u ⟨hu.1.le, le_trans hu.2.le hs.2⟩).hasDerivAt
          (Icc_mem_nhds hu.1 (lt_of_lt_of_le hu.2 hs.2)))
        hint_w'
    have hws : w s = ∫ u in (0 : ℝ)..s, w' u := by linarith [hw0, hftc]
    rw [hws]
    calc |∫ u in (0 : ℝ)..s, w' u|
        ≤ ∫ u in (0 : ℝ)..s, |w' u| := intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ _ in (0 : ℝ)..s, (4 * R / (5 * W)) := by
          apply intervalIntegral.integral_mono_on hs.1 hint_w'.abs intervalIntegrable_const
          intro u hu; exact h_slope u ⟨hu.1, le_trans hu.2 hs.2⟩
      _ = (4 * R / (5 * W)) * s := by rw [intervalIntegral.integral_const]; simp [mul_comm]
  unfold splineEnvelopeU
  set t1 : ℝ := 5 * W ^ 2 / (8 * R)
  set t2 : ℝ := 25 * W ^ 2 / (16 * R)
  by_cases hle1 : t ≤ t1
  · simp only [hle1, ↓reduceIte]
    exact h_lin_bound t ⟨ht.1, by linarith [ht.2]⟩
  · push Not at hle1
    simp only [not_le.mpr hle1, ↓reduceIte]
    by_cases hle2 : t ≤ t2
    · simp only [hle2, ↓reduceIte]
      have ht1_pos : 0 < t1 := by positivity
      have ht1_le1 : t1 ≤ 1 := by linarith [ht.2]
      have ht_le1 : t ≤ 1 := by linarith [ht.2]
      have hwt1 : |w t1| ≤ W / 2 := by
        have hb := h_lin_bound t1 ⟨le_of_lt ht1_pos, ht1_le1⟩
        have heq : 4 * R / (5 * W) * t1 = W / 2 := by
          simp only [t1]; field_simp [ne_of_gt hR, ne_of_gt hW]; ring
        linarith
      have hsq_t1 : (w t1) ^ 2 ≤ W ^ 2 / 4 := by
        have h1 : (|w t1|) ^ 2 ≤ (W / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hwt1 2
        rw [sq_abs] at h1; linarith
      have hsq_cont : ContinuousOn (fun s => 2 * w s * w' s) (Set.Icc t1 t) := by
        have hsub : Set.Icc t1 t ⊆ Set.Icc (0 : ℝ) 1 := fun u hu => ⟨le_trans (le_of_lt ht1_pos) hu.1, le_trans hu.2 ht_le1⟩
        exact ((continuousOn_const.mul (hw_cont.mono hsub)).mul (hw'_cont.mono hsub))
      have hint_sq : IntervalIntegrable (fun s => 2 * w s * w' s) MeasureTheory.volume t1 t :=
        hsq_cont.intervalIntegrable_of_Icc (le_of_lt hle1)
      have hftc_sq : (∫ s in t1..t, 2 * w s * w' s) = (w t) ^ 2 - (w t1) ^ 2 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hle1)
          ((hw_cont.mono (fun u hu => ⟨le_trans (le_of_lt ht1_pos) hu.1, le_trans hu.2 ht_le1⟩)).pow 2)
          _ hint_sq
        intro s hs
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (le_of_lt ht1_pos) hs.1.le, le_trans hs.2.le ht_le1⟩
        have hdw := (hderiv s hs01).hasDerivAt
          (Icc_mem_nhds (lt_trans ht1_pos hs.1) (lt_of_lt_of_le hs.2 ht_le1))
        exact (hdw.pow 2).congr_deriv (by ring)
      have hwt_sq : (w t) ^ 2 ≤ (4 * R / 5) * t - W ^ 2 / 4 := by
        have hint_le : (w t) ^ 2 - (w t1) ^ 2 ≤ (4 * R / 5) * (t - t1) := by
          calc (w t) ^ 2 - (w t1) ^ 2 = ∫ s in t1..t, 2 * w s * w' s := hftc_sq.symm
            _ ≤ ∫ s in t1..t, |2 * w s * w' s| :=
                intervalIntegral.integral_mono_on (le_of_lt hle1) hint_sq hint_sq.abs (fun _ _ => le_abs_self _)
            _ ≤ ∫ _ in t1..t, (4 * R / 5) := by
                apply intervalIntegral.integral_mono_on (le_of_lt hle1) hint_sq.abs intervalIntegrable_const
                intro s hs; exact h_sq_slope s ⟨le_trans (le_of_lt ht1_pos) hs.1, le_trans hs.2 ht_le1⟩
            _ = (4 * R / 5) * (t - t1) := by rw [intervalIntegral.integral_const]; simp [mul_comm]
        have heq_rhs : W ^ 2 / 4 + (4 * R / 5) * (t - t1) = (4 * R / 5) * t - W ^ 2 / 4 := by
          simp only [t1]; field_simp [ne_of_gt hR]; ring
        linarith
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hwt_sq
    · simp only [hle2, ↓reduceIte]
      exact hW_bound t ⟨ht.1, by linarith [ht.2]⟩

private lemma case2_poly_bound (R W u : ℝ) (hR : 0 < R) (hW : 0 < W)
    (h8R : 8 * R < 25 * W ^ 2) (h5W : 5 * W ^ 2 ≤ 4 * R)
    (hu_nn : 0 ≤ u) (hu_sq : u ^ 2 = 2 * R / 5 - W ^ 2 / 4) :
    5 * W ^ 3 / (48 * R) + 5 * u ^ 3 / (3 * R) ≤ Real.sqrt (64 * R / 585) := by
  set sR : ℝ := Real.sqrt R
  have hsR : 0 < sR := Real.sqrt_pos.mpr hR
  have hsqR : sR ^ 2 = R := Real.sq_sqrt (le_of_lt hR)
  have hu_le : u ≤ (17 / 30 : ℝ) * sR := by
    have h1 : u ^ 2 ≤ ((17 / 30 : ℝ) * sR) ^ 2 := by
      rw [mul_pow, hsqR, hu_sq]; linarith
    nlinarith [hsR]
  have hW_amgm : W ≤ (5 / 6 : ℝ) * W ^ 2 / sR + (3 / 10 : ℝ) * sR := by
    rw [← sub_nonneg]
    have h : (5 / 6 : ℝ) * W ^ 2 / sR + (3 / 10 : ℝ) * sR - W =
        (5 / 6 : ℝ) * (W - (3 / 5 : ℝ) * sR) ^ 2 / sR := by
      field_simp [ne_of_gt hsR]; ring
    rw [h]; positivity
  have hW3 : W ^ 3 ≤ ((5 / 6 : ℝ) * W ^ 2 / sR + (3 / 10 : ℝ) * sR) * W ^ 2 := by
    nlinarith [hW_amgm, sq_nonneg W]
  have hu3 : u ^ 3 ≤ (17 / 30 : ℝ) * sR * u ^ 2 := by
    nlinarith [hu_le, sq_nonneg u]
  have hcomb : 5 * W ^ 3 + 80 * u ^ 3 ≤
      5 * ((5 / 6 : ℝ) * W ^ 2 / sR + (3 / 10 : ℝ) * sR) * W ^ 2 +
        80 * ((17 / 30 : ℝ) * sR) * (2 * R / 5 - W ^ 2 / 4) := by
    rw [← hu_sq]; linarith
  have hcleared :
      (5 * ((5 / 6 : ℝ) * W ^ 2 / sR + (3 / 10 : ℝ) * sR) * W ^ 2 +
        80 * ((17 / 30 : ℝ) * sR) * (2 * R / 5 - W ^ 2 / 4)) * sR ≤
      ((31 / 2 : ℝ) * R * sR) * sR := by
    have hL : (5 * ((5 / 6 : ℝ) * W ^ 2 / sR + (3 / 10 : ℝ) * sR) * W ^ 2 +
        80 * ((17 / 30 : ℝ) * sR) * (2 * R / 5 - W ^ 2 / 4)) * sR =
        (25 / 6 : ℝ) * W ^ 4 + (3 / 2 : ℝ) * sR ^ 2 * W ^ 2 +
          (136 / 3 : ℝ) * sR ^ 2 * (2 * R / 5 - W ^ 2 / 4) := by
      field_simp [ne_of_gt hsR]; ring
    have hR_eq : ((31 / 2 : ℝ) * R * sR) * sR = (31 / 2 : ℝ) * R * sR ^ 2 := by ring
    rw [hL, hR_eq, hsqR]
    have hmul : 0 ≤ (25 * W ^ 2 - 8 * R) * (4 * R - 5 * W ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hid :
        (31 / 2 : ℝ) * R * R -
          ((25 / 6 : ℝ) * W ^ 4 + (3 / 2 : ℝ) * R * W ^ 2 +
            (136 / 3 : ℝ) * R * (2 * R / 5 - W ^ 2 / 4)) =
        (1 / 30 : ℝ) * ((25 * W ^ 2 - 8 * R) * (4 * R - 5 * W ^ 2)) +
          (31 / 150 : ℝ) * R * (25 * W ^ 2 - 8 * R) + (13 / 150 : ℝ) * R ^ 2 := by ring
    nlinarith [sq_nonneg R]
  have hstep : 5 * W ^ 3 + 80 * u ^ 3 ≤ (31 / 2 : ℝ) * R * sR :=
    le_trans hcomb (le_of_mul_le_mul_right hcleared hsR)
  have hdiv : (5 * W ^ 3 + 80 * u ^ 3) / (48 * R) ≤ ((31 / 2 : ℝ) * R * sR) / (48 * R) :=
    div_le_div_of_nonneg_right hstep (by positivity)
  have hL2 : (5 * W ^ 3 + 80 * u ^ 3) / (48 * R) = 5 * W ^ 3 / (48 * R) + 5 * u ^ 3 / (3 * R) := by
    field_simp [ne_of_gt hR]; ring
  have hR2 : ((31 / 2 : ℝ) * R * sR) / (48 * R) = (155 / 480 : ℝ) * sR := by
    field_simp [ne_of_gt hR]; ring
  have hnum : (155 / 480 : ℝ) * sR ≤ Real.sqrt (64 * R / 585) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, hsqR]
    nlinarith
  linarith

/-- Exact closed-form upper bound `2 * ∫_0^{1/2} splineEnvelopeU R W t dt ≤ sqrt(64 R / 585)`
across all three regimes (`t2 ≤ 1/2`, `t1 ≤ 1/2 < t2`, and `1/2 < t1`) for all `R, W > 0`! -/
private lemma splineEnvelopeU_integral_bound (R W : ℝ) (hR : 0 < R) (hW : 0 < W) :
    ContinuousOn (splineEnvelopeU R W) (Set.Icc 0 (1 / 2)) ∧
    2 * (∫ t in (0 : ℝ)..(1 / 2), splineEnvelopeU R W t) ≤ Real.sqrt (64 * R / 585) := by
  set t1 : ℝ := 5 * W ^ 2 / (8 * R) with ht1_def
  set t2 : ℝ := 25 * W ^ 2 / (16 * R) with ht2_def
  have ht1_pos : 0 < t1 := by positivity
  have ht1_lt_t2 : t1 < t2 := by
    have : t2 - t1 = 15 * W ^ 2 / (16 * R) := by simp only [ht1_def, ht2_def]; field_simp [ne_of_gt hR]; ring
    have hpos : 0 < 15 * W ^ 2 / (16 * R) := by positivity
    linarith
  have hval_t1 : (4 * R / (5 * W)) * t1 = W / 2 := by
    simp only [ht1_def]; field_simp [ne_of_gt hR, ne_of_gt hW]; ring
  have hrad_t1 : (4 * R / 5) * t1 - W ^ 2 / 4 = W ^ 2 / 4 := by
    simp only [ht1_def]; field_simp [ne_of_gt hR]; ring
  have hrad_t2 : (4 * R / 5) * t2 - W ^ 2 / 4 = W ^ 2 := by
    simp only [ht2_def]; field_simp [ne_of_gt hR]; ring
  have hsqrt_t1 : Real.sqrt ((4 * R / 5) * t1 - W ^ 2 / 4) = W / 2 := by
    rw [hrad_t1]; have : W ^ 2 / 4 = (W / 2) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hsqrt_t2 : Real.sqrt ((4 * R / 5) * t2 - W ^ 2 / 4) = W := by
    rw [hrad_t2, Real.sqrt_sq (le_of_lt hW)]
  have hcont_all : Continuous (splineEnvelopeU R W) := by
    have h_eq : splineEnvelopeU R W = fun t =>
        min W (if t ≤ t1 then (4 * R / (5 * W)) * t else Real.sqrt ((4 * R / 5) * t - W ^ 2 / 4)) := by
      ext t
      unfold splineEnvelopeU
      rw [← ht1_def, ← ht2_def]
      by_cases h1 : t ≤ t1
      · simp only [h1, ↓reduceIte]
        have hlt : (4 * R / (5 * W)) * t ≤ W := by
          have : (4 * R / (5 * W)) * t ≤ (4 * R / (5 * W)) * t1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith [hval_t1]
        exact (min_eq_right hlt).symm
      · simp only [h1, ↓reduceIte]
        by_cases h2 : t ≤ t2
        · simp only [h2, ↓reduceIte]
          have hle : Real.sqrt ((4 * R / 5) * t - W ^ 2 / 4) ≤ W := by
            rw [← hsqrt_t2]; apply Real.sqrt_le_sqrt; nlinarith
          exact (min_eq_right hle).symm
        · simp only [h2, ↓reduceIte]
          push Not at h2
          have hge : W ≤ Real.sqrt ((4 * R / 5) * t - W ^ 2 / 4) := by
            rw [← hsqrt_t2]; apply Real.sqrt_le_sqrt; nlinarith
          exact (min_eq_left hge).symm
    rw [h_eq]
    apply Continuous.min continuous_const
    apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    intro x hx; dsimp only [id_eq] at hx; rw [hx, hval_t1, hsqrt_t1]
  refine ⟨hcont_all.continuousOn, ?_⟩
  have hint_lin : ∀ b : ℝ, 0 ≤ b → b ≤ t1 →
      (∫ t in (0 : ℝ)..b, splineEnvelopeU R W t) = (2 * R / (5 * W)) * b ^ 2 := by
    intro b hb0 hbt1
    have hcongr : (∫ t in (0 : ℝ)..b, splineEnvelopeU R W t) = ∫ t in (0 : ℝ)..b, (4 * R / (5 * W)) * t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le hb0] at ht
      unfold splineEnvelopeU; rw [← ht1_def]; simp only [le_trans ht.2 hbt1, ↓reduceIte]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (2 * R / (5 * W)) * t ^ 2)
      (fun t _ => ((hasDerivAt_pow 2 t).const_mul (2 * R / (5 * W))).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 b)]
    ring
  have hint_mid : ∀ b : ℝ, t1 ≤ b → b ≤ t2 →
      (∫ t in t1..b, splineEnvelopeU R W t) = sqrtAntideriv R W b - sqrtAntideriv R W t1 := by
    intro b h1b hb2
    have hcongr : (∫ t in t1..b, splineEnvelopeU R W t) =
        ∫ t in t1..b, Real.sqrt ((4 * R / 5) * t - W ^ 2 / 4) := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le h1b] at ht
      unfold splineEnvelopeU; rw [← ht1_def, ← ht2_def]
      by_cases h_eq1 : t = t1
      · rw [h_eq1]; simp only [le_refl, ↓reduceIte, hval_t1, hsqrt_t1]
      · have hgt1 : t1 < t := lt_of_le_of_ne ht.1 (Ne.symm h_eq1)
        simp only [not_le.mpr hgt1, ht.2.trans hb2, ↓reduceIte]
    rw [hcongr]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (Continuous.intervalIntegrable (by fun_prop) t1 b)
    intro t ht; rw [Set.uIcc_of_le h1b] at ht
    apply hasDerivAt_sqrtAntideriv R W t hR
    have hrad_ge : W ^ 2 / 4 ≤ (4 * R / 5) * t - W ^ 2 / 4 := by
      rw [← hrad_t1]; nlinarith [ht.1]
    have : 0 < W ^ 2 / 4 := by positivity
    linarith
  have hint_top : ∀ b : ℝ, t2 ≤ b →
      (∫ t in t2..b, splineEnvelopeU R W t) = W * (b - t2) := by
    intro b h2b
    have hcongr : (∫ t in t2..b, splineEnvelopeU R W t) = ∫ _ in t2..b, W := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le h2b] at ht
      unfold splineEnvelopeU; rw [← ht1_def, ← ht2_def]
      have hgt1 : t1 < t := lt_of_lt_of_le ht1_lt_t2 ht.1
      by_cases h_eq2 : t = t2
      · rw [h_eq2]; simp only [not_le.mpr ht1_lt_t2, le_refl, ↓reduceIte, hsqrt_t2]
      · have hgt2 : t2 < t := lt_of_le_of_ne ht.1 (Ne.symm h_eq2)
        simp only [not_le.mpr hgt1, not_le.mpr hgt2, ↓reduceIte]
    rw [hcongr, intervalIntegral.integral_const]; simp [mul_comm]
  have hF_t1 : sqrtAntideriv R W t1 = 5 * W ^ 3 / (48 * R) := by
    unfold sqrtAntideriv; rw [hsqrt_t1, hrad_t1]; field_simp [ne_of_gt hR]; ring
  have hF_t2 : sqrtAntideriv R W t2 = 5 * W ^ 3 / (6 * R) := by
    unfold sqrtAntideriv; rw [hsqrt_t2, hrad_t2]; field_simp [ne_of_gt hR]
  -- Now split into the 3 exhaustive cases for 1/2 relative to t1 < t2:
  by_cases hcase1 : t2 ≤ 1 / 2
  · have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) 0 t1)
      (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) t1 (1 / 2))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) t1 t2)
      (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) t2 (1 / 2))).symm
    rw [hsplit1, hsplit2, hint_lin t1 (le_of_lt ht1_pos) le_rfl,
      hint_mid t2 (le_of_lt ht1_lt_t2) le_rfl, hint_top (1 / 2) hcase1, hF_t1, hF_t2]
    have hval : 2 * ((2 * R / (5 * W)) * t1 ^ 2 + ((5 * W ^ 3 / (6 * R) - 5 * W ^ 3 / (48 * R)) +
        W * (1 / 2 - t2))) = W - 65 * W ^ 3 / (48 * R) := by
      simp only [t1, t2]; field_simp [ne_of_gt hR, ne_of_gt hW]; ring
    rw [hval]
    have hsq_bound : (W - 65 * W ^ 3 / (48 * R)) ^ 2 ≤ 64 * R / 585 := by
      have h25W : 25 * W ^ 2 ≤ 8 * R := by
        simp only [t2] at hcase1
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * R)] at hcase1
        linarith
      have hdiff : 64 * R / 585 - (W - 65 * W ^ 3 / (48 * R)) ^ 2 =
          9 * (65 * W ^ 2 - 16 * R) ^ 2 * (64 * R - 65 * W ^ 2) / (585 * 2304 * R ^ 2) := by
        field_simp [ne_of_gt hR]; ring
      have h64 : 0 ≤ 64 * R - 65 * W ^ 2 := by linarith
      have hnn : 0 ≤ 9 * (65 * W ^ 2 - 16 * R) ^ 2 * (64 * R - 65 * W ^ 2) / (585 * 2304 * R ^ 2) := by
        positivity
      linarith
    exact Real.le_sqrt_of_sq_le hsq_bound
  · push Not at hcase1
    by_cases hcase2 : t1 ≤ 1 / 2
    · have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) 0 t1)
        (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) t1 (1 / 2))).symm
      rw [hsplit1, hint_lin t1 (le_of_lt ht1_pos) le_rfl,
        hint_mid (1 / 2) hcase2 (le_of_lt hcase1), hF_t1]
      -- Here 8 R < 25 W^2 and 5 W^2 <= 4 R; let u = sqrt(2 R / 5 - W^2 / 4) >= 0:
      set u : ℝ := Real.sqrt ((4 * R / 5) * (1 / 2) - W ^ 2 / 4)
      have hrad_nn : 0 ≤ (4 * R / 5) * (1 / 2) - W ^ 2 / 4 := by
        have : 5 * W ^ 2 ≤ 4 * R := by
          have := hcase2; simp only [t1] at this; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * R)] at this; linarith
        linarith
      have hu_sq : u ^ 2 = 2 * R / 5 - W ^ 2 / 4 := by
        have h1 : (4 * R / 5) * (1 / 2) - W ^ 2 / 4 = 2 * R / 5 - W ^ 2 / 4 := by ring
        rw [← h1]; exact Real.sq_sqrt hrad_nn
      have hval : 2 * ((2 * R / (5 * W)) * t1 ^ 2 + (sqrtAntideriv R W (1 / 2) - 5 * W ^ 3 / (48 * R))) =
          5 * W ^ 3 / (48 * R) + 5 * u ^ 3 / (3 * R) := by
        unfold sqrtAntideriv
        have h1 : (4 * R / 5) * (1 / 2) - W ^ 2 / 4 = u ^ 2 := by rw [hu_sq]; ring
        have h2 : Real.sqrt ((4 * R / 5) * (1 / 2) - W ^ 2 / 4) = u := rfl
        rw [h2, h1]; simp only [t1]; field_simp [ne_of_gt hR, ne_of_gt hW]; ring
      rw [hval]
      have h8R_lt : 8 * R < 25 * W ^ 2 := by
        simp only [t2] at hcase1; rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * R)] at hcase1; linarith
      have h5W_le : 5 * W ^ 2 ≤ 4 * R := by
        simp only [t1] at hcase2; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * R)] at hcase2; linarith
      exact case2_poly_bound R W u hR hW h8R_lt h5W_le (Real.sqrt_nonneg _) hu_sq
    · push Not at hcase2
      rw [hint_lin (1 / 2) (by norm_num) (le_of_lt hcase2)]
      have h4R_lt : 4 * R < 5 * W ^ 2 := by
        simp only [t1] at hcase2; rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * R)] at hcase2; linarith
      have hval : 2 * ((2 * R / (5 * W)) * (1 / 2) ^ 2) = R / (5 * W) := by
        field_simp [ne_of_gt hW]
      rw [hval]
      apply Real.le_sqrt_of_sq_le
      have hsq : (R / (5 * W)) ^ 2 = R ^ 2 / (25 * W ^ 2) := by ring
      rw [hsq, div_le_div_iff₀ (by positivity : (0 : ℝ) < 25 * W ^ 2) (by norm_num : (0 : ℝ) < 585)]
      nlinarith

/-- Main Section 2 theorem (universal continuous spline lower bound):
1. Exact symbolic width-4 basis contractions for `flow2` and `flow3` patterns
   (`(1 + x - x^2) w(y) w(z)`, `(2 F(x) - 1) w(y) w(z)`) plus exact `x = 1/2` algebraic derivatives
   `(5/4) W w'(t)` and `(5/2) w(t) w'(t)` (linking these symbolic contractions to the 300-face
   discrete circulation norm bound `≤ R` is an external premise).
2. **Universal Continuous Unbudgeted Spline Lower Bound (`R ≥ 585 / 64 = 9.140625`)**:
   for EVERY `C^1[0, 1]` profile `w` with `w 0 = 0`, `w 1 = 0`, `∫_0^1 w = 1`, `|w| ≤ W`, and
   `(5/4) W |w'| ≤ R` and `(5/2) |w w'| ≤ R` (NO symmetry, NO nonnegativity, NO fourth-derivative
   budget `M`), we have `585 / 64 ≤ R` (strictly exceeding `22579200 / 4355569` and `6`).
3. **Exact Saturation of the Pointwise Envelope Estimate**: at `W = 3/2, R = 585/64`,
   `splineEnvelopeU` attains `2 * ∫_0^{1/2} splineEnvelopeU (585/64) (3/2) t dt = 1` exactly
   (saturating the pointwise envelope upper bound used in the proof; note that `splineEnvelopeU`
   itself has a derivative corner at `t = 5/13` with left derivative `39/16` and right derivative
   `0`, so this certifies saturation of the envelope estimate rather than `C^1` attainment). -/
theorem universal_continuous_spline_lower_bound_585_over_64 :
    (∀ x y z wy wz Fx wpy : ℝ,
      let phi0 := Fx / 4 - x / 2 + x ^ 2 / 4
      let phi1 := 1 - x ^ 2 / 4 - 3 * Fx / 4
      let phi2 := x / 2 - x ^ 2 / 4 + 3 * Fx / 4
      let phi3 := x ^ 2 / 4 - Fx / 4
      let psiY0 := (1 - y) / 2 - wy / 4
      let psiY1 := (1 + wy) / 2
      let psiY2 := y / 2 - wy / 4
      let psiZ0 := (1 - z) / 2 - wz / 4
      let psiZ1 := (1 + wz) / 2
      let psiZ2 := z / 2 - wz / 4
      (-phi0 + phi1 + phi2 - phi3) * (-psiY0 + psiY1 - psiY2) * (-psiZ0 + psiZ1 - psiZ2) =
        (1 + x - x ^ 2) * wy * wz ∧
      (phi0 - phi1 + phi2 - phi3) * (-psiY0 + psiY1 - psiY2) * (-psiZ0 + psiZ1 - psiZ2) =
        (2 * Fx - 1) * wy * wz ∧
      (1 + (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) * wpy * wz = (5 / 4 : ℝ) * wz * wpy ∧
      (1 + (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) * (wpy * wy + wy * wpy) = (5 / 2 : ℝ) * wy * wpy) ∧
    (∀ (w w' : ℝ → ℝ) (R W : ℝ), 0 < R → 0 < W →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w (w' t) (Set.Icc (0 : ℝ) 1) t) →
      ContinuousOn w' (Set.Icc 0 1) →
      w 0 = 0 → w 1 = 0 →
      (∫ t in (0 : ℝ)..1, w t) = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |w t| ≤ W) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (5 / 4 : ℝ) * W * |w' t| ≤ R) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (5 / 2 : ℝ) * |w t * w' t| ≤ R) →
      (585 / 64 : ℝ) ≤ R) ∧
    ((22579200 / 4355569 : ℝ) < 6 ∧ (6 : ℝ) < 585 / 64 ∧
      2 * (∫ t in (0 : ℝ)..(1 / 2), splineEnvelopeU (585 / 64) (3 / 2) t) = 1) := by
  refine ⟨fun x y z wy wz Fx wpy => ⟨by ring, by ring, by ring, by ring⟩, ?_, ?_⟩
  · intro w w' R W hR hW hderiv hw'_cont hw0 hw1 hint1 hW_b hB1 hB2
    have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
      fun s hs => (hderiv s hs).continuousWithinAt
    have hdom_L := pointwise_dominance_left w w' R W hR hW hderiv hw'_cont hw0 hW_b hB1 hB2
    -- Apply pointwise_dominance_left to reflected profile wr(t) = w(1 - t), wr'(t) = -w'(1 - t):
    let wr : ℝ → ℝ := fun t => w (1 - t)
    let wr' : ℝ → ℝ := fun t => -w' (1 - t)
    have hderiv_r : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt wr (wr' t) (Set.Icc (0 : ℝ) 1) t := by
      intro t ht
      have h1mt : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hsub : HasDerivWithinAt (fun s : ℝ => 1 - s) (-1) (Set.Icc (0 : ℝ) 1) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)).hasDerivWithinAt
      have hmap : Set.MapsTo (fun s : ℝ => 1 - s) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
        fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact ((hderiv (1 - t) h1mt).comp t hsub hmap).congr_deriv (by simp only [wr']; ring)
    have hwr'_cont : ContinuousOn wr' (Set.Icc 0 1) := by
      have hmap : Set.MapsTo (fun s : ℝ => 1 - s) (Set.Icc 0 1) (Set.Icc 0 1) :=
        fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact (hw'_cont.comp (continuousOn_const.sub continuousOn_id) hmap).neg
    have hdom_R : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), |w (1 - t)| ≤ splineEnvelopeU R W t := by
      apply pointwise_dominance_left wr wr' R W hR hW hderiv_r hwr'_cont
      · simp only [wr]; norm_num; exact hw1
      · intro t ht; exact hW_b (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · intro t ht; simp only [wr', abs_neg]; exact hB1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · intro t ht; simp only [wr, wr', mul_neg, abs_neg]; exact hB2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨hU_cont, hU_int⟩ := splineEnvelopeU_integral_bound R W hR hW
    have hI_split : (∫ t in (0 : ℝ)..1, w t) =
        (∫ t in (0 : ℝ)..(1 / 2), w t) + (∫ t in (1 / 2 : ℝ)..1, w t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hw_cont.mono (fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable)
        ((hw_cont.mono (fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable)).symm
    have hI_ref : (∫ t in (1 / 2 : ℝ)..1, w t) = ∫ t in (0 : ℝ)..(1 / 2), w (1 - t) := by
      have h := intervalIntegral.integral_comp_sub_left w (1 : ℝ) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      have ha : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have hb : (1 : ℝ) - 0 = 1 := by norm_num
      rw [ha, hb] at h
      exact h.symm
    have hI_L_le : (∫ t in (0 : ℝ)..(1 / 2), w t) ≤ ∫ t in (0 : ℝ)..(1 / 2), splineEnvelopeU R W t := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((hw_cont.mono (fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable)
        (hU_cont.intervalIntegrable_of_Icc (by norm_num))
      intro t ht; exact le_trans (le_abs_self _) (hdom_L t ht)
    have hI_R_le : (∫ t in (0 : ℝ)..(1 / 2), w (1 - t)) ≤ ∫ t in (0 : ℝ)..(1 / 2), splineEnvelopeU R W t := by
      have hwr_cont : ContinuousOn wr (Set.Icc 0 (1 / 2)) :=
        hw_cont.comp (continuousOn_const.sub continuousOn_id) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      apply intervalIntegral.integral_mono_on (by norm_num)
        (hwr_cont.intervalIntegrable_of_Icc (by norm_num))
        (hU_cont.intervalIntegrable_of_Icc (by norm_num))
      intro t ht; exact le_trans (le_abs_self _) (hdom_R t ht)
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (64 * R / 585) := by linarith
    have h1_le_sq : (1 : ℝ) ^ 2 ≤ (Real.sqrt (64 * R / 585)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by positivity)] at h1_le_sq
    linarith
  · refine ⟨by norm_num, by norm_num, ?_⟩
    set R0 : ℝ := 585 / 64
    set W0 : ℝ := 3 / 2
    have ht1 : 5 * W0 ^ 2 / (8 * R0) = 2 / 13 := by simp only [R0, W0]; norm_num
    have ht2 : 25 * W0 ^ 2 / (16 * R0) = 5 / 13 := by simp only [R0, W0]; norm_num
    have hcont : ContinuousOn (splineEnvelopeU R0 W0) (Set.Icc 0 (1 / 2)) :=
      (splineEnvelopeU_integral_bound R0 W0 (by positivity) (by positivity)).1
    have hI12 : (∫ t in (0 : ℝ)..(1 / 2), splineEnvelopeU R0 W0 t) =
        (∫ t in (0 : ℝ)..(2 / 13), splineEnvelopeU R0 W0 t) +
          ((∫ t in (2 / 13 : ℝ)..(5 / 13), splineEnvelopeU R0 W0 t) +
            (∫ t in (5 / 13 : ℝ)..(1 / 2), splineEnvelopeU R0 W0 t)) := by
      have hi1 : IntervalIntegrable (splineEnvelopeU R0 W0) MeasureTheory.volume 0 (2 / 13) :=
        (hcont.mono (fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable
      have hi23 : IntervalIntegrable (splineEnvelopeU R0 W0) MeasureTheory.volume (2 / 13) (1 / 2) :=
        (hcont.mono (fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable (splineEnvelopeU R0 W0) MeasureTheory.volume (2 / 13) (5 / 13) :=
        (hcont.mono (fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).intervalIntegrable
      have hi3 : IntervalIntegrable (splineEnvelopeU R0 W0) MeasureTheory.volume (5 / 13) (1 / 2) :=
        (hcont.mono (fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi23,
        ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]
    have hseg1 : (∫ t in (0 : ℝ)..(2 / 13), splineEnvelopeU R0 W0 t) = 3 / 52 := by
      have hc : (∫ t in (0 : ℝ)..(2 / 13), splineEnvelopeU R0 W0 t) =
          ∫ t in (0 : ℝ)..(2 / 13), (39 / 8 : ℝ) * t := by
        apply intervalIntegral.integral_congr
        intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
        unfold splineEnvelopeU; rw [ht1]; simp only [ht.2, ↓reduceIte, R0, W0]; ring
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (39 / 16 : ℝ) * t ^ 2)
        (fun t _ => ((hasDerivAt_pow 2 t).const_mul (39 / 16)).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num
    have hseg2 : (∫ t in (2 / 13 : ℝ)..(5 / 13), splineEnvelopeU R0 W0 t) = 7 / 26 := by
      have hc : (∫ t in (2 / 13 : ℝ)..(5 / 13), splineEnvelopeU R0 W0 t) =
          ∫ t in (2 / 13 : ℝ)..(5 / 13), Real.sqrt ((4 * R0 / 5) * t - W0 ^ 2 / 4) := by
        apply intervalIntegral.integral_congr
        intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
        unfold splineEnvelopeU; rw [ht1, ht2]
        by_cases h_eq : t = 2 / 13
        · rw [h_eq]; simp only [le_refl, ↓reduceIte, R0, W0]
          have : (4 * (585 / 64 : ℝ) / 5) * (2 / 13) - (3 / 2) ^ 2 / 4 = (3 / 4) ^ 2 := by norm_num
          rw [this, Real.sqrt_sq (by norm_num)]; norm_num
        · have hgt : (2 / 13 : ℝ) < t := lt_of_le_of_ne ht.1 (Ne.symm h_eq)
          simp only [not_le.mpr hgt, ht.2, ↓reduceIte]
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          apply hasDerivAt_sqrtAntideriv R0 W0 t (by positivity)
          have : (4 * R0 / 5) * (2 / 13) - W0 ^ 2 / 4 = 9 / 16 := by simp only [R0, W0]; norm_num
          have hR0 : 0 < 4 * R0 / 5 := by positivity
          nlinarith [ht.1])
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      unfold sqrtAntideriv
      have hv1 : (4 * R0 / 5) * (5 / 13) - W0 ^ 2 / 4 = (3 / 2) ^ 2 := by simp only [R0, W0]; norm_num
      have hv2 : (4 * R0 / 5) * (2 / 13) - W0 ^ 2 / 4 = (3 / 4) ^ 2 := by simp only [R0, W0]; norm_num
      rw [hv1, hv2, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
      simp only [R0]; norm_num
    have hseg3 : (∫ t in (5 / 13 : ℝ)..(1 / 2), splineEnvelopeU R0 W0 t) = 9 / 52 := by
      have hc : (∫ t in (5 / 13 : ℝ)..(1 / 2), splineEnvelopeU R0 W0 t) =
          ∫ _ in (5 / 13 : ℝ)..(1 / 2), W0 := by
        apply intervalIntegral.integral_congr
        intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
        unfold splineEnvelopeU; rw [ht1, ht2]
        by_cases h_eq : t = 5 / 13
        · rw [h_eq]; simp only [show ¬((5 / 13 : ℝ) ≤ 2 / 13) by norm_num, le_refl, ↓reduceIte, R0, W0]
          have : (4 * (585 / 64 : ℝ) / 5) * (5 / 13) - (3 / 2) ^ 2 / 4 = (3 / 2) ^ 2 := by norm_num
          rw [this, Real.sqrt_sq (by norm_num)]
        · have hgt2 : (5 / 13 : ℝ) < t := lt_of_le_of_ne ht.1 (Ne.symm h_eq)
          have hgt1 : (2 / 13 : ℝ) < t := by linarith
          simp only [not_le.mpr hgt1, not_le.mpr hgt2, ↓reduceIte]
      rw [hc, intervalIntegral.integral_const]; simp only [W0]; norm_num
    rw [hI12, hseg1, hseg2, hseg3]; norm_num

/-! ## Section 3: Exact `Q[zeta]/(H)` Repair Closure & Local Sonic Crossing -/

/-- Minimal quartic `H(zeta) = 256 zeta^4 + 512 zeta^3 - 608 zeta^2 - 96 zeta + 1` satisfied by
`zeta = 1 / C_{*,2}`. -/
def repairQuarticH (zeta : ℝ) : ℝ :=
  256 * zeta ^ 4 + 512 * zeta ^ 3 - 608 * zeta ^ 2 - 96 * zeta + 1

/-- Equivalent quartic `C^4 - 96 C^3 - 608 C^2 + 512 C + 256` for `C_{*,2} = 1 / zeta`. -/
def repairQuarticC (C : ℝ) : ℝ :=
  C ^ 4 - 96 * C ^ 3 - 608 * C ^ 2 + 512 * C + 256

/-- Quadratic factor parameters `(A_o, B_o)` and `(A_e, B_e)` of the optimal 4-knot perfect
spline `P(x) = (x^2 - A_o x + B_o)(x^2 - A_e x + B_e)` in `Q[zeta] / (H)`. -/
noncomputable def repairAo (zeta : ℝ) : ℝ :=
  (48 * zeta ^ 3 + 104 * zeta ^ 2 - 103 * zeta + 25) / 38

noncomputable def repairBo (zeta : ℝ) : ℝ :=
  -repairAo zeta * zeta + repairAo zeta / 4 + 3 * zeta / 2 - 1 / 8

noncomputable def repairAe (zeta : ℝ) : ℝ :=
  repairAo zeta + 1 / 2

noncomputable def repairBe (zeta : ℝ) : ℝ :=
  -repairAo zeta * zeta + 3 * repairAo zeta / 4 + 2 * zeta - 1 / 4

/-- Newton power sums `S_m(A, B) = r_1^m + r_2^m` of quadratic `x^2 - A x + B = 0` for `m = 1..5`. -/
def newtonPowSum (A B : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => A ^ 2 - 2 * B
  | ⟨2, _⟩ => A ^ 3 - 3 * A * B
  | ⟨3, _⟩ => A ^ 4 - 4 * A ^ 2 * B + 2 * B ^ 2
  | ⟨4, _⟩ => A ^ 5 - 5 * A ^ 3 * B + 5 * A * B ^ 2

/-- Simonov (2013) `4 x 4` symmetric integer Hankel matrix `U` whose largest eigenvalue satisfies
`C_{*,2} = 2 lambda_max(U)` (`det(C I_4 - 2 U) = C^4 - 96 C^3 - 608 C^2 + 512 C + 256`). -/
def simonovU4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![40, 20, 8, 2],
    ![20, 8, 2, 0],
    ![8, 2, 0, 0],
    ![2, 0, 0, 0]]

/-- Exact `4 x 4` desingularized sonic Jacobian at `(s, A, a) = (3/2, 1, 1/2)`,
`(u, T, Q, P) = (4/5, 6/25, -1/25, 0)`. -/
noncomputable def sonicDesingJac4 (kap lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-13 / 25, -2 / 5, -4 / 5, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![-29 * kap / (375 * lam ^ 2), 0, 0, 0]]

private lemma repair_moments_mod_H (zeta : ℝ) (hH : repairQuarticH zeta = 0) :
    ∀ m : Fin 5,
      1 + 2 * (newtonPowSum (repairAo zeta) (repairBo zeta) m -
        newtonPowSum (repairAe zeta) (repairBe zeta) m) =
        ((m.1 + 1 : ℝ) * (m.1 : ℝ)) * zeta := by
  have hBo : repairBo zeta =
      2 * zeta ^ 3 / 19 + 15 * zeta ^ 2 / 38 - 47 * zeta / 152 + 27 / 608 := by
    have h : repairBo zeta - (2 * zeta ^ 3 / 19 + 15 * zeta ^ 2 / 38 - 47 * zeta / 152 + 27 / 608) =
        -(3 / 608 : ℝ) * repairQuarticH zeta := by
      unfold repairBo repairAo repairQuarticH; ring
    rw [hH, mul_zero] at h; linarith
  have hBe : repairBe zeta =
      14 * zeta ^ 3 / 19 + 67 * zeta ^ 2 / 38 - 177 * zeta / 152 + 151 / 608 := by
    have h : repairBe zeta - (14 * zeta ^ 3 / 19 + 67 * zeta ^ 2 / 38 - 177 * zeta / 152 + 151 / 608) =
        -(3 / 608 : ℝ) * repairQuarticH zeta := by
      unfold repairBe repairAo repairQuarticH; ring
    rw [hH, mul_zero] at h; linarith
  set Ao := repairAo zeta
  set Bo := repairBo zeta
  set Ae := repairAe zeta
  set Be := repairBe zeta
  set S2o : ℝ := 752 * zeta ^ 3 / 361 + 1585 * zeta ^ 2 / 361 - 2955 * zeta / 722 + 2055 / 5776
  set S3o : ℝ := 19332 * zeta ^ 3 / 6859 + 39815 * zeta ^ 2 / 6859 - 135229 * zeta / 27436 + 24281 / 109744
  set S4o : ℝ := 461944 * zeta ^ 3 / 130321 + 948502 * zeta ^ 2 / 130321 - 1407861 * zeta / 260642 + 310169 / 2085136
  set S5o : ℝ := 10637816 * zeta ^ 3 / 2476099 + 22622672 * zeta ^ 2 / 2476099 - 111272089 * zeta / 19808792 + 267342 / 2476099
  set S2e : ℝ := 752 * zeta ^ 3 / 361 + 1585 * zeta ^ 2 / 361 - 3677 * zeta / 722 + 4943 / 5776
  set S3e : ℝ := 19332 * zeta ^ 3 / 6859 + 39815 * zeta ^ 2 / 6859 - 217537 * zeta / 27436 + 79153 / 109744
  set S4e : ℝ := 461944 * zeta ^ 3 / 130321 + 948502 * zeta ^ 2 / 130321 - 2971713 * zeta / 260642 + 1352737 / 2085136
  set S5e : ℝ := 10637816 * zeta ^ 3 / 2476099 + 22622672 * zeta ^ 2 / 2476099 - 309360009 * zeta / 19808792 + 3010783 / 4952198
  have hS2o : newtonPowSum Ao Bo 1 = S2o := by
    have h : Ao ^ 2 - 2 * Bo - S2o =
        (9 * zeta ^ 2 / 1444 + 21 * zeta / 1444 - 17 / 1444) * repairQuarticH zeta := by
      simp only [Ao, S2o, hBo]; unfold repairAo repairQuarticH; ring
    rw [hH, mul_zero] at h; simp only [newtonPowSum]; linarith
  have hS2e : newtonPowSum Ae Be 1 = S2e := by
    have h : Ae ^ 2 - 2 * Be - S2e =
        (9 * zeta ^ 2 / 1444 + 21 * zeta / 1444 - 17 / 1444) * repairQuarticH zeta := by
      simp only [Ae, S2e, hBe]; unfold repairAe repairAo repairQuarticH; ring
    rw [hH, mul_zero] at h; simp only [newtonPowSum]; linarith
  have hS3o : newtonPowSum Ao Bo 2 = S3o := by
    have hrec : newtonPowSum Ao Bo 2 = Ao * newtonPowSum Ao Bo 1 - Bo * Ao := by
      simp only [newtonPowSum]; ring
    rw [hrec, hS2o]
    have h : Ao * S2o - Bo * Ao - S3o =
        (1071 * zeta ^ 2 / 109744 + 9369 * zeta / 438976 - 7199 / 438976) * repairQuarticH zeta := by
      simp only [Ao, S2o, S3o, hBo]; unfold repairAo repairQuarticH; ring
    rw [hH, mul_zero] at h; linarith
  have hS3e : newtonPowSum Ae Be 2 = S3e := by
    have hrec : newtonPowSum Ae Be 2 = Ae * newtonPowSum Ae Be 1 - Be * Ae := by
      simp only [newtonPowSum]; ring
    rw [hrec, hS2e]
    have h : Ae * S2e - Be * Ae - S3e =
        (729 * zeta ^ 2 / 109744 + 6177 * zeta / 438976 - 983 / 54872) * repairQuarticH zeta := by
      simp only [Ae, S2e, S3e, hBe]; unfold repairAe repairAo repairQuarticH; ring
    rw [hH, mul_zero] at h; linarith
  have hS4o : newtonPowSum Ao Bo 3 = S4o := by
    have hrec : newtonPowSum Ao Bo 3 = Ao * newtonPowSum Ao Bo 2 - Bo * newtonPowSum Ao Bo 1 := by
      simp only [newtonPowSum]; ring
    rw [hrec, hS3o, hS2o]
    have h : Ao * S3o - Bo * S2o - S4o =
        (6803 * zeta ^ 2 / 521284 + 461325 * zeta / 16681088 - 1267223 / 66724352) * repairQuarticH zeta := by
      simp only [Ao, S2o, S3o, S4o, hBo]; unfold repairAo repairQuarticH; ring
    rw [hH, mul_zero] at h; linarith
  have hS4e : newtonPowSum Ae Be 3 = S4e := by
    have hrec : newtonPowSum Ae Be 3 = Ae * newtonPowSum Ae Be 2 - Be * newtonPowSum Ae Be 1 := by
      simp only [newtonPowSum]; ring
    rw [hrec, hS3e, hS2e]
    have h : Ae * S3e - Be * S2e - S4e =
        (1031 * zeta ^ 2 / 130321 + 266347 * zeta / 16681088 - 1745339 / 66724352) * repairQuarticH zeta := by
      simp only [Ae, S2e, S3e, S4e, hBe]; unfold repairAe repairAo repairQuarticH; ring
    rw [hH, mul_zero] at h; linarith
  have hS5o : newtonPowSum Ao Bo 4 = S5o := by
    have hrec : newtonPowSum Ao Bo 4 = Ao * newtonPowSum Ao Bo 3 - Bo * newtonPowSum Ao Bo 2 := by
      simp only [newtonPowSum]; ring
    rw [hrec, hS4o, hS3o]
    have h : Ao * S4o - Bo * S3o - S5o =
        (1294005 * zeta ^ 2 / 79235168 + 5453319 * zeta / 158470336 - 25267657 / 1267762688) * repairQuarticH zeta := by
      simp only [Ao, S3o, S4o, S5o, hBo]; unfold repairAo repairQuarticH; ring
    rw [hH, mul_zero] at h; linarith
  have hS5e : newtonPowSum Ae Be 4 = S5e := by
    have hrec : newtonPowSum Ae Be 4 = Ae * newtonPowSum Ae Be 3 - Be * newtonPowSum Ae Be 2 := by
      simp only [newtonPowSum]; ring
    rw [hrec, hS4e, hS3e]
    have h : Ae * S4e - Be * S3e - S5e =
        (743043 * zeta ^ 2 / 79235168 + 1500105 * zeta / 79235168 - 45523557 / 1267762688) * repairQuarticH zeta := by
      simp only [Ae, S3e, S4e, S5e, hBe]; unfold repairAe repairAo repairQuarticH; ring
    rw [hH, mul_zero] at h; linarith
  intro m
  fin_cases m
  · simp only [newtonPowSum, Ao, Ae, repairAe]; norm_num
  · rw [show (⟨1, by decide⟩ : Fin 5) = 1 from rfl, hS2o, hS2e]
    simp only [Fin.isValue, Fin.val_one, S2o, S2e]; ring
  · rw [show (⟨2, by decide⟩ : Fin 5) = 2 from rfl, hS3o, hS3e]
    simp only [Fin.isValue, Fin.val_two, S3o, S3e]; ring
  · rw [show (⟨3, by decide⟩ : Fin 5) = 3 from rfl, hS4o, hS4e]
    simp only [Fin.isValue, S4o, S4e]; norm_num; ring
  · rw [show (⟨4, by decide⟩ : Fin 5) = 4 from rfl, hS5o, hS5e]
    simp only [Fin.isValue, S5o, S5e]; norm_num; ring

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.det M =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue,
    show (0 : Fin 4).succAbove 0 = 1 from rfl,
    show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl,
    show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
  ring

private lemma det_simonovU4 (C : ℝ) :
    Matrix.det (C • (1 : Matrix (Fin 4) (Fin 4) ℝ) - (2 : ℝ) • simonovU4) =
      repairQuarticC C := by
  rw [det_fin_four]
  simp [simonovU4, repairQuarticC]
  ring

private lemma det_sonicDesingJac4 (kap lam rho : ℝ) :
    Matrix.det (rho • (1 : Matrix (Fin 4) (Fin 4) ℝ) - sonicDesingJac4 kap lam) =
      rho ^ 3 * (rho + 13 / 25) := by
  rw [det_fin_four]
  simp [sonicDesingJac4]
  ring

/-- Main Section 3 theorem (exact repair quartic & local sonic crossing):
1. **Exact `Q[zeta] / (H)` Algebraic Closure of `C_{*,2}`**:
   For ANY real root `zeta` of `repairQuarticH zeta = 0` (`zeta ≠ 0`), `C = 1 / zeta` solves
   `C^4 - 96 C^3 - 608 C^2 + 512 C + 256 = 0`, all five exact Newton power-sum moments
   `1 + 2 (S_m(A_o, B_o) - S_m(A_e, B_e)) = m (m - 1) zeta` hold identically (`m = 1..5`),
   `repairQuarticH` changes sign on `(98119/10^7, 98120/10^7)` (with `repairQuarticC` changing sign
   on `(10191/100, 10192/100)`), and `det(C I - 2 simonovU4) = repairQuarticC C` identically
   (identifying the unique root `C_{*,2}` as the global `L^inf` repair optimum is an external premise).
2. **Exact Local Analytic Sonic Crossing Algebra** at `(s, A, a) = (3/2, 1, 1/2)`,
   `(u, T, Q, P) = (4/5, 6/25, -1/25, 0)`:
   `D0 = 0`, `F0 = 0`, `(16 u0 - 5 J) / 3 = 29/15`, `u0 * (-13/20) / (29/15) = -39/145`,
   `(29/15) * (-39/145) = -13/25`, exact `4 x 4` characteristic polynomial of `sonicDesingJac4`
   equals `rho^3 (rho + 13/25)`, and `![1, 0, 0, 29 kap / (195 lam^2)]` is an exact `-13/25`
   eigenvector for every `kap, lam ≠ 0` (the identification of `F_u = -13/20` and `sonicDesingJac4`
   with the underlying 4-ODE two-temperature shock system is an external premise). -/
theorem exact_algebraic_repair_quartic_and_sonic_crossing :
    ((∀ zeta : ℝ, repairQuarticH zeta = 0 → zeta ≠ 0 →
        repairQuarticC (1 / zeta) = 0 ∧
        (∀ m : Fin 5,
          1 + 2 * (newtonPowSum (repairAo zeta) (repairBo zeta) m -
            newtonPowSum (repairAe zeta) (repairBe zeta) m) =
            ((m.1 + 1 : ℝ) * (m.1 : ℝ)) * zeta)) ∧
      repairQuarticH (98119 / 10000000) > 0 ∧
      repairQuarticH (98120 / 10000000) < 0 ∧
      repairQuarticC (10191 / 100) < 0 ∧
      repairQuarticC (10192 / 100) > 0 ∧
      (∀ C : ℝ, Matrix.det (C • (1 : Matrix (Fin 4) (Fin 4) ℝ) - (2 : ℝ) • simonovU4) =
        repairQuarticC C)) ∧
    (let s : ℝ := 3 / 2
     let J : ℝ := (5 * s + 3) / (5 * s)
     let up : ℝ := (s + 3) / (4 * s)
     let u0 : ℝ := 4 / 5
     let T0 : ℝ := 6 / 25
     let Q0 : ℝ := -1 / 25
     let D0 : ℝ := (8 * u0 ^ 2 - 5 * J * u0 + 2 * T0) / 3
     let q0 : ℝ := 2 * (u0 - 1) * (u0 - up)
     let E0 : ℝ := (2 / 3) * (1 * T0 / u0 ^ 2) * (u0 * (J - u0) - 2 * T0)
     let F0 : ℝ := (q0 - (1 / 2) * Q0) / (1 / 2) + E0
     D0 = 0 ∧ F0 = 0 ∧
     (16 * u0 - 5 * J) / 3 = 29 / 15 ∧
     u0 * (-13 / 20 : ℝ) / (29 / 15) = -39 / 145 ∧
     (29 / 15 : ℝ) * (-39 / 145) = -13 / 25 ∧
     ∀ kap lam rho : ℝ, lam ≠ 0 →
       Matrix.det (rho • (1 : Matrix (Fin 4) (Fin 4) ℝ) - sonicDesingJac4 kap lam) =
         rho ^ 3 * (rho + 13 / 25) ∧
       (sonicDesingJac4 kap lam).mulVec ![1, 0, 0, 29 * kap / (195 * lam ^ 2)] =
         (-(13 / 25 : ℝ)) • ![1, 0, 0, 29 * kap / (195 * lam ^ 2)]) := by
  refine ⟨⟨?_, by unfold repairQuarticH; norm_num, by unfold repairQuarticH; norm_num,
    by unfold repairQuarticC; norm_num, by unfold repairQuarticC; norm_num, det_simonovU4⟩, ?_⟩
  · intro zeta hH hz
    refine ⟨?_, repair_moments_mod_H zeta hH⟩
    unfold repairQuarticC
    unfold repairQuarticH at hH
    field_simp [hz]
    linarith
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro kap lam rho hlam
    refine ⟨det_sonicDesingJac4 kap lam rho, ?_⟩
    ext i
    fin_cases i <;> simp [sonicDesingJac4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    field_simp [hlam]; ring

end StokesBubbleSplineInfimumFrontiers
end Mhd
