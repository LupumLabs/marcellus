import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticField
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspTensor

/-! # The normalized cubic response of the physical field

At a centre with sufficiently small first and second derivatives, take
R = g / 2^(K+47), where g is the pole gap. Rescaling by g²/(S R³),
with S the unsigned slope, puts the signed-moment error at most
2^−(K+23). The third-order test uses the full derivative norm.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticNormal

open Electrostatics Conditioned SplitScale BranchSpectrum BranchCuspImplicit
open BranchFlatMoment BranchFlatCost BranchFlatField BranchQuarticField Finset
open scoped BranchCuspTensor
open BranchBinarySlice (basis)
open BranchHarmonicCubic (unit)

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {n K L : ℕ} [NeZero n]
variable {x : Space} {p : Fin n → Space} {q : Fin n → ℝ}

/-- A test on the complete third derivative of the field. -/
def Large (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (K : ℕ) :=
  slope p q x ≤ 2^K * gap p x ^ 2 * ‖T p q x‖

/-- Dimensionless third Taylor coefficient, including its factor 1/6. -/
def response (p : Fin n → Space) (q : Fin n → ℝ) (x w : Space) :=
  (gap p x ^ 2 / slope p q x) • third p q x w

omit [NeZero n] in
theorem bilinear (v : ι → Space) (A : Space →L[ℝ] Space →L[ℝ] Space) (j : Fin 3) :
    Cost v (fun i => A (v i) (v i) j) (9*‖A‖) := by
  have eq (w : Space) : ∑ k, w k • basis k = w := by
    ext l
    simp [WithLp.ofLp_sum,Finset.sum_apply,basis,Pi.single_apply]
  have h (k : Fin 3) : Cost v (fun i => v i k * A (basis k) (v i) j) (3*‖A‖) := by
    apply ((coord v k).mul (operator v (A (basis k)) j)).mono
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans_eq
      (by rw [unit,mul_one])) (by norm_num)
  refine ((total h).mono ?_).congr ?_
  · simp
    linarith
  intro i
  conv_rhs => lhs; lhs; rw [← eq (v i),map_sum]
  simp only [_root_.sum_apply,map_smul,smul_apply,WithLp.ofLp_sum,
    Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]

theorem quadratic (v : ι → Space) (off : ∀ i, x ≠ p i)
    (small : ¬ BranchBinarySlice.Large p q x L) (j : Fin 3) :
    Cost v (fun i => term p q x (v i) j) (9*slope p q x / (gap p x * 2^L)) := by
  have gp := gap_pos off
  have h : (2:ℝ)^L * gap p x * ‖H p q x‖ < slope p q x := lt_of_not_ge small
  refine (((bilinear v (H p q x) j).scale (1/2)).mono ?_).congr ?_
  · rw [le_div_iff₀ (by positivity),abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [h,show 0 ≤ (2:ℝ)^L * gap p x * ‖H p q x‖ by positivity]
  intro i
  rw [BranchFlatRayAxis.diagonal off,PiLp.smul_apply,smul_eq_mul]
  ring

def factor (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (K : ℕ) :=
  gap p x ^ 2 / (slope p q x * reach p x (K+29)^3)

private theorem price (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (K : ℕ) :
    let R := reach p x (K+29)
    let S := slope p q x
    let g := gap p x
    |factor p q x K| * (2^20 * R^4/g^3 * S + |R| * (6*S / (2:ℝ)^(3*K+121)) +
      |R^2| * (9*S / (g * 2^(2*K+74)))) = 1 / (2:ℝ)^(K+23) := by
  have gp := gap_pos off
  have sp := slope_pos live off
  have rp := reach_pos off (K+29)
  dsimp only
  rw [factor,abs_of_pos (by positivity),abs_of_pos rp,abs_of_pos (by positivity),
    BranchFlatNormal.radius,show K+29+18 = K+47 by omega,pow_add _ K 47,pow_add _ K 23,
    pow_add _ (3*K) 121,pow_add _ (2*K) 74,mul_comm 3 K,mul_comm 2 K,pow_mul,pow_mul]
  field_simp
  ring

theorem comparison (box : UnitBox v) (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (flat : Flat p q x (3*K+121)) (small : ¬ BranchBinarySlice.Large p q x (2*K+74))
    (j : Fin 3) :
    Cost v (fun i => factor p q x K * field p q (x + reach p x (K+29) • v i) j -
      response p q x (v i) j) (1 / (2:ℝ)^(K+23)) := by
  let R := reach p x (K+29)
  have rp : 0 < R := reach_pos root.1 _
  have e := BranchQuarticField.expansion box root.1 rp (BranchFlatNormal.narrow root.1 _) q j
  have a := (linear_cost v flat j).scale R
  have b := (quadratic v root.1 small j).scale (R^2)
  refine ((((e.add a).add b).scale (factor p q x K)).mono (price live root.1 K).le).congr ?_
  intro i
  rw [root.2,PiLp.zero_apply,sub_zero,response,PiLp.smul_apply,smul_eq_mul]
  unfold factor R
  unfold R at rp
  have sp := slope_pos live root.1
  field_simp
  ring

theorem zeros (box : UnitBox v) (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (flat : Flat p q x (3*K+121)) (small : ¬ BranchBinarySlice.Large p q x (2*K+74))
    (all : ∀ i, field p q (x + reach p x (K+29) • v i) = 0) (j : Fin 3) :
    Cost v (fun i => response p q x (v i) j) (1 / (2:ℝ)^(K+23)) := by
  refine (comparison box live root flat small j).neg.congr ?_
  intro i
  rw [all,PiLp.zero_apply,mul_zero,zero_sub,neg_neg]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticNormal
