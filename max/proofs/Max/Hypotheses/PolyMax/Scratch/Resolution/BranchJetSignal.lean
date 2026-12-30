import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPick

/-! # A bound at the actual clearance for each positive order

For any positive order k, every normalized null moment is bounded by
clearance times unsigned inverse-cube slope. Transfer to a real vector
costs 4(k+1) and Cartesian coefficient extraction costs 32^k per row.
The estimate includes arbitrary strengths and requires no separation
between the source labels themselves.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSignal

open Finset Electrostatics Conditioned SplitScale BranchJetTensor BranchJetMeasure
open HeightAdaptivePower Angular
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c b u : Space} {z : NullDirection}

theorem baseline (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) :
    0 ≤ gap p c * slope p q c :=
  mul_nonneg (gap_pos off).le (sum_nonneg fun _ _ => by positivity)

theorem null (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (hk : 0 < k) (hz : ‖z.u‖ = 1) :
    ‖power p q c (gap p c) z k‖ ≤ gap p c * slope p q c := by
  rw [power,HeightAdaptiveExtract.moment,Conditioned.slope,mul_sum]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun i _ => ?_
  have gp := gap_pos off
  have dp := dist_pos.mpr (off i)
  have a := (z.coord_norm_le hz (direction p c i)).trans_eq (HeightAdaptivePower.unit off i)
  rw [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) a)).trans
  rw [HeightAdaptivePower.weight,abs_mul,abs_div,abs_of_pos (pow_pos dp _),abs_pow,
    abs_of_pos (div_pos gp dp)]
  have b : gap p c / dist c (p i) ≤ 1 := (div_le_one dp).mpr (nearest p c i)
  have h := pow_le_pow_of_le_one (div_pos gp dp).le b hk
  rw [pow_one] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |q i| / dist c (p i)^2)).trans_eq
  field_simp

theorem scalar (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (hk : 0 < k)
    (one : ‖b‖ = 1) (unit : ‖u‖ = 1) :
    |⟪b,HeightAdaptiveVector.vector p q c (gap p c) k u⟫| ≤
      4*((k:ℝ)+1)*(gap p c * slope p q c) := by
  obtain ⟨F,rfl⟩ := Frame.through unit
  rw [HeightAdaptiveVector.component off,HeightAdaptiveLine.coeff]
  apply (Complex.abs_re_le_norm _).trans
  rw [Data.radial]
  apply norm_mean_le
  intro ζ hζ
  let z := F.null ζ hζ
  change ‖(data p q c b (gap p c)).moment k z.coord‖ ≤ _
  rw [moment_eq off]
  exact HeightAdaptiveComponent.transfer off one (baseline off q) (fun _ => null off q hk)
    (z := z) F.nu

theorem row (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (hk : 0 < k) (i : Fin 3) :
    BranchFormMass.size (jet p q c (gap p c) k i) ≤
      32^k * (4*((k:ℝ)+1)*(gap p c * slope p q c)) := by
  have h := baseline off q
  apply BranchJetSphere.size_le (BranchJetExpansion.jet_form ..) (by positivity)
  intro e unit
  have b := scalar off q hk (b := standard i) (by simp [standard]) unit
  rw [physical off]
  simpa [standard,EuclideanSpace.inner_single_left,HeightAdaptiveVector.vector] using b

theorem bound (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (hk : 0 < k) :
    amp p q c (gap p c) k ≤ 12*64^k*(gap p c * slope p q c) := by
  apply (sum_le_sum fun i _ => row off q hk i).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  have le : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self : k < 2^k)
  calc
    _ = (12*32^k*((k:ℝ)+1))*(gap p c * slope p q c) := by ring
    _ ≤ (12*32^k*2^k)*(gap p c * slope p q c) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le (by positivity)) (baseline off q)
    _ = _ := by rw [mul_assoc (12:ℝ),← mul_pow]; norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSignal
