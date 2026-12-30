import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPrimitive

/-! # Comparing all orders with the same source normalization

The sum of absolute Cartesian coefficients dominates every axial coefficient
on the unit sphere. Each order scales exactly by the corresponding power of
the radius. This allows a scale search using a single list of n real numbers.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetMeasure

open MvPolynomial Finset BranchFormShear BranchJetTensor Electrostatics
open BranchFormMass (size)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {r M : ℝ}

def amp (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ) (k : ℕ) :=
  ∑ i, size (jet p q c r k i)

theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ) (k : ℕ) :
    0 ≤ amp p q c r k := sum_nonneg fun _ _ => BranchFormMass.nonneg _

theorem active : 0 < amp p q c r k ↔ ∃ j, jet p q c r k j ≠ 0 := by
  constructor
  · intro h
    by_contra! no
    simp [amp,no,size] at h
  rintro ⟨j,h⟩
  exact sum_pos' (fun _ _ => BranchFormMass.nonneg _)
    ⟨j,mem_univ _,BranchFormMass.positive h⟩

theorem start (zero : field p q c = 0) (r : ℝ) : amp p q c r 0 = 0 := by
  have eq (i) : jet p q c r 0 i = 0 := by
    apply MvPolynomial.funext
    intro x
    let u : Space := WithLp.toLp 2 x
    change eval u _ = eval u _
    rw [jet,evaluate,tensor,ContinuousMultilinearMap.smul_apply,iteratedFDeriv_zero_apply,
      zero,smul_zero,map_zero]
    rfl
  simp [amp,eq,size]

theorem dilate (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r a : ℝ)
    (k : ℕ) (i : Fin 3) :
    jet p q c (a*r) k i = C (a^k) * jet p q c r k i := by
  apply MvPolynomial.funext
  intro x
  let u : Space := WithLp.toLp 2 x
  change eval u _ = eval u _
  rw [map_mul,eval_C,jet,evaluate,jet,evaluate,tensor,tensor,
    ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.smul_apply,
    PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,mul_pow]
  ring

theorem size_mul (P : Form) (a : ℝ) : size (C a * P) = |a| * size P := by
  have sub : (C a * P).support ⊆ P.support := by
    intro d hd
    rw [mem_support_iff,coeff_C_mul] at hd
    exact mem_support_iff.mpr (right_ne_zero_of_mul hd)
  rw [BranchFormMass.expand _ _ sub,size,mul_sum]
  simp only [coeff_C_mul,abs_mul]

theorem scale (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ)
    {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : amp p q c (a*r) k = a^k * amp p q c r k := by
  simp only [amp,dilate p q c r a,size_mul,abs_of_nonneg (pow_nonneg ha k),mul_sum]

theorem sphere {u : Space} (unit : ‖u‖ = 1) (P : Form) : |eval u P| ≤ size P := by
  rw [eval_eq',size]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul,Finset.abs_prod]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _)
    (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le u i).trans unit.le)

theorem axial [NeZero n] (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (r : ℝ)
    (k : ℕ) {u : Space} (unit : ‖u‖ = 1) :
    |HeightAdaptivePower.coefficient p q c r k u| ≤ amp p q c r k := by
  obtain ⟨F,rfl⟩ := Angular.Frame.through unit
  have h : HeightAdaptiveAxial.curve p q c F.u = HeightAdaptiveLine.line p q c F.u F := by
    funext s
    exact real_inner_comm _ _
  rw [HeightAdaptivePower.coefficient,h,← HeightAdaptiveLine.derivative off,
    ← HeightAdaptiveVector.component off,PiLp.inner_apply]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [Real.inner_apply,abs_mul,mul_comm]
  apply mul_le_of_le_one_right (abs_nonneg _) ?_ |>.trans
  · simpa only [physical off,HeightAdaptiveVector.vector] using sphere unit (jet p q c r k i)
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le F.u i).trans unit.le

theorem initial [NeZero n] (off : ∀ i, c ≠ p i) (bd : ∀ k < n, amp p q c r k ≤ M) :
    HeightAdaptiveDecay.Initial p q c r M :=
  fun k h _ unit => (axial off q r k unit).trans (bd k h)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetMeasure
