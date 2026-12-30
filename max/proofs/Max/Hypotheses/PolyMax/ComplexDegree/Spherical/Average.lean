import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Pairing

/-! # A nonnegative detector with one inverse distance per label -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*}

/-- The complex expression never takes an absolute value or chooses a
branch of a square root. Only the selected labels occur. -/
def detector [LinearOrder ι] (s : Finset ι) (c : ι → ι → ℂ) : ℂ :=
  (∑ t ∈ s.powerset, pairing t c) / 2^s.card

def likelihood (s : Finset ι) (v : ι → Space) : C(UnitSphere, ℝ) :=
  ((2:ℝ)^s.card)⁻¹ • ∏ i ∈ s, (1 + linear (v i))

theorem likelihood_apply (s : Finset ι) (v : ι → Space) (w : UnitSphere) :
    likelihood s v w = ∏ i ∈ s, (1+⟪v i,(w:Space)⟫)/2 := by
  simp only [likelihood,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.prod_apply,
    ContinuousMap.add_apply,ContinuousMap.one_apply,linear_apply,prod_div_distrib,prod_const]
  rw [div_eq_inv_mul]

/-- For real Gram data the matching formula is an average of products
of elementary linear weights. -/
theorem detector_gram [LinearOrder ι] (s : Finset ι) (v : ι → Space) :
    detector s (fun i j => (⟪v i,v j⟫ : ℂ)) = (mean (likelihood s v) : ℂ) := by
  simp only [detector,pairing_gram,likelihood,prod_one_add,map_smul,map_sum,
    smul_eq_mul,monomial]
  push_cast
  rw [div_eq_inv_mul]

theorem likelihood_range (s : Finset ι) (v : ι → Space)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) (w : UnitSphere) :
    0 ≤ likelihood s v w ∧ likelihood s v w ≤ 1 := by
  have step (i) (hi : i ∈ s) :
      0 ≤ (1+⟪v i,(w:Space)⟫)/2 ∧ (1+⟪v i,(w:Space)⟫)/2 ≤ 1 := by
    have bound := abs_real_inner_le_norm (v i) (w:Space)
    rw [unit,mul_one] at bound
    obtain ⟨lo,up⟩ := abs_le.mp (bound.trans (hv _ hi))
    constructor <;> linarith
  rw [likelihood_apply]
  exact ⟨prod_nonneg fun i hi => (step i hi).1,
    prod_le_one (fun i hi => (step i hi).1) (fun i hi => (step i hi).2)⟩

theorem mean_mono {f g : C(UnitSphere, ℝ)} (le : ∀ w, f w ≤ g w) : mean f ≤ mean g := by
  have pos : 0 ≤ mean (g-f) := mean_nonneg fun w => sub_nonneg.mpr (le w)
  rwa [map_sub,sub_nonneg] at pos

theorem mean_range (s : Finset ι) (v : ι → Space) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    0 ≤ mean (likelihood s v) ∧ mean (likelihood s v) ≤ 1 :=
  ⟨mean_nonneg fun w => (likelihood_range s v hv w).1,
    (mean_mono (g := 1) fun w => (likelihood_range s v hv w).2).trans_eq mean_one⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
