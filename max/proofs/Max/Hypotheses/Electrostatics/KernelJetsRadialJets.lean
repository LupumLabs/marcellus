import Max.Hypotheses.Electrostatics.KernelJetsRadialRule

/-! # From supported rules to failure of first-jet detection -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

open JetControl Cubic Finset
set_option autoImplicit false
noncomputable section

/-- The degree budget applies to balance. The extra factor has unrestricted degree. -/
def MissedJets (r s : ℝ) : Prop :=
  ∃ (m n : ℕ) (x : Fin m → UnitNode Ambient) (y : Fin n → UnitNode Ambient)
    (w : Fin m → ℝ) (v : Fin n → ℝ), TwoRadius x y w v r 8 ∧
    ∃ (k : ℕ) (F : Ambient → ℝ) (hF : F ∈ space Ambient k),
      (∀ u : UnitNode Ambient, F u.val = 0 → u.val 2 ^ 2 ≤ s) ∧
      (∀ i, 0 < w i → (xy * F) (x i).val = 0) ∧
      (∀ i, 0 < v i → firstJet y (2+k) (restrict (mul_mem xy_mem hF)) i = 0)

private theorem latitudes (T : Finset ℝ) :
    ∃ (k : ℕ) (G : Ambient → ℝ), G ∈ space Ambient k ∧
      ∀ u : Ambient, G u = 0 ↔ u 2 ^ 2 ∈ T := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, _, const_mem 1, by simp⟩
  | @insert t T _ ih =>
    obtain ⟨k, G, hG, zeros⟩ := ih
    have layer := (space Ambient 2).sub_mem (pow_mem (coord_mem 2) 2) (const_mem t)
    exact ⟨2+k, _, mul_mem layer hG, fun u => by
      simp [mul_eq_zero, sub_eq_zero, zeros, coord]⟩

private theorem vanish {n k : ℕ} {G : Ambient → ℝ} (hG : G ∈ space Ambient k)
    (y : Fin n → UnitNode Ambient) (i : Fin n)
    (site : (y i).val 2 ^ 2 = 1 ∨ G (y i).val = 0) :
    firstJet y (2+k*2) (restrict (mul_mem xy_mem (pow_mem hG 2))) i = 0 := by
  have zero : (y i).val 0 = 0 ∧ (y i).val 1 = 0 ∨ G (y i).val = 0 := by
    apply site.imp_left
    intro pole
    constructor <;> nlinarith [sphere_eq (y i), sq_nonneg ((y i).val 0), sq_nonneg ((y i).val 1)]
  refine Prod.ext ?_ (LinearMap.ext fun v => ?_)
  · change (xy * G ^ 2) (y i).val = 0
    rcases zero with ⟨a,b⟩ | h
    · simp [xy, coord, a]
    · simp [h]
  · rw [(firstJet_restrict y (mul_mem xy_mem (pow_mem hG 2)) i v).2, d_xy_mul (pow_mem hG 2)]
    rcases zero with ⟨a,b⟩ | h
    · simp [a,b]
    · rw [sq G, fderiv_mul (Rotation.differentiable hG _) (Rotation.differentiable hG _)]
      simp [h]

/-- Squaring the latitude product kills the derivative at every required strip site.
At the poles the two coordinate factors already do so. -/
theorem supportedRule_iff_missedJets {r s : ℝ} : SupportedRule r s ↔ MissedJets r s := by
  classical
  constructor
  · rintro ⟨m,n,x,y,w,v,mom,outer,inner⟩
    let T := (univ.image fun i => (x i).val 2 ^ 2) ∪ (univ.image fun i => (y i).val 2 ^ 2)
    obtain ⟨k,G,hG,zeros⟩ := latitudes (T.filter (· ≤ s))
    refine ⟨m,n,x,y,w,v,mom,k*2,_,pow_mem hG 2,fun u h => ?_,fun i hi => ?_,fun i hi => ?_⟩
    · rw [Pi.pow_apply, sq_eq_zero_iff, zeros] at h
      exact (mem_filter.mp h).2
    · rw [Pi.mul_apply, Pi.pow_apply, mul_eq_zero, sq_eq_zero_iff, zeros]
      exact (outer i hi).imp_right fun ht =>
        mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ i)), ht⟩
    · apply vanish hG
      rw [zeros]
      exact (inner i hi).imp_right fun ht =>
        mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ i)), ht⟩
  · rintro ⟨m,n,x,y,w,v,mom,k,F,hF,strip,outer,inner⟩
    exact ⟨m,n,x,y,w,v,mom,
      fun i hi => (mul_eq_zero.mp (outer i hi)).imp_right (strip _),
      fun i hi => (singular_site hF i (inner i hi)).imp_right (strip _)⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
