import Max.Hypotheses.Electrostatics.KernelJetsTriple
import Max.Hypotheses.Electrostatics.KernelJetsClassification

/-! # Universal upper bound for three layers

Beyond the first quartic zero, the leading sign forces the entire first
layer to vanish on the sphere. The two remaining layers would then give
a strip wider than the sharp two-layer bound.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic

variable {i j k : ℕ} {s : ℝ} {g : Ambient → ℝ}

/-- A zero orbit sum on the belt forces each nonnegative summand to vanish.
The identity permutation gives the value at the original point. -/
private theorem zero_of_orbit (hg : Band.Layer i g) (hs : 0 < s)
    (lead : ∀ u : UnitNode Ambient, u.val 2 ^ 2 = 1 ∨ u.val 2 ^ 2 ≤ s → 0 ≤ g u.val)
    (zero : ∀ u : UnitNode Ambient, ∑ a, g (node u a).val = 0) :
    ∀ u : UnitNode Ambient, g u.val = 0 := by
  apply zero_of_belt hg.1 hs
  intro u hu
  have nonneg (a : Bool × Orbit.Signs) : 0 ≤ g (node u a).val :=
    lead _ (Or.inr ((node_height u a).trans_le hu.le))
  have eq := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => nonneg a)).mp (zero u)
    (true, true, true, true) (Finset.mem_univ _)
  have id : (node u (true, true, true, true)).val = u.val := by
    ext j
    fin_cases j <;> exact one_mul _
  rwa [id] at eq

private theorem quartic_zero (hg : Band.Layer 3 g) (lo : tripleThreshold < s)
    (lead : ∀ u : UnitNode Ambient, u.val 2 ^ 2 = 1 ∨ u.val 2 ^ 2 ≤ s → 0 ≤ g u.val) :
    ∀ u : UnitNode Ambient, g u.val = 0 := by
  have hs : 0 < s := by linarith [tripleThreshold_bounds.1]
  obtain ⟨A,B,pg⟩ := orbit_four hg
  obtain ⟨pole,axis,diag⟩ := orbit_leading_signs hs.le pg lead
  obtain ⟨t,ht,ht',belt,neg⟩ := triple_negative lo
  have sign (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) : 0 ≤ symFour A B t (longitude t q) := by
    obtain ⟨u,hz,hr,-⟩ := exists_longitude ht ht' hq hq'
    rw [← hr, ← hz, ← pg]
    exact Finset.sum_nonneg fun a _ => lead _ (Or.inr
      (((node_height u a).trans hz).trans_le belt))
  have mer := sign 1 zero_le_one le_rfl
  have mid := sign (1/2) (by norm_num) (by norm_num)
  unfold symFour at pole axis diag mer mid
  unfold longitude at mer mid
  have az : A = 0 := by
    refine le_antisymm (le_of_not_gt fun pos => ?_) (by linarith only [pole])
    linarith only [mer,mid,mul_neg_of_pos_of_neg pos neg]
  have bz : B = 0 := by linarith only [az,axis,diag]
  exact zero_of_orbit hg hs lead (fun u => by simp [pg,symFour,az,bz])

private theorem triple_leading_zero (hg : Band.Layer i g) (lo : tripleThreshold < s)
    (lead : ∀ u : UnitNode Ambient, u.val 2 ^ 2 = 1 ∨ u.val 2 ^ 2 ≤ s → 0 ≤ g u.val) :
    ∀ u : UnitNode Ambient, g u.val = 0 := by
  have hs : 0 < s := by linarith [tripleThreshold_bounds.1]
  rcases (show 5 ≤ i ∨ i % 2 = 0 ∨ i = 1 ∨ i = 3 by omega) with high | odd | rfl | rfl
  · have small : 1/10 ≤ s := by linarith [tripleThreshold_bounds.1]
    exact high_leading_zero high hg (fun u hu => lead u (Or.inr (hu.trans small)))
  · apply zero_of_belt hg.1 hs
    intro u hu
    have neg : 0 ≤ g (-u.val) :=
      lead ⟨-u.val, (norm_neg _).trans u.property⟩ (Or.inr (by simpa using hu.le))
    rw [HarmonicLayer.antipode (n := i+1) hg _ u.property,
      show i+1 = 2*(i/2)+1 by omega, pow_succ, pow_mul] at neg
    norm_num at neg
    exact le_antisymm neg (lead u (Or.inr hu.le))
  · obtain ⟨A,pg⟩ := orbit_two hg
    obtain ⟨pole,axis,-⟩ := orbit_leading_signs (p := fun t _ => A * P₂ t) hs.le pg lead
    have az : A = 0 := by unfold P₂ at pole axis; linarith
    exact zero_of_orbit hg hs lead (fun u => by simp [pg,az])
  · exact quartic_zero hg lo lead

/-- Only the two remaining layers need to be ordered. -/
theorem StripTriple.le_threshold (p : StripTriple i j k s) (jk : j ≤ k) :
    s ≤ tripleThreshold := by
  by_contra! lo
  obtain ⟨g,h,f,b,hg,hh,hf,hb,outer,lead⟩ := p
  have zero := triple_leading_zero hg lo (fun u hu => (lead u hu).1)
  have pair : StripPair j k s := by
    refine ⟨h,f,b,hh,hf,hb,fun u hu => ?_,fun u hu => ?_⟩
    · simpa [zero u] using outer u hu
    · simpa [zero u] using (lead u hu).2
  have hs : 0 ≤ s := by linarith [tripleThreshold_bounds.1]
  have below := (unrestricted_threshold hs).mp ⟨j,k,jk,pair⟩
  linarith only [below,lo,threshold_bounds.2,tripleThreshold_bounds.1]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
