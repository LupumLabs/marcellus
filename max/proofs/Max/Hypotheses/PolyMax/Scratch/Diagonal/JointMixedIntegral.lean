import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWeight

/-! # Integrate repeated observations of the same angular endpoint

Every finite family of measurable subsets of a physical set in the
atlas admits an exact accounting by overlap. The integral can be
bounded with a uniform cap or estimated directly.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIntegral

open Electrostatics RaySurface RayIntegral RayAtlas RayAngle RayPartition
open JointMixedWeight MeasureTheory Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {V : ι → Set Space} {T : Finset ι}

def value (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (w : Space → ℝ≥0∞) :=
  ∫⁻ a, weighted S (bearing p q) a w * RayBudget.window a

theorem identity (A : Atlas S) (dom : S ⊆ Domain p q)
    (sub : ∀ i ∈ T, V i ⊆ S) (meas : ∀ i ∈ T, MeasurableSet (V i)) :
    value p q S (fun y => overlap T V y) = ∑ i ∈ T, RayApart.charge p q (V i) := by
  have ae (i) (hi : i ∈ T) : AEMeasurable
      (fun a => number (V i) (bearing p q) a * RayBudget.window a) volume := by
    let C := trim A (sub i hi) (meas i hi)
    simp_rw [RayIntegral.count C,← ENNReal.tsum_mul_right]
    exact AEMeasurable.tsum fun j => RayArea.measurable (C.image j)
      (smooth C (differentiable ((sub i hi).trans dom)) j) RayBudget.measurable
  unfold value RayApart.charge
  simp_rw [JointMixedWeight.sum T _ _ sub,Finset.sum_mul]
  exact lintegral_finsetSum' _ ae

theorem upper (S : Set Space) (p : Fin n → Space) (q : Fin n → ℝ)
    (w : Space → ℝ≥0∞) (k : ℕ) (cap : ∀ y ∈ S, w y ≤ k) :
    value p q S w ≤ k * RayApart.charge p q S := by
  unfold value RayApart.charge
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  apply lintegral_mono
  intro a
  dsimp only
  rw [← mul_assoc,← JointMixedWeight.const]
  exact mul_le_mul_left (JointMixedWeight.mono _ _ cap) _

theorem fee (A : Atlas S) (dom : S ⊆ Domain p q)
    (sub : ∀ i ∈ T, V i ⊆ S) (meas : ∀ i ∈ T, MeasurableSet (V i)) (k : ℕ)
    (cap : ∀ y ∈ S, overlap T V y ≤ k) :
    ∑ i ∈ T, RayApart.charge p q (V i) ≤ k * RayApart.charge p q S := by
  rw [← identity A dom sub meas]
  exact upper S p q _ k (fun y hy => by exact_mod_cast cap y hy)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIntegral
