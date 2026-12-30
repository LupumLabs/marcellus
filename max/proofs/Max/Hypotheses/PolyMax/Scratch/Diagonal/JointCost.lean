import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointReach
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedList

/-! # After selecting rows, test arbitrary weights on the same reached region

The price H is a bound on one weighted integral. Even the weight,
the aspect parameter and the auxiliary constant may be selected afresh
at every scale and after the sample and the atlas have been fixed.
We do not charge a grid or a new factor for the number of scales.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCost

open Electrostatics Level RayReached RayAtlas JointShelter RayCopyArea Set MeasureTheory

set_option autoImplicit false
noncomputable section

open scoped ENNReal
open Challenge.Path (P)

variable {n m L K H : ℕ} {R : Type*} {A : P (n+1)} {u : R → Space} {z : Fin m → Space}

def unpaid (s : Sample A.1 A.2 0 z) (B : Atlas (ends s)) (W : Space → ℝ≥0∞)
    (k b : ℕ) (D : ℝ) :=
  ∫⁻ x in (RayFoldLoss.paid A.1 A.2 k b D)ᶜ, 1 - W x ∂RaySpatial.mass A.1 A.2 B

theorem weighted (hp : Function.Injective A.1) (hq : ∀ i, A.2 i ≠ 0)
    (safe : Guard L A u) (s : Sample A.1 A.2 0 z) (sel : range z ⊆ range u)
    (B : Atlas (ends s)) {W : Space → ℝ≥0∞} (hw : Measurable W)
    (cost : ∫⁻ x, W x ∂RaySpatial.mass A.1 A.2 B ≤ H)
    {k : ℕ} (le : k ≤ L) (b : ℕ) (D : ℝ) :
    (m : ℝ≥0∞) ≤ n + 2 * (↑H + unpaid s B W k b D) := by
  let μ := RaySpatial.mass A.1 A.2 B
  let S := common A.1 A.2 L
  have eq : μ S ≤ (∫⁻ x in S, W x ∂μ) + (∫⁻ x in S, 1 - W x ∂μ) := by
    rw [← lintegral_add_left hw]
    calc
      _ = ∫⁻ _ in S, (1 : ℝ≥0∞) ∂μ := by rw [setLIntegral_const,one_mul]
      _ ≤ _ := lintegral_mono fun x => by
        rw [add_comm]
        exact le_tsub_add
  have sub : S ⊆ (RayFoldLoss.paid A.1 A.2 k b D)ᶜ := fun _ h => h k le b D
  apply (JointReach.raw hp hq safe s sel B).trans
  exact add_le_add le_rfl (mul_le_mul_right (eq.trans (add_le_add
    ((setLIntegral_le_lintegral _ _).trans cost) (lintegral_mono_set sub))) 2)

theorem mean (hp : Function.Injective A.1) (hq : ∀ i, A.2 i ≠ 0)
    (safe : Guard L A u) (s : Sample A.1 A.2 0 z) (sel : range z ⊆ range u)
    (B : Atlas (ends s)) {W : ℕ → Space → ℝ≥0∞} (hw : ∀ k ≤ 4*K, Measurable (W k))
    (cost : ∀ k ≤ 4*K, ∫⁻ x, W k x ∂RaySpatial.mass A.1 A.2 B ≤ H)
    (le : 4*K ≤ L) (b : ℕ → ℕ) (D : ℕ → ℝ)
    (low : ∑ k ∈ Finset.range (4*K+1), unpaid s B (W k) k (b k) (D k) ≤ (K:ℝ≥0∞)*m) :
    m ≤ 2*n + 4*H := by
  obtain ⟨k,hk,small⟩ := RayMean.select _ low
  exact RayMean.charge (weighted hp hq safe s sel B (hw k hk) (cost k hk)
    (hk.trans le) (b k) (D k)) small

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCost
