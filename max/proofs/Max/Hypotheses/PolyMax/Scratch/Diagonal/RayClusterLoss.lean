import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterLine
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleArea
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeMass

/-! # Removing the supported region from the reached integral

Use the better of the signed and unsigned cancellation weights. Only
the residual outside all successful comparison balls is retained.
Inside these balls the support estimate pays the full absolute mass,
regardless of either ratio. No disjointness of the balls is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterLoss

open Level RayClusterModel RayClusterZone RayAtlas RayReached RayIntegral
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {S : Set Space} {C : ℝ}

def best (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  max (RaySlopeWeight.weight p q x) (RayDipoleFee.weight p q x)

def price (n L : ℕ) := RaySlopeArea.price n + RayDipoleMenu.price n +
  RayClusterLine.price n L

theorem upper (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : best p q x ≤ 1 :=
  max_le (RaySlopeMass.upper ..) (RayDipoleFee.upper ..)

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) : Measurable (best p q) :=
  (RaySlopeWeight.measurable ..).max (RayDipoleFee.measurable ..)

theorem estimate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (live : (∑ i, q i) ≠ 0)
    (legal : S ⊆ Domain p q) (A : Atlas S) :
    ∫⁻ x, best p q x ∂RaySpatial.mass p q A ≤ RaySlopeArea.price n + RayDipoleMenu.price n := by
  have both := add_le_add (RaySlopeWeight.estimate hp hq live legal A)
    (RayDipoleArea.estimate hp hq live legal A)
  rw [← lintegral_add_left (RaySlopeWeight.measurable ..)] at both
  exact (lintegral_mono fun x => max_le le_self_add le_add_self).trans both

theorem actual (hc : Constants C) (L : ℕ) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (live : (∑ i, q i) ≠ 0)
    (s : Sample p q 0 z) (A : Atlas (ends s)) :
    let V := ∫⁻ x in (zone p q L C)ᶜ, 1 - best p q x ∂RaySpatial.mass p q A
    V ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 * (price n L + V) := by
  obtain ⟨up,lo⟩ := RayFinite.actual hp hq 0 s A
  have e := RayReached.sub s
  let μ := RaySpatial.mass p q A
  let Z := zone p q L C
  have eq : ((∫⁻ x, best p q x ∂μ) + (∫⁻ x in Z, 1 - best p q x ∂μ)) +
      (∫⁻ x in Zᶜ, 1 - best p q x ∂μ) = area A (bearing p q) RayBudget.window := by
    rw [add_assoc,lintegral_add_compl _ (RayClusterZone.isOpen ..).measurableSet,
      ← lintegral_add_left (measurable ..)]
    simp_rw [add_tsub_cancel_of_le (upper p q _)]
    rw [lintegral_const,one_mul,RaySpatial.apply A e MeasurableSet.univ,inter_univ,
      RayApart.charge,angular A e RayBudget.measurable]
  have part : (∫⁻ x in Z, 1 - best p q x ∂μ) ≤ RayClusterLine.price n L := by
    apply le_trans _ (RayClusterLine.mass hc ⟨0,hq 0⟩ L s A)
    apply le_trans _ (le_of_eq (lintegral_indicator_one
      (μ := μ) (RayClusterZone.isOpen p q L C).measurableSet))
    rw [lintegral_indicator (RayClusterZone.isOpen ..).measurableSet]
    exact lintegral_mono fun _ => tsub_le_self
  rw [← eq] at up lo
  rw [price,Nat.cast_add,Nat.cast_add]
  exact ⟨le_add_self.trans up,lo.trans (add_le_add le_rfl (mul_le_mul_right
    (add_le_add (add_le_add (estimate hp hq live e A) part) le_rfl) 2))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterLoss
