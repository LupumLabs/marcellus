import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointScreen
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSeriesArea
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPermit

/-! # A direction test retaining all the earlier endpoint exclusions

Use one larger measurable region of discarded endpoints together
with the full trajectory test. The price is independent of the sample
and of every later decomposition into an unmoved array plus a signed
transport plan. Grouped higher derivative tests still use the fixed
menu.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAlong

open Electrostatics RaySurface RayAtlas JointScreen JointPermit RaySignedPlan
open Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n l b : ℕ} [NeZero n] {C D : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ}

def region (p : Fin n → Space) (q : Fin n → ℝ) (π : ι → Plan n l) (L b : ℕ) (D : ℝ) :=
  screen p q π L b D ∪ JointSeriesZone.zone p q (JointBitBudget.cut L)

def price (n L b c : ℕ) :=
  2 * (JointScreen.cost n L b c + JointSeriesPrice.budget n (JointBitBudget.cut L) +
    JointRoute.price n (JointBitBudget.cut L))

theorem bound (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (π : ι → Plan n l) (L J : ℕ) :
    (↑(J+1) : ℝ≥0∞) * volume {a ∈ RayBudget.square |
      ¬Permit p q (region p q π L b D) (JointBitBudget.cut L) J a} ≤
        price n L b (Fintype.card ι) := by
  apply JointPermit.cost hq
  obtain ⟨B⟩ := exists_atlas hp hq 0
  have mg : MeasurableSet (screen p q π L b D) :=
    (((RayFoldZone.isOpen ..).union (RayClusterZone.isOpen ..)).measurableSet.union
      (JointTransport.measurable ..)).union (RayMomentZone.isOpen ..).measurableSet
  have ok : MeasurableSet (region p q π L b D) := mg.union (JointSeriesZone.measured ..)
  apply (JointUniversal.exceptional hp hq B ok _).trans
  rw [Nat.cast_add]
  exact (measure_union_le ..).trans (add_le_add (JointScreen.charge hc hd hp hq net B π L)
    (JointSeriesArea.mass hp hq (Subset.refl _) B _))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAlong
