import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedMenu
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldLoss

/-! # The signed first-jet residual on reached angular sheets

Any fixed positive menu is permitted in the absolute integral. For the
joined menu the new residual is no larger than the earlier complementary
weight, with exactly the same price including all repeated slots.
No injectivity or preferred orientation of the angular projection is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedArea

open Level RayFoldPhysical RayAtlas RayReached RayIntegral RaySignedFee RaySignedMenu
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι] {n m L b : ℕ} [NeZero n]
  {p : Fin n → Space} {q : Fin n → ℝ} {T : Fin n → ι → ℝ}
  {z : Fin m → Space} {C D : ℝ}

def cost (n count L b : ℕ) := RayGaugeArea.price n count +
  RayClusterLine.price n L + RayFoldZone.price n L b

def rest (s : Sample p q 0 z) (A : Atlas (ends s)) (T : Fin n → ι → ℝ)
    (L b : ℕ) (D : ℝ) :=
  ∫⁻ x in (RayFoldLoss.paid p q L b D)ᶜ, 1 - weight p q T x ∂RaySpatial.mass p q A

theorem actual (hc : Constants C b) (hd : RayClusterModel.Constants D) (L : ℕ)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (live : (∑ i, q i) ≠ 0)
    (s : Sample p q 0 z) (A : Atlas (ends s)) (pos : ∀ i a, 0 < T i a) :
    rest s A T L b D ≤ m ∧
    (m : ℝ≥0∞) ≤ n + 2 * (cost n (Fintype.card ι) L b + rest s A T L b D) := by
  obtain ⟨up,lo⟩ := RayFinite.actual hp hq 0 s A
  let μ := RaySpatial.mass p q A
  let Z := RayFoldLoss.paid p q L b D
  have mz : MeasurableSet Z :=
    ((RayFoldZone.isOpen ..).union (RayClusterZone.isOpen ..)).measurableSet
  have e := RayReached.sub s
  have eq : ((∫⁻ x, weight p q T x ∂μ) + (∫⁻ x in Z, 1 - weight p q T x ∂μ)) +
      rest s A T L b D = area A (bearing p q) RayBudget.window := by
    rw [rest,add_assoc,lintegral_add_compl _ mz,← lintegral_add_left (measurable ..)]
    simp_rw [add_tsub_cancel_of_le (upper p q T _)]
    rw [lintegral_const,one_mul,RaySpatial.apply A e MeasurableSet.univ,inter_univ,
      RayApart.charge,angular A e RayBudget.measurable]
  have part : (∫⁻ x in Z, 1 - weight p q T x ∂μ) ≤
      RayClusterLine.price n L + (RayFoldZone.price n L b : ℝ≥0∞) := by
    apply le_trans _ (le_trans (measure_union_le _ _) (add_le_add
      (RayFoldZone.estimate hc ⟨0,hq 0⟩ e A L) (RayClusterLine.mass hd ⟨0,hq 0⟩ L s A))
      |>.trans_eq (add_comm _ _))
    change _ ≤ μ Z
    rw [← lintegral_indicator_one mz,lintegral_indicator mz]
    exact lintegral_mono fun _ => tsub_le_self
  rw [← eq] at up lo
  rw [cost,Nat.cast_add,Nat.cast_add,add_assoc _ (RayClusterLine.price n L : ℝ≥0∞)]
  exact ⟨le_add_self.trans up,lo.trans (add_le_add le_rfl (mul_le_mul_right
    (add_le_add (add_le_add (estimate hp hq live e A pos) part) le_rfl) 2))⟩

theorem stronger (s : Sample p q 0 z) (A : Atlas (ends s)) (L b : ℕ) (D : ℝ) :
    rest s A (joined p q) L b D ≤ RayFoldLoss.rest s A L b D := by
  have ms : MeasurableSet (ends s) := A.cover ▸ MeasurableSet.iUnion A.measurable
  have hz : RaySpatial.mass p q A (ends s)ᶜ = 0 := by
    rw [RaySpatial.apply A (RayReached.sub s) ms.compl]
    simp [RayApart.charge,RayPartition.number]
  apply lintegral_mono_ae
  apply ae_restrict_of_ae
  filter_upwards [ae_iff.mpr hz] with x hx
  exact tsub_le_tsub_left (better (RayReached.sub s hx)) _

theorem same_price (n L b : ℕ) :
    cost n (Fintype.card (Choice n)) L b = RayFoldLoss.cost n L b := by
  rw [cost,price]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedArea
