import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedGrade
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Strict reduction on a positive-mass set of reached positions

Only the original regular start is used. The improvement in the
integral is strict even for arbitrarily small selected fields. The
remaining integral may still be arbitrarily close to one.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedLoss

open RayPairSplit RayPairSample RayPairReach RayAtlas RayReached RaySignedPatch
open RaySignedFee RaySignedMenu Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {A t u B δ η : ℝ} {K k : ℕ}

structure Witness (A t u : ℝ) (K : ℕ) (B δ η : ℝ) : Prop where
  patch : Patch A t u K (1048576*B) δ η
  large : ∀ x : Space, ‖x‖ < δ → Good (P u) (Q A t u) x
  high : 0 < η
  cap : η < 1
  one : 1 ≤ B

def region (w : Witness A t u K B δ η) :=
  ends w.patch.valid.sample ∩ tiny (P u) (Q A t u) (1048576*B) δ

theorem measurable (w : Witness A t u K B δ η) : MeasurableSet (region w) :=
  (RayReached.measurable w.patch.valid.inj w.patch.valid.active w.patch.valid.sample).inter
    (RayPairReach.measurable ..)

theorem outside (w : Witness A t u K B δ η) (le : k ≤ K) (b : ℕ) (D : ℝ) :
    region w ⊆ (RayFoldLoss.paid (P u) (Q A t u) k b D)ᶜ :=
  fun _ hx => RayPairOutside.none w.patch.quiet hx.2.1 le b D

theorem area (w : Witness A t u K B δ η) (M : Atlas (ends w.patch.valid.sample)) :
    ENNReal.ofReal (1-η) ≤ RaySpatial.mass (P u) (Q A t u) M (region w) := by
  have sub := RayReached.sub w.patch.valid.sample
  rw [RaySpatial.apply M sub (measurable w),region,← inter_assoc,inter_self,
    ← RaySpatial.apply M sub (RayPairReach.measurable ..)]
  exact RayBiasCharge.area w.high _ w.patch.hit (RayPairReach.measurable ..) M

theorem ceiling (w : Witness A t u K B δ η) (le : k ≤ K) (b : ℕ) (D : ℝ)
    (M : Atlas (ends w.patch.valid.sample)) {ι : Type} [Fintype ι] [Nonempty ι]
    (L : Fin 6 → ι → ℝ) :
    (1 - (ENNReal.ofReal B ^ 2)⁻¹) * ENNReal.ofReal (1-η) ≤
      RaySignedArea.rest w.patch.valid.sample M L k b D := by
  apply (mul_le_mul_right (area w M) _).trans
  rw [← setLIntegral_const]
  apply le_trans _ (lintegral_mono_set (outside w le b D))
  exact setLIntegral_mono' (measurable w) fun x hx =>
    tsub_le_tsub_left (RaySignedGrade.upper w.patch.valid
      (RayReached.sub w.patch.valid.sample hx.1) (w.large x hx.2.2.1) hx.2 L) _

theorem sub_strict {u v : ℝ≥0∞} (le : v ≤ 1) (lt : u < v) : 1-v < 1-u := by
  have fin : 1-u ≠ (⊤ : ℝ≥0∞) := ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top)
  rw [ENNReal.sub_lt_iff_lt_right (ne_of_lt (le.trans_lt ENNReal.one_lt_top)) le]
  exact (tsub_add_cancel_of_le (lt.le.trans le)).symm.trans_lt (ENNReal.add_lt_add_left fin lt)

theorem strict (w : Witness A t u K B δ η) (le : k ≤ K) (b : ℕ) (D : ℝ)
    (M : Atlas (ends w.patch.valid.sample)) :
    RaySignedArea.rest w.patch.valid.sample M (joined (P u) (Q A t u)) k b D <
      RayFoldLoss.rest w.patch.valid.sample M k b D := by
  let s := w.patch.valid.sample
  let μ := RaySpatial.mass (P u) (Q A t u) M
  let C := (RayFoldLoss.paid (P u) (Q A t u) k b D)ᶜ
  have e := RayReached.sub s
  have ne : μ.restrict C (region w) ≠ 0 := by
    rw [Measure.restrict_apply (measurable w),inter_eq_left.mpr (outside w le b D)]
    exact ne_of_gt ((ENNReal.ofReal_pos.mpr (sub_pos.mpr w.cap)).trans_le (area w M))
  have ae : ∀ᵐ x ∂μ.restrict C, x ∈ Domain (P u) (Q A t u) := by
    apply ae_restrict_of_ae
    have ms : MeasurableSet (ends s) := M.cover ▸ MeasurableSet.iUnion M.measurable
    have hz : μ (ends s)ᶜ = 0 := by
      rw [RaySpatial.apply M e ms.compl]
      simp [RayApart.charge,RayPartition.number]
    filter_upwards [ae_iff.mpr hz] with x hx
    exact e hx
  apply lintegral_strict_mono_of_ae_le_of_ae_lt_on _ _ _ ne
  · filter_upwards [ae] with x hx h
    exact sub_strict (upper ..) (RaySignedGrade.strict w.patch.valid hx
      (w.large x h.2.2.1) h.2 w.one)
  · exact (measurable_const.sub (RayClusterLoss.measurable ..)).aemeasurable
  · have hi := (RayFinite.actual w.patch.valid.inj w.patch.valid.active 0 s M).1
    have fin : μ Set.univ ≤ 1 := by
      rw [RaySpatial.apply M e MeasurableSet.univ,inter_univ,RayApart.charge,
        RayIntegral.angular M e RayBudget.measurable]
      simpa using hi
    apply ne_of_lt
    apply lt_of_le_of_lt _ (fin.trans_lt ENNReal.one_lt_top)
    apply le_trans _ (measure_mono (subset_univ C))
    rw [← one_mul (μ C),← setLIntegral_const]
    exact lintegral_mono fun _ => tsub_le_self
  filter_upwards [ae] with x hx
  exact tsub_le_tsub_left (better hx) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedLoss
