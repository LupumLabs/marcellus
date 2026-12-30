import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayBasin

/-! # Angular mass retained inside the common spatial tube

Every direction in the strip sees at least m different singular
positions reached from this list. Thus the angular mass paid inside
the shrinking tube is at least m/2 with the standard square window.
No exceptional directions or choice of atlas enter the inequality.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayArea

open BranchCircleInverse BranchPairsData BranchPairsRayJet BranchPairsRayRoute
open BranchPairsRayBasin Diagonal RaySurface RayAngle RayIntegral RayPartition RayAtlas
open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {B R h δ : ℝ}

def captured (b : Basin a z B R h δ) := RayReached.ends b.sample ∩ tube a h δ

theorem charts (b : Basin a z B R h δ) (inj : Function.Injective a.1)
    (live : ∀ i, a.2 i ≠ 0) : Nonempty (Atlas (captured b)) := by
  obtain ⟨A⟩ := RayReached.charts inj live 0 b.sample
  have cont : Continuous side := by unfold side axial; fun_prop
  have ms : MeasurableSet (tube a h δ) := measurableSet_closedBall.inter
    ((measurableSet_le (RayReached.field_measurable _ _).norm measurable_const).inter
      (measurableSet_le cont.norm.measurable measurable_const))
  exact ⟨trim A inter_subset_left ((RayReached.measurable inj live b.sample).inter ms)⟩

theorem count (b : Basin a z B R h δ) {d : Plane} (hd : d ∈ strip) :
    (m : ℝ≥0∞) ≤ number (captured b) (bearing a.1 a.2) d := by
  obtain ⟨P,le,all⟩ := arrivals b hd
  have sub : (P : Set Space) ⊆ captured b ∩ bearing a.1 a.2 ⁻¹' {d} :=
    fun x hx => ⟨(all x hx).1,(all x hx).2.1⟩
  exact (Nat.cast_le.mpr le).trans (by
    simpa [number] using ENat.toENNReal_mono (encard_mono sub))

theorem mass : volume strip = (1:ℝ≥0∞)/2 := by
  rw [strip,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem charge (b : Basin a z B R h δ) (A : Atlas (captured b)) :
    (m : ℝ≥0∞) / 2 ≤ area A (bearing a.1 a.2) RayBudget.window := by
  have work : (∫⁻ d, strip.indicator (fun _ => (m:ℝ≥0∞)) d) ≤
      ∫⁻ d, number (captured b) (bearing a.1 a.2) d * RayBudget.window d := by
    refine lintegral_mono fun d => ?_
    by_cases hd : d ∈ strip
    · have sq : d ∈ RayBudget.square := ⟨hd.1,by linarith [hd.2.1],hd.2.2⟩
      simpa [RayBudget.window,hd,sq] using count b hd
    simp [hd]
  have ms : MeasurableSet strip := measurableSet_Ioo.prod measurableSet_Ioo
  rw [lintegral_indicator ms,
    setLIntegral_const,mass,angular A (inter_subset_left.trans (RayReached.sub b.sample))
    RayBudget.measurable] at work
  simpa [div_eq_mul_inv] using work

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayArea
