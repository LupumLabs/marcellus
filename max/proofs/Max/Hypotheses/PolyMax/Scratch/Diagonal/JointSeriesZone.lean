import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeries
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCoulomb

/-! # A relative test in every admissible signed expansion

At one point there can be several nearest sites and ties in the
largest coordinate. The paid region is a union over all charts. A
point that survives has a large signed moment on every valid chart.
No lower bound on the separation of the individual bases is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSeriesZone

open Electrostatics RaySeriesFrame RaySeriesModel RaySeriesRecords JointProbe
open RayRationalFrame RaySurface RayAtlas RayIntegral Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {f : Chart n}

def zone (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) :=
  {x | ∃ f, Fits p f x ∧ ∀ r, |moment p q f r x| ≤ (2:ℝ)^d * ‖field p q x‖}

theorem visible (out : x ∉ zone p q d) (cone : Fits p f x) :
    ∃ r, 2^d * ‖field p q x‖ < |moment p q f r x| := by
  by_contra! fail
  exact out ⟨f,cone,fail⟩

theorem cone_measurable (p : Fin n → Space) (f : Chart n) : MeasurableSet {x | Fits p f x} := by
  have e : {x | Fits p f x} = {x | 0 < height p f x} ∩
      (⋂ i, {x | dist x (p f.1) ≤ dist x (p i)}) ∩
      {x | height p f x ≤ dist x (p f.1)} ∩ {x | dist x (p f.1) ≤ 2*height p f x} ∩
      (⋂ i, {x | |(x-p f.1) i| ≤ height p f x}) := by
    ext x
    simp only [mem_setOf,mem_inter_iff,mem_iInter]
    exact ⟨fun h => ⟨⟨⟨⟨h.pos,h.near⟩,h.lower⟩,h.upper⟩,h.accept⟩,
      fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨a,b,c,d,e⟩⟩
  rw [e]
  unfold height
  refine ((((measurableSet_lt measurable_const (by fun_prop)).inter
    (MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop))).inter
    (measurableSet_le (by fun_prop) (by fun_prop))).inter
    (measurableSet_le (by fun_prop) (by fun_prop))).inter ?_
  exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)

theorem measured (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) :
    MeasurableSet (zone p q d) := by
  have m (f : Chart n) (r : Row n) : Measurable (moment p q f r) := by
    unfold moment RaySeriesPower.term factor defect lengthAt height
    fun_prop
  rw [zone,setOf_exists]
  refine MeasurableSet.iUnion fun f => ?_
  rw [setOf_and,setOf_forall]
  exact (cone_measurable p _).inter (MeasurableSet.iInter fun r =>
    measurableSet_le (continuous_abs.measurable.comp (m f r))
      (measurable_const.mul (RayReached.field_measurable p q).norm))

theorem choose [NeZero n] (cone : Fits p f x) (nz : field p q x ≠ 0) :
    ∃ a, Ready p q a x ∧ a.1 = f := by
  obtain ⟨r,_,top⟩ := Finset.exists_max_image Finset.univ
    (fun r => |moment p q f r x|) Finset.univ_nonempty
  let b := RayDial.slot (moment p q f r x)
  have eq : pivot p q (f,r,b) x = |moment p q f r x| := RayDial.signed _
  refine ⟨(f,r,b),⟨cone,?_,fun s => (top s (Finset.mem_univ _)).trans_eq eq.symm⟩,rfl⟩
  rw [eq]
  by_contra! bad
  exact nz (silent cone (fun s => abs_nonpos_iff.mp ((top s (Finset.mem_univ _)).trans bad)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSeriesZone
