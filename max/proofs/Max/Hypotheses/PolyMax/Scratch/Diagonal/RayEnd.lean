import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayChart
import Max.Hypotheses.PolyMax.SignSpread.Escape
import Max.Hypotheses.PolyMax.Energy.Flux.Limits

/-! # The two possible ends of a regular component

An inverse image of a varying target can terminate at a critical point or
escape to infinity at a zero target. A collision with an active pole is
impossible. The critical point must be in the closure of this particular
regular component. No assumption is made on other solutions of the same level.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEnd

open Electrostatics Level RayChart Set Filter Topology SignSpread
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : unitInterval → Space}
  {a : locus p q v} {t : unitInterval} {x : Space}

def arc (a : locus p q v) := Subtype.val '' connectedComponent a

def Reaches (a : locus p q v) (t : unitInterval) (x : Space) :=
  Discriminant.critical p q x ∧ field p q x = v t ∧ (t,x) ∈ closure (arc a)

def Stops (a : locus p q v) := ∃ t x, Reaches a t x

theorem member (a : locus p q v) : arc a ⊆ locus p q v := by
  rintro _ ⟨z,_,rfl⟩
  exact z.property

theorem away (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (cv : Continuous v)
    (lim : (t,x) ∈ closure (arc a)) : ∀ i, x ≠ p i := by
  intro i eq
  subst x
  have pos := abs_pos.mpr (hq i)
  have near := eventually_nhdsWithin_iff.mp ((Energy.Flux.pole_field hp q i).eventually
    (lt_mem_nhds (half_lt_self pos)))
  have ct : Continuous (fun z : unitInterval × Space => dist z.2 (p i)^2 * ‖v z.1‖) :=
    ((continuous_snd.dist continuous_const).pow 2).mul (cv.comp continuous_fst).norm
  have low := (ct.continuousAt (x := (t,p i))).eventually
    (gt_mem_nhds (show dist (p i) (p i)^2 * ‖v t‖ < |q i|/2 by simp [pos]))
  obtain ⟨z,hz,up,lo⟩ := ((mem_closure_iff_frequently.mp lim).and_eventually
    ((continuousAt_snd.eventually near).and low)).exists
  have r : Regular p q (v z.1) z.2 := member _ hz
  have gt : |q i|/2 < dist z.2 (p i)^2 * ‖field p q z.2‖ := up (r.off i)
  rw [r.value] at gt
  exact gt.not_ge (le_of_lt lo)

theorem value (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (cv : Continuous v)
    (lim : (t,x) ∈ closure (arc a)) : field p q x = v t := by
  have off := away hp hq cv lim
  have c : ContinuousAt (fun z : unitInterval × Space => field p q z.2) (t,x) :=
    (hasStrictFDerivAt_field (q := q) off).continuousAt.comp (f := Prod.snd)
      (x := (t,x)) continuousAt_snd
  by_contra ne
  have bad := (c.ne_iff_eventually_ne (cv.comp continuous_fst).continuousAt).mp ne
  obtain ⟨z,hz,e⟩ := ((mem_closure_iff_frequently.mp lim).and_eventually bad).exists
  exact e (show Regular p q (v z.1) z.2 from member _ hz).value

theorem far (cv : Continuous v) (endpt : Escape.Far (arc a) t) : v t = 0 := by
  by_contra live
  obtain ⟨K,cp,hold⟩ := LevelCapture.capture p q live
  obtain ⟨R,bd⟩ := (cp.image continuous_norm).bddAbove
  have ct : Continuous (fun s => (p,q,v s)) :=
    continuous_const.prodMk (continuous_const.prodMk cv)
  obtain ⟨s,⟨y,hy,big⟩,hs⟩ := ((endpt R).and_eventually
    ((ct.continuousAt (x := t)).eventually hold)).exists
  have r : Regular p q (v s) y := member _ hy
  have mem := hs y (LevelBias.zeros.mpr (.inr ⟨r.off,r.value⟩))
  exact big.not_ge (bd (mem_image_of_mem _ (interior_subset mem)))

theorem noncompact (h : Stops a) : ¬ IsCompact (arc a) := by
  obtain ⟨t,x,crit,_,lim⟩ := h
  intro cp
  have r : Regular p q (v t) x := member _ (cp.isClosed.closure_subset lim)
  exact (det_ne_iff_bijective _).mpr r.bij crit.2

theorem classify (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (cv : Continuous v) :
    ¬ IsCompact (arc a) ↔ Stops a ∨ ∃ t, v t = 0 ∧ Escape.Far (arc a) t := by
  constructor
  · intro bad
    rcases Escape.boundary bad with ⟨⟨s,y⟩,lim,out⟩ | ⟨s,hit⟩
    · left
      have off := away hp hq cv lim
      have val := value hp hq cv lim
      refine ⟨s,y,⟨off,?_⟩,val,lim⟩
      by_contra ne
      let z : locus p q v := ⟨(s,y),⟨off,val,(det_ne_iff_bijective _).mp ne⟩⟩
      exact out ⟨z,(IsInducing.subtypeVal.isClosed_iff'.mp isClosed_connectedComponent) z lim,rfl⟩
    exact .inr ⟨s,far cv hit,hit⟩
  rintro (h|⟨_,_,h⟩)
  · exact noncompact h
  exact Escape.far_noncompact h

theorem top (cv : Continuous v) (zero : time a = 0) (cp : IsCompact (arc a)) :
    ∃ b ∈ connectedComponent a, time b = 1 := by
  obtain ⟨g,cg,base,sec⟩ := Interval.section_of_compact (chart cv) zero
    (Subtype.isCompact_iff.mpr cp)
  have sub := (isPreconnected_range cg).subset_connectedComponent
    (show a ∈ range g from ⟨0,base⟩)
  exact ⟨g 1,sub (mem_range_self 1),sec 1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEnd
