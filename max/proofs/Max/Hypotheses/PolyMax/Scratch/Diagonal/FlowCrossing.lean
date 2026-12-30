import Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowLift
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLayers

/-! # Reaching a prescribed field-to-slope level on one regular route

At the initial regular zero the first field coordinate lies strictly
below every positive level of gap times unsigned slope. Connectedness
suffices for a crossing, even if the nearest label changes. A strict
bound on the route extends weakly to all off-site accumulation points,
including singular contacts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowCrossing

open Electrostatics Level RayTube RayTrace RayChart Resolution.SplitScale Conditioned
open Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x z c : Space}
  {t : ℝ} {u : unitInterval}

def contrast (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (y : Space) :=
  field p q y 0 - t * gap p y * slope p q y

theorem continuous (off : ∀ i, z ≠ p i) (q : Fin n → ℝ) (t : ℝ) :
    ContinuousAt (contrast p q t) z := by
  have flow := (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.continuousAt.comp
    (analyticAt_field off q).continuousAt
  have cost : ContinuousAt (slope p q) z := by
    unfold Conditioned.slope
    fun_prop (disch := exact pow_ne_zero _ (dist_ne_zero.mpr (off _)))
  exact flow.sub ((continuousAt_const.mul (RayLayers.gap_cont p).continuousAt).mul cost)

omit [NeZero n] in
theorem regular (h : (u,z) ∈ route p q x c) : Regular p q (path c u) z :=
  connectedComponentIn_subset (locus p q (path c)) _ h

theorem level (active : ∃ i, q i ≠ 0) (h : (u,z) ∈ route p q x c) (tp : 0 < t)
    (hi : t * gap p z * slope p q z ≤ field p q z 0) :
    ∃ v y, (v,y) ∈ route p q x c ∧ (∀ j, y ≠ p j) ∧ 0 < field p q y 0 ∧
      field p q y 0 = t * gap p y * slope p q y := by
  have start : ((0:unitInterval),x) ∈ route p q x c :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,h⟩)
  have first := regular start
  have zero : field p q x = 0 := by simpa [path] using first.value
  have low : contrast p q t x < 0 := by
    rw [contrast,zero]
    exact sub_neg.mpr (mul_pos (mul_pos tp (gap_pos first.off)) (slope_pos active first.off))
  have ct : ContinuousOn (fun w : Point => contrast p q t w.2) (route p q x c) := by
    rintro ⟨v,y⟩ hy
    exact ((continuous (regular hy).off q t).comp (x := (v,y)) (f := Prod.snd)
      continuousAt_snd).continuousWithinAt
  obtain ⟨⟨v,y⟩,hy,eq⟩ := isPreconnected_connectedComponentIn.intermediate_value start h ct
    (show (0:ℝ) ∈ Icc (contrast p q t x) (contrast p q t z) from ⟨low.le,sub_nonneg.mpr hi⟩)
  have off := (regular hy).off
  have e : field p q y 0 = t * gap p y * slope p q y := sub_eq_zero.mp eq
  exact ⟨v,y,hy,off,(mul_pos (mul_pos tp (gap_pos off)) (slope_pos active off)).trans_eq e.symm,e⟩

theorem hit (hq : ∀ i, q i ≠ 0) (h : (u,z) ∈ route p q x c) (tp : 0 < t)
    (hi : t * gap p z * slope p q z ≤ field p q z 0) :
    ∃ v y i, (v,y) ∈ route p q x c ∧ (∀ j, y ≠ p j) ∧ 0 < field p q y 0 ∧
      field p q y 0 = t * dist y (p i) * slope p q y := by
  obtain ⟨v,y,hy,off,pos,eq⟩ := level ⟨0,hq 0⟩ h tp hi
  obtain ⟨i,_,near⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist y (p i)
  exact ⟨v,y,i,hy,off,pos,by rwa [gap,near] at eq⟩

theorem bound
    (low : ∀ v y, (v,y) ∈ route p q x c → field p q y 0 < t * gap p y * slope p q y)
    (h : (u,z) ∈ closure (route p q x c)) (off : ∀ i, z ≠ p i) :
    field p q z 0 ≤ t * gap p z * slope p q z := by
  by_contra! high
  have ci : ContinuousAt (fun w : Point => contrast p q t w.2) (u,z) :=
    (continuous off q t).comp (x := (u,z)) (f := Prod.snd) continuousAt_snd
  have pos : 0 < contrast p q t z := sub_pos.mpr high
  obtain ⟨⟨v,y⟩,hy,lt⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (ci.eventually (lt_mem_nhds pos))).exists
  exact (low v y hy).not_ge (sub_pos.mp lt).le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowCrossing
