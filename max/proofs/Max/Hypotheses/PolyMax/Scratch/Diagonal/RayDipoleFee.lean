import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleMenu

/-! # A Borel weight from signed clusters

Take the best weight over the possible nearest sites. The inner set
is forced by distance at most four times the gap, including ties.
No measurability of a nearest-point choice or vector frame is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleFee

open Electrostatics (field)
open RaySplit RayDipoleInside RayDipoleBounds RayDipoleMenu RayAtlas
open Set Finset MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space}
  {s : Finset (Fin n)} {i j : Fin n} {B : ℝ}

def scale (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n)) (x : Space) :=
  max (|net q s| / dist x c ^ 2)
    (max (moment p q c s / dist x c ^ 3) (dist x c * grade p q c s))

def ratio (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n)) (x : Space) :=
  max 1 (scale p q c s x / ‖field p q x‖)

def atSite (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n)) :=
  {x | Layout p x c s}.indicator fun x => (ENNReal.ofReal (ratio p q c s x) ^ 2)⁻¹

theorem compare : scale p q c s x ≤ B ↔ Budget p q x c s B := by
  rw [scale,max_le_iff,max_le_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.total,h.first,h.exterior⟩⟩

theorem measurable_set (p : Fin n → Space) (c : Space) (s : Finset (Fin n)) :
    MeasurableSet {x | Layout p x c s} := by
  have eq : {x | Layout p x c s} =
      {x | 0 < dist x c} ∩ (⋂ j, {x | dist x c ≤ dist x (p j)}) ∩
      (⋂ j ∈ s, {x | dist c (p j) ≤ 4 * dist x c}) ∩
      (⋂ j ∈ sᶜ, {x | 4 * dist x c < dist c (p j)}) := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.pos,h.least⟩,h.near⟩,h.far⟩,
      fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩⟩
  rw [eq]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_) ?_
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)
  · exact Finset.measurableSet_biInter _ fun _ _ => measurableSet_le measurable_const (by fun_prop)
  exact Finset.measurableSet_biInter _ fun _ _ => measurableSet_lt (by fun_prop) measurable_const

theorem measurable_entry (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n)) :
    Measurable (atSite p q c s) := by
  have hf := RayReached.field_measurable p q
  apply Measurable.indicator _ (measurable_set ..)
  unfold ratio scale
  fun_prop

theorem pos (h : x ∈ Domain p q) : 0 < ‖field p q x‖ :=
  norm_pos_iff.mpr fun eq => by
    have a := h.2
    rw [eq] at a
    exact lt_irrefl _ a

theorem exact (h : x ∈ Domain p q) (c : Space) (s : Finset (Fin n)) :
    Budget p q x c s (ratio p q c s x * ‖field p q x‖) :=
  compare.mp ((div_le_iff₀ (pos h)).mp (le_max_right ..))

theorem lower (h : x ∈ Domain p q) (l : Layout p x c s) (b : 1 ≤ B)
    (fit : Budget p q x c s (B * ‖field p q x‖)) :
    (ENNReal.ofReal B ^ 2)⁻¹ ≤ atSite p q c s x := by
  rw [atSite,indicator_of_mem (show x ∈ {y | Layout p y c s} from l),ENNReal.inv_le_inv]
  exact pow_le_pow_left₀ (by positivity)
    (ENNReal.ofReal_le_ofReal (max_le b ((div_le_iff₀ (pos h)).mpr (compare.mpr fit)))) _

variable [NeZero n]

def entry (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin n × Fin n) :=
  atSite p q (p z.1) (RayLengths.group p z.1 z.2)

def weight (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  Finset.univ.sup' univ_nonempty (fun z => entry p q z x)

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) : Measurable (weight p q) := by
  convert Finset.measurable_sup' univ_nonempty
    (f := entry p q) (fun _ _ => measurable_entry ..) using 1
  funext x
  rw [Finset.sup'_apply]
  rfl

theorem at_le (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :
    atSite p q (p i) (RayLengths.group p i j) x ≤ weight p q x :=
  le_sup' (fun z => entry p q z x) (mem_univ (i,j))

theorem upper (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : weight p q x ≤ 1 := by
  classical
  apply sup'_le _ _ _
  intro z _
  unfold entry atSite
  rw [indicator_apply]
  split
  · rw [ENNReal.inv_le_one]
    apply one_le_pow₀
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (le_max_left ..)
  exact zero_le_one

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleFee
