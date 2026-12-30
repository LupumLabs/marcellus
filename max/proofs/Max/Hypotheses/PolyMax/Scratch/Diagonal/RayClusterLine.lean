import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterZone

/-! # One global price for all supported critical images

The open region of successful comparison balls has a uniform
multiplicity cap over every affine line in field space. It applies
also to the zero fibre, tangencies and repeated critical values.
Angular and reached-area bounds follow with the same constant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterLine

open Electrostatics RayClusterGrid RayClusterModel RayClusterZone
open RayAngle RaySurface RayAtlas RayIntegral RayPartition RayBudget RayReached
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n L m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {C : ℝ} {z : Fin m → Space}

def price (n L : ℕ) := cost n L * 2

theorem line (hc : Constants C) (active : ∃ i, q i ≠ 0)
    (sub : S ⊆ zone p q L C) (c d : Space)
    (crit : ∀ x ∈ S, Discriminant.critical p q x)
    (val : ∀ x ∈ S, ∃ t : ℝ, field p q x = c + t • d) : S.encard ≤ price n L := by
  let V (v : Cell n L) := S ∩ part p q C v
  have union : S ⊆ ⋃ v, V v := by
    intro x hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp (cover hc active (sub hx))
    exact mem_iUnion.mpr ⟨v,hx,hv⟩
  have cap (v : Cell n L) : (V v).encard ≤ (2 : ℕ) := by
    rcases (V v).eq_empty_or_nonempty with h|⟨y,hy⟩
    · simp [h]
    obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp hy.2
    obtain ⟨M,fit⟩ := hx.1.2
    have reg := hc.localize active hx.1.1.1 fit
    push_cast
    apply le_trans _ (RayExposeLocal.line reg c d)
    exact encard_mono (fun w hw => ⟨contain hx hw.2,crit w hw.1,val w hw.1⟩)
  have h := total V union cap
  rw [card] at h
  exact h

theorem fiber (hc : Constants C) (active : ∃ i, q i ≠ 0) (a : Plane)
    (sub : S ⊆ zone p q L C) (legal : S ⊆ Domain p q) :
    number S (bearing p q) a ≤ price n L := by
  have h := line hc active (inter_subset_left.trans sub :
      S ∩ bearing p q ⁻¹' {a} ⊆ zone p q L C) 0 (dir a)
    (fun _ hx => (legal hx.1).1) (fun x hx => by
      have e : angle (field p q x) = a := hx.2
      refine ⟨field p q x 0,?_⟩
      rw [zero_add,← e]
      exact recover (legal hx.1).2.ne')
  exact (ENat.toENNReal_mono h).trans_eq (ENat.toENNReal_coe _)

theorem charge (hc : Constants C) (active : ∃ i, q i ≠ 0)
    (sub : S ⊆ zone p q L C) (legal : S ⊆ Domain p q) :
    RayApart.charge p q S ≤ price n L := by
  have cmp : RayApart.charge p q S ≤ ∫⁻ a, price n L * window a :=
    lintegral_mono fun a => mul_le_mul_left (fiber hc active a sub legal) _
  refine cmp.trans_eq ?_
  rw [lintegral_const_mul _ RayBudget.measurable,RayBudget.unit,mul_one]

theorem mass (hc : Constants C) (active : ∃ i, q i ≠ 0) (L : ℕ)
    (s : Level.Sample p q 0 z) (A : Atlas (ends s)) :
    RaySpatial.mass p q A (zone p q L C) ≤ price n L := by
  rw [RaySpatial.apply A (RayReached.sub s) (RayClusterZone.isOpen ..).measurableSet]
  exact charge hc active inter_subset_right (inter_subset_left.trans (RayReached.sub s))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterLine
