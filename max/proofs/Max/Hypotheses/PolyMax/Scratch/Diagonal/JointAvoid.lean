import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExponent
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRows

/-! # Independent directional choice after countably many sightings

Each line through a site meets only finitely many critical positions.
Discard the corresponding field bearings at zero area cost. The new
positions then avoid exact parallels with all previous sightlines,
even when observers differ. No positive angular gap is asserted.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAvoid

open Electrostatics RaySurface RayAtlas RayAngle RayPanels JointScreen JointRows JointUniversal
open RayIntegral RaySignedPlan JointExponent Set MeasureTheory Filter

set_option autoImplicit false
noncomputable section

open scoped ENNReal

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {B : Set Plane} {W : Set Space} {a : Plane}

def Fresh (p : Fin n → Space) (q : Fin n → ℝ) (a : Plane) (W : Set Space) :=
  ∀ x ∈ Domain p q, bearing p q x = a → ∀ i, ∀ w ∈ W, ∀ t : ℝ, x - p i ≠ t • w

theorem avoid (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (hc : W.Countable) :
    ∀ᵐ a : Plane ∂volume, Fresh p q a W := by
  letI : Countable W := hc.to_subtype
  have one (i : Fin n) (w : W) : ∀ᵐ a : Plane ∂volume,
      ∀ x ∈ Domain p q, bearing p q x = a → ∀ t : ℝ, x - p i ≠ t • w.val := by
    let Z := {t : ℝ | Discriminant.critical p q (p i + t • w.val)}
    let f (t : ℝ) := bearing p q (p i + t • w.val)
    have fin : Z.Finite := (Discriminant.site_line hp hq i w.val).1
    have ae : ∀ᵐ a : Plane ∂volume, a ∉ f '' Z :=
      ae_iff.mpr (by
        simpa only [not_not,setOf_mem_eq] using
          (fin.image f).countable.measure_zero (volume : Measure Plane))
    filter_upwards [ae] with a out
    intro x hx bear t eq
    have id : p i + t • w.val = x := by rw [← eq,add_sub_cancel]
    apply out
    exact ⟨t,show Discriminant.critical p q _ by rw [id]; exact hx.1,
      by rw [show f t = bearing p q x by unfold f; rw [id],bear]⟩
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (one i)] with a h
  exact fun x hx bear i w hw t => h i ⟨w,hw⟩ x hx bear t

theorem room {Y : Set Plane} {L : ℕ} {P : Plane → Prop}
    (sub : Y ⊆ RayBudget.square)
    (large : 1 < 2^L * volume Y)
    (small : 2^L * volume {a ∈ RayBudget.square | ¬P a} ≤ 1)
    (ok : ∀ᵐ a : Plane ∂volume, Fresh p q a W) (hb : B.Countable) :
    ∃ a ∈ Y, a ∉ B ∧ P a ∧ Fresh p q a W := by
  by_contra! miss
  have ae : ∀ᵐ a : Plane ∂volume, a ∉ B :=
    ae_iff.mpr (by simpa using hb.measure_zero (volume : Measure Plane))
  apply large.not_ge
  apply le_trans _ small
  apply mul_le_mul_right _ _
  apply measure_mono_ae
  filter_upwards [ok,ae] with a fresh out
  exact fun h => ⟨sub h,fun good => miss a h out good fresh⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAvoid
