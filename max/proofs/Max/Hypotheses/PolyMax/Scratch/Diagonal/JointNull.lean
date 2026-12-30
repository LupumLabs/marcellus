import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCurve

/-! # Removing negligible bearing sets without shrinking the angular allowance

We can remove a countable family of differentiable curve traces.
The covering curves can be chosen locally and can cross poles.
Only membership at actual legal positions enters the exceptional set.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointNull

open Electrostatics RaySurface RayAngle RayAtlas RayIntegral RayPanels Set
open MeasureTheory Filter Topology JointCurve

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S T : Set Space} {x : Space} {t : ℝ}

def Clear (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (a : Plane) :=
  ∀ x ∈ Domain p q, bearing p q x = a → x ∉ S

def window (L : ℕ) (Y : Set Plane) : Prop :=
  Y ⊆ RayBudget.square ∧ 1 < 2^L * volume Y

theorem retain {Y : Set Plane} {L : ℕ} (big : window L Y) (thin : Absent p q S) :
    window L (Y ∩ {a | Clear p q S a}) := by
  have le : volume Y ≤ volume (Y ∩ {a | Clear p q S a}) := by
    apply measure_mono_ae
    filter_upwards [thin] with a ok
    exact fun h => ⟨h,ok⟩
  exact ⟨inter_subset_left.trans big.1,big.2.trans_le (mul_le_mul_right le _)⟩

theorem countable {ι : Type*} [Countable ι] (U : ι → Set Space)
    (sub : S ⊆ ⋃ j, U j) (h : ∀ j, Absent p q (U j)) : Absent p q S :=
  JointCurve.mono (JointCurve.union h) sub

theorem neighborhoods (p : Fin n → Space) (q : Fin n → ℝ)
    (chart : ∀ x ∈ S, ∃ f : ℝ → Space, ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ trace f) :
    Absent p q S := by
  choose f good using chart
  let U (x : Space) (hx : x ∈ S) := {y | y ∈ S → y ∈ trace (f x hx)}
  obtain ⟨B,hb,sub⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U good
  letI : Countable B := hb.to_subtype
  apply countable (fun z : B => trace (f z.val z.val.property)) _ (fun _ => curve ..)
  intro y hy
  obtain ⟨x,hx,here⟩ := mem_iUnion₂.mp (sub hy)
  exact mem_iUnion.mpr ⟨⟨x,hx⟩,here hy⟩

theorem both (a : Absent p q S) (b : Absent p q T) : Absent p q (S ∪ T) := by
  filter_upwards [a,b] with u h k
  exact fun y hy eq e => e.elim (h y hy eq) (k y hy eq)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointNull
