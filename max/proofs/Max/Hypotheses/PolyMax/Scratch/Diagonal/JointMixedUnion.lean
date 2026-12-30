import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedParity
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIntegral

/-! # Exact angular additivity for any selection of one determinant sign

Count each distinct physical position reached from the selected
starts once. Additivity of the individual charges holds even when
positions overlap on the exceptional null set of bearings.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedUnion

open Electrostatics Level RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailNamed RayDirection RayReached RayCount
open JointMixedWeight RayPartition
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {S : Set Space} {T : Finset (Fin m)} {σ : Bool}

def part (s : Sample p q 0 z) (S : Set Space) (a : Fin m) :=
  {y ∈ S | arrives s a y}

def collected (s : Sample p q 0 z) (S : Set Space) (T : Finset (Fin m)) :=
  {y ∈ S | ∃ a ∈ T, arrives s a y}

omit [NeZero n] in
theorem measured (s : Sample p q 0 z) (ms : MeasurableSet S) (T : Finset (Fin m)) :
    MeasurableSet (collected s S T) := by
  have eq : collected s S T = S ∩ ⋃ a ∈ T, {y | arrives s a y} := by
    ext y
    simp [collected]
  rw [eq]
  exact ms.inter (MeasurableSet.biUnion T.countable_toSet fun a _ => JointTailNamed.measurable s a)

omit [NeZero n] in
theorem once (s : Sample p q 0 z) (sub : S ⊆ ends s)
    (fixed : ∀ a ∈ T, side σ (LevelBalance.volume p q z a)) {y : Space} (hy : y ∈ S)
    (good : Good p q (dir (bearing p q y))) :
    (overlap T (part s S) y : ℝ≥0∞) = (collected s S T).indicator 1 y := by
  let A := T.filter fun a => y ∈ part s S a
  have cap : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ma,_,ra⟩ := Finset.mem_filter.mp ha
    obtain ⟨mb,_,rb⟩ := Finset.mem_filter.mp hb
    exact JointMixedParity.unique s (sub hy) good ra rb (fixed a ma) (fixed b mb)
  have present : y ∈ collected s S T ↔ A.Nonempty := by
    simp [collected,A,Finset.Nonempty,part,hy]
  change (A.card : ℝ≥0∞) = _
  by_cases mem : y ∈ collected s S T
  · have one := le_antisymm cap (Finset.card_pos.mpr (present.mp mem))
    rw [indicator_of_mem mem,Pi.one_apply,one,Nat.cast_one]
  have empty := Finset.not_nonempty_iff_eq_empty.mp (mt present.mpr mem)
  simp [indicator_of_notMem mem,empty]

theorem exact_charge (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (sub : S ⊆ ends s) (ms : MeasurableSet S)
    (fixed : ∀ a ∈ T, side σ (LevelBalance.volume p q z a)) :
    RayApart.charge p q (collected s S T) = ∑ a ∈ T, RayApart.charge p q (part s S a) := by
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  obtain ⟨B⟩ := RayAtlas.exists_atlas hp hq 0
  have inc : collected s S T ⊆ S := fun _ h => h.1
  rw [← JointMixedIntegral.identity (V := part s S) (trim A sub ms)
    (sub.trans (RayReached.sub s)) (fun _ _ _ h => h.1)
    (fun a _ => ms.inter (JointTailNamed.measurable s a))]
  apply lintegral_congr_ae
  filter_upwards [RayPanels.generic B] with b good
  rw [← JointMixedWeight.indicator _ _ inc]
  congr 1
  apply tsum_congr
  intro y
  apply Eq.symm
  exact once s sub fixed y.property.1 (by rw [show bearing p q y = b from y.property.2]; exact good)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedUnion
