import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayTrace

/-! # A finite menu of square frames on one observed fiber

Each reading may select any member of the menu. A nonprimitive
choice has to supply live denominators at the position using it.
The positions, direction and adaptive subset may all be fixed first.
The supply of reference sites need not be shared between members.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayMenu

open Electrostatics Diagonal Diagonal.Level Diagonal.RayDirection Diagonal.RaySurface
open Diagonal.RayAngle Diagonal.RayIntegral Diagonal.RayPartition Diagonal.RayReached
open HeightApolloniusOrientation HeightApolloniusRayTrace HeightApolloniusMissing
open Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m b d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {a : Plane} {S U : Set Space}

def Uses (p : Fin n → Space) (F : Frame n b d) (y : Space) :=
  Law F p y ∧ (Primitive F ∨ Live F y)

def pool (p : Fin n → Space) (L : Finset (Frame n b d)) := {y | ∃ F ∈ L, Uses p F y}

def cost (n b d l : ℕ) := l * HeightApolloniusRayMissing.bound n b d

theorem fits {F : Frame n b d} (ev : ∀ y ∈ S, Uses p F y) : ValidOn F p S := by
  refine ⟨fun y hy => (ev y hy).1,or_iff_not_imp_left.mpr ?_⟩
  exact fun bad y hy => (ev y hy).2.resolve_left bad

theorem covered (ok : Good p q (dir a)) (ev : ∀ y ∈ S, Event p q a y)
    {L : Finset (Frame n b d)} (sub : S ⊆ pool p L) : S.encard ≤ cost n b d L.card := by
  refine HeightApolloniusAtlas.combine L (fun F => {y | Uses p F y}) (fun _ h => sub h) ?_
  exact fun F _ => HeightApolloniusRayTrace.count ok (fun y h => ev y h.1)
    (F := F) (fits fun _ h => h.2)

theorem terminal (s : Sample p q 0 z) {y : Space} (hit : y ∈ ends s)
    (angle : bearing p q y = a) : Event p q a y := by
  obtain ⟨legal,j,lim⟩ := (RayReached.iff s).mp hit
  exact ⟨legal,angle,_,lim⟩

theorem reading (s : Sample p q 0 z) (sub : S ⊆ ends s) (ok : Good p q (dir a))
    {L : Finset (Frame n b d)} (hit : S ∩ bearing p q ⁻¹' {a} ⊆ pool p L) :
    number S (bearing p q) a ≤ (cost n b d L.card : ℝ≥0∞) := by
  simpa [number] using ENat.toENNReal_mono
    (covered ok (fun y hy => terminal s (sub hy.1) hy.2) hit)

theorem split (s : Sample p q 0 z) (ok : Good p q (dir a))
    {L : Finset (Frame n b d)} (hit : (ends s \ U) ∩ bearing p q ⁻¹' {a} ⊆ pool p L) :
    number (ends s) (bearing p q) a ≤ cost n b d L.card + number U (bearing p q) a := by
  let A := (ends s \ U) ∩ bearing p q ⁻¹' {a}
  let B := U ∩ bearing p q ⁻¹' {a}
  have sub : ends s ∩ bearing p q ⁻¹' {a} ⊆ A ∪ B := by
    intro y hy
    by_cases h : y ∈ U
    · exact Or.inr ⟨h,hy.2⟩
    exact Or.inl ⟨⟨hy.1,h⟩,hy.2⟩
  have card := ENat.toENNReal_mono ((encard_mono sub).trans (encard_union_le A B))
  rw [ENat.toENNReal_add] at card
  exact card.trans (add_le_add (reading s sdiff_subset ok hit) le_rfl)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayMenu
