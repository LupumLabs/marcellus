import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFinite

/-! # Debit reached positions to marked bearings of their original starts

A label arrives at a point when its normalized regular lift has that
point in its closure. Distinct labels may arrive at the same singular
point. On an ordinary bearing, any one label has at most one such
position, even if the two field heights were chosen independently.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailNamed

open Electrostatics Level RaySurface RayAtlas RayAngle RayTrace RayDirection RayReached
open RayIntegral RayPartition Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {s : Sample p q 0 z} {j : Fin m} {x : Space} {a : Plane} {S : Set Space}

def arrives (_s : Sample p q 0 z) (j : Fin m) (x : Space) :=
  ((1 : unitInterval),x) ∈ closure (route p q (z j) (field p q x))

theorem measurable (s : Sample p q 0 z) (j : Fin m) :
    MeasurableSet {x | arrives s j x} := by
  let f (x : Space) := (field p q x,(1:unitInterval),x)
  have mf : Measurable f := (RayReached.field_measurable p q).prodMk
    (measurable_const.prodMk measurable_id)
  change MeasurableSet (f ⁻¹' {u : Space × RayTube.Point |
    u.2 ∈ closure (route p q (z j) u.1)})
  exact (RayTrace.measurable (s.reg j)).preimage mf

theorem hit (s : Sample p q 0 z) (hx : x ∈ Domain p q) (eq : bearing p q x = a)
    (arr : arrives s j x) :
    RayFinite.hit (dir a) s j (field p q x 0) 1 x := by
  have value : field p q x = field p q x 0 • dir a := by
    rw [← eq]; exact RayAngle.recover hx.2.ne'
  have same : RayTube.path (field p q x) = RayDirection.path (dir a) (field p q x 0) := by
    funext t
    rw [RayTube.path,RayDirection.path,mul_smul,← value]
  refine ⟨hx.1,by rw [← same]; simp [RayTube.path],?_⟩
  unfold arrives route at arr
  rw [same,connectedComponentIn_eq_image
    (show ((0:unitInterval),z j) ∈ RayChart.locus p q
      (RayDirection.path (dir a) (field p q x 0)) from
        (RayDirection.sample _ _ s).reg j)] at arr
  exact arr

def marked (s : Sample p q 0 z) (E : Fin m → Set Plane) :=
  {x | ∃ j, arrives s j x ∧ bearing p q x ∈ E j}

theorem measured (s : Sample p q 0 z) {E : Fin m → Set Plane}
    (h : ∀ j, MeasurableSet (E j)) : MeasurableSet (marked s E) := by
  have hf := RayReached.field_measurable p q
  have b : Measurable (bearing p q) := by unfold bearing RayAngle.angle; fun_prop
  have eq : marked s E = ⋃ j, {x | arrives s j x} ∩ bearing p q ⁻¹' E j := by
    ext x
    simp only [marked,mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
  rw [eq]
  exact MeasurableSet.iUnion fun j => (measurable s j).inter ((h j).preimage b)

theorem per_ray (s : Sample p q 0 z) (E : Fin m → Set Plane)
    (sub : S ⊆ Domain p q) (ok : Good p q (dir a)) :
    number (S ∩ marked s E) (bearing p q) a ≤
      ↑(Finset.univ.filter fun j => a ∈ E j).card := by
  let T := (S ∩ marked s E) ∩ bearing p q ⁻¹' {a}
  let U := Finset.univ.filter fun j => a ∈ E j
  have each (y : T) : ∃ j : U, arrives s j.val y.val := by
    obtain ⟨j,arr,ha⟩ := y.property.1.2
    have eq : bearing p q y.val = a := y.property.2
    exact ⟨⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ ha⟩⟩,arr⟩
  choose f reach using each
  have inj : Function.Injective f := by
    intro x y eq
    have hx := sub x.property.1.1
    have hy := sub y.property.1.1
    have ex : bearing p q x.val = a := x.property.2
    have ey : bearing p q y.val = a := y.property.2
    have tr := ok x.val (RayAngle.position.mpr ⟨hx,ex⟩)
    have left := hit s hx ex (reach x)
    rw [eq] at left
    exact Subtype.ext (RayFinite.same (RayAngle.live a) tr hx.2 hy.2 left
      (hit s hy ey (reach y)))
  letI := Fintype.ofInjective f inj
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at le
  change (T.encard : ℝ≥0∞) ≤ _
  rw [← Set.coe_fintypeCard]
  exact_mod_cast le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailNamed
