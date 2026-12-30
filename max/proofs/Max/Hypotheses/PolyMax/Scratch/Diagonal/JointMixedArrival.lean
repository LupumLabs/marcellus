import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailNamed

/-! # The actual named arrivals at one regular bearing

Normalize each arriving path at the terminal field height. For this
one position all such normalizations have exactly the same ray and
the same truncation. Two is the capacity for all labels together.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedArrival

open Electrostatics Level RaySurface RayAtlas RayAngle RayTrace RayDirection RayReached
open RayIntegral RayPartition JointTailNamed RayCount Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {a : Plane} {y : Space}

def arrivals (s : Sample p q 0 z) (y : Space) :=
  Finset.univ.filter fun i => arrives s i y

theorem two (s : Sample p q 0 z) (hy : y ∈ ends s) (eq : bearing p q y = a)
    (good : Good p q (dir a)) : (arrivals s y).card ≤ 2 := by
  have dom := RayReached.sub s hy
  have tr := good _ (on_ray ((RayReached.fiber s).mp ⟨hy,eq⟩))
  let R := field p q y 0
  let v := path (dir a) R
  let b := sample (dir a) R s
  have inj : Function.Injective (fun i : ↥(arrivals s y) => starts v b i) := by
    intro i j h
    exact Subtype.ext (b.inj (congrArg RayChart.point h))
  have all (i : ↥(arrivals s y)) : ∃ t, RayEnd.Reaches (starts v b i) t y :=
    ⟨1,JointTailNamed.hit s dom eq (Finset.mem_filter.mp i.property).2⟩
  have bound := RayCapacity.two (line (RayAngle.live a) dom.2) tr _ inj (fun _ => rfl) all
  rwa [Fintype.card_coe] at bound

theorem single {ι : Type*} [DecidableEq ι] (s : Sample p q 0 z)
    (hy : y ∈ ends s) (eq : bearing p q y = a)
    (good : Good p q (dir a)) (T : Finset ι) (V : Fin m → Finset ι)
    (sub : T ⊆ (arrivals s y).biUnion V) {k : ℕ} (big : 2*k < T.card) :
    ∃ i, arrives s i y ∧ k < (V i).card := by
  by_contra! thin
  apply big.not_ge
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ arrivals s y, k :=
      Finset.sum_le_sum fun i hi => thin i (Finset.mem_filter.mp hi).2
    _ = (arrivals s y).card * k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (two s hy eq good)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedArrival
