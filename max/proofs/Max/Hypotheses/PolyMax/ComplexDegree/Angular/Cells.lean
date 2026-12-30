import Max.Hypotheses.PolyMax.Annulus.Cuts
import Max.Hypotheses.PolyMax.Annulus.Matching.Dimension

/-! # Cubic cost for coding a finite list of positions -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus

set_option autoImplicit false
noncomputable section

open Finset MvPolynomial

variable {m : ℕ} {ι β : Type*} [Fintype ι] [DecidableEq β]

/-- Different observations can have the same position. A label determined
by quartic tests has a cubic bound in the number of tests. -/
theorem code_count (x : Fin m → Space) (label : Fin m → β)
    (cuts : ι → Set (Fin m)) (allowed : ∀ j, cuts j ∈ quartics x)
    (read : ∀ a b, (∀ j, a ∈ cuts j ↔ b ∈ cuts j) → label a = label b) :
    (univ.image label).card ≤ 8^3 * (Fintype.card ι + 1)^3 := by
  classical
  let e := Fintype.equivFin ι
  let t := cuts ∘ e.symm
  have bound := quartics_cubic x _ t (fun i => allowed (e.symm i))
  rw [← Matching.card_patterns] at bound
  refine le_trans ?_ bound
  choose rep hrep using fun a : ↥(univ.image label) =>
    show ∃ i, label i = a.val by simpa only [mem_image,mem_univ,true_and] using a.property
  let f (a : ↥(univ.image label)) : ↥(univ.image (Matching.pattern t)) :=
    ⟨Matching.pattern t (rep a),mem_image_of_mem _ (mem_univ _)⟩
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rw [← hrep a,← hrep b]
    apply read
    intro j
    have eq : Matching.pattern t (rep a) = Matching.pattern t (rep b) := congrArg Subtype.val h
    simpa [t] using (show e j ∈ Matching.pattern t (rep a) ↔
      e j ∈ Matching.pattern t (rep b) by rw [eq])
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

abbrev Poly := MvPolynomial (Fin 3) ℝ

/-- A squared Euclidean distance in the observation variable. -/
def sqDist (a : Space) : Poly := ∑ i, (X i - C (a i))^2

theorem eval_sqDist (x a : Space) :
    eval (fun j => x j) (sqDist a) = dist x a ^ 2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq]
  simp [sqDist,Real.norm_eq_abs,sq_abs]

theorem deg_sqDist (a : Space) : (sqDist a).totalDegree ≤ 2 := by
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (show _ ≤ 1 from ?_))
  exact (totalDegree_sub ..).trans (by simp)

theorem scale_degree {d : ℕ} {P : Poly} (a : ℝ) (deg : P.totalDegree ≤ d) :
    (C a * P).totalDegree ≤ d := by
  exact (totalDegree_mul ..).trans (by simpa using deg)

theorem nonnegative_cut (x : Fin m → Space) {P : Poly} (deg : P.totalDegree ≤ 4)
    (f : Fin m → ℝ) (value : ∀ i, eval (fun j => x i j) P = f i) :
    {i | 0 ≤ f i} ∈ quartics x := by
  have d : (-P).totalDegree ≤ 4 := by simpa using deg
  simpa only [map_neg,value,neg_nonpos] using Cuts.sublevel x (-P) d 0

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
