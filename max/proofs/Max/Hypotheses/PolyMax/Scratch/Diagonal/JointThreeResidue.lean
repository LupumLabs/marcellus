import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeScale

/-! # The quotient keeps the real order

Use the order on quotients with convex fibres, as for
Mathlib's finite residue field in Algebra.Order.Ring.StandardPart.
Here the allowed scale is variable, so no Archimedean conclusion
is assumed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeResidue

open Hyperreal Filter JointThreeScale
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {s : Scale}

def Body (s : Scale) := IsLocalRing.ResidueField s.Part
deriving Field

private theorem fibre (s : Scale) : ∀ x, Set.OrdConnected <| Quotient.mk
    (Submodule.quotientRel (IsLocalRing.maximalIdeal s.Part)) ⁻¹' {x} := by
  refine fun x => ⟨?_⟩
  rintro x rfl y hy z ⟨lx,ly⟩
  rw [Set.mem_preimage,Set.mem_singleton_iff,Quotient.eq,Submodule.quotientRel_def,
    IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,Scale.small] at hy ⊢
  intro d
  have a : x.val ≤ z.val := lx
  have b : z.val ≤ y.val := ly
  have le : |(z-x).val| ≤ |(y-x).val| := by
    change |z.val-x.val| ≤ |y.val-x.val|
    rw [abs_of_nonneg (sub_nonneg.mpr a),abs_of_nonneg (sub_nonneg.mpr (a.trans b))]
    exact sub_le_sub_right b _
  exact (mul_le_mul_of_nonneg_right le (pow_nonneg s.pos.le _)).trans_lt (hy d)

instance : LinearOrder (Body s) := by
  letI := fibre s
  letI := Submodule.quotientRel (IsLocalRing.maximalIdeal s.Part)
  exact inferInstanceAs (LinearOrder (Quotient _))

def reduce : s.Part →+* Body s := IsLocalRing.residue _

@[induction_eliminator]
theorem ind {motive : Body s → Prop} (lift : ∀ x, motive (reduce x)) :
    ∀ x, motive x := Quotient.ind lift

theorem le {x y : s.Part} : reduce x ≤ reduce y ↔ x ≤ y ∨ reduce x = reduce y := by
  refine (Quotient.mk_le_mk (H := fibre s)).trans ?_
  rw [← Quotient.eq_iff_equiv]
  rfl

theorem mono : Monotone (@reduce s) := fun _ _ h => le.mpr (.inl h)

instance : IsOrderedRing (Body s) where
  zero_le_one := by simpa only [map_zero,map_one] using mono (s := s) zero_le_one
  add_le_add_left x y low z := by
    induction x with | lift x
    induction y with | lift y
    induction z with | lift z
    rcases le.mp low with lift|eq
    · rw [← map_add,← map_add]
      exact mono (add_le_add_left lift _)
    rw [eq]
  mul_le_mul_of_nonneg_left z hz x y h := by
    induction x with | lift x
    induction y with | lift y
    induction z with | lift z
    rw [← map_zero reduce] at hz
    rcases le.mp hz with pos|eq
    · rcases le.mp h with low|eq
      · rw [← map_mul,← map_mul]
        exact mono (mul_le_mul_of_nonneg_left low pos)
      rw [eq]
    rw [← eq,map_zero,zero_mul,zero_mul]
  mul_le_mul_of_nonneg_right x hx y z h := by
    induction x with | lift x
    induction y with | lift y
    induction z with | lift z
    rw [← map_zero reduce] at hx
    rcases le.mp hx with pos|eq
    · rcases le.mp h with low|eq
      · rw [← map_mul,← map_mul]
        exact mono (mul_le_mul_of_nonneg_right low pos)
      rw [eq]
    rw [← eq,map_zero,mul_zero,mul_zero]

theorem zero {x : s.Part} : reduce x = 0 ↔ ∀ d : ℕ, |x.val| * s.base^d < 1 := by
  change IsLocalRing.residue s.Part x = 0 ↔ _
  rw [IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    Scale.small]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeResidue
