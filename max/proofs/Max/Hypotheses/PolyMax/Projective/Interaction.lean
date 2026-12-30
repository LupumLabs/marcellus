import Max.Hypotheses.PolyMax.Projective.Derivative

/-! # Invertibility of the interaction between coincident factors -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {b : ℕ} {r : Fin b → ℝ} {y v : Fin b → ℂ} {i j : Fin b}

theorem interaction_eq (r : Fin b → ℝ) (v : Fin b → ℂ) (eq : y i = y j) :
    interaction r y v i = interaction r y v j := by
  unfold interaction
  rw [eq]

theorem interaction_conj (r : Fin b → ℝ) (v : Fin b → ℂ) (eq : y i = conj (y j)) :
    interaction r y v i = conj (interaction r y v j) := by
  rw [interaction,interaction,map_sum]
  refine sum_congr rfl fun h _ => ?_
  have one : y i = y h ↔ y j = conj (y h) := by
    rw [eq]
    constructor
    · intro h
      simpa using congrArg (starRingEnd ℂ) h
    intro h
    simpa using congrArg (starRingEnd ℂ) h
  have two : y i = conj (y h) ↔ y j = y h := by rw [eq,(starRingEnd ℂ).injective.eq_iff]
  simp only [map_mul,map_div₀,map_ofNat,Complex.conj_ofReal,map_add,apply_ite conj,
    map_zero,starRingEnd_self_apply,one,two]
  rw [add_comm]

private theorem compatible (zero : ∀ i, v i + interaction r y v i = 0) :
    (∀ i j, y i = y j → v i = v j) ∧ (∀ i j, y i = conj (y j) → v i = conj (v j)) := by
  have eq (i) := eq_neg_of_add_eq_zero_left (zero i)
  constructor
  · intro i j e
    rw [eq i,eq j,interaction_eq r v e]
  intro i j e
  rw [eq i,eq j,interaction_conj r v e,map_neg]

/-- A vector in the kernel agrees across equal slots and is conjugate
across reflected slots. Each interaction now adds a nonnegative multiple
of the vector's own coordinate. -/
theorem trivial_kernel (pos : ∀ i, 0 ≤ r i)
    (zero : ∀ i, v i + interaction r y v i = 0) : v = 0 := by
  obtain ⟨same,reflected⟩ := compatible zero
  funext i
  let a (h : Fin b) := (if y i = y h then 1 else 0 : ℝ) +
    (if y i = conj (y h) then 1 else 0)
  let K := ∑ h, r h/2 * a h
  have nn : 0 ≤ K := by
    refine sum_nonneg fun h _ => mul_nonneg (div_nonneg (pos h) (by norm_num)) ?_
    unfold a
    split_ifs <;> norm_num
  have act : interaction r y v i = (K:ℂ) * v i := by
    unfold interaction K
    rw [Complex.ofReal_sum,sum_mul]
    refine sum_congr rfl fun h _ => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,mul_assoc]
    congr 1
    have left : (if y i = y h then v h else 0) =
        ((if y i = y h then 1 else 0 : ℝ) : ℂ) * v i := by
      split
      · rename_i e; simp [same i h e]
      simp
    have right : (if y i = conj (y h) then conj (v h) else 0) =
        ((if y i = conj (y h) then 1 else 0 : ℝ) : ℂ) * v i := by
      split
      · rename_i e; simp [reflected i h e]
      simp
    rw [left,right,← add_mul,← Complex.ofReal_add]
  have scale : ((1+K:ℝ):ℂ) * v i = 0 := by
    rw [Complex.ofReal_add,Complex.ofReal_one,add_mul,one_mul,← act,zero]
  exact (mul_eq_zero.mp scale).resolve_left (Complex.ofReal_ne_zero.mpr (show 0 < 1+K by positivity).ne')

end
end Max.Hypotheses.PolyMax.Projective
