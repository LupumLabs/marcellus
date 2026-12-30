import Max.Hypotheses.PolyMax.Conditioned.Rigidity.Characterization
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Zero-bit amplitude conditioning singles out an equal pair -/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Finset NormedSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- Zero bits of amplitude conditioning leave room for at most two distinct sites. -/
theorem zero_bit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (h : Resolved p q 0 x) :
    n ≤ 2 := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl e =>
    have := Fintype.card_eq_zero (α := Fin n)
    rw [Fintype.card_fin] at this
    omega
  | inr ne =>
    obtain ⟨i⟩ := ne
    obtain ⟨_,e,unit,axis⟩ := Rigidity.aligned hq h.slopeResolved
    let d := dist x (p i)
    let f (j : Fin n) := x - p j
    have inj : Function.Injective f := sub_right_injective.comp hp
    have sub : univ.image f ⊆ {d • e, -(d • e)} := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      obtain ⟨t,eq⟩ := axis j
      have pos : 0 ≤ d := dist_nonneg
      have u : |t| = d := by
        have a := h.equidistant hq j i
        rwa [dist_eq_norm, eq, norm_smul, Real.norm_eq_abs, unit, mul_one] at a
      rw [mem_insert, mem_singleton]
      unfold f
      rw [eq]
      exact ((abs_eq pos).mp u).imp (fun a => by rw [a]) (fun a => by rw [a,neg_smul])
    have le := (card_le_card sub).trans (card_insert_le _ _)
    simpa [card_image_of_injective _ inj] using le

theorem zero_bit_nonempty (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Resolved p q 0 x) : n = 2 := by
  have le := zero_bit hp hq h
  by_contra ne
  have one : n = 1 := by omega
  subst n
  have f := h.root.2
  rw [field, Fin.sum_univ_one, weight, smul_eq_zero] at f
  exact f.elim (div_ne_zero (hq _) (pow_ne_zero _ (dist_ne_zero.mpr (h.root.1 _))))
    (sub_ne_zero.mpr (h.root.1 _))

/-- For distinct sites the unique remaining case consists of two equal
charges at opposite displacements from the equilibrium. -/
theorem zero_bit_pair {p : Fin 2 → Space} {q : Fin 2 → ℝ}
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    Resolved p q 0 x ↔ q 0 = q 1 ∧ x - p 0 = -(x - p 1) := by
  constructor
  · intro h
    have same := h.equidistant hq 1 0
    have pos := dist_pos.mpr (h.root.1 0)
    have eq := h.root.2
    rw [field, Fin.sum_univ_two, weight, weight, same, ← eq_neg_iff_add_eq_zero] at eq
    have norm := congrArg norm eq
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← dist_eq_norm,
      ← dist_eq_norm, same, abs_div, abs_div] at norm
    have size : |q 0| = |q 1| := by
      field_simp at norm
      exact norm
    have same_q : q 0 = q 1 := by
      rcases (Rigidity.aligned hq h.slopeResolved).1 with sign | sign
      · rwa [abs_of_pos (sign 0), abs_of_pos (sign 1)] at size
      · rwa [abs_of_neg (sign 0), abs_of_neg (sign 1), neg_inj] at size
    rw [← same_q, ← smul_neg] at eq
    exact ⟨same_q,smul_right_injective _ (div_ne_zero (hq 0) (pow_pos pos 3).ne') eq⟩
  · rintro ⟨same_q,opposite⟩
    have ne : p 0 ≠ p 1 := hp.ne (by decide)
    have off (i : Fin 2) : x ≠ p i := by
      fin_cases i
      · intro h
        change x = p 0 at h
        rw [h,sub_self,eq_neg_iff_add_eq_zero,zero_add] at opposite
        exact ne (sub_eq_zero.mp opposite)
      · intro h
        change x = p 1 at h
        rw [h,sub_self,neg_zero] at opposite
        exact ne (sub_eq_zero.mp opposite).symm
    have same : dist x (p 0) = dist x (p 1) := by
      rw [dist_eq_norm,opposite,norm_neg,dist_eq_norm]
    apply (resolved_zero_iff hq).mpr
    refine ⟨(slope_zero_iff hq).mpr ⟨⟨off,?_⟩,?_,?_⟩,?_⟩
    · rw [field, Fin.sum_univ_two, weight, weight, same_q, same, opposite, smul_neg, neg_add_cancel]
    · rcases (hq 0).lt_or_gt with neg | pos
      · exact Or.inr fun i => by fin_cases i <;> simp [← same_q, neg]
      · exact Or.inl fun i => by fin_cases i <;> simp [← same_q, pos]
    · let u := x - p 1
      refine ⟨NormedSpace.normalize u,norm_normalize (sub_ne_zero.mpr (off 1)),fun i => ?_⟩
      fin_cases i
      · exact ⟨-‖u‖,by rw [neg_smul,norm_smul_normalize]; exact opposite⟩
      · exact ⟨‖u‖,(norm_smul_normalize u).symm⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [same]

end
end Max.Hypotheses.PolyMax.Conditioned
