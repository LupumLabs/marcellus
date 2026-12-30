import Max.Hypotheses.PolyMax.Projective.Factors

/-! # Completing the prescribed row zeros with imaginary pairs -/

namespace Max.Hypotheses.PolyMax.Projective.Endpoint

open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

private def up {m : ℕ} (i : Fin m) : ℂ := ((i.val : ℝ) + 1 : ℝ) * Complex.I

private lemma inj (m : ℕ) : Function.Injective (@up m) := by
  intro i j eq
  have h := congrArg Complex.im eq
  simpa [up,Fin.ext_iff] using h

private lemma pos {m : ℕ} (i : Fin m) : 0 < (up i).im := by
  simp [up]
  positivity

private lemma pair (x : ℝ) {m : ℕ} (i : Fin m) :
    form x (up i) * form x (-up i) = ((1 + (x * (i.val + 1))^2 : ℝ) : ℂ) := by
  simp only [form,up]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem pairs (m : ℕ) :
    ∃ U : Finset ℂ, U.card = 2*m ∧ (∀ z ∈ U, z.im ≠ 0) ∧
      ∀ x : ℝ, ∃ a : ℝ, 0 < a ∧ (a : ℂ) = ∏ z ∈ U, form x z := by
  let I := (univ : Finset (Fin m))
  let U := I.image up
  let V := I.image fun i => -up i
  have upper : ∀ z ∈ U, 0 < z.im := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact pos i
  have lower : ∀ z ∈ V, z.im < 0 := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    simpa using pos i
  have dis : Disjoint U V := disjoint_left.mpr fun z hu hv => (upper z hu).not_ge (lower z hv).le
  have neg : Function.Injective (fun i : Fin m => -up i) := fun _ _ h => inj m (neg_injective h)
  refine ⟨U ∪ V,?_,?_,?_⟩
  · rw [card_union_of_disjoint dis,card_image_of_injective _ (inj m),
      card_image_of_injective _ neg]
    simp [I,two_mul]
  · intro z hz
    exact (mem_union.mp hz).elim (fun h => (upper z h).ne') (fun h => (lower z h).ne)
  intro x
  refine ⟨∏ i ∈ I, (1 + (x * (i.val + 1))^2),prod_pos (fun i _ => by positivity),?_⟩
  rw [Complex.ofReal_prod,prod_union dis,prod_image (inj m).injOn,prod_image neg.injOn,
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (pair x i).symm

/-- Supply V/2 conjugate pairs, and one positive real slot for odd V. -/
theorem extra (V : ℕ) :
    ∃ U : Finset ℂ, U.card = V ∧ (∀ z ∈ U, z.im = 0 → z = 1) ∧
      (U.filter fun z => z.im ≠ 0).card = 2*(V/2) ∧
      ∀ x : ℝ, 0 ≤ x → ∃ a : ℝ, 0 < a ∧ (a : ℂ) = ∏ z ∈ U, form x z := by
  obtain ⟨U,size,nr,prod⟩ := pairs (V/2)
  have flt : U.filter (fun z => z.im ≠ 0) = U := filter_true_of_mem nr
  by_cases h : V = 2*(V/2)
  · exact ⟨U,size.trans h.symm,fun z hz eq => (nr z hz eq).elim,by rw [flt,size],fun x _ => prod x⟩
  have out : (1 : ℂ) ∉ U := fun h1 => nr 1 h1 (by simp)
  refine ⟨insert 1 U,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem out]
    omega
  · intro z hz eq
    exact (mem_insert.mp hz).resolve_right (fun hu => nr z hu eq)
  · simp [filter_insert,flt,size]
  intro x hx
  obtain ⟨a,ha,eq⟩ := prod x
  refine ⟨(1+x)*a,by positivity,?_⟩
  simp [prod_insert out,form,eq]

end
end Max.Hypotheses.PolyMax.Projective.Endpoint
