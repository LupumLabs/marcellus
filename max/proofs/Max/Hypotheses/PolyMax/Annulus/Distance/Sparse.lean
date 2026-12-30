import Max.Hypotheses.PolyMax.Annulus.Distance.Contact

/-! # No four near contacts

Four site columns would be independent even after adjoining the
null lift and its complex conjugate. This would give six independent
vectors in dimension five. -/

namespace Max.Hypotheses.PolyMax.Annulus.Distance

open Filter Topology Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {M : ℝ}

variable {x : Fin 3 → ℂ} {s : Finset (Fin n)}

private theorem no_relation (ctx : Contact M x) (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    {mark : Fin n} (m : Marked p M mark) (hm : mark ∈ s) (size : s.card = 4) (small : ∀ i ∈ s, M^90 * ‖square x (p i)‖ ≤ scale x)
    (c : Fin n → ℂ) (a b : ℂ) (rel : combine p s c = a • lift x + b • lift (mirror x)) :
    (∀ i ∈ s, c i = 0) ∧ a = 0 ∧ b = 0 := by
  have mp : 0 < M := by linarith
  obtain ⟨j, hj, top⟩ := s.exists_max_image (fun i => ‖c i‖)
    (card_pos.mp (by omega))
  have h : ∀ i ∈ s, M^90 * (‖c i‖ * ‖square x (p i)‖) ≤ ‖c j‖ * scale x := by
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul (top i hi) (small i hi) (by positivity) (norm_nonneg _)
  obtain ⟨g, gc⟩ := gaps_small hM hn (norm_nonneg _) h
  rw [rel, map_add, map_smul, map_smul, gap_self, smul_zero, zero_add,
    smul_eq_mul, norm_mul] at g
  rw [rel, map_add, map_smul, map_smul, gap_self, smul_zero, add_zero,
    smul_eq_mul, norm_mul, gap_symm] at gc
  have dub : ‖c j‖ * scale x ≤ 2 * (‖c j‖ * scale x) :=
    le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (scale_pos _).le) (by norm_num)
  have ha := ctx.coefficient hM (gc.trans dub)
  have hb := ctx.coefficient hM (g.trans dub)
  have bound := m.four s hm size.le c j hj
  rw [show (∑ i ∈ s, c i • lift (coords (p i))) = combine p s c from rfl, rel] at bound
  have u := bound.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) mp.le)
  rw [norm_smul, norm_smul, norm_lift_mirror] at u
  have zero : ‖c j‖ ≤ 0 := by linarith
  have pos : 0 < ‖lift x‖ := by
    rw [Prod.norm_def]
    exact lt_max_of_lt_left (by simp [lift])
  refine ⟨fun i hi => norm_le_zero_iff.mp ((top i hi).trans zero), ?_, ?_⟩
  · apply norm_le_zero_iff.mp
    apply nonpos_of_mul_nonpos_left _ pos
    exact nonpos_of_mul_nonpos_right (ha.trans zero) (by positivity)
  apply norm_le_zero_iff.mp
  apply nonpos_of_mul_nonpos_left _ pos
  exact nonpos_of_mul_nonpos_right (hb.trans zero) (by positivity)

/-- There are at most three small bilinear squares at a transverse
complex contact, independently of the strengths. -/
theorem Contact.sparse (ctx : Contact M x) (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    {mark : Fin n} (m : Marked p M mark) (hm : mark ∈ s) (small : ∀ i ∈ s, M^90 * ‖square x (p i)‖ ≤ scale x) :
    s.card ≤ 3 := by
  by_contra! big
  obtain ⟨t, inner, sub, size⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hm)
    (by simp : ({mark} : Finset (Fin n)).card ≤ 4) (show 4 ≤ s.card from big)
  let v : (↥t ⊕ Bool) → Ambient := Sum.elim (fun i => lift (coords (p i)))
    (fun b => if b then lift x else lift (mirror x))
  have li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g sum
    let c (i : Fin n) := if hi : i ∈ t then g (.inl ⟨i,hi⟩) else 0
    have rel : combine p t c =
        (-g (.inr true)) • lift x + (-g (.inr false)) • lift (mirror x) := by
      rw [combine, sum_subtype t (p := fun i => i ∈ t) (F := inferInstanceAs (Fintype ↥t)) (fun _ => Iff.rfl),
        neg_smul, neg_smul, ← neg_add, eq_neg_iff_add_eq_zero]
      rw [Fintype.sum_sum_type, Fintype.sum_bool] at sum
      simpa [v, c] using sum
    obtain ⟨cz, az, bz⟩ := no_relation ctx hM hn m (singleton_subset_iff.mp inner) size
      (fun i hi => small i (sub hi)) _ _ _ rel
    rintro (i | b)
    · simpa [c] using cz i i.property
    cases b
    · exact neg_eq_zero.mp bz
    exact neg_eq_zero.mp az
  have dim := li.fintype_card_le_finrank
  simp [Ambient, Module.finrank_prod, Fintype.card_coe, size] at dim

end
end Max.Hypotheses.PolyMax.Annulus.Distance
