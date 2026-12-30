import Max.Hypotheses.Diophantine.ThreeLogZeroAndDeterminantHypotheses
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Leading total degree under rational plane translations

Working modulo terms of strictly lower total degree preserves the entire
top homogeneous part and avoids choosing a monomial order. The degree-zero case
uses literal equality since the zero polynomial has natural total degree zero.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Filtration

open MvPolynomial ThreeLogZeroAndDeterminantHypotheses

set_option autoImplicit false
noncomputable section

abbrev Plane := MvPolynomial (Fin 2) ℚ

/-- An error below the d-th term of the total-degree filtration. -/
def Lower (d : ℕ) (f : Plane) : Prop := f = 0 ∨ f.totalDegree < d

/-- A polynomial f agrees in degree d with a polynomial g of degree at most d. -/
structure Top (d : ℕ) (f g : Plane) : Prop where
  bound : g.totalDegree ≤ d
  lower : Lower d (f - g)

variable {d e : ℕ} {f g h p : Plane} {ι : Type*}

theorem lower_add (hf : Lower d f) (hg : Lower d g) : Lower d (f + g) := by
  rcases hf with rfl | hf
  · rwa [zero_add]
  rcases hg with rfl | hg
  · rw [add_zero]; exact Or.inr hf
  exact Or.inr ((totalDegree_add f g).trans_lt (max_lt hf hg))

theorem lower_mul (hf : Lower d f) (hg : g.totalDegree ≤ e) : Lower (d + e) (f * g) := by
  rcases hf with rfl | hf
  · exact Or.inl (zero_mul g)
  exact Or.inr ((totalDegree_mul f g).trans_lt (Nat.add_lt_add_of_lt_of_le hf hg))

theorem lower_sum {s : Finset ι} {P : ι → Plane} (h : ∀ i ∈ s, Lower d (P i)) :
    Lower d (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (Finset.sum_empty)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lower_add (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bound (h : Top d f g) : f.totalDegree ≤ d := by
  have hd : (f - g).totalDegree ≤ d := by
    rcases h.lower with z | lt
    · simp [z]
    exact lt.le
  simpa only [sub_add_cancel] using (totalDegree_add (f - g) g).trans (max_le hd h.bound)

theorem weaken (h : Top d f g) (le : d ≤ e) : Top e f g :=
  ⟨h.bound.trans le, h.lower.imp_right fun t => t.trans_le le⟩

theorem refl (h : f.totalDegree ≤ d) : Top d f f := ⟨h, Or.inl (sub_self _)⟩

theorem top_mul (hf : Top d f g) (hh : Top e h p) : Top (d + e) (f * h) (g * p) := by
  refine ⟨(totalDegree_mul g p).trans (Nat.add_le_add hf.bound hh.bound), ?_⟩
  rw [show f * h - g * p = (f - g) * h + (h - p) * g by ring]
  exact lower_add (lower_mul hf.lower (bound hh))
    (Nat.add_comm e d ▸ lower_mul hh.lower hf.bound)

theorem top_prod {s : Finset ι} {P Q : ι → Plane} {D : ι → ℕ}
    (h : ∀ i ∈ s, Top (D i) (P i) (Q i)) :
    Top (∑ i ∈ s, D i) (∏ i ∈ s, P i) (∏ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (refl (f := (1 : Plane)) totalDegree_one.le)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact top_mul (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem top_sum {s : Finset ι} {P Q : ι → Plane} (h : ∀ i ∈ s, Top d (P i) (Q i)) :
    Top d (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).bound), ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact lower_sum fun i hi => (h i hi).lower

theorem top_sign (u : ℤˣ) (h : Top d f g) : Top d (u • f) (u • g) := by
  simp only [Units.smul_def]
  refine ⟨(totalDegree_smul_le _ _).trans h.bound, ?_⟩
  erw [← smul_sub (u : ℤ) f g]
  rcases h.lower with z | lt
  · exact Or.inl (by rw [z, smul_zero])
  exact Or.inr ((totalDegree_smul_le _ _).trans_lt lt)

theorem top_eq (h : Top d f g) :
    homogeneousComponent d f = homogeneousComponent d g := by
  rw [← sub_eq_zero, ← map_sub]
  rcases h.lower with z | lt
  · rw [z, map_zero]
  exact homogeneousComponent_eq_zero _ _ lt

/-- A nonzero leading part prevents any loss of degree, including at degree zero. -/
theorem preserve (h : Top d f g) (hg : g ≠ 0) (hd : g.totalDegree = d) :
    f ≠ 0 ∧ f.totalDegree = d := by
  rcases h.lower with z | lt
  · rw [sub_eq_zero.mp z]; exact ⟨hg, hd⟩
  have e : f.totalDegree = d := by
    have w := totalDegree_add_eq_right_of_totalDegree_lt
      (show (f - g).totalDegree < g.totalDegree by rwa [hd])
    simpa only [sub_add_cancel, hd] using w
  refine ⟨?_, e⟩
  rintro rfl
  simp only [totalDegree_zero] at e
  exact (Nat.not_lt_zero _ (e.symm ▸ lt))

theorem shift_C (a : ℚ × ℚ) (c : ℚ) : translate2 a (C c) = C c := by
  simp [translate2]

theorem shift_X (a : ℚ × ℚ) (i : Fin 2) :
    translate2 a (X i) = X i + C (![a.1, a.2] i) := by
  fin_cases i <;> simp [translate2]

theorem shift_power (a : ℚ × ℚ) (i : Fin 2) (m : ℕ) :
    Top m (translate2 a (X i ^ m)) (X i ^ m) := by
  induction m with
  | zero => simpa using (refl (f := (1 : Plane)) totalDegree_one.le)
  | succ m ih =>
    rw [pow_succ, map_mul]
    refine top_mul ih ⟨(totalDegree_X _).le, Or.inr ?_⟩
    simp [shift_X]

theorem shift_monomial (a : ℚ × ℚ) (s : Fin 2 →₀ ℕ) (c : ℚ) :
    Top (s.sum fun _ m => m) (translate2 a (monomial s c)) (monomial s c) := by
  rw [monomial_eq, map_mul, shift_C]
  unfold Finsupp.prod Finsupp.sum
  rw [map_prod, ← Nat.zero_add (∑ i ∈ s.support, s i)]
  exact top_mul (refl (totalDegree_C _).le) (top_prod fun i _ => shift_power a i (s i))

/-- Translation preserves the full highest homogeneous component. -/
theorem shift (a : ℚ × ℚ) (f : Plane) : Top f.totalDegree (translate2 a f) f := by
  have h : Top f.totalDegree (translate2 a (∑ s ∈ f.support, monomial s (coeff s f)))
      (∑ s ∈ f.support, monomial s (coeff s f)) := by
    rw [map_sum]
    exact top_sum fun s hs => weaken (shift_monomial a s _) (le_totalDegree hs)
  rwa [← as_sum f] at h

theorem shift_degree (a : ℚ × ℚ) (hf : f ≠ 0) :
    translate2 a f ≠ 0 ∧ (translate2 a f).totalDegree = f.totalDegree :=
  preserve (shift a f) hf rfl

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Filtration
