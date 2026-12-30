import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixShift

/-! # Degree comparison for trivariate translates

Comparison by a degree bound and a strictly smaller error works also for
constant columns. In degree zero the error has to be the zero polynomial.
The comparison rules below work for arbitrary variable sets.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixTop

open MvPolynomial SixDegree SixShift

set_option autoImplicit false
noncomputable section

variable {σ ι : Type*} {n m : ℕ} {f g p q : MvPolynomial σ ℚ}

def Small (n : ℕ) (f : MvPolynomial σ ℚ) : Prop := f = 0 ∨ f.totalDegree < n

structure Compare (n : ℕ) (f g : MvPolynomial σ ℚ) : Prop where
  degree : g.totalDegree ≤ n
  diff : Small n (f - g)

theorem Small.add (hf : Small n f) (hg : Small n g) : Small n (f + g) := by
  rcases hf with rfl | hf
  · rwa [zero_add]
  rcases hg with rfl | hg
  · rw [add_zero]; exact Or.inr hf
  exact Or.inr ((totalDegree_add _ _).trans_lt (max_lt hf hg))

theorem Small.mul (hf : Small n f) (hg : g.totalDegree ≤ m) : Small (n + m) (f * g) :=
  hf.imp (fun e => by rw [e, zero_mul])
    (fun h => (totalDegree_mul _ _).trans_lt (Nat.add_lt_add_of_lt_of_le h hg))

theorem Compare.refl (h : f.totalDegree ≤ n) : Compare n f f := ⟨h, Or.inl (sub_self f)⟩

theorem Compare.le (h : Compare n f g) : f.totalDegree ≤ n := by
  have e : (f - g).totalDegree ≤ n := h.diff.elim (fun z => by simp [z]) LT.lt.le
  simpa only [sub_add_cancel] using (totalDegree_add (f - g) g).trans (max_le e h.degree)

theorem Compare.weaken (h : Compare n f g) (le : n ≤ m) : Compare m f g :=
  ⟨h.degree.trans le, h.diff.imp_right (fun e => e.trans_le le)⟩

theorem Compare.mul (a : Compare n f g) (b : Compare m p q) :
    Compare (n + m) (f * p) (g * q) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add a.degree b.degree), ?_⟩
  rw [show f * p - g * q = (f - g) * p + (p - q) * g by ring]
  exact (a.diff.mul b.le).add (Nat.add_comm m n ▸ b.diff.mul a.degree)

theorem product {s : Finset ι} {f g : ι → MvPolynomial σ ℚ} {d : ι → ℕ}
    (h : ∀ i ∈ s, Compare (d i) (f i) (g i)) :
    Compare (∑ i ∈ s, d i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact .refl totalDegree_one.le
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum {s : Finset ι} {f g : ι → MvPolynomial σ ℚ}
    (h : ∀ i ∈ s, Compare n (f i) (g i)) :
    Compare n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .refl (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have u := h i (Finset.mem_insert_self ..)
    have v := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨(totalDegree_add _ _).trans (max_le u.degree v.degree),
      by rw [add_sub_add_comm]; exact u.diff.add v.diff⟩

theorem Compare.sign (h : Compare n f g) (u : ℤˣ) : Compare n (u • f) (u • g) := by
  simp only [Units.smul_def]
  refine ⟨(totalDegree_smul_le _ _).trans h.degree, ?_⟩
  erw [← smul_sub (u : ℤ) f g]
  exact h.diff.imp (fun e => by rw [e, smul_zero]) (fun e => (totalDegree_smul_le _ _).trans_lt e)

theorem Compare.preserve (h : Compare n f g) (nz : g ≠ 0) (deg : g.totalDegree = n) :
    f ≠ 0 ∧ f.totalDegree = n := by
  rcases h.diff with z | e
  · rw [sub_eq_zero.mp z]
    exact ⟨nz, deg⟩
  have eq := totalDegree_add_eq_right_of_totalDegree_lt
    (show (f - g).totalDegree < g.totalDegree by rwa [deg])
  rw [sub_add_cancel, deg] at eq
  exact ⟨fun h => by rw [h, totalDegree_zero] at eq; omega, eq⟩

theorem power (a : Point) (i : Fin 3) (k : ℕ) : Compare k (shift a (X i ^ k)) (X i ^ k) := by
  induction k with
  | zero => simp only [pow_zero, map_one]; exact .refl totalDegree_one.le
  | succ k ih =>
    rw [pow_succ, map_mul]
    refine ih.mul ⟨(totalDegree_X _).le, Or.inr ?_⟩
    simp [shift_X]

theorem translation (a : Point) (f : Poly) : Compare f.totalDegree (shift a f) f := by
  conv_rhs => rw [as_sum f]
  conv_lhs => rw [as_sum f, map_sum]
  apply sum
  intro s hs
  apply Compare.weaken _ (le_totalDegree hs)
  rw [monomial_eq, map_mul, shift_C]
  unfold Finsupp.prod Finsupp.sum
  rw [map_prod, ← Nat.zero_add (∑ i ∈ s.support, s i)]
  exact (Compare.refl (totalDegree_C _).le).mul (product fun i _ => power a i _)

theorem degree (a : Point) {f : Poly} (hf : f ≠ 0) :
    shift a f ≠ 0 ∧ (shift a f).totalDegree = f.totalDegree :=
  (translation a f).preserve hf rfl

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixTop
