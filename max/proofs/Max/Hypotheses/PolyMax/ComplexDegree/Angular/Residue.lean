import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Kernel

/-! # Finite phase cancellation in a contact residue

The radial order, cube phases and exterior distance signs are encoded separately.
The analytic contact chart and its contour identity are discussed in
`docs/maxwell-angular-contacts.typ`. No analytic residue formula is assumed or
asserted here.
-/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular.Residue

open Annulus

set_option autoImplicit false
noncomputable section

open Finset Lift Moments

variable {n : ℕ} {s t I : Finset (Fin n)} {j : Fin n} {a b m : Fin n → ℕ}

/-- Multiplicity of a vertex in the edge set indexed as in `Angular.kernel`. -/
def mult (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (i : Fin n) : ℕ :=
  (if e.symm i ∈ s then 1 else 0) +
  (if (finRotate n).symm (e.symm i) ∈ s then 1 else 0)

theorem mult_le (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (i : Fin n) :
    mult e s i ≤ 2 := by
  unfold mult
  split_ifs <;> omega

theorem factor {R : Type*} [CommMonoid R] (e : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (r : Fin n → R) :
    (∏ i, r i ^ mult e s i) = ∏ i ∈ s, r (e i) * r (e (finRotate n i)) := by
  rw [← Equiv.prod_comp e (fun i => r i ^ mult e s i)]
  have pw (x : R) (i : Fin n) : x ^ (if i ∈ s then 1 else 0 : ℕ) =
      if i ∈ s then x else 1 := by split <;> simp
  simp only [mult,Equiv.symm_apply_apply,pow_add,pw,prod_mul_distrib]
  congr 1
  · rw [prod_ite_mem,univ_inter]
  rw [← Equiv.prod_comp (finRotate n)
    (fun i => if (finRotate n).symm i ∈ s then r (e i) else 1)]
  simp only [Equiv.symm_apply_apply,prod_ite_mem,univ_inter]

/-- Direct expansion of the angular kernel, with every radical exponent explicit. -/
theorem kernel_expansion (p : Fin n → Space) (e : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (y : Space) (z : Point n) :
    kernel p e s y z =
      (∑ t ∈ s.powerset, (∏ i ∈ t, forms p e y i (Distance.lift (z ∘ Sum.inl))) /
        ∏ j, radii z j ^ mult e t j) / 2 ^ s.card := by
  simp only [kernel,prod_div_distrib,prod_const,prod_one_add,graphEdge,Moments.pair,factor]

/-- On a proper subgraph, an all-even degree vector forces the empty choice. -/
theorem empty_of_even (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) (sub : t ⊆ s)
    (even : ∀ i, mult e t i % 2 = 0) : t = ∅ := by
  by_contra ne
  have all (u : Sheet.Signs n) : PathTest.character e t u = 1 := by
    rw [PathTest.character,show PathTest.parity e u =
      (fun i => Sheet.polarity (u (e i)) * Sheet.polarity (u (e (finRotate n i)))) from rfl,
      ← factor e t (fun i => Sheet.polarity (u i))]
    apply prod_eq_one
    intro i _
    have h := mult_le e t i
    have v := even i
    rcases show mult e t i = 0 ∨ mult e t i = 2 by omega with h0 | h2
    · rw [h0,pow_zero]
    rw [h2]
    cases u i <;> norm_num [Sheet.polarity]
  have ortho := PathTest.orthogonal e cut sub (empty_subset s)
  simp [ne,all,show ∀ u : Sheet.Signs n, PathTest.character e ∅ u = 1 from
    fun u => by simp [PathTest.character]] at ortho

/-- Necessary conditions for a radial constant term surviving the two phase sums.
The pivot `j` has radial weight two but carries no independent cube phase. -/
structure Index (I : Finset (Fin n)) (j : Fin n) (m a b : Fin n → ℕ) : Prop where
  order : (∑ i ∈ I, 2 * a i) + (∑ i ∈ Iᶜ, 3 * b i) = ∑ i ∈ I, m i
  cube : ∀ i ∈ I, i ≠ j → (2 * a i) % 3 = m i % 3
  sign : ∀ i ∈ Iᶜ, b i % 2 = m i % 2

/-- The missing pivot congruence follows from radial order alone after the
other internal cube phases have survived. -/
theorem Index.pivot (h : Index I j m a b) (hj : j ∈ I) :
    (2 * a j) % 3 = m j % 3 := by
  have eq : (∑ i ∈ I.erase j, 2 * a i) % 3 = (∑ i ∈ I.erase j, m i) % 3 := by
    rw [sum_nat_mod _ _ (fun i => 2 * a i),sum_nat_mod _ _ m]
    exact congrArg (· % 3) (sum_congr rfl fun i hi =>
      h.cube i (mem_erase.mp hi).2 (mem_erase.mp hi).1)
  have ord := h.order
  rw [← add_sum_erase I _ hj,← add_sum_erase I m hj,← mul_sum Iᶜ b 3] at ord
  omega

/-- All surviving monomials have the minimum radial order at every label.
In particular all exterior powers of the analytic variables vanish. -/
theorem Index.rigid (h : Index I j m a b) (hj : j ∈ I) (le : ∀ i, m i ≤ 2) :
    (∀ i ∈ I, 2 * a i = m i) ∧ (∀ i ∈ Iᶜ, b i = 0) ∧ ∀ i, m i % 2 = 0 := by
  have low (i) (hi : i ∈ I) : m i ≤ 2 * a i := by
    have c : (2 * a i) % 3 = m i % 3 := by
      by_cases ij : i = j
      · exact ij.symm ▸ h.pivot hj
      exact h.cube _ hi ij
    have := le i
    omega
  have sumle := sum_le_sum low
  have ord := h.order
  have ev (i) (hi : i ∈ I) : 2 * a i = m i := by
    have rem : (∑ k ∈ I.erase i, m k) ≤ ∑ k ∈ I.erase i, 2 * a k :=
      sum_le_sum fun k hk => low k (mem_of_mem_erase hk)
    have := low i hi
    rw [← add_sum_erase I _ hi,← add_sum_erase I m hi] at ord
    omega
  have vanish (i) (hi : i ∈ Iᶜ) : b i = 0 := by
    have : 3 * b i ≤ ∑ k ∈ Iᶜ, 3 * b k := single_le_sum (f := fun k => 3 * b k)
      (fun _ _ => Nat.zero_le _) hi
    omega
  refine ⟨ev,vanish,fun i => ?_⟩
  by_cases hi : i ∈ I
  · rw [← ev i hi]
    omega
  have hc := mem_compl.mpr hi
  rw [← h.sign i hc,vanish i hc]

/-- Only the empty path monomial and the constant analytic coefficient survive. -/
theorem Index.empty {e : Equiv.Perm (Fin n)} (h : Index I j (mult e t) a b)
    (hj : j ∈ I) (cut : s ≠ univ) (sub : t ⊆ s) :
    t = ∅ ∧ (∀ i ∈ I, a i = 0) ∧ ∀ i ∈ Iᶜ, b i = 0 := by
  obtain ⟨ha,hb,ev⟩ := h.rigid hj (mult_le e t)
  have ht := empty_of_even e cut sub ev
  refine ⟨ht,fun i hi => ?_,hb⟩
  simpa [ht,mult] using ha i hi

/-- Sum a monomial over all cube words or all exterior sign words. -/
def words (S : Finset (Fin n)) (k : ℕ) (ω : ℂ) (d : Fin n → ℕ) : ℂ :=
  ∑ u : S → Fin k, ∏ i : S, (ω ^ d i) ^ (u i).val

theorem words_dvd {S : Finset (Fin n)} {k : ℕ} {ω : ℂ} {d : Fin n → ℕ}
    (hw : IsPrimitiveRoot ω k) (ne : words S k ω d ≠ 0) {i : Fin n} (hi : i ∈ S) :
    k ∣ d i := by
  by_contra bad
  apply ne
  rw [words,← Fintype.prod_sum (fun j : S => fun t : Fin k => (ω ^ d j) ^ t.val)]
  apply prod_eq_zero (mem_univ (⟨i,hi⟩ : S))
  change (∑ t : Fin k, (ω ^ d i) ^ t.val) = 0
  rw [Fin.sum_univ_eq_sum_range (fun u => (ω ^ d i) ^ u)]
  have nz := sub_ne_zero.mpr (mt (hw.pow_eq_one_iff_dvd (d i)).mp bad)
  have geom := geom_sum_mul (ω ^ d i) k
  rw [← pow_mul ω (d i) k,mul_comm (d i) k,pow_mul ω k,hw.pow_eq_one,one_pow,sub_self] at geom
  exact (mul_eq_zero.mp geom).resolve_right nz

/-- The cube phase has exponent `2a − m` modulo three. The sign exponent
is `b − m` modulo two. Natural representatives avoid negative powers. -/
def phases (I : Finset (Fin n)) (j : Fin n) (ω : ℂ) (m a b : Fin n → ℕ) : ℂ :=
  words (I.erase j) 3 ω (fun i => 2 * a i + 2 * m i) *
  words Iᶜ 2 (-1) (fun i => b i + m i)

theorem index_of_ne {ω : ℂ} (hw : IsPrimitiveRoot ω 3)
    (ord : (∑ i ∈ I, 2 * a i) + (∑ i ∈ Iᶜ, 3 * b i) = ∑ i ∈ I, m i)
    (ne : phases I j ω m a b ≠ 0) : Index I j m a b := by
  unfold phases at ne
  refine ⟨ord,?_,?_⟩
  · intro i hi ij
    have d := words_dvd hw (left_ne_zero_of_mul ne) (mem_erase.mpr ⟨ij,hi⟩)
    omega
  intro i hi
  have d := words_dvd (IsPrimitiveRoot.neg_one 0 (by decide))
    (right_ne_zero_of_mul ne) hi
  omega

/-- Cancellation for each term of the expanded path kernel. The coefficient
vanishing hypothesis handles the constant of the logarithmic derivative.
All other terms of the required radial order have zero phase sum. -/
theorem no_residue {ω c : ℂ} {e : Equiv.Perm (Fin n)} (hw : IsPrimitiveRoot ω 3)
    (hj : j ∈ I) (cut : s ≠ univ) (sub : t ⊆ s)
    (ord : (∑ i ∈ I, 2 * a i) + (∑ i ∈ Iᶜ, 3 * b i) = ∑ i ∈ I, mult e t i)
    (zero : t = ∅ → (∀ i ∈ I, a i = 0) → (∀ i ∈ Iᶜ, b i = 0) → c = 0) :
    c * phases I j ω (mult e t) a b = 0 := by
  by_cases ne : phases I j ω (mult e t) a b = 0
  · exact mul_eq_zero_of_right _ ne
  obtain ⟨empty,ha,hb⟩ := (index_of_ne hw ord ne).empty hj cut sub
  exact mul_eq_zero_of_left (zero empty ha hb) _

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular.Residue
