import Max.Hypotheses.PolyMax.MarkedSite.Resonance

/-! # Equal magnitudes on a four-site circle

The cube-root relation and the total-mass relation force opposite
pairs of coefficients. Their moment relation gives parallel chords.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Electrostatics.SevenSystem EuclideanGeometry Resonance

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {q : ι → ℝ} {A : Finset ι}

/-- Four different labels, paired so that the two chords are parallel. -/
def ParallelChords (p : ι → Space) (A : Finset ι) : Prop :=
  ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, ∃ l ∈ A,
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    ∃ t : ℝ, t ≠ 0 ∧ p i - p j = t • (p k - p l)

private theorem opposite {a b c d : ℝ} (total : a + (b + (c + d)) = 0)
    (sum : root a + (root b + (root c + root d)) = 0) :
    a + b = 0 ∨ a + c = 0 ∨ a + d = 0 := by
  have cube : root a ^ 3 + (root b ^ 3 + (root c ^ 3 + root d ^ 3)) = 0 := by
    simpa only [root_cube] using total
  have mul : 3 * (root a + root b) * (root a + root c) * (root a + root d) = 0 := by
    have ed : root d = -(root a + root b + root c) := by linarith
    rw [ed] at cube ⊢
    linear_combination cube
  have pair {u v : ℝ} (h : root u + root v = 0) : u + v = 0 := by
    rw [← root_cube u,← root_cube v,eq_neg_of_add_eq_zero_left h]
    ring
  simp only [mul_eq_zero,OfNat.ofNat_ne_zero,false_or] at mul
  exact mul.elim (fun h => h.elim (fun ab => .inl (pair ab)) (fun ac => .inr (.inl (pair ac))))
    (fun ad => .inr (.inr (pair ad)))

variable [Fintype ι]

/-- Equal absolute strengths on these four sites suffice, irrespective
of the remaining charges. -/
theorem parallel_of_quartet (test : Quartet p q A) (card : A.card = 4)
    {Q : ℝ} (ne : Q ≠ 0) (common : ∀ i ∈ A, q i ^ 2 = Q) : ParallelChords p A := by
  classical
  obtain ⟨b,hb,supp⟩ := test.relation
  have out (i) (hi : i ∉ A) : b i = 0 := by_contra fun h => hi ((supp i).mp h)
  have short {V : Type} [AddCommMonoid V] (f : ι → V) (zero : ∀ i, i ∉ A → f i = 0) :
      (∑ i ∈ A, f i) = ∑ i, f i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ => zero i
  obtain ⟨mass,vec⟩ := mem_moments.mp hb.1
  rw [← short b out] at mass
  rw [← short (fun i => b i • p i) (fun i hi => by simp [out i hi])] at vec
  have sum : ∑ i ∈ A, root (b i) = 0 := by
    have nz : root Q ≠ 0 := fun h => ne (by rw [← root_cube Q,h]; norm_num)
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl (g := fun i => root (q i ^ 2 * b i))
      (fun i hi => by rw [common i hi,root_mul])).trans ?_
    rw [short (fun i => root (q i ^ 2 * b i)) (fun i hi => by simp [out i hi,root]),test.cubic b hb out]
  have chord (i j k l : ι) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
      (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (eq : A = {i,j,k,l})
      (op : b i + b j = 0) : ParallelChords p A := by
    have hi : b i ≠ 0 := (supp _).mpr (by simp [eq])
    have hk : b k ≠ 0 := (supp _).mpr (by simp [eq])
    refine ⟨i,by simp [eq],j,by simp [eq],k,by simp [eq],l,by simp [eq],
      ij,ik,il,jk,jl,kl,-b k / b i,div_ne_zero (neg_ne_zero.mpr hk) hi,?_⟩
    simp [eq,ij,ik,il,jk,jl,kl] at mass vec
    have bj : b j = -b i := by linarith
    have bl : b l = -b k := by linarith
    rw [bj,bl,neg_smul,neg_smul] at vec
    apply smul_right_injective Space hi
    dsimp only
    rw [smul_smul,mul_div_cancel₀ _ hi,neg_smul,smul_sub,smul_sub,← sub_eq_zero]
    convert vec using 1
    abel
  obtain ⟨i,j,k,l,ij,ik,il,jk,jl,kl,eq⟩ := Finset.card_eq_four.mp card
  simp [eq,ij,ik,il,jk,jl,kl] at mass sum
  rcases opposite mass sum with h|h|h
  · exact chord i j k l ij ik il jk jl kl eq h
  · exact chord i k j l ik ij il jk.symm kl jl (by rw [eq,Finset.insert_comm j k]) h
  exact chord i l k j il ik ij kl.symm jl.symm jk.symm (by ext; simp [eq]; tauto) h

/-- A geometric test for charges of equal magnitude. It suffices to
test circles meeting a chosen noncollinear subset of sites. -/
theorem finite_equal (hp : Function.Injective p) {Q : ℝ} (ne : Q ≠ 0)
    (common : ∀ i, q i ^ 2 = Q) {S : Set ι} (rank : ¬Collinear ℝ (p '' S))
    (test : ∀ i ∈ S, ∀ A : Finset ι, i ∈ A → 4 ≤ A.card → Concyclic (p '' (A : Set ι)) →
      A.card = 4 ∧ ¬ParallelChords p A) : {x | Equilibrium p q x}.Finite := by
  have hq (i) : q i ≠ 0 := fun h => ne (by rw [← common i,h]; norm_num)
  apply finite_no_resonance hp hq rank
  intro i hi A hit size circle
  obtain ⟨four,no⟩ := test i hi A hit size circle
  exact ⟨four,fun h => no (parallel_of_quartet h four ne fun j _ => common j)⟩

end
end Max.Hypotheses.PolyMax.MarkedSite.Components
