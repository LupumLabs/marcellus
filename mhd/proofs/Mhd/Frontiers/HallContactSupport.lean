import Mhd.Frontiers.HallContactVariation
import Mhd.Frontiers.HallSupportAlternative
import Mathlib.Algebra.BigOperators.Fin

/-!
# The common Hall supporting equation

At the unique contact the four adjugate tests are affine in the trial
design and vanish at the contact. Their image is a hyperplane. The same
equation controls all finite designs and solves the first variation.
-/

namespace Mhd.HallContrast
noncomputable section

open Filter Topology
variable {p q : Design} {c ε : ℝ}

private theorem test_blend (p q r : Design) (t : ℝ) (i : Fin 4) :
    tests p (blend q r t) critical 0 i =
      (1-t)*tests p q critical 0 i + t*tests p r critical 0 i := by
  fin_cases i <;>
    simp [tests, blocks, Block.support, left_blend, right_blend, Block.blend] <;> ring

private def testSpace (hp : Weak p critical 0) : Submodule ℝ (Fin 4 → ℝ) where
  carrier := Set.range fun q => tests p q critical 0
  zero_mem' := ⟨p,funext (tests_self hp)⟩
  add_mem' := by
    rintro _ _ ⟨q,rfl⟩ ⟨r,rfl⟩
    refine ⟨blend p (blend q r (1/2)) 2, funext fun i => ?_⟩
    simp only [test_blend, tests_self hp, Pi.add_apply]
    ring
  smul_mem' := by
    rintro t _ ⟨q,rfl⟩
    exact ⟨blend p q t,funext fun i => by simp [test_blend, tests_self hp]⟩

private theorem deletions (hp : Weak p critical 0) (i : Fin 4) :
    ∃ x ∈ testSpace hp, ∀ j, j ≠ i → 0 < x j := by
  suffices h : ∃ q, ∀ j, j ≠ i → (blocks q critical 0 j).Strict by
    obtain ⟨q,hq⟩ := h
    exact ⟨_,⟨q,rfl⟩,fun j hj => support_pos (blocks_rank_one hp j) (hq j hj)⟩
  fin_cases i
  · obtain ⟨q,a,b,d⟩ := omit_first_left
    exact ⟨q,by intro j hj; fin_cases j; exact (hj rfl).elim; exact a; exact b; exact d⟩
  · obtain ⟨q,a,b,d⟩ := omit_first_right
    exact ⟨q,by intro j hj; fin_cases j; exact a; exact (hj rfl).elim; exact b; exact d⟩
  · obtain ⟨q,a,b,d⟩ := omit_last_left
    exact ⟨q,by intro j hj; fin_cases j; exact a; exact b; exact (hj rfl).elim; exact d⟩
  · obtain ⟨q,a,b,d⟩ := omit_last_right
    exact ⟨q,by intro j hj; fin_cases j; exact a; exact b; exact d; exact (hj rfl).elim⟩

/-- An exact dual certificate together with primal solvability on its kernel. -/
structure Contact where
  design : Design
  feasible : Weak design critical 0
  weight : Fin 4 → ℝ
  positive : ∀ i, 0 < weight i
  range_iff : ∀ x : Fin 4 → ℝ,
    (∃ q, tests design q critical 0 = x) ↔ ∑ i, weight i * x i = 0

theorem contact_exists : Nonempty Contact := by
  obtain ⟨p,hp⟩ := critical_weak
  have hn : ¬ ∃ x ∈ testSpace hp, ∀ i, 0 < x i := by
    rintro ⟨_,⟨q,rfl⟩,hx⟩
    have ht := variation_strict (q := q) (d := 0) (e := 0) hp (by simpa using hx)
    obtain ⟨t,h⟩ := ht.exists
    have h' : Strict (blend p q t) critical 0 := by simpa using h
    exact (lt_irrefl critical) (h'.lt_critical critical_nonneg)
  obtain ⟨w,hw,hr⟩ := support_alternative _ hn (deletions hp)
  exact ⟨p,hp,w,hw,hr⟩

namespace Contact

variable (A : Contact)

/-- Support gained per unit decrease in contrast, at a trial design. -/
def gain (q : Design) : ℝ :=
  ∑ i, A.weight i * (tests A.design q (critical-1) 0 i - tests A.design q critical 0 i)

/-- Support spent per unit inverse squared rate. -/
def cost (q : Design) : ℝ :=
  ∑ i, A.weight i * (tests A.design q critical 0 i - tests A.design q critical 1 i)

private theorem test_eq (p q : Design) (c ε : ℝ) (i : Fin 4) :
    tests p q c ε i = tests p q critical 0 i +
      (critical-c)*(tests p q (critical-1) 0 i - tests p q critical 0 i) -
      ε*(tests p q critical 0 i - tests p q critical 1 i) := by
  fin_cases i <;> simp [tests, blocks, Block.support, left, right, Block.penalize, ratio] <;> ring

theorem support_eq (q : Design) (c ε : ℝ) :
    ∑ i, A.weight i * tests A.design q c ε i = (critical-c)*A.gain q - ε*A.cost q := by
  have hz := (A.range_iff _).mp ⟨q,rfl⟩
  rw [← zero_add ((critical-c)*_), ← hz, gain, cost, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [test_eq A.design q c ε]
  ring

theorem budget (h : Weak q c ε) : ε*A.cost q ≤ (critical-c)*A.gain q := by
  rw [← sub_nonneg, ← A.support_eq]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (A.positive i).le (tests_nonneg A.feasible h i)

/-- The two endpoint blocks share a diagonal. Pairing their adjugates
across the interval therefore leaves just a squared off-diagonal change. -/
theorem gain_identity :
    critical * A.gain A.design = (ratio critical - 1)^2 *
      (A.weight 2 * A.design.Y^2 + A.weight 3 * A.design.X^2) := by
  have he := A.support_eq A.design 0 0
  rw [sub_zero, zero_mul, sub_zero, Fin.sum_univ_four] at he
  obtain ⟨a,b,d,e⟩ := critical_determinants A.feasible
  rw [← he]
  have hl : tests A.design A.design 0 0 2 = (ratio critical - 1)^2 * A.design.Y^2 := by
    norm_num [tests, blocks, Matrix.cons_val_two, Block.support, Block.det, left, Block.penalize, ratio] at a d ⊢
    linarith only [a,d]
  have hr : tests A.design A.design 0 0 3 = (ratio critical - 1)^2 * A.design.X^2 := by
    norm_num [tests, blocks, Matrix.cons_val_three, Block.support, Block.det, right, Block.penalize, ratio] at b e ⊢
    linarith only [b,e]
  rw [hl, hr]
  have h₀ : tests A.design A.design 0 0 0 = 0 := tests_self A.feasible 0
  have h₁ : tests A.design A.design 0 0 1 = 0 := tests_self A.feasible 1
  rw [h₀,h₁]
  ring

theorem gain_pos : 0 < A.gain A.design := by
  apply pos_of_mul_pos_right _ critical_pos.le
  rw [gain_identity]
  have hr : 0 < ratio critical - 1 := by unfold ratio; linarith only [critical_pos]
  have hx : 0 < A.design.X := by linarith only [A.feasible.bounds.1]
  exact mul_pos (sq_pos_of_pos hr) (add_pos_of_nonneg_of_pos
    (mul_nonneg (A.positive 2).le (sq_nonneg _)) (mul_pos (A.positive 3) (sq_pos_of_pos hx)))

/-- Spend a strictly positive budget equally among the four weighted
tests. The hyperplane equation makes the required movement solvable. -/
theorem corrector {a : ℝ} (h : a * A.cost A.design < A.gain A.design) :
    ∃ q, ∀ᶠ t in 𝓝[>] (0:ℝ), Strict (blend A.design q t) (critical-t) (a*t) := by
  let s := (A.gain A.design - a*A.cost A.design)/4
  let x := fun i => s/A.weight i - tests A.design A.design (critical-1) a i
  have hs : 0 < s := div_pos (sub_pos.mpr h) (by norm_num)
  have hz : ∑ i, A.weight i * x i = 0 := by
    have hsum (i) : A.weight i * x i = s -
        A.weight i * tests A.design A.design (critical-1) a i := by
      unfold x
      rw [mul_sub, mul_div_cancel₀ _ (A.positive i).ne']
    simp_rw [hsum]
    rw [Finset.sum_sub_distrib, support_eq]
    simp [s]
    ring
  obtain ⟨q,hq⟩ := (A.range_iff x).mpr hz
  refine ⟨q,?_⟩
  have hh (i) : 0 < tests A.design q critical 0 i +
      1 * tests A.design A.design (critical-1) 0 i +
      a * tests A.design A.design critical 1 i := by
    rw [hq]
    unfold x
    rw [test_eq A.design A.design (critical-1) a, tests_self A.feasible]
    linarith only [div_pos hs (A.positive i)]
  simpa only [one_mul] using variation_strict A.feasible hh

end Contact
end
end Mhd.HallContrast
