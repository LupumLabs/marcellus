import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixAdditive
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Vandermonde

/-! # Three additive coordinates and one positive multiplicative coordinate

A generalized Vandermonde determinant controls the highest-degree term
of the elimination determinant. The additive test then excludes
simultaneous vanishing. The common multiplicative coordinate can depend
on all three additive summands and need only be nonzero.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixGroup

open MvPolynomial SixDegree SixShift SixFactors SixAdditive SixTop

set_option autoImplicit false
noncomputable section

variable {r K L : ℕ} {Q : Fin r → Poly} {k : Fin r → ℕ}
variable {w : Fin r → Point} {z : Fin r → ℚ} {A B C₀ : Finset Point}

def matrix (Q : Fin r → Poly) (k : Fin r → ℕ) (w : Fin r → Point) (z : Fin r → ℚ) :
    Matrix (Fin r) (Fin r) Poly :=
  Matrix.of fun i j => shift (w i) (Q j) * C (z i ^ k j)

theorem leading (Q : Fin r → Poly) (k : Fin r → ℕ) (w : Fin r → Point) (z : Fin r → ℚ) :
    Compare (∑ i, (Q i).totalDegree) (matrix Q k w z).det
      ((∏ i, Q i) * C (Matrix.of fun i j => z i ^ k j).det) := by
  rw [RingHom.map_det, ← Matrix.det_mul_row, Matrix.det_apply, Matrix.det_apply]
  refine SixTop.sum fun σ _ => Compare.sign ?_ _
  refine SixTop.product fun j _ => ?_
  have h := (translation (w (σ j)) (Q j)).mul
    (Compare.refl (f := (C (z (σ j) ^ k j) : Poly)) (totalDegree_C _).le)
  rw [Nat.add_zero] at h
  exact h

theorem degree_product (h : ∀ i, Q i ≠ 0) (s : Finset (Fin r)) :
    (∏ i ∈ s, Q i).totalDegree = ∑ i ∈ s, (Q i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, totalDegree_mul_of_isDomain (h i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => h j), ih]

theorem degree_det (h : ∀ i, Q i ≠ 0) (hk : Function.Injective k)
    (w : Fin r → Point) (inj : Function.Injective z) (pos : ∀ i, 0 < z i) :
    (matrix Q k w z).det ≠ 0 ∧ (matrix Q k w z).det.totalDegree = ∑ i, (Q i).totalDegree := by
  have u : ∏ i, Q i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h i
  have v : (C (Matrix.of fun i j => z i ^ k j).det : Poly) ≠ 0 :=
    C_ne_zero.mpr (Vandermonde.det_ne hk inj pos)
  apply (leading Q k w z).preserve (mul_ne_zero u v)
  rw [totalDegree_mul_of_isDomain u v, degree_product h, totalDegree_C, add_zero]

def value (Q : Fin r → Poly) (k : Fin r → ℕ) (x : Point) (y : ℚ) : ℚ :=
  ∑ i, eval x (Q i) * y ^ k i

theorem eliminates {x : Point} {y : ℚ} (hr : 0 < r) (hy : y ≠ 0)
    (h : ∀ i, value Q k (x + w i) (z i * y) = 0) :
    eval x (matrix Q k w z).det = 0 := by
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun i => y ^ k i, fun e => pow_ne_zero _ hy (congrFun e ⟨0, hr⟩), ?_⟩
  ext i
  rw [Pi.zero_apply, ← h i]
  simp only [Matrix.mulVec, dotProduct, value]
  refine Finset.sum_congr rfl fun j _ => ?_
  change eval x (shift (w i) (Q j) * C (z i ^ k j)) * y ^ k j =
    eval (x + w i) (Q j) * (z i * y) ^ k j
  rw [map_mul, eval_shift, eval_C, mul_assoc, mul_pow]

structure Large (d : ℕ) (A B C₀ : Finset Point) : Prop where
  first : Wide A d
  second : Spread B (d ^ 2)
  third : d ^ 3 < C₀.card
  zeroA : 0 ∈ A
  zeroB : 0 ∈ B

theorem sparse (hr : 0 < r) (nz : ∀ i, Q i ≠ 0) (hk : Function.Injective k)
    (inj : Function.Injective z) (pos : ∀ i, 0 < z i)
    (size : Large (L * (K - 1)) A B C₀) (le : r ≤ L) (deg : ∀ i, (Q i).totalDegree < K)
    (hz : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C₀, ∃ y ≠ 0,
      ∀ i, value Q k (c + b + a + w i) (z i * y) = 0) : False := by
  obtain ⟨hn, eq⟩ := degree_det nz hk w inj pos
  have bound : (matrix Q k w z).det.totalDegree ≤ L * (K - 1) := by
    rw [eq]
    refine le_trans (Finset.sum_le_sum (s := Finset.univ)
      (g := fun _ : Fin r => K - 1) fun i _ => Nat.le_pred_of_lt (deg i)) ?_
    simpa using Nat.mul_le_mul_right (K - 1) le
  apply size.third.not_ge
  refine SixAdditive.bound hn bound size.first size.second size.zeroA size.zeroB ?_
  intro a ha b hb c hc
  obtain ⟨y, hy, h⟩ := hz a ha b hb c hc
  exact eliminates hr hy h

/-- Injectivity for every dense coefficient vector, including K = 0 and L = 0. -/
theorem dense {Q : Fin L → Poly} {w : Fin L → Point} {z : Fin L → ℚ}
    (inj : Function.Injective z) (pos : ∀ i, 0 < z i)
    (size : Large (L * (K - 1)) A B C₀) (deg : ∀ i, (Q i).totalDegree < K)
    (hz : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C₀, ∃ y ≠ 0,
      ∀ i, value Q Fin.val (c + b + a + w i) (z i * y) = 0) : Q = 0 := by
  classical
  funext i
  by_contra ne
  let J := Finset.univ.filter fun j => Q j ≠ 0
  have hr : 0 < J.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ne⟩⟩
  have le : J.card ≤ L := (Finset.card_le_univ J).trans (Fintype.card_fin _).le
  let e := J.equivFin.symm
  let I (j : Fin J.card) := (e j).val
  have ik : Function.Injective I := fun _ _ eq => e.injective (Subtype.ext eq)
  have nz (j) : (Q ∘ I) j ≠ 0 := (Finset.mem_filter.mp (e j).2).2
  refine sparse (w := w ∘ I) hr nz (Fin.val_injective.comp ik) (inj.comp ik)
    (fun j => pos (I j)) size le (fun j => deg (I j)) ?_
  intro a ha b hb c hc
  obtain ⟨y, hy, h⟩ := hz a ha b hb c hc
  refine ⟨y, hy, fun j => ?_⟩
  let t (i : Fin L) := eval (c + b + a + w (I j)) (Q i) * (z (I j) * y) ^ i.val
  calc
    _ = ∑ i : J, t i := e.sum_comp (fun i => t i)
    _ = ∑ i ∈ J, t i := Finset.sum_coe_sort J t
    _ = ∑ i, t i := Finset.sum_filter_of_ne fun i _ hn eq => hn (by simp [t, eq])
    _ = 0 := h (I j)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixGroup
