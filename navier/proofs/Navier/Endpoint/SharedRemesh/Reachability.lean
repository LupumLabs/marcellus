import Navier.Endpoint.SharedRemesh.Basic
import Navier.Endpoint.SharedRemesh.HingeInterpolation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! The image of a common transfer contains the convex hull of deterministic cell assignments.
Each linear observation on this hull takes its maximum by assigning each source cell to a
maximizing row. The resulting upper envelope has a supporting line at every source or target
composition, so its weighted sum is controlled by the hinge inequalities. -/

namespace Navier.Endpoint.SharedRemesh

open JointProbeBudget Matrix
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {n m : ℕ}

private def share (a r : ℝ) : ℝ := a / (a + r)

private theorem share_mem {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    share a r ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg ha (add_nonneg ha hr), ?_⟩
  rcases (add_nonneg ha hr).eq_or_lt with h | h
  · simp [share, ← h]
  · exact (div_le_one h).mpr (le_add_of_nonneg_right hr)

private theorem weight_share {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    (a + r) * share a r = a := by
  rcases (add_nonneg ha hr).eq_or_lt with h | h
  · rw [← h, zero_mul]
    linarith
  · exact mul_div_cancel₀ _ h.ne'

private theorem weighted_hinges {a r : Amount n} (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i)
    (t : ℝ) : (∑ i, (a i + r i) * max (share (a i) (r i) - t) 0) = hinge a r t := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_max_of_nonneg _ _ (add_nonneg (ha i) (hr i)), mul_zero, mul_sub, weight_share (ha i) (hr i)]
  congr 1
  ring

/-- For any pair of terminal rows there is a deterministic assignment whose observation
dominates the proposed target observation. -/
private theorem payoff_le_assignment {a r : Amount n} {A R : Amount m}
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hR : ∀ i, 0 ≤ R i)
    (ma : (∑ i, a i) = ∑ i, A i) (mr : (∑ i, r i) = ∑ i, R i)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, hinge A R t ≤ hinge a r t) (p q : Amount m) :
    ∃ k : Fin (n + 1) → Fin (m + 1),
      (∑ i, (A i * p i + R i * q i)) ≤ ∑ j, (a j * p (k j) + r j * q (k j)) := by
  classical
  let line (i : Fin (m + 1)) (z : ℝ) := z * p i + (1 - z) * q i
  let f (z : ℝ) := Finset.univ.sup' Finset.univ_nonempty (fun i => line i z)
  have upper (i) (z) : line i z ≤ f z := Finset.le_sup' (fun j => line j z) (Finset.mem_univ i)
  have best (z) : ∃ i, f z = line i z := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => line i z)
    exact ⟨i, hi⟩
  choose opt hopt using best
  have supported (z : ℝ) (_ : z ∈ Set.Icc (0 : ℝ) 1) :
      ∃ d, ∀ y, f z + d * (y - z) ≤ f y := by
    refine ⟨p (opt z) - q (opt z), fun y => ?_⟩
    calc
      _ = line (opt z) y := by rw [hopt z]; dsimp [line]; ring
      _ ≤ _ := upper _ _
  have weighted (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (i) :
      (u + v) * line i (share u v) = u * p i + v * q i := by
    have actual := weight_share hu hv
    have reference : (u + v) * (1 - share u v) = v := by rw [mul_sub, mul_one, actual]; ring
    dsimp only [line]
    rw [mul_add, ← mul_assoc, actual, ← mul_assoc, reference]
  have comparison := Internal.weighted_support_le
    (fun j => a j + r j) (fun j => share (a j) (r j))
    (fun i => A i + R i) (fun i => share (A i) (R i))
    (fun j => share_mem (ha j) (hr j)) (fun i => share_mem (hA i) (hR i))
    (by simp only [Finset.sum_add_distrib, ma, mr])
    (by simpa only [fun i => weight_share (ha i) (hr i), fun i => weight_share (hA i) (hR i)] using ma.symm)
    (fun t ht => by rw [weighted_hinges hA hR, weighted_hinges ha hr]; exact h t ht) f supported
  refine ⟨fun j => opt (share (a j) (r j)), ?_⟩
  calc
    _ ≤ ∑ i, (A i + R i) * f (share (A i) (R i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← weighted _ _ (hA i) (hR i) i]
      exact mul_le_mul_of_nonneg_left (upper _ _) (add_nonneg (hA i) (hR i))
    _ ≤ _ := comparison
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hopt]
      exact weighted _ _ (ha j) (hr j) _

/-- Place both amounts of a single source cell in terminal row `i`. -/
private def cell (i : Fin (m + 1)) (a r : ℝ) : Amount m × Amount m :=
  (Pi.single i a, Pi.single i r)

private theorem cell_eval (L : (Amount m × Amount m) →L[ℝ] ℝ) (i : Fin (m + 1)) (a r : ℝ) :
    L (cell i a r) = a * L (cell i 1 0) + r * L (cell i 0 1) := by
  have split : cell i a r = a • cell i 1 0 + r • cell i 0 1 := by
    ext j <;> by_cases heq : j = i <;> simp [cell, heq]
  rw [split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem sum_cells (a r : Amount m) : (∑ i, cell i (a i) (r i)) = (a, r) := by
  ext j <;> simp [cell, Prod.fst_sum, Prod.snd_sum]

private def assignment (a r : Amount n) (k : Fin (n + 1) → Fin (m + 1)) : Amount m × Amount m :=
  ∑ j, cell (k j) (a j) (r j)

private def deterministic (k : Fin (n + 1) → Fin (m + 1)) : Transfer n m where
  matrix i j := if i = k j then 1 else 0
  nonneg i j := by split <;> norm_num
  columnSum j := by simp

private theorem deterministic_mulVec (k : Fin (n + 1) → Fin (m + 1)) (v : Amount n) :
    (deterministic k).matrix *ᵥ v = ∑ j, Pi.single (k j) (v j) := by
  ext i
  simp only [deterministic, Matrix.mulVec, dotProduct, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = k j <;> simp [h]

private abbrev outputs (a r : Amount n) (m : ℕ) : Set (Amount m × Amount m) :=
  Set.range (fun T : Transfer n m => (T.matrix *ᵥ a, T.matrix *ᵥ r))

private theorem assignments_reached (a r : Amount n) (k : Fin (n + 1) → Fin (m + 1)) :
    assignment a r k ∈ outputs a r m := by
  refine ⟨deterministic k, ?_⟩
  ext1 <;> simp [assignment, cell, Prod.fst_sum, Prod.snd_sum, deterministic_mulVec]

private theorem convex_outputs (a r : Amount n) (m : ℕ) : Convex ℝ (outputs a r m) := by
  rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ u v hu hv huv
  let mix : Transfer n m :=
    { matrix := u • S.matrix + v • T.matrix
      nonneg := fun i j => add_nonneg (mul_nonneg hu (S.nonneg i j)) (mul_nonneg hv (T.nonneg i j))
      columnSum := fun j => by
        change (∑ i, (u * S.matrix i j + v * T.matrix i j)) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, S.columnSum, T.columnSum]
        simpa using huv }
  refine ⟨mix, ?_⟩
  ext1 <;> simp [mix, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- Nonnegative fields with matching totals admit a common transfer when every hinge contracts. -/
theorem transfer_exists_of_hinge {a r : Amount n} {A R : Amount m}
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hR : ∀ i, 0 ≤ R i)
    (ma : (∑ i, a i) = ∑ i, A i) (mr : (∑ i, r i) = ∑ i, R i)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, hinge A R t ≤ hinge a r t) :
    ∃ T : Transfer n m, T.matrix *ᵥ a = A ∧ T.matrix *ᵥ r = R := by
  classical
  let vertices := Set.range (assignment (m := m) a r)
  have hull : (A, R) ∈ convexHull ℝ vertices := by
    rw [← iInter_halfSpaces_eq (convex_convexHull ℝ vertices) ((Set.finite_range _).isClosed_convexHull ℝ)]
    apply Set.mem_iInter.mpr
    intro L
    obtain ⟨k, hk⟩ := payoff_le_assignment ha hr hA hR ma mr h
      (fun i => L (cell i 1 0)) (fun i => L (cell i 0 1))
    refine ⟨assignment a r k, subset_convexHull ℝ vertices ⟨k, rfl⟩, ?_⟩
    calc
      L (A, R) = ∑ i, L (cell i (A i) (R i)) := by rw [← map_sum, sum_cells]
      _ ≤ ∑ j, L (cell (k j) (a j) (r j)) := by simpa only [← cell_eval] using hk
      _ = _ := (map_sum L _ _).symm
  have included : vertices ⊆ outputs a r m := by
    rintro _ ⟨k, rfl⟩
    exact assignments_reached a r k
  obtain ⟨T, hT⟩ := convexHull_min included (convex_outputs a r m) hull
  exact ⟨T, congrArg Prod.fst hT, congrArg Prod.snd hT⟩

end

end Navier.Endpoint.SharedRemesh

/-- info: 'Navier.Endpoint.SharedRemesh.transfer_exists_of_hinge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.SharedRemesh.transfer_exists_of_hinge
