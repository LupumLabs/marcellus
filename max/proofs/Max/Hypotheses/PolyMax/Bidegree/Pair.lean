import Max.Hypotheses.PolyMax.Bidegree.Level

/-! # Separated polynomials with a joint bidegree bound

A divided difference spends one coordinate degree in its column.
The remaining budget can be split arbitrarily across the two input points.
Recording the cost on the left of the inequality lets an identically zero
entry occur even when its column cost exceeds the whole row budget.
-/

set_option autoImplicit false

namespace Max.Hypotheses.PolyMax.Bidegree

variable {α β ι : Type}

/-- Finite sums of separated terms with a common bound on the sum of
both bidegrees and a prescribed cost. -/
inductive PairBound (cost total : Degree) : (Point α β → Point α β → ℝ) → Prop where
  | zero : PairBound cost total 0
  | pure {a b : Degree} {f g : Form α β}
      (hf : f ∈ level α β a) (hg : g ∈ level α β b) (le : a + b + cost ≤ total) :
      PairBound cost total (fun u v => f u * g v)
  | add {A B} : PairBound cost total A → PairBound cost total B → PairBound cost total (A + B)

namespace PairBound

variable {c d e r : Degree} {A B : Point α β → Point α β → ℝ}

theorem mul (ha : PairBound c d A) (hb : PairBound e r B) :
    PairBound (c + e) (d + r) (A * B) := by
  induction ha with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih jh => rw [add_mul]; exact .add ih jh
  | @pure a b f g hf hg h =>
    induction hb with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ih jh => rw [mul_add]; exact .add ih jh
    | @pure a' b' f' g' hf' hg' h' =>
      have le : (a + a') + (b + b') + (c + e) ≤ d + r := by
        rw [show (a + a') + (b + b') + (c + e) = (a + b + c) + (a' + b' + e) by ac_rfl]
        exact ⟨Nat.add_le_add h.1 h'.1, Nat.add_le_add h.2 h'.2⟩
      have eq : (fun u v => f u * g v) * (fun u v => f' u * g' v) =
          (fun u v => (f * f') u * (g * g') v) := by
        funext u v
        simp only [Pi.mul_apply]
        ac_rfl
      rw [eq]
      exact .pure (Bidegree.mul hf hf') (Bidegree.mul hg hg') le

theorem smul (ha : PairBound c d A) (t : ℝ) : PairBound c d (t • A) := by
  induction ha with
  | zero => rw [smul_zero]; exact .zero
  | add _ _ ih jh => rw [smul_add]; exact .add ih jh
  | @pure a b f g hf hg h =>
    simpa only [Pi.smul_def, smul_eq_mul, mul_assoc] using
      (PairBound.pure ((level α β a).smul_mem t hf) hg h)

theorem sum {s : Finset ι} {P : ι → Point α β → Point α β → ℝ}
    (h : ∀ i ∈ s, PairBound c d (P i)) : PairBound c d (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {s : Finset ι} {P : ι → Point α β → Point α β → ℝ} {cost total : ι → Degree}
    (h : ∀ i ∈ s, PairBound (cost i) (total i) (P i)) :
    PairBound (∑ i ∈ s, cost i) (∑ i ∈ s, total i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    simpa only [Pi.one_def, one_mul] using
      (PairBound.pure (α := α) (β := β) (cost := 0) (total := 0)
        (one 0) (one 0) (by simp))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_apply {s : Finset ι} {P : ι → Point α β → Point α β → ℝ}
    (h : ∀ i ∈ s, PairBound c d (P i)) :
    PairBound c d (fun u v => ∑ i ∈ s, P i u v) := by
  have eq : (fun u v => ∑ i ∈ s, P i u v) = ∑ i ∈ s, P i := by
    funext u v
    simp only [Finset.sum_apply]
  rw [eq]
  exact sum h

theorem prod_apply {s : Finset ι} {P : ι → Point α β → Point α β → ℝ} {cost total : ι → Degree}
    (h : ∀ i ∈ s, PairBound (cost i) (total i) (P i)) :
    PairBound (∑ i ∈ s, cost i) (∑ i ∈ s, total i) (fun u v => ∏ i ∈ s, P i u v) := by
  have eq : (fun u v => ∏ i ∈ s, P i u v) = ∏ i ∈ s, P i := by
    funext u v
    simp only [Finset.prod_apply]
  rw [eq]
  exact prod h

end PairBound

end Max.Hypotheses.PolyMax.Bidegree
