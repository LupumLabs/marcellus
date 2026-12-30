import Max.Hypotheses.PolyMax.Projective.Isolation.Order
import Max.Hypotheses.PolyMax.Projective.Isolation.Weights

/-! # A nonvanishing leading row on every weighted ray -/

namespace Max.Hypotheses.PolyMax.Projective.Isolation

open Finset Filter Topology
open scoped ComplexConjugate ContDiff

set_option autoImplicit false
noncomputable section

variable {n b : ℕ} {d w : Fin n → ℝ} {y : Fin b → ℂ} {p l : Fin b → ℕ}

def family (d w : Fin n → ℝ) (y : Fin b → ℂ) (p : Fin b → ℕ)
    (i : Fin b ⊕ Fin b) (u : (Fin b → ℂ) × (Fin b → ℝ)) (t : ℝ) :=
  paired (system d (thaw d w u.2 y) u.2 (move y p u.1 t)) i

private lemma paired_order (ho : ∀ i, Order d w (y i) (l i)) :
    ∀ i, Order d w (paired y i) (twice l i)
  | Sum.inl i => ho i
  | Sum.inr i => (ho i).conjugate

/-- A common integer clock for the original slots and their reflections. -/
theorem exists_clock (hd : Function.Injective d) (nw : ∃ j, w j ≠ 0)
    (hn : NoPole d y) (root : ∀ i, row d w (y i) = 0) :
    ∃ l p : Fin b → ℕ, (∀ i, Order d w (y i) (l i)) ∧
      Clock (paired y) (twice l) (twice p) n.factorial := by
  choose l _ size ho using fun i => exists_order hd nw (hn i) (root i)
  let p := fun i => n.factorial / (l i + 1)
  have eq (i) : (l i + 1) * p i = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.succ_pos _) (size i))
  have total : ∀ i, (twice l i + 1) * twice p i = n.factorial := by
    rintro (i|i) <;> exact eq i
  refine ⟨l,p,ho,?_,?_,total⟩
  · intro i
    apply Nat.pos_of_ne_zero
    intro zero
    have h := total i
    rw [zero,mul_zero] at h
    exact (Nat.factorial_pos n).ne h
  intro i h same
  have ol := paired_order ho i
  rw [same] at ol
  have oh := ol.unique (paired_order ho h)
  have eq' := (total i).trans (total h).symm
  rw [oh] at eq'
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) eq'

/-- At least one leading derivative survives in each nonstationary cluster.
The lower-order vanishing holds for every exponent vector. -/
theorem leading {N : ℕ} (hn : NoPole d y)
    (ho : ∀ i, Order d w (y i) (l i))
    (clock : Clock (paired y) (twice l) (twice p) N)
    (u : (Fin b → ℂ) × (Fin b → ℝ)) :
    (∀ i k, k < twice l i * twice p i → jet (family d w y p i u) k = 0) ∧
    (u.1 ≠ 0 → (∀ i, 0 ≤ u.2 i) →
      ∃ i, jet (family d w y p i u) (twice l i * twice p i) ≠ 0) := by
  have off : ∀ i j, form (d j) (paired y i) ≠ 0 := by
    rintro (i|i) j
    · exact hn i j
    · exact hn.conj_right i j
  have pos (i) : 0 < p i := clock.pos (Sum.inl i)
  let c := thaw d w u.2 y
  let W := pathWeight d c y p u.2 u.1
  have start (j) : W j 0 = (w j : ℂ) := by
    simp only [W,pathWeight,c,move_zero pos,weights_thaw _ _ hn]
  have jets := expansion clock.pos (paired_order ho) off (pathWeight_smooth hn pos c u.2 u.1)
    start (pathWeight_euler hn pos c u.2 u.1)
  have actual (i h : Fin b ⊕ Fin b) (same : paired y i = paired y h) :
      turned d (paired y) (twice p) (paired u.1) W i 0 h = family d w y p h u := by
    funext t
    rw [turned_row off same]
    cases h with
    | inl h => rfl
    | inr h =>
      simp only [paired,twice,move,Sum.elim_inr,family,system,conj_row,
        map_sub,map_mul,map_pow,Complex.conj_ofReal]
      rfl
  constructor
  · intro i k hk
    rw [← actual i i rfl]
    exact jets.lower clock i i k hk
  intro ne nonneg
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have scale (j) : 0 ≤ u.2 j * p j / 2 :=
    div_nonneg (mul_nonneg (nonneg j) (Nat.cast_nonneg _)) (by norm_num)
  have good : ∀ j, 0 ≤ scales p u.2 j := by rintro (j|j) <;> exact scale j
  obtain ⟨h,same,top⟩ := jets.leading clock good (.inl i) hi
  have ol := paired_order ho (.inl i)
  rw [same] at ol
  refine ⟨h,?_⟩
  rw [← actual _ h same,← ol.unique (paired_order ho h),← clock.same _ _ same]
  exact top

end
end Max.Hypotheses.PolyMax.Projective.Isolation
