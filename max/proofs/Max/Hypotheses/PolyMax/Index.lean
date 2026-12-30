import Max.Hypotheses.PolyMax.Index.Signed
import Max.Hypotheses.PolyMax.OneSite

/-! # The equilibrium count by orientation

For positive charges every positive field determinant forces one more
negative determinant beyond the N−1 required by the sites. For signed
charges, moving one prescribed site suffices to reach a configuration
where the full signed count is known, preserving the isolated lower bound.
-/

namespace Max.Hypotheses.PolyMax.Index

open Electrostatics Finset Filter Topology MeasureTheory OneSite

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private theorem positive_sign {x : ℝ} (hx : 0 < x) : orientation x = 1 := by
  simp [orientation, hx, hx.not_gt]

/-- Recover the full count from the positive determinant class and the
imbalance of the charges. The equality is in ℝ to allow either sign. -/
theorem count_from_positive (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∃ s : Finset Space, (∀ x, x ∈ s ↔ Equilibrium p q x) ∧
      (s.card : ℝ) + orientation (∑ i, q i) =
        2 * (s.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card +
          ∑ i, orientation (q i) := by
  obtain ⟨s, zeros, h⟩ := signed_balance hp hq far reg
  have part := card_partition s fun x hx => reg x ((zeros x).mp hx)
  refine ⟨s, zeros, ?_⟩
  rw [← part, Nat.cast_add, ← h]
  simp only [orientation, sum_sub_distrib, sum_boole]
  ring

/-- Count *all* equilibria using just those of positive field determinant. -/
theorem positive_count [NeZero n] (hp : Function.Injective p) (hq : ∀ i, 0 < q i)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∃ s : Finset Space, (∀ x, x ∈ s ↔ Equilibrium p q x) ∧
      s.card = n - 1 + 2 * (s.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card := by
  have mass : 0 < ∑ i, q i := sum_pos (fun i _ => hq i) univ_nonempty
  obtain ⟨s, zeros, h⟩ := count_from_positive hp (fun i => (hq i).ne') (.inl mass.ne') reg
  have sites : ∑ i, orientation (q i) = (n : ℝ) := by
    simp [fun i => positive_sign (hq i)]
  rw [sites, positive_sign mass] at h
  refine ⟨s, zeros, ?_⟩
  have eq : s.card + 1 =
      2 * (s.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card + n := by
    exact_mod_cast h
  have := NeZero.pos n
  omega

/-- With zero mass, balanced charge signs and a nonzero dipole, both
determinant classes have exactly the same size. -/
theorem balanced_count (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : ∑ i, q i = 0) (balanced : ∑ i, orientation (q i) = 0)
    (dipole : (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∃ s : Finset Space, (∀ x, x ∈ s ↔ Equilibrium p q x) ∧
      s.card = 2 * (s.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card := by
  obtain ⟨s, zeros, h⟩ := count_from_positive hp hq (.inr dipole) reg
  rw [mass, balanced, show orientation 0 = 0 by simp [orientation], add_zero, add_zero] at h
  exact ⟨s, zeros, by exact_mod_cast h⟩

private theorem dipole (j : Fin n) (hj : q j ≠ 0) (p : Fin n → Space) :
    ∀ᵐ h : Space, (∑ i, q i • move p j h i) ≠ 0 := by
  let a := ∑ i, q i • p i
  filter_upwards [volume.ae_ne ((q j)⁻¹ • (-a))] with h hn
  have shift : ∑ i, q i • move p j h i = a + q j • h := by
    have term (i : Fin n) : q i • move p j h i =
        q i • p i + if i = j then q j • h else 0 := by
      by_cases e : i = j
      · subst i
        simp [smul_add]
      simp [move_other p h e, e]
    simp [term, sum_add_distrib, a]
  rw [shift]
  intro e
  exact hn (by rw [neg_eq_of_add_eq_zero_right e, inv_smul_smul₀ hj])

/-- Remove a possible cancellation at infinity without changing any
strengths. The old isolated count survives inside the prescribed
neighborhood and the new signed count is exact on the entire space. -/
theorem regularize (j : Fin n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) {U : Set Space} (near : ∀ x ∈ isolatedLocus p q, U ∈ 𝓝 x) :
    ∃ h : Space, h ≠ 0 ∧ ‖h‖ < δ ∧ Function.Injective (move p j h) ∧
      (∑ i, q i • move p j h i) ≠ 0 ∧ ∃ s : Finset Space,
      (∀ x, x ∈ s ↔ Equilibrium (move p j h) q x) ∧
      (∀ x ∈ s, Nondegenerate (move p j h) q x) ∧
      (∑ x ∈ s, orientation (fderiv ℝ (field (move p j h) q) x).det) +
        (∑ i, orientation (q i)) = orientation (∑ i, q i) ∧
      ∃ y : isolatedLocus p q → Space, Function.Injective y ∧ ∀ a, y a ∈ U ∧ y a ∈ s := by
  obtain ⟨h, ne, small, inj, far, reg, y, yi, roots⟩ :=
    regularize_with hp (hq j) hδ near (dipole j (hq j) p)
  obtain ⟨s, all, count⟩ := signed_balance inj hq (.inr far) reg
  exact ⟨h, ne, small, inj, far, s, all, fun x hx => reg x ((all x).mp hx), count,
    y, yi, fun a => ⟨(roots a).1, (all _).mpr (roots a).2.1⟩⟩

end
end Max.Hypotheses.PolyMax.Index
