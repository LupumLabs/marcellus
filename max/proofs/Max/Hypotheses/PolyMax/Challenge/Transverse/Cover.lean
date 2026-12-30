import Max.Hypotheses.PolyMax.Challenge.Transverse.Records

/-! # Finite covers by radius or distance-ratio intervals

The site labels and scales may vary with the interval. The cost is
linear in the number of intervals. The marked roots can be any finite
subset of a maximizing family of regular equilibria.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Transverse

open Electrostatics Record Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {I J : Type} [Fintype I] [Fintype J] {x : J → Space}
    {B : ℕ → ℕ}

private theorem count_cover {b : ℕ} (inj : Function.Injective x)
    (roots : ∀ k, Nondegenerate p q (x k)) (P : I → Space → Prop)
    (cover : ∀ k, ∃ i, P i (x k))
    (per : ∀ i : I, ∀ {K : Type} [Fintype K] {y : K → Space},
      Function.Injective y → (∀ k, Nondegenerate p q (y k)) → (∀ k, P i (y k)) →
        Fintype.card K ≤ b) :
    Fintype.card J ≤ Fintype.card I * b := by
  classical
  choose f hf using cover
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
  suffices ∀ a, Fintype.card {k // f k = a} ≤ b by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => this a
  intro a
  exact per a (y := fun k : {k // f k = a} => x k.val)
    (inj.comp Subtype.val_injective) (fun k => roots k.val) fun k =>
      by simpa only [k.property] using hf k.val

/-- A radius interval for the maximizing label `j`. Ties are allowed. -/
def Radius (p : Fin n → Space) (q : Fin n → ℝ) (y : Space) (j : Fin n) (R : ℝ) : Prop :=
  (∀ l, mass p q y l ≤ mass p q y j) ∧ R ≤ ‖y-p j‖ ∧ ‖y-p j‖ ≤ 8*R

/-- A relative distance interval with a transverse pole `i` of any
nonzero strength, measured against a maximizing label `j`. -/
def Ratio (p : Fin n → Space) (q : Fin n → ℝ) (y : Space) (i j : Fin n) (R : ℝ) : Prop :=
  (∀ l, mass p q y l ≤ mass p q y j) ∧ R * ‖y-p j‖ ≤ ‖y-p i‖ ∧
    ‖y-p i‖ ≤ 8*R * ‖y-p j‖ ∧ |⟪axis p y j,y-p i⟫| < (15/16 : ℝ)*‖y-p i‖

theorem RadiusTest.intervals (test : RadiusTest n B) (hn : 2 ≤ n) (hp : Function.Injective p)
    (hq : ∀ a, q a ≠ 0) (keep : (maxCount n : ℕ∞) ≤ (nondegenerateEquilibria q p).encard)
    (inj : Function.Injective x) (roots : ∀ k, Nondegenerate p q (x k))
    (j : I → Fin n) (R : I → ℝ) (pos : ∀ a, 0 < R a)
    (cover : ∀ k, ∃ a, Radius p q (x k) (j a) (R a)) :
    Fintype.card J ≤ 2 * Fintype.card I * B (n+2) := by
  let P (u : Fin 2 × I) (v : Space) := Radius p q v (j u.2) (R u.2) ∧
    |(v-p (j u.2)) u.1.castSucc| ≤ (3/4 : ℝ)*‖v-p (j u.2)‖
  rw [← Fintype.card_fin 2,← Fintype.card_prod]
  refine count_cover inj roots P ?_ ?_
  · intro k
    obtain ⟨a,ha⟩ := cover k
    obtain ⟨d,hd⟩ := coordinate (x k-p (j a))
    exact ⟨(d,a),ha,hd⟩
  · rintro ⟨d,a⟩ K _ y hy good fit
    exact test.count hn keep (radius_output hp (hq (j a)) hy good
      (fun k => (fit k).1.1) (pos a) (fun k => (fit k).1.2.1)
      (fun k => (fit k).1.2.2) (d := d) (fun k => (fit k).2))

theorem Test.ratios (test : Test 0 B) (hn : 3 ≤ n)
    (hq : ∀ a, q a ≠ 0) (keep : (maxCount n : ℕ∞) ≤ (nondegenerateEquilibria q p).encard)
    (inj : Function.Injective x) (roots : ∀ k, Nondegenerate p q (x k))
    (i j : I → Fin n) (R : I → ℝ) (pos : ∀ a, 0 < R a)
    (cover : ∀ k, ∃ a, Ratio p q (x k) (i a) (j a) (R a)) :
    Fintype.card J ≤ Fintype.card I * B (n+1) := by
  refine count_cover inj roots (fun a v => Ratio p q v (i a) (j a) (R a)) cover ?_
  intro a K _ y hy good fit
  cases isEmpty_or_nonempty K with
  | inl => simp
  | inr h =>
    obtain ⟨k⟩ := h
    have ne : j a ≠ i a := by
      intro e
      have ang := (fit k).2.2.2
      rw [e,axis_self ((good k).1.1 _),abs_of_nonneg (norm_nonneg _)] at ang
      linarith [norm_nonneg (y k - p (i a))]
    exact test.count (by omega : 4 ≤ n+1) (ratio_sample hq keep hy good ne
      (fun k => (fit k).1) (pos a) (fun k => (fit k).2.1)
      (fun k => (fit k).2.2.1) (fun k => (fit k).2.2.2))

end
end Max.Hypotheses.PolyMax.Challenge.Transverse
