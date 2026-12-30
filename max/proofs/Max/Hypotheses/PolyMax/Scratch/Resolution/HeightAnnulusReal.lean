import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCover

/-! # A height-free precision estimate for a nonflat field

For arbitrary real sites and signed strengths the number of roots
passing the two derivative tests is at most
9 n² (2L+97) 2^(3(L+25)) 4(K+53). No geometric separation, arithmetic
height, nonneutrality or distinct-site assumption enters. The bound
is linear in determinant precision K for fixed L.
The dependence on the derivative threshold L remains
exponential. No bound is asserted here on how many roots fail a test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusReal

open HeightAnnulusCases HeightAnnulusBands HeightAnnulusCover
open Electrostatics Conditioned BranchSpectrum LiftProject

set_option autoImplicit false
noncomputable section

variable {n L K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {T : Finset Space}

theorem finite_test (S : Set Space) (k : ℕ)
    (test : ∀ T : Finset Space, (∀ x ∈ T, x ∈ S) → T.card ≤ k) : S.encard ≤ k := by
  by_contra! lt
  have next : ((k + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (by simp)).mpr lt
  obtain ⟨U,sub,eq⟩ := Set.exists_subset_encard_eq next
  have fin := Set.finite_of_encard_eq_coe eq
  rw [fin.encard_eq_coe_toFinset_card,Nat.cast_inj] at eq
  have le := test fin.toFinset fun _ hx => sub (fin.mem_toFinset.mp hx)
  omega

omit [NeZero n] in
theorem live {x : Space} (lo : 1 ≤ (2:ℝ)^K * |relative p q x|) : ∃ i, q i ≠ 0 := by
  by_contra! zero
  norm_num [relative,Conditioned.slope,zero] at lo

theorem sample (roots : ∀ x ∈ T, Equilibrium p q x) (strong : ∀ x ∈ T, ¬Flat p q x L)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^K * |relative p q x|) :
    T.card ≤ HeightAnnulusCover.cost n L K := by
  rcases T.eq_empty_or_nonempty with eq|⟨x,hx⟩
  · simp [eq]
  exact HeightAnnulusCover.count (first (live (low x hx)) roots strong low) roots
    (fun y hy _ _ _ h => classify h (roots y hy) (strong y hy)) low

theorem count (roots : ∀ x ∈ S, Equilibrium p q x) (strong : ∀ x ∈ S, ¬Flat p q x L)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^K * |relative p q x|) :
    S.encard ≤ HeightAnnulusCover.cost n L K :=
  finite_test S _ (fun _ sub => sample (fun x hx => roots x (sub x hx))
    (fun x hx => strong x (sub x hx)) (fun x hx => low x (sub x hx)))

theorem physical (roots : ∀ x ∈ S, Equilibrium p q x)
    (strong : ∀ x ∈ S, 2*slope p q x < 2^L * ‖fderiv ℝ (field p q) x‖)
    (low : ∀ x ∈ S, slope p q x ^ 3 ≤ (2:ℝ)^K * |(fderiv ℝ (field p q) x).det|) :
    S.encard ≤ ((9*n^2*((2*L+97)*(2^(3*(L+25))*(4*(K+53)))) : ℕ) : ℕ∞) := by
  have bound : S.encard ≤ HeightAnnulusCover.cost n L K := by
    apply count roots (fun x hx => not_le.mpr (strong x hx))
    intro x hx
    have active : ∃ i, q i ≠ 0 := by
      by_contra! zero
      have eq : field p q = 0 := by ext y j; simp [field,weight,zero]
      have b := strong x hx
      simp [eq,Conditioned.slope,zero] at b
    have pos := slope_pos active (roots x hx).1
    rw [relative,abs_mul,abs_of_pos (by positivity : 0 < (slope p q x)⁻¹^3),
      inv_pow,mul_left_comm,le_inv_mul_iff₀ (by positivity),mul_one]
    exact low x hx
  simpa only [HeightAnnulusCover.cost,short,grid,HeightAnnulusBands.price,
    HeightAnnulusCases.depth,Nat.mul_add,Nat.add_assoc] using bound

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusReal
