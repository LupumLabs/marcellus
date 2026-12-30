import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusBalance
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusReal
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicCover

/-! # A height-free two-derivative estimate

The linear chart handles a nonflat centre. A flat centre with large
second derivative uses a harmonic frame instead, and at this centre
the two unsigned slopes must be balanced whenever the sites split.
The common long-annulus estimate continues to apply because its
hypotheses are tested only when the last balance alternative holds.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusMixed

open Electrostatics Conditioned SplitScale LiftProject BranchSpectrum BranchChartPlane
open HeightAnnulusBands HeightAnnulusCover BranchHarmonicCover BranchFlatNormal Finset

set_option autoImplicit false
noncomputable section

variable {n K J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c x : Space} {T : Finset Space} {S : Set Space}

theorem test (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (good : Good p q K x) :
    Test p q (level (K+30)) x := by
  intro c rad A h
  by_cases flat : Flat p q x (level (K+30))
  · have large := good.resolve_left (not_not.mpr flat)
    exact Or.inr (Or.inl (HeightAnnulusBalance.balanced live root.1 large flat
      (by unfold level; omega) rad h))
  exact HeightAnnulusCases.classify h root flat

theorem boxes (live : ∃ i, q i ≠ 0) (roots : ∀ x ∈ T, Equilibrium p q x)
    (good : ∀ x ∈ T, Good p q K x) (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    Boxes p (level (K+30)) J T := by
  intro c hc V sub close
  have root := roots c hc
  by_contra! many
  obtain ⟨U,inc,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  have sm : U.card ≤ 2^(J+53+3) := by
    rw [size,price,pow_add]
    have := Nat.lt_two_pow_self (n := J+53)
    norm_num
    omega
  have all (x) (hx : x ∈ U) := roots x (sub (inc hx))
  have det (x) (hx : x ∈ U) := low x (sub (inc hx))
  have paid : J+22+(J+53+3) ≤ 2*(J+53) := by omega
  suffices U.card ≤ 4*(J+53) by unfold price at size; omega
  by_cases flat : Flat p q c (level (K+30))
  · have large := (good c hc).resolve_left (not_not.mpr flat)
    apply BranchHarmonicBox.count live root flat large all _ det sm paid
    intro x hx
    apply (close x (inc hx)).trans
    rw [← BranchHarmonicCover.compare]
    exact compare_second root.1 K
  obtain ⟨e,axis,trans⟩ := (alternative root.1 q _).resolve_left flat
  obtain ⟨D,inv⟩ := exists_inverse live root.1 axis trans
  have bd := HeightMomentBox.count live root inv all (fun x hx => close x (inc hx)) det sm paid
  omega

theorem sample (roots : ∀ x ∈ T, Equilibrium p q x)
    (good : ∀ x ∈ T, Good p q K x) (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    T.card ≤ cost n (level (K+30)) J := by
  rcases T.eq_empty_or_nonempty with eq|⟨x,hx⟩
  · simp [eq]
  have active := HeightAnnulusReal.live (low x hx)
  exact HeightAnnulusCover.count (boxes active roots good low) roots
    (fun y hy => test active (roots y hy) (good y hy)) low

theorem count (roots : ∀ x ∈ S, Equilibrium p q x)
    (good : ∀ x ∈ S, Good p q K x) (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    S.encard ≤ cost n (level (K+30)) J :=
  HeightAnnulusReal.finite_test S _ fun _ sub => sample (fun x hx => roots x (sub x hx))
    (fun x hx => good x (sub x hx)) (fun x hx => low x (sub x hx))

theorem physical (roots : ∀ x ∈ S, Equilibrium p q x)
    (high : ∀ x ∈ S, 2*slope p q x < 2^(2*K+96)*‖fderiv ℝ (field p q) x‖ ∨
      slope p q x ≤ 2^K*gap p x*‖fderiv ℝ (fderiv ℝ (field p q)) x‖)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    S.encard ≤ ((9*n^2*((4*K+289)*(2^(3*(2*K+121))*(4*(J+53)))) : ℕ) : ℕ∞) := by
  have good (x) (hx : x ∈ S) : Good p q K x := by
    rw [Good,Flat,not_le,show level (K+30) = 2*K+96 by unfold level; omega]
    exact high x hx
  have b := count roots good low
  unfold cost short grid HeightAnnulusBands.price HeightAnnulusCases.depth at b
  rwa [show 2*(level (K+30)+48)+1 = 4*K+289 by unfold level; omega,
    show level (K+30)+25 = 2*K+121 by unfold level; omega] at b

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusMixed
