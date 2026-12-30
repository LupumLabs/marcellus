import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveThird
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveChoice
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelCover
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticBox

/-! # Fitting the quartic chart into the same short-band budget

The quartic chart uses nine axial moment lists. Four more radial bits
than in the harmonic chart let us truncate each list at one third the
length, so the common budget of 4(J+53) still suffices. A first global
radius follows from the two-derivative count at level 2K+74.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveQuartic

open Electrostatics SplitScale BranchSpectrum HeightAdaptiveThird
open HeightAdaptiveKernelCover LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {n K D L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space}

theorem narrow {b : ℕ} (off : ∀ i, c ≠ p i) (le : L ≤ M)
    (chart : Chart p q L b c) : Chart p q M b c := by
  intro J U roots close low
  apply chart J U roots _ low
  intro y hy
  apply (close y hy).trans
  exact div_le_div_of_nonneg_left (gap_pos off).le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem discount (deep : K+53 ≤ D)
    (close : HeightMomentBox.near p c D 2 x) :
    2^6 * dist c x ≤ BranchQuarticBox.radius p c K := by
  rw [BranchQuarticBox.radial,le_div_iff₀ (by positivity)]
  rw [HeightMomentBox.near,HeightMomentBox.radius,le_div_iff₀ (by positivity)] at close
  rw [mul_right_comm,← pow_add] at close ⊢
  apply le_trans _ close
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) dist_nonneg

theorem small (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (flat : Flat p q c (3*K+121)) (low : ¬ BranchBinarySlice.Large p q c (2*K+74))
    (high : BranchQuarticNormal.Large p q c K) (deep : K+53 ≤ D) :
    Chart p q D 0 c := by
  intro J U roots close det
  rw [pow_zero,one_mul]
  by_contra! many
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  have sz : T.card ≤ 2^(J+53+3) := by
    rw [size,pow_add]
    have := Nat.lt_two_pow_self (n := J+53)
    norm_num
    omega
  have paid : J+22+(J+53+3) ≤ 6*((J+55)/3) := by omega
  have h := BranchQuarticBox.count live root flat low high
    (fun x hx => roots x (sub hx)) (fun x hx => discount deep (close x (sub hx)))
    (fun x hx => det x (sub hx)) sz paid
  omega

omit [NeZero n] in
theorem strong (h : ¬ Flat p q x L) (le : L ≤ M) : ¬ Flat p q x M := by
  intro weak
  exact h ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le)
    (norm_nonneg _)).trans weak)

theorem initial (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c) (good : Good p q K c) :
    Chart p q (2*K+160) 0 c := by
  by_cases prior : BranchHarmonicCover.Good p q (2*K+74) c
  · intro J U roots close det
    rw [pow_zero,one_mul]
    exact HeightAdaptiveChoice.cell live root prior roots close det
  rw [BranchHarmonicCover.Good,not_or,not_not] at prior
  have flat : Flat p q c (3*K+121) := by
    by_contra why
    exact strong why (by unfold BranchFlatNormal.level; omega) prior.1
  exact small live root flat prior.2
    ((good.resolve_left (not_not.mpr flat)).resolve_left prior.2) (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveQuartic
