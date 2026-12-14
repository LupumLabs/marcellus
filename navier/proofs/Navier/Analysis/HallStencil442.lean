import Navier.Analysis.HallStencilLift
import Navier.Analysis.HallRadius442

/-!
# From the 300 live Hall samples to a physical radius-442 matrix

The even sublattice size is 600. Reflection and translation of the
frequency by 600 reduce the positive speeds on the original 1200 sites
to the sine samples at indices 1 through 300. This step uses no arithmetic
approximations to the sample values.
-/

namespace Navier.Analysis.Hall.Stencil

open Real

set_option autoImplicit false
noncomputable section

/-- A family of strict modal samples supporting all positive speeds gives
one real symmetric ambient matrix on all sites. -/
theorem strict_of_realized {n d : ℕ} [NeZero n] {ι : Type*} {I : Finset ι}
    {s : ι → ℝ} {l : ℝ} (hn : 2 ∣ n) (hd : 0 < d)
    (covers : ∀ k : Frequency n, 0 < speed k → ∃ i ∈ I, speed k = s i)
    (h : Hall.Radius.Realized I s l d) :
    ∃ A : Matrix (Site n) (Site n) ℝ, Supported A (2 * d) ∧ Strict l A := by
  obtain ⟨c, u, z, f, hc, hu, hz, hf, good⟩ := h
  refine ⟨ambient n c u z f, supported hc hu hz hf (by omega) le_rfl, strict_of_modes hn ?_⟩
  intro k hk
  obtain ⟨i, hi, he⟩ := covers k hk
  rw [he]
  exact good i hi

private theorem fold_index (j : ℕ) (hj : j < 1200) :
    ∃ i : ℕ, i ≤ 300 ∧ |sin (j * π / 600)| = |sin (i * π / 600)| := by
  by_cases a : j ≤ 300
  · exact ⟨j, a, rfl⟩
  by_cases b : j ≤ 600
  · refine ⟨600 - j, by omega, ?_⟩
    rw [Nat.cast_sub b, show ((600 : ℕ) : ℝ) = 600 by norm_num,
      show (600 - (j : ℝ)) * π / 600 = π - j * π / 600 by ring, sin_pi_sub]
  by_cases c : j ≤ 900
  · refine ⟨j - 600, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : 600 ≤ j), show ((600 : ℕ) : ℝ) = 600 by norm_num,
      show (j : ℝ) * π / 600 = (j - 600 : ℝ) * π / 600 + π by ring, sin_add_pi, abs_neg]
  · refine ⟨1200 - j, by omega, ?_⟩
    rw [Nat.cast_sub hj.le, show ((1200 : ℕ) : ℝ) = 1200 by norm_num,
      show (1200 - (j : ℝ)) * π / 600 = 2 * π - j * π / 600 by ring, sin_two_pi_sub, abs_neg]

theorem positive_speed_1200 (k : Frequency 1200) (hk : 0 < speed k) :
    ∃ i ∈ Finset.Icc (1 : ℕ) 300, speed k = sin (i * π / 600) := by
  obtain ⟨i, hi, he⟩ := fold_index k.1.val k.1.val_lt
  have hangle : angle k.1 = k.1.val * π / 600 := by
    unfold angle
    push_cast
    ring
  have hs : 0 ≤ sin (i * π / 600) := by
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have h : (i : ℝ) ≤ 300 := by exact_mod_cast hi
    linarith only [mul_le_mul_of_nonneg_right h pi_pos.le, pi_pos]
  have eq : speed k = sin (i * π / 600) := by
    rw [speed, hangle, he, abs_of_nonneg hs]
  refine ⟨i, Finset.mem_Icc.mpr ⟨?_, hi⟩, eq⟩
  by_contra bad
  have hz : i = 0 := by omega
  simp [eq, hz] at hk

/-- The remaining premise concerns only the common-rate polynomial samples.
No assumption about Fourier completeness or physical locality is required. -/
theorem strict442 (h : Hall.Radius.Realized (Finset.Icc 1 300)
    (fun i : ℕ => sin (i * π / 600)) 720000 221) :
    ∃ A : Matrix (Site 1200) (Site 1200) ℝ, Supported A 442 ∧ Strict 720000 A :=
  strict_of_realized (by decide : 2 ∣ 1200) (by decide : 0 < 221) positive_speed_1200 h

end
end Navier.Analysis.Hall.Stencil

/-- info: 'Navier.Analysis.Hall.Stencil.strict_of_realized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.strict_of_realized

/-- info: 'Navier.Analysis.Hall.Stencil.positive_speed_1200' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.positive_speed_1200

/-- info: 'Navier.Analysis.Hall.Stencil.strict442' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.strict442
