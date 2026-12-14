import Navier.Endpoint.JointGuard.BenchmarkReplay.Computed
import Navier.Endpoint.JointGuard.BenchmarkReplay.Physical

/-! The certified numerical gap is tied to the registered alternating meshes and the
same parameters and physical time used to interpret the two guard integrals. -/

namespace Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay

open Set

structure Sample (N : ℕ) (positive : 0 < N) where
  window : Fin (windows N positive).length
  a : ℝ
  b : ℝ
  phase : ℝ
  aBound : |a| ≤ 1 / 20
  bBound : |b| ≤ 1 / 100
  phaseBound : phase ∈ Icc 0 1

variable {N : ℕ} {positive : 0 < N}

noncomputable def Sample.time (s : Sample N positive) : ℝ :=
  ((s.window.val : ℝ) + s.phase) / (N : ℝ)

noncomputable def Sample.physicalGap (s : Sample N positive) : ℝ :=
  physicalGuardOne s.a s.b s.time - physicalGuardTwo s.a s.b s.time

noncomputable def Sample.numericalGap (s : Sample N positive) : ℝ :=
  fvmGap N positive s.a s.b s.window.val s.phase

theorem Sample.numericalGap_eq_replay (s : Sample N positive) :
    s.numericalGap = ((windows N positive).get s.window).value s.a s.b s.phase :=
  (windows_value_eq_fvm N positive s.a s.b s.phase s.window).symm

/-- The same parameters are admitted at every physical time in each closed window.
At a join, the two windows therefore check both one-sided numerical values. -/
theorem Sample.covers_window (j : Fin (windows N positive).length) {a b t : ℝ}
    (ha : |a| ≤ 1 / 20) (hb : |b| ≤ 1 / 100)
    (ht : t ∈ Icc ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
    ∃ s : Sample N positive, s.window = j ∧ s.a = a ∧ s.b = b ∧ s.time = t := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr positive
  have phase : (N : ℝ) * t - (j.val : ℝ) ∈ Icc 0 1 := by
    have lower := (div_le_iff₀ hN).mp ht.1
    have upper := (le_div_iff₀ hN).mp ht.2
    exact ⟨by linarith only [lower], by linarith only [upper]⟩
  refine ⟨⟨j, a, b, _, ha, hb, phase⟩, rfl, rfl, rfl, ?_⟩
  apply (div_eq_iff hN.ne').mpr
  ring

private theorem unit_intervals_cover {n : ℕ} (size : 0 < n) {t : ℝ}
    (ht : t ∈ Icc 0 (n : ℝ)) : ∃ j : Fin n, t ∈ Icc (j.val : ℝ) ((j.val : ℝ) + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : (n : ℝ) ≤ t
    · exact ⟨Fin.last n, last, by simpa only [Fin.val_last, Nat.cast_succ] using ht.2⟩
    · have earlier : 0 < n := by
        by_contra stopped
        have empty : n = 0 := by omega
        exact last (by simpa only [empty, Nat.cast_zero] using ht.1)
      obtain ⟨j, inside⟩ := ih earlier ⟨ht.1, (lt_of_not_ge last).le⟩
      exact ⟨j.castSucc, inside⟩

theorem Sample.covers_route {a b t : ℝ} (ha : |a| ≤ 1 / 20) (hb : |b| ≤ 1 / 100)
    (ht : t ∈ Icc 0 1) : ∃ s : Sample N positive, s.a = a ∧ s.b = b ∧ s.time = t := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr positive
  have scaled : t * (N : ℝ) ∈ Icc 0 (N : ℝ) :=
    ⟨mul_nonneg ht.1 hN.le, by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hN.le⟩
  obtain ⟨i, lower, upper⟩ := unit_intervals_cover positive scaled
  let j : Fin (windows N positive).length := i.cast (windows_length N positive).symm
  have inside : t ∈ Icc ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) :=
    ⟨(div_le_iff₀ hN).mpr lower, (le_div_iff₀ hN).mpr upper⟩
  obtain ⟨s, _, same⟩ := Sample.covers_window j ha hb inside
  exact ⟨s, same⟩

private theorem bounds_of_checked {lowN lowD : ℕ}
    (checked : (windows N positive).all (checkWindow N lowN lowD) = true)
    (s : Sample N positive) : (lowN : ℝ) / (lowD : ℝ) ≤ s.numericalGap ∧
      |s.numericalGap - s.physicalGap| ≤ directionalBudget N := by
  have accepted := List.all_eq_true.mp checked _ (List.get_mem _ s.window)
  simpa only [Sample.numericalGap_eq_replay, Sample.physicalGap, physical_guard_gap, directionalBudget] using
    checkWindow_sound accepted s.aBound s.bBound s.phaseBound

theorem numerical_lower_80 (s : Sample 80 (by decide)) :
    (808967999 : ℝ) / 81920000000 ≤ s.numericalGap :=
  (bounds_of_checked checked80 s).1

theorem numerical_lower_160 (s : Sample 160 (by decide)) :
    (12943391999 : ℝ) / 1310720000000 ≤ s.numericalGap :=
  (bounds_of_checked checked160 s).1

theorem rate_80 : DirectionalRate 80
    (Sample.physicalGap (N := 80) (positive := by decide)) Sample.numericalGap :=
  fun s => (bounds_of_checked checked80 s).2

theorem rate_160 : DirectionalRate 160
    (Sample.physicalGap (N := 160) (positive := by decide)) Sample.numericalGap :=
  fun s => (bounds_of_checked checked160 s).2

theorem replay_80 (s : Sample 80 (by decide)) : (112663997 : ℝ) / 245760000000 ≤ s.physicalGap := by
  have transferred := one_charge rate_80 numerical_lower_80 s
  norm_num [directionalBudget] at transferred
  exact transferred

theorem replay_160 (s : Sample 160 (by decide)) :
    (20316255997 : ℝ) / 3932160000000 ≤ s.physicalGap := by
  have transferred := one_charge rate_160 numerical_lower_160 s
  norm_num [directionalBudget] at transferred
  exact transferred

private theorem numerical_isLeast {lower : ℝ} (bound : ∀ s : Sample N positive, lower ≤ s.numericalGap)
    (hit : ∃ w ∈ windows N positive, w.value 0 (1 / 100) 0 = lower) :
    IsLeast (range (Sample.numericalGap (positive := positive))) lower := by
  obtain ⟨w, member, attained⟩ := hit
  obtain ⟨j, selected⟩ := List.get_of_mem member
  let s : Sample N positive :=
    ⟨j, 0, 1 / 100, 0, by norm_num, by norm_num, by norm_num [mem_Icc]⟩
  refine ⟨⟨s, ?_⟩, ?_⟩
  · simpa only [Sample.numericalGap_eq_replay, s, selected] using attained
  · rintro _ ⟨sample, rfl⟩
    exact bound sample

theorem numerical_min_80 : IsLeast
    (range (Sample.numericalGap (N := 80) (positive := by decide))) (808967999 / 81920000000) :=
  numerical_isLeast numerical_lower_80 attains80

theorem numerical_min_160 : IsLeast
    (range (Sample.numericalGap (N := 160) (positive := by decide))) (12943391999 / 1310720000000) :=
  numerical_isLeast numerical_lower_160 attains160

end Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay
