import Mhd.Kyp.Hall.Locality.SampledDilation

/-!
# Comparing least degrees across sample counts

Lifting to a common multiple and folding back bounds the limiting
fraction by a single finite sampled problem.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

variable {m n : ℕ} {η : ℝ}

/-- Least passing degree for a positive tolerance. -/
def degreeAt (m : ℕ) (η : ℝ) : ℕ := sInf {d | PassesAt m d η}

theorem passes_full_at (m : ℕ) (hη : 0 < η) : PassesAt m (m/2) η := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact passes_of_good (Harmonics.const 0 1) ⟨rfl,fun i _ hi => by omega⟩
  refine passes_of_good (dirichlet_degree m) ⟨dirichlet_zero hm,?_⟩
  intro i hi hu
  rw [point,dirichlet_kill hm hi hu,abs_zero]
  exact hη

theorem passes_degreeAt (m : ℕ) (hη : 0 < η) : PassesAt m (degreeAt m η) η :=
  Nat.sInf_mem (show {d | PassesAt m d η}.Nonempty from ⟨_,passes_full_at m hη⟩)

theorem PassesAt.degree_le {d : ℕ} (h : PassesAt m d η) : degreeAt m η ≤ d :=
  Nat.sInf_le (s := {e | PassesAt m e η}) h

theorem PassesAt.relax {d : ℕ} {ξ : ℝ} (h : PassesAt m d η) (he : η ≤ ξ) :
    PassesAt m d ξ := by
  obtain ⟨a,ha,hb⟩ := h
  exact ⟨a,ha,fun i => (hb i).trans_le he⟩

theorem compare_at (hη : 0 < η) (hm : 0 < m) (hn : 0 < n) :
    (2*(degreeAt m η:ℝ)-2)/m ≤ (2*(degreeAt n η:ℝ)+1)/n := by
  have h := dilate_at hn hm hη (passes_degreeAt n hη)
  rw [Nat.mul_comm n m] at h
  have hd := (fold_at hm hn h).degree_le
  have he : 2*degreeAt m η*n ≤ 2*degreeAt n η*m + m + 2*n := by
    have a := (Nat.le_div_iff_mul_le hn).mp hd
    rw [mul_assoc,mul_assoc]
    omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he' : 2*(degreeAt m η:ℝ)*n ≤ 2*(degreeAt n η:ℝ)*m + m + 2*n := by
    exact_mod_cast he
  linarith only [he']

/-- Comparison through a common multiple. -/
theorem compare_degrees (hm : 0 < m) (hn : 0 < n) :
    (2*(scalarDegree m:ℝ)-2)/m ≤ (2*(scalarDegree n:ℝ)+1)/n :=
  compare_at (by norm_num : (0:ℝ) < 1/6) hm hn

/-- Limiting twice-degree per sample. Zero tolerance denotes the endpoint by continuity. -/
def bandwidth (η : ℝ) : ℝ :=
  if 0 < η then sSup {x : ℝ | ∃ m : ℕ, 0 < m ∧ x = (2*(degreeAt m η:ℝ)-2)/m} else 1

theorem bandwidth_bounds (hη : 0 < η) (hm : 0 < m) :
    (2*(degreeAt m η:ℝ)-2)/m ≤ bandwidth η ∧ bandwidth η ≤ (2*(degreeAt m η:ℝ)+1)/m := by
  rw [bandwidth,if_pos hη]
  let S := {x : ℝ | ∃ m : ℕ, 0 < m ∧ x = (2*(degreeAt m η:ℝ)-2)/m}
  have h : (2*(degreeAt m η:ℝ)-2)/m ∈ S := ⟨m,hm,rfl⟩
  have u : ∀ x ∈ S, x ≤ (2*(degreeAt m η:ℝ)+1)/m := by
    rintro _ ⟨n,hn,rfl⟩
    exact compare_at hη hn hm
  exact ⟨le_csSup ⟨_,u⟩ h,csSup_le ⟨_,h⟩ u⟩

/-- Radius as a fraction of the maximum cyclic distance m. -/
def fraction : ℝ := sSup {x : ℝ | ∃ m : ℕ, 0 < m ∧ x = (2*(scalarDegree m:ℝ)-2)/m}

theorem bandwidth_sixth : bandwidth (1/6) = fraction := by
  rw [bandwidth,if_pos (by norm_num)]
  rfl

/-- An interval of length 3/m from a single finite sampled problem. -/
theorem fraction_bounds (hm : 0 < m) :
    (2*(scalarDegree m:ℝ)-2)/m ≤ fraction ∧ fraction ≤ (2*(scalarDegree m:ℝ)+1)/m := by
  rw [← bandwidth_sixth]
  exact bandwidth_bounds (by norm_num : (0:ℝ) < 1/6) hm

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
