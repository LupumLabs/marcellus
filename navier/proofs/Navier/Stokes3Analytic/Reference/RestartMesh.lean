import Navier.Stokes3Analytic.Gluing

/-! A positive restart length can be shortened to a uniform mesh of any
positive horizon. The same local restart estimates apply on the shorter mesh. -/

namespace Navier.Stokes3Analytic.Reference.RestartMesh

open Set Mild

/-- A positive horizon admits an exact mesh with length at most `δ`. -/
theorem exists_uniform_mesh {T δ : ℝ} (horizon : 0 < T) (length : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ 0 < T / (n : ℝ) ∧ T / (n : ℝ) ≤ δ ∧
      T = (n : ℝ) * (T / (n : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
  have n_pos : 0 < (n : ℝ) := (div_pos horizon length).trans_le hn
  have product : T ≤ δ * (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ length).mp hn
  refine ⟨n, by exact_mod_cast n_pos, div_pos horizon n_pos,
    (div_le_iff₀ n_pos).mpr product, ?_⟩
  rw [mul_comm, div_mul_cancel₀ _ n_pos.ne']

/-- The heat and self-map inequalities are preserved when shortening a step. -/
theorem restart_bounds_of_le {nu δ η M G K0 Jd : ℝ} (viscous : 0 < nu) (shorter : η ≤ δ)
    (source_nonneg : 0 ≤ G) (kernel : J nu δ ≤ Jd)
    (selfMap : K0 + δ * G + Jd * M ^ 2 ≤ M) :
    J nu η ≤ Jd ∧ K0 + η * G + Jd * M ^ 2 ≤ M := by
  refine ⟨(Local.J_mono viscous shorter).trans kernel, ?_⟩
  have bound := mul_le_mul_of_nonneg_right shorter source_nonneg
  linarith

/-- A restart estimate available at each positive partial horizon gives existence
and uniqueness on the whole closed interval for any admitted positive step length. -/
theorem exists_through_of_restart_bound {nu ρ δ T M G K0 Jd : ℝ} {L : Lengths}
    {u0 : Coeff} {g : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (length : 0 < δ) (horizon : 0 < T)
    (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal L u0)
    (initial : normRho ρ L u0 ≤ K0) (source : Local.ForcingPath ρ L T G g)
    (kernel : J nu δ ≤ Jd) (selfMap : K0 + δ * G + Jd * M ^ 2 ≤ M)
    (contraction : 2 * M * Jd < 1)
    (restart : ∀ a : ℝ, 0 < a → a < T → ∀ u, Gluing.Solves nu ρ L M u0 g a u →
      normRho ρ L (u a) ≤ K0) :
    ∃ u, Gluing.Solves nu ρ L M u0 g T u ∧
      ∀ v, PathIn ρ L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
        (∀ t ∈ Icc 0 T, v t = Local.mild nu L u0 g v t) → ∀ t ∈ Icc 0 T, v t = u t := by
  obtain ⟨n, _, positive, shorter, mesh⟩ := exists_uniform_mesh horizon length
  have G_nonneg : 0 ≤ G := (normRho_nonneg _ _ _).trans (source.bound 0 ⟨le_rfl, horizon.le⟩)
  obtain ⟨kernel', selfMap'⟩ := restart_bounds_of_le viscous shorter G_nonneg kernel selfMap
  refine Gluing.exists_through viscous radius positive mesh finite real mean solenoidal initial
    source kernel' selfMap' contraction ?_
  intro k hk hn u sol
  have k_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have k_lt : (k : ℝ) < n := by exact_mod_cast hn
  exact restart _ (mul_pos k_pos positive)
    ((mul_lt_mul_of_pos_right k_lt positive).trans_eq mesh.symm) u sol

end Navier.Stokes3Analytic.Reference.RestartMesh

/-- info: 'Navier.Stokes3Analytic.Reference.RestartMesh.exists_through_of_restart_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.RestartMesh.exists_through_of_restart_bound
