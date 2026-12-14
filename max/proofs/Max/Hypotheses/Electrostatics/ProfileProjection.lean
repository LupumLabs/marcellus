import Max.Hypotheses.Electrostatics.ProfileBoundary
import Max.Hypotheses.Electrostatics.ComplexProjection
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-! # Finite gap values in the critical equations

The normalized solutions form a compact set disjoint from each zero gap.
A cofinite projection would give arbitrarily small gaps before normalization,
and normalization can only shrink them.
-/

namespace Max.Hypotheses.Electrostatics.ProfileCritical

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open MvPolynomial Filter Topology

private def normalized (b : ι → V) (A : ι → ℝ) : Set (ℝ × (ι → ℂ)) :=
  {z | 0 ≤ z.1 ∧ z.1 + ‖z.2‖ = 1 ∧ System b A z.1 z.2}

private theorem compact (b : ι → V) (A : ι → ℝ) : IsCompact (normalized b A) := by
  apply (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod
    (isCompact_closedBall (0 : ι → ℂ) 1)).of_isClosed_subset
  · unfold normalized
    simp only [Set.setOf_and, system_iff, Set.setOf_forall, gap, row]
    repeat' first
      | apply IsClosed.inter
      | (apply isClosed_iInter; intro i)
      | (apply isClosed_eq <;> fun_prop)
      | (apply isClosed_le <;> fun_prop)
  · rintro ⟨s, v⟩ ⟨hs, hn, _⟩
    change s + ‖v‖ = 1 at hn
    exact ⟨⟨hs, by linarith [norm_nonneg v]⟩, by
      simpa using (show ‖v‖ ≤ 1 by change 0 ≤ s at hs; linarith)⟩

private theorem scale_row (b : ι → V) (s : ℝ) (v : ι → ℂ) (i : ι) :
    row b ((s : ℂ) • v) i = s * row b v i := by
  simp only [row, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem scale_gap (b : ι → V) (s : ℝ) (v : ι → ℂ) (i : ι) :
    gap b s ((s : ℂ) • v) i = s * gap b 1 v i := by
  rw [gap, gap, scale_row, Complex.ofReal_one]
  ring

variable {b : ι → V} {A : ι → ℝ}

private theorem scale_system {v : ι → ℂ} (h : System b A 1 v) (s : ℝ) :
    System b A s ((s : ℂ) • v) := by
  constructor
  · calc
      _ = (s : ℂ)^2 * ∑ i, v i * row b v i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [scale_row, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by simp [h.quad]
  · intro i j
    simp only [scale_gap, Pi.smul_apply, smul_eq_mul]
    linear_combination (s : ℂ)^7 * h.ratio i j

private def linear (b : ι → V) (i : ι) : MvPolynomial ι ℂ :=
  ∑ j, C (inner ℝ (b i) (b j) : ℂ) * X j

private def equations (b : ι → V) (A : ι → ℝ) : Set (MvPolynomial ι ℂ) :=
  {(∑ i, X i * linear b i) - 1} ∪ Set.range fun e : ι × ι =>
    X e.1 ^ 2 * (1 - linear b e.1) ^ 5 * C (A e.2 : ℂ) ^ 2 -
    X e.2 ^ 2 * (1 - linear b e.2) ^ 5 * C (A e.1 : ℂ) ^ 2

private theorem equations_iff (v : ι → ℂ) :
    (∀ f ∈ equations b A, eval v f = 0) ↔ System b A 1 v := by
  simp only [equations, linear, Set.mem_union, or_imp, forall_and, Set.forall_mem_range,
    Set.mem_singleton_iff, forall_eq, map_sub, map_mul, map_one, map_pow, map_sum,
    eval_X, eval_C, sub_eq_zero, Prod.forall, system_iff, gap, row,
    Complex.ofReal_one, one_pow]

theorem finite_gaps (li : LinearIndependent ℝ b) (inside : ∀ i, ‖b i‖ < 1)
    (nz : ∀ i, A i ≠ 0) (j : ι) :
    {g | ∃ v, System b A 1 v ∧ gap b 1 v j = g}.Finite := by
  suffices (ComplexProjection.values (equations b A) 1 (1 - linear b j)).Finite by
    apply this.subset
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, (equations_iff v).mpr hv, by simp, by simp [linear, gap, row]⟩
  by_contra inf
  let f (z : ℝ × (ι → ℂ)) := gap b z.1 z.2 j
  have hc := ((compact b A).image (f := f) (by unfold f gap row; fun_prop)).isClosed
  have avoid : (0 : ℂ) ∉ f '' normalized b A := by
    rintro ⟨⟨s, v⟩, ⟨hs, he, sys⟩, hz⟩
    exact no_boundary li inside nz sys hs he j hz
  obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl 0 avoid
  let r (n : ℕ) := (n : ℂ)⁻¹
  have inj : Function.Injective r := inv_injective.comp Nat.cast_injective
  have ev : ∀ᶠ n in atTop, r n ∈ ComplexProjection.values (equations b A) 1 (1 - linear b j) :=
    (inj.tendsto_cofinite.mono_left atTop_le_cofinite)
      (mem_cofinite.mpr (ComplexProjection.cofinite inf))
  have lim : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  obtain ⟨n, ⟨v, hv, _, he⟩, small⟩ := (ev.and (lim.eventually (Metric.ball_mem_nhds _ hε))).exists
  have eq : gap b 1 v j = r n := by simpa [linear, gap, row] using he
  let s := 1 / (1 + ‖v‖)
  have hs : 0 < s := by unfold s; positivity
  have hn : s + ‖(s : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      ← mul_one_add]
    exact div_mul_cancel₀ _ (by positivity)
  apply ball (a := f (s, (s : ℂ) • v)) _ ⟨_, ⟨hs.le, hn,
    scale_system ((equations_iff v).mp hv) s⟩, rfl⟩
  simp only [Metric.mem_ball, dist_zero_right, f, scale_gap, eq, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs] at small ⊢
  have le : s ≤ 1 := by linarith [norm_nonneg ((s : ℂ) • v)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) le) small

end
end Max.Hypotheses.Electrostatics.ProfileCritical
