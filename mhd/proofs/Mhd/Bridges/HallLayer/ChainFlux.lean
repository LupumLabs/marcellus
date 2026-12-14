import Mhd.Bridges.HallLayer.DensityFrame
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Flux functionals and the graph inverse in a registered mass frame. -/

noncomputable section

namespace Mhd.LayerCertificate.Moments.DensityFrame

open Finset Mhd.HallLayer.DualFlux
open Mhd.HallLayer.Resistance (Solution)

variable {N : ℕ} {ε : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (d : DensityFrame N ε E) {r : ℕ → ℝ}

private def cumulative (k : ℕ) : E →ₗ[ℂ] ℂ :=
  ε • ∑ i ∈ range k, d.density i

/-- Resistance-weighted offset minus the load accumulated up to the face. -/
def flux (r : ℕ → ℝ) (k : ℕ) : E →ₗ[ℂ] ℂ :=
  ((∑ i ∈ range N, r i)⁻¹ • ∑ i ∈ range N, r i • d.cumulative (i + 1)) - d.cumulative k

theorem closed (r : ℕ → ℝ) (z : E) : d.flux r N z = d.flux r 0 z := by
  simp [flux, cumulative, LinearMap.sum_apply, d.zero]

theorem balance (r : ℕ → ℝ) (z : E) (i : ℕ) :
    d.flux r i z - d.flux r (i + 1) z = ε • d.density i z := by
  simp [flux, cumulative, sum_range_succ, smul_add]

theorem projected_solution (hr : ∀ i < N, 0 < r i) (z : E) (π : ℂ →ₗ[ℝ] ℝ) :
    ∃ u, Solution N r (fun i ↦ ε * π (d.density i z)) u (fun i ↦ π (d.flux r i z)) := by
  let q (i : ℕ) := π (d.flux r i z)
  refine ⟨fun k ↦ ∑ i ∈ range k, r i * q (i + 1), ?_, by rw [d.closed], ?_, ?_⟩
  · by_cases hn : N = 0
    · rw [hn]
    have hpos : 0 < ∑ i ∈ range N, r i :=
      sum_pos (fun i hi ↦ hr i (mem_range.mp hi)) ⟨0, mem_range.mpr (Nat.pos_of_ne_zero hn)⟩
    simp only [q, flux, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_sub,
      map_smul, map_sum, smul_eq_mul, mul_sub, sum_sub_distrib, ← sum_mul, range_zero, sum_empty]
    rw [mul_inv_cancel_left₀ hpos.ne', sub_self, zero_mul, sub_self]
  · intro i _
    rw [← map_sub, d.balance, map_smul, smul_eq_mul]
  · intro i _
    simp [q, sum_range_succ]

variable [FiniteDimensional ℂ E]

def gram (N : ℕ) (w : ℕ → ℝ) (F : ℕ → E →ₗ[ℂ] ℂ) : E →ₗ[ℂ] E :=
  ∑ i ∈ range N, (w i : ℂ) • ((F i).adjoint ∘ₗ F i)

theorem gram_inner (w : ℕ → ℝ) (F : ℕ → E →ₗ[ℂ] ℂ) (z : E) :
    inner ℂ z (gram N w F z) = ((∑ i ∈ range N, w i * ‖F i z‖ ^ 2 : ℝ) : ℂ) := by
  simp only [gram, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_sum, inner_smul_right, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  rfl

def graphInverse (r : ℕ → ℝ) : E →ₗ[ℂ] E :=
  gram N r (fun i ↦ d.flux r (i + 1))

theorem graph_eq (hr : ∀ i < N, 0 < r i) (z : E) {u q v p : ℕ → ℝ}
    (hu : Solution N r (fun i ↦ ε * (d.density i z).re) u q)
    (hv : Solution N r (fun i ↦ ε * (d.density i z).im) v p) :
    (inner ℂ z (d.graphInverse r z)).re = work N ε (fun i ↦ (d.density i z).re) u +
      work N ε (fun i ↦ (d.density i z).im) v := by
  obtain ⟨x, hx⟩ := d.projected_solution hr z Complex.reLm
  obtain ⟨y, hy⟩ := d.projected_solution hr z Complex.imLm
  rw [work_eq hu hx, work_eq hv hy, graphInverse, gram_inner, Complex.ofReal_re]
  unfold work
  simp only [mul_comm _ (x _), mul_comm _ (y _)]
  erw [graph_pairing hx hx, graph_pairing hy hy, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply, mul_add]
  rfl

theorem gram_symmetric (w : ℕ → ℝ) (F : ℕ → E →ₗ[ℂ] ℂ) :
    (gram N w F).IsSymmetric :=
  LinearMap.isSymmetric_sum _ fun i _ ↦
    (F i).isSymmetric_adjoint_comp_self.smul (Complex.conj_ofReal _)

omit [FiniteDimensional ℂ E] in
theorem positive_of_strict {T : E →ₗ[ℂ] E} (symm : T.IsSymmetric)
    (strict : ∀ z, z ≠ 0 → 0 < (inner ℂ z (T z)).re) :
    T.IsPositive ∧ T.ker = ⊥ := by
  refine ⟨⟨symm, fun z ↦ ?_⟩, LinearMap.ker_eq_bot'.mpr fun z hz ↦ ?_⟩
  · rw [symm z z]
    by_cases h : z = 0
    · simp [h]
    exact (strict z h).le
  · by_contra h
    have he := strict z h
    simp [hz] at he

/-- A zero graph energy forces every outgoing flux to vanish. Periodicity
then fixes the first incoming flux and divergence fixes the density. -/
theorem graph_positive (hε : 0 < ε) (hr : ∀ i < N, 0 < r i) :
    (d.graphInverse r).IsPositive ∧ (d.graphInverse r).ker = ⊥ := by
  apply positive_of_strict (gram_symmetric r (fun i ↦ d.flux r (i + 1)))
  intro z hz
  rw [gram_inner, Complex.ofReal_re]
  have h (i : ℕ) (hi : i ∈ range N) : 0 ≤ r i * ‖d.flux r (i + 1) z‖ ^ 2 :=
    mul_nonneg (hr i (mem_range.mp hi)).le (sq_nonneg _)
  refine lt_of_le_of_ne (sum_nonneg h) fun he ↦ hz ?_
  have out (i : ℕ) (hi : i < N) : d.flux r (i + 1) z = 0 := by
    have hzero := (sum_eq_zero_iff_of_nonneg h).mp he.symm i (mem_range.mpr hi)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left (hr i hi).ne'))
  have zero (i : ℕ) (hi : i < N) : d.density i z = 0 := by
    have hin : d.flux r i z = 0 := by
      cases i with
      | zero =>
        simpa only [Nat.sub_add_cancel hi, d.closed] using out (N - 1) (by omega)
      | succ j => exact out j (by omega)
    have eq := d.balance r z i
    rw [out i hi, hin, sub_zero] at eq
    exact (smul_eq_zero.mp eq.symm).resolve_left hε.ne'
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← d.mass, sum_eq_zero (fun i hi ↦ by rw [zero i (mem_range.mp hi)]; simp), mul_zero]

end Mhd.LayerCertificate.Moments.DensityFrame
