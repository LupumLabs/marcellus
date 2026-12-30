import Max.Hypotheses.Electrostatics.KernelLatitudeAdjoint
import Max.Hypotheses.Electrostatics.KernelLegendrePoisson

/-! # A polynomial density for a gap in Legendre moments

Monic height harmonics are orthogonal on the interval. Dividing each
moment by the squared norm of its monic polynomial gives the coefficients
of a density for normalized interval measure.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Latitude Latitude.Circle.Legendre

/-- A nonzero polynomial has strictly positive squared interval norm. -/
theorem square_pos {p : ℝ[X]} (hp : p ≠ 0) :
    0 < ∫ a in (-1:ℝ)..1, (p*p).eval a := by
  obtain ⟨x, hx, ne⟩ := exists_nonzero_product (W := fun _ => 1)
    continuousOn_const ⟨0, by norm_num, one_ne_zero⟩ hp
  rw [mul_one] at ne
  refine intervalIntegral.integral_pos (by norm_num) (p*p).continuousOn
    (fun a _ => ?_) ⟨x, Set.Ioo_subset_Icc_self hx, ?_⟩
  · rw [eval_mul]
    exact mul_self_nonneg _
  · rw [eval_mul, ← sq]
    exact sq_pos_of_ne_zero ne

/-- Monic Legendre polynomials with orthogonality against every lower degree. -/
theorem exists_monic (d : ℕ) :
    ∃ p : ℝ[X], p.natDegree = d ∧ p.Monic ∧ Eigen d p ∧
      ∀ q : ℝ[X], q.natDegree < d → (∫ a in (-1:ℝ)..1, (q*p).eval a) = 0 := by
  cases d with
  | zero => exact ⟨1, by simp, monic_one, by simp [Eigen, flux], fun q h => by omega⟩
  | succ n =>
    let V := EuclideanSpace ℝ (Fin 3)
    have dim : Module.finrank ℝ V = 3 := by simp [V]
    let a : UnitNode V := ⟨EuclideanSpace.single 2 1, by simp [V]⟩
    obtain ⟨p, dp, lead, layer, avg⟩ := exists_monic_layer dim a n
    refine ⟨p, dp.antisymm (le_natDegree_of_ne_zero (lead ▸ one_ne_zero)),
      monic_of_natDegree_le_of_coeff_eq_one _ dp lead, eigen_of_layer dim a n p layer, ?_⟩
    intro q dq
    simp only [eval_mul]
    refine moments_ext dim a (F := integralMoment _ p.continuousOn) (G := 0)
      (N := n) ?_ ?_ q (Nat.le_of_lt_succ dq)
    · simpa [integralMoment] using avg
    · intro k hk r _ hr _
      change (∫ t in (-1:ℝ)..1, r.eval t * p.eval t) = 0
      simp_rw [mul_comm _ (p.eval _), ← eval_mul]
      rw [Circle.height_integral dim a]
      simp only [eval_mul]
      exact mul_eq_zero_of_right _ (layer.2 _ (mono hk hr.1))

def pair (p : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ :=
  (2:ℝ)⁻¹ • integralMoment _ p.continuousOn

theorem pair_apply (p q : ℝ[X]) :
    pair p q = (∫ a in (-1:ℝ)..1, (q*p).eval a) / 2 := by
  simp [pair, integralMoment, div_eq_inv_mul]

private theorem pair_comm (p q : ℝ[X]) : pair p q = pair q p := by
  rw [pair_apply, pair_apply, mul_comm q p]

/-- Monic basis used to reconstruct each measured mode. -/
def basis (d : ℕ) := (exists_monic d).choose

theorem basis_spec (d : ℕ) :
    (basis d).natDegree = d ∧ (basis d).Monic ∧ Eigen d (basis d) ∧
      ∀ q : ℝ[X], q.natDegree < d → (∫ a in (-1:ℝ)..1, (q*basis d).eval a) = 0 :=
  (exists_monic d).choose_spec

def mode (L : ℝ[X] →ₗ[ℝ] ℝ) (d : ℕ) : ℝ[X] :=
  (L (basis d) / pair (basis d) (basis d)) • basis d

/-- Signed density relative to the uniform probability, truncated at degree m. -/
def density (L : ℝ[X] →ₗ[ℝ] ℝ) (m : ℕ) := ∑ d ∈ Finset.range (m+1), mode L d

theorem density_degree (L : ℝ[X] →ₗ[ℝ] ℝ) (m : ℕ) : (density L m).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => (natDegree_smul_le _ _).trans ?_
  rw [(basis_spec d).1]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hd)

theorem density_exact (L : ℝ[X] →ₗ[ℝ] ℝ) (D : ℕ) (g : ℝ[X]) (dg : g.natDegree ≤ D) :
    L g = (∫ a in (-1:ℝ)..1, (g*density L D).eval a) / 2 := by
  have lead (d : ℕ) : (basis d).coeff d = 1 := by
    simpa only [(basis_spec d).1] using (basis_spec d).2.1.coeff_natDegree
  have first : basis 0 = 1 := by
    rw [eq_C_of_natDegree_eq_zero (basis_spec 0).1, lead, map_one]
  have ortho (i j : ℕ) (lt : i < j) : pair (basis j) (basis i) = 0 := by
    rw [pair_apply, (basis_spec j).2.2.2 _ (by rwa [(basis_spec i).1]), zero_div]
  have row (d : ℕ) (hd : d ≤ D) : L (basis d) = pair (density L D) (basis d) := by
    have nonzero : pair (basis d) (basis d) ≠ 0 := by
      rw [pair_apply]
      exact (div_pos (square_pos (basis_spec d).2.1.ne_zero) (by norm_num)).ne'
    rw [pair_comm, density, map_sum, Finset.sum_eq_single_of_mem d
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))]
    · simp only [mode, map_smul, smul_eq_mul, div_mul_cancel₀ _ nonzero]
    · intro i _ ne
      have zero : pair (basis d) (basis i) = 0 := by
        rcases lt_or_gt_of_ne ne with lt | lt
        · exact ortho i d lt
        · rw [pair_comm, ortho d i lt]
      simp only [mode, map_smul, zero, smul_zero]
  have all : ∀ g : ℝ[X], g.natDegree ≤ D → L g = pair (density L D) g :=
    monic_ext (fun n => basis (n+1)) (fun n => ⟨(basis_spec _).1.le, lead _⟩)
      (by simpa only [first] using row 0 (Nat.zero_le D)) (fun n hn => row (n+1) hn)
  exact (all g dg).trans (pair_apply _ _)

/-- A gap above degree `m` gives a signed polynomial density of degree at
most `m` for every test through degree `D`. Mass one forces it to be nonzero. -/
theorem exists_density {m D : ℕ} (hm : m ≤ D) (L : ℝ[X] →ₗ[ℝ] ℝ) (mass : L 1 = 1)
    (gap : ∀ d : ℕ, m < d → d ≤ D → ∀ p : ℝ[X], p.natDegree ≤ d → Eigen d p → L p = 0) :
    ∃ W : ℝ[X], W ≠ 0 ∧ W.natDegree ≤ m ∧
      ∀ g : ℝ[X], g.natDegree ≤ D → L g = (∫ a in (-1:ℝ)..1, (g*W).eval a) / 2 := by
  have expand : density L m = density L D := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) ?_
    intro d hd lo
    simp only [Finset.mem_range] at hd lo
    simp only [mode, gap d (by omega) (by omega) _ (basis_spec d).1.le
      (basis_spec d).2.2.1, zero_div, zero_smul]
  refine ⟨density L m, ?_, density_degree L m, fun g dg => ?_⟩
  · intro zero
    have h := density_exact L m 1 (by simp)
    simp [zero, mass] at h
  · rw [expand, ← density_exact L D g dg]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
