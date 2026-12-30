import Max.Hypotheses.Electrostatics.PolarInterpolation
import Max.Hypotheses.Electrostatics.PolarResidualSupport
import Max.Hypotheses.Electrostatics.PolarSpacing

/-! # Small values of the reconstructed density on Gaussian nodes -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Finset Polynomial JetControl
open scoped RealInnerProductSpace

variable {N m q D : ℕ} {δ R b : ℝ} {L : ℝ[X] →ₗ[ℝ] ℝ}

/-- Strict because equality counts as small. Scale with the physical mass,
so neither the moments nor their error bounds need renormalization. -/
def DensityPrecision (N m q : ℕ) (mass δ : ℝ) : Prop :=
  ((2*m).choose m : ℝ) * (32 * (N:ℝ)^2)^m * δ <
    (m.factorial : ℝ)^2 * mass * ((q:ℝ)^2)^m

private theorem sample_spacing {z : ℕ → ℝ} (hq : 0 < q)
    (nodes : ∀ i ≤ m*q, z i ∈ (legendre N).roots.toFinset)
    (inc : ∀ i j, i < j → j ≤ m*q → z i < z j)
    (i j : ℕ) (lt : i < j) (hj : j ≤ m) :
    ((j-i:ℕ):ℝ)^2 ≤ 16 * (N:ℝ)^2 / (q:ℝ)^2 * (z (j*q) - z (i*q)) := by
  have hi := Nat.mul_lt_mul_of_pos_right lt hq
  have top := Nat.mul_le_mul_right q hj
  have h := legendre_spacing (k := j*q-i*q) (x := fun r => z (i*q+r))
    (fun r hr => nodes _ (by omega)) (fun r s rs hs => inc _ _ (by omega) (by omega))
  rw [Nat.add_sub_of_le hi.le, Nat.add_zero, ← Nat.sub_mul, Nat.cast_mul, mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact h

/-- If more than m q nodes are small, every q-th one gives m+1 samples.
Their interpolant cannot carry the constant moment under the strict budget. -/
theorem small_count (hq : 0 < q) (precision : DensityPrecision N m q (L 1) δ) :
    ((legendre N).roots.toFinset.filter fun a => |(density L m).eval a| ≤ δ).card ≤ m*q := by
  by_contra! many
  let s := (legendre N).roots.toFinset.filter fun a => |(density L m).eval a| ≤ δ
  change m*q < s.card at many
  let e := s.orderEmbOfFin rfl
  let z (i : ℕ) := if h : i < s.card then e ⟨i, h⟩ else 0
  have mem (i : ℕ) (hi : i ≤ m*q) : z i ∈ s := by
    rw [show z i = e ⟨i, hi.trans_lt many⟩ from dif_pos _]
    exact orderEmbOfFin_mem s rfl _
  have inc (i j : ℕ) (lt : i < j) (hj : j ≤ m*q) : z i < z j := by
    simp only [z, dif_pos (lt.trans (hj.trans_lt many)), dif_pos (hj.trans_lt many)]
    exact e.strictMono lt
  have nodes (i : ℕ) (hi : i ≤ m*q) := (mem_filter.mp (mem i hi)).1
  have sep := sample_spacing hq nodes inc
  obtain ⟨_, _, _, _, _, interior, _⟩ := (exists_legendre_quadrature N).choose_spec
  let A := 16 * (N:ℝ)^2 / (q:ℝ)^2
  let M := ((2*m).choose m : ℝ) * (2*A)^m * δ
  have bound : mean ((m.factorial : ℝ)^2 • density L m) ≤ mean (C M) := by
    apply mean_mono
    intro t ht
    rw [eval_smul, smul_eq_mul, eval_C]
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
      (interpolate_bound (x := fun i => z (i*q)) (density_degree L m) (by unfold A; positivity)
        sep ?_ ?_ (abs_le.mpr ht))
    · exact fun i hi => abs_le.mpr (Set.Ioo_subset_Icc_self
        (interior _ (nodes _ (Nat.mul_le_mul_right q hi))))
    · exact fun i hi => (mem_filter.mp (mem _ (Nat.mul_le_mul_right q hi))).2
  have mass : mean (density L m) = L 1 := by
    rw [mean_apply, density_exact L m 1 (by simp), one_mul]
  have const : mean (C M) = M := by simp [mean_apply]; ring
  rw [map_smul, smul_eq_mul, mass, const] at bound
  have eq : M = ((2*m).choose m : ℝ) * (32 * (N:ℝ)^2)^m * δ / ((q:ℝ)^2)^m := by
    unfold M A
    rw [← mul_div_assoc, show (2:ℝ)*(16*(N:ℝ)^2) = 32*(N:ℝ)^2 by ring, div_pow]
    ring
  rw [eq, le_div_iff₀ (by positivity)] at bound
  exact precision.not_ge bound

theorem density_constant (mass : L 1 = 1) : density L 0 = 1 := by
  have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (density_degree L 0))
  rw [density_exact L 0 1 (by simp), one_mul, eq] at mass
  norm_num at mass
  rw [eq, show (density L 0).coeff 0 = 1 by linarith, map_one]

/-- The midpoint count no longer requires any evaluations of the signed density. -/
theorem resolved_edge (hm : m < D) (order : N = (D+m+1)/2) (hq : 0 < q)
    (budget : residual L m D ≤ R) (precision : DensityPrecision N m q (L 1) (2*R))
    (hb : b < 1) (square : ∀ f : ℝ[X], 0 ≤ L (f^2))
    (localize : ∀ f : ℝ[X], 0 ≤ L ((C b-X)*f^2)) :
    ((legendre N).roots.toFinset.filter fun a => b+(1-b)/2 < a).card ≤ max m 1 + m*q :=
  (measured_edge hm order budget hb square localize).trans
    (Nat.add_le_add_left (small_count hq precision) _)

/-- Inverting the midpoint costs a factor of two in the height deficit. -/
theorem buffered_support {ι : Type*} [Fintype ι] {x : ι → UnitNode Ambient} {w : ι → ℝ}
    (hm : m < D) (order : N = (D+m+1)/2) (hq : 0 < q)
    (rank : max m 1 + m*q + 1 ≤ N)
    (a : UnitNode Ambient) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (budget : residual (projection a x w) m D ≤ R) (precision : DensityPrecision N m q 1 (2*R)) :
    ∃ i, 0 < w i ∧ 2 * node N (max m 1 + m*q + 1) ⟨by omega, rank⟩ - 1 ≤ ⟪a.val, (x i).val⟫ := by
  obtain ⟨i, hi, cap⟩ := active_max a hw mass x
  refine ⟨i, hi, ?_⟩
  let b := ⟪a.val, (x i).val⟫
  have le : node N (max m 1 + m*q + 1) ⟨by omega, rank⟩ ≤ b+(1-b)/2 := by
    apply node_le
    rcases lt_or_ge b 1 with hb | hb
    · obtain ⟨square, localize⟩ := projection_positive a hw cap
      have unit : projection a x w 1 = 1 := by simpa [projection_apply] using mass
      rw [← unit] at precision
      exact Nat.lt_succ_of_le (resolved_edge hm order hq budget precision hb square localize)
    · obtain ⟨_, _, _, _, _, interior, _⟩ := (exists_legendre_quadrature N).choose_spec
      have empty : ((legendre N).roots.toFinset.filter fun t => b+(1-b)/2 < t) = ∅ :=
        filter_eq_empty_iff.mpr fun t ht => by linarith [(interior t ht).2]
      simp [empty]
  change _ ≤ b
  linarith

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
