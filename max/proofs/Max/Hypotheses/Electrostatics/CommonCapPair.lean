import Max.Hypotheses.Electrostatics.CommonCapLocalization

/-! # Coupled positive moment functionals on a common interval -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset

open JetControl
open scoped RealInnerProductSpace

/-- Positivity is tested on the full support interval. Either functional can vanish. -/
structure Completed (μ ν : ℝ[X] →ₗ[ℝ] ℝ) (r b : ℝ) (D : ℕ) : Prop where
  outer : ∀ p : ℝ[X], (∀ x ∈ Set.Icc (-1:ℝ) b, 0 ≤ p.eval x) → 0 ≤ μ p
  inner : ∀ p : ℝ[X], (∀ x ∈ Set.Icc (-1:ℝ) b, 0 ≤ p.eval x) → 0 ≤ ν p
  mass : μ 1 + ν 1 = 1
  rows : ∀ d : ℕ, 0 < d → d ≤ D → μ (normalized d) + r^d * ν (normalized d) = 0

variable {μ ν : ℝ[X] →ₗ[ℝ] ℝ} {r b c : ℝ} {D : ℕ}

theorem Completed.enlarge (pair : Completed μ ν r b D) (bc : b ≤ c) :
    Completed μ ν r c D where
  outer p hp := pair.outer p fun x hx => hp x ⟨hx.1, hx.2.trans bc⟩
  inner p hp := pair.inner p fun x hx => hp x ⟨hx.1, hx.2.trans bc⟩
  mass := pair.mass
  rows := pair.rows

/-- Damping is relative to the combined mass, including degree zero. -/
theorem Completed.damped (pair : Completed μ ν r b D) (hr : 0 ≤ r) (hb : b ≤ 1)
    (d : ℕ) (hd : d ≤ D) : |μ (normalized d)| ≤ r^d := by
  have mo := pair.outer 1 (by simp)
  have mi := pair.inner 1 (by simp)
  cases d with
  | zero =>
    rw [normalized_zero, pow_zero, abs_of_nonneg mo]
    linarith [pair.mass]
  | succ d =>
    have bd (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) b) :=
      abs_le.mp (normalized_le (d+1) ⟨hx.1, hx.2.trans hb⟩)
    have plus := pair.inner (1 + normalized (d+1)) (fun x hx => by
      rw [eval_add, eval_one]; linarith [(bd x hx).1])
    have minus := pair.inner (1 - normalized (d+1)) (fun x hx => by
      rw [eval_sub, eval_one]; exact sub_nonneg.mpr (bd x hx).2)
    rw [map_add] at plus
    rw [map_sub] at minus
    rw [eq_neg_of_add_eq_zero_left (pair.rows _ (Nat.succ_pos d) hd),
      abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hr _)]
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr (by constructor <;> linarith [pair.mass]))

/-- A single outer measure must realize both localized tests. -/
theorem Completed.energy (pair : Completed μ ν r b D) {A L : ℝ[X]} {s : ℝ}
    (budget : A.natDegree + L.natDegree ≤ D)
    (pos : ∀ t ∈ Set.Icc (-1:ℝ) b, 0 ≤ L.eval t)
    (small : ∀ t ∈ Set.Icc (-1:ℝ) b, A.eval t ≤ s) :
    mean (A^2) ≤ s^2 + mean ((A - L * density μ D)^2) := by
  apply localized_energy budget
  have h := pair.outer (s • L - A*L) (fun x hx => by
    rw [eval_sub, eval_smul, smul_eq_mul, eval_mul, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (small x hx)) (pos x hx))
  rwa [map_sub, map_smul, smul_eq_mul, sub_nonneg] at h

section Measures
open MeasureTheory

def intervalMoments (σ : Measure ℝ) [IsFiniteMeasure σ]
    (supp : ∀ᵐ x ∂σ, x ∈ Set.Icc (-1:ℝ) b) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂σ
  map_add' p q := by
    have ht (f : ℝ[X]) : Integrable (fun x => f.eval x) σ := by
      have h : IntegrableOn (fun x => f.eval x) (Set.Icc (-1:ℝ) b) σ :=
        f.continuous.integrableOn_Icc
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem supp] at h
    simp only [eval_add, integral_add (ht p) (ht q)]
  map_smul' c p := by simp only [eval_smul, integral_smul, RingHom.id_apply]

private theorem moments_pos (σ : Measure ℝ) [IsFiniteMeasure σ]
    (supp : ∀ᵐ x ∂σ, x ∈ Set.Icc (-1:ℝ) b)
    (p : ℝ[X]) (hp : ∀ x ∈ Set.Icc (-1:ℝ) b, 0 ≤ p.eval x) :
    0 ≤ intervalMoments σ supp p :=
  integral_nonneg_of_ae (supp.mono hp)

theorem completed_of_measures {σ τ : Measure ℝ} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (outer : ∀ᵐ x ∂σ, x ∈ Set.Icc (-1:ℝ) b)
    (inner : ∀ᵐ x ∂τ, x ∈ Set.Icc (-1:ℝ) b)
    (mass : σ.real Set.univ + τ.real Set.univ = 1)
    (rows : ∀ d : ℕ, 0 < d → d ≤ D →
      (∫ x, (normalized d).eval x ∂σ) + r^d * (∫ x, (normalized d).eval x ∂τ) = 0) :
    Completed (intervalMoments σ outer) (intervalMoments τ inner) r b D where
  outer := moments_pos σ outer
  inner := moments_pos τ inner
  mass := by simpa [intervalMoments, integral_const] using mass
  rows := rows

end Measures

private theorem projection_pos_on {ι : Type*} [Fintype ι] {x : ι → UnitNode Ambient} {w : ι → ℝ}
    (a : UnitNode Ambient) (hw : ∀ i, 0 ≤ w i)
    (cap : ∀ i, 0 < w i → ⟪a.val,(x i).val⟫ ≤ b)
    (p : ℝ[X]) (hp : ∀ t ∈ Set.Icc (-1:ℝ) b, 0 ≤ p.eval t) : 0 ≤ projection a x w p := by
  rw [projection_apply]
  refine sum_nonneg fun i _ => ?_
  rcases (hw i).eq_or_lt with zero | hi
  · simp [← zero]
  have ht : |⟪a.val,(x i).val⟫| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by rw [a.property, (x i).property, one_mul])
  exact mul_nonneg hi.le (hp _ ⟨(abs_le.mp ht).1, cap i hi⟩)

theorem completed_of_projection {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient} {w : κ → ℝ} {v : ι → ℝ}
    (mom : TwoRadius x y w v r D) (a : UnitNode Ambient)
    (outer : ∀ i, 0 < w i → ⟪a.val,(x i).val⟫ ≤ b)
    (inner : ∀ i, 0 < v i → ⟪a.val,(y i).val⟫ ≤ b) :
    Completed (projection a x w) (projection a y v) r b D where
  outer := projection_pos_on a mom.outer outer
  inner := projection_pos_on a mom.inner inner
  mass := by simpa [projection_apply] using mom.mass
  rows := by
    rintro (_ | d) lo hi
    · omega
    exact mom.balance d hi _ (layer_of_eigen a (normalized_spec _).1)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
