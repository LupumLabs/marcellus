import Max.Hypotheses.Electrostatics.KernelJetsSymmetryOctic
import Max.Hypotheses.Electrostatics.KernelJetsThreshold

/-! # Strict separation at a specified radius

The same harmonic coefficients serve on both shells. Only their radial
multipliers change. No partial sum needs a sign.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

open JetControl Cubic Finset
set_option autoImplicit false
noncomputable section

/-- Invariant nonconstant modes through degree eight, grouped by degree. -/
structure OcticProfile where
  z₂ : ℝ
  z₄ : ℝ
  horizontal : ℝ
  z₆ : ℝ
  sixFour : ℝ
  z₈ : ℝ
  eightFour : ℝ
  eightEight : ℝ

namespace OcticProfile

/-- Squared shell radius, squared height, and the horizontal harmonic R. -/
def value (c : OcticProfile) (p t a : ℝ) : ℝ :=
  p * (c.z₂ * P₂ t) + p^2 * symFour c.z₄ c.horizontal t a +
    p^3 * symSix c.z₆ c.sixFour t a + p^4 * symEight c.z₈ c.eightFour c.eightEight t a

def Separates (c : OcticProfile) (q s : ℝ) : Prop :=
  ∀ {t a : ℝ}, 0 ≤ t → t ≤ 1 → -(1-t)^2 ≤ a → a ≤ (1-t)^2 →
    (a = (1-t)^2 ∨ t ≤ s → 0 < c.value 1 t a) ∧
    (t = 1 ∨ t ≤ s → 0 < c.value q t a)

theorem symTwo_layer (a : ℝ) :
    Band.Layer 1 (fun u : Ambient => a * P₂ (u 2 ^ 2)) := by
  let pole : UnitNode Ambient := ⟨EuclideanSpace.single 2 1, by simp⟩
  simpa [pole, EuclideanSpace.inner_single_left, Pi.smul_def] using (P₂_layer pole).smul a

theorem symEight_layer (e f g : ℝ) :
    Band.Layer 7 (fun u : Ambient => symEight e f g (u 2 ^ 2) (R u)) := by
  simpa only [symEight, mul_assoc, Pi.add_def, Pi.smul_def, smul_eq_mul, octicZonal,
    octicFour, octicEight] using
      ((octicZonal_layer.smul e).add (octicFour_layer.smul f)).add (octicEight_layer.smul g)

def test (c : OcticProfile) (p : ℝ) (u : Ambient) := c.value p (u 2 ^ 2) (R u)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient}
  {w : κ → ℝ} {v : ι → ℝ} {r s : ℝ} {D n : ℕ} {F : Ambient → ℝ} {c : OcticProfile}

theorem balance (c : OcticProfile) (mom : TwoRadius x y w v r D) (budget : 8 ≤ D) :
    evaluate x w (c.test 1) + evaluate y v (c.test (r^2)) = 0 := by
  have h₂ := mom.balance 1 (by omega) _ (symTwo_layer c.z₂)
  have h₄ := mom.balance 3 (by omega) _ (symFour_layer c.z₄ c.horizontal)
  have h₆ := mom.balance 5 (by omega) _ (symSix_layer c.z₆ c.sixFour)
  have h₈ := mom.balance 7 (by omega) _ (symEight_layer c.z₈ c.eightFour c.eightEight)
  simp only [test, value, one_pow, one_mul, evaluate, mul_add, sum_add_distrib,
    ← pow_mul, mul_sum, mul_left_comm (v _) (r^_)] at h₂ h₄ h₆ h₈ ⊢
  linarith only [h₂,h₄,h₆,h₈]

/-- Strict positivity is needed only on active sites. Either shell may be empty. -/
private theorem shell {g : Ambient → ℝ} (hw : ∀ i, 0 ≤ w i)
    (pos : ∀ i, 0 < w i → 0 < g (x i).val) :
    0 ≤ evaluate x w g ∧ (evaluate x w g = 0 → ∑ i, w i = 0) := by
  have sign (i : κ) (_ : i ∈ univ) : 0 ≤ w i * g (x i).val := by
    rcases (hw i).eq_or_lt with h | h
    · simp [← h]
    · exact (mul_pos h (pos i h)).le
  refine ⟨sum_nonneg sign, fun hz => sum_eq_zero fun i hi => ?_⟩
  exact (hw i).antisymm' (le_of_not_gt fun h =>
    (mul_pos h (pos i h)).ne' ((sum_eq_zero_iff_of_nonneg sign).mp hz i hi))

theorem Separates.exclude (sep : c.Separates (r^2) s)
    (mom : TwoRadius x y w v r D) (budget : 8 ≤ D)
    (outer : ∀ i, 0 < w i → xy (x i).val = 0 ∨ (x i).val 2 ^ 2 ≤ s)
    (inner : ∀ i, 0 < v i → (y i).val 2 ^ 2 = 1 ∨ (y i).val 2 ^ 2 ≤ s) : False := by
  have signs (u : UnitNode Ambient) :=
    sep (sq_nonneg (u.val 2)) (by linarith [sphere_eq u, sq_nonneg (u.val 0), sq_nonneg (u.val 1)])
      (horizontal_bounds u).1 (horizontal_bounds u).2
  obtain ⟨ho,zo⟩ := shell (x := x) (g := c.test 1) mom.outer fun i hi =>
    (signs (x i)).1 ((outer i hi).imp_left fun mer => by
      change (x i).val 0 * (x i).val 1 = 0 at mer
      rcases mul_eq_zero.mp mer with h | h <;> simp [R, h])
  obtain ⟨hi,zi⟩ := shell (x := y) (g := c.test (r^2)) mom.inner fun i h =>
    (signs (y i)).2 (inner i h)
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg ho hi).mp (c.balance mom budget)
  linarith only [zo a, zi b, mom.mass]

/-- The extra factor has arbitrary degree and zero multiplicities. -/
theorem Separates.detect (sep : c.Separates (r^2) s)
    (mom : TwoRadius x y w v r D) (budget : 8 ≤ D)
    (hF : F ∈ space Ambient n) (strip : ∀ u : UnitNode Ambient, F u.val = 0 → u.val 2 ^ 2 ≤ s)
    (outer : ∀ i, 0 < w i → (xy * F) (x i).val = 0) :
    ∃ i, 0 < v i ∧ firstJet y (2+n) (restrict (mul_mem xy_mem hF)) i ≠ 0 := by
  by_contra! hj
  exact sep.exclude mom budget
    (fun i hi => (mul_eq_zero.mp (outer i hi)).imp_right (strip _))
    (fun i hi => (singular_site hF i (hj i hi)).imp_right (strip _))

end OcticProfile
end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
