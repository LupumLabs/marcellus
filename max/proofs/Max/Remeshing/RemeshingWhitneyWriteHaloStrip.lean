import Max.Remeshing.RemeshingWhitneyWriteHaloStripTransfer
import Max.Remeshing.RemeshingWriteHaloStripIncidence
import Max.Remeshing.RemeshingWhitneyWriteHaloStripPartition
import Max.Remeshing.RemeshingWriteHaloStripMetric
import Max.Remeshing.RemeshingWriteHalo

/-!
# Exact write radius of the connected Whitney strip family

The physical mass adjoint conserves every old-cell circulation and contracts the
native energy. A far-edge copy already fails the scalar dual-Gram test without
coarse reproduction or any restriction on reads. The meshes have varying polygons
and a fixed finite anisotropic material catalogue.
-/

namespace Max.RemeshingWhitneyWriteHaloStrip

open LinearMap (BilinForm)
open RemeshingWriteHalo (NestedMass EnergyNonincreasing riesz riesz_apply)

noncomputable section
set_option autoImplicit false

variable {n : ℕ}

theorem nested (n : ℕ) : NestedMass (coarseMass n) (fineMass n) (inject n) :=
  ⟨coarse_metric n, fine_metric n, inject_isometry⟩

theorem electric_contractive (n : ℕ) : EnergyNonincreasing (coarseMass n) (fineMass n) (project n) :=
  (nested n).energy_nonincreasing mass_adjoint

theorem project_inject (c : Coarse n) : project n (inject n c) = c :=
  LinearMap.congr_fun ((nested n).leftInverse mass_adjoint) c

/-- Exact physical Schur form on both full native detail modes. -/
theorem normal_pair (a b c d : ℝ) :
    fineMass n (normal n a b) (normal n c d) =
      (17*a*c + 13*(a*d+b*c) + 38*b*d)/18 := by
  change fineMass n (detail n a b - inject n _) (normal n c d) = _
  rw [BilinForm.sub_left, normal_orthogonal, sub_zero]
  change fineMass n (detail n a b) (detail n c d - inject n _) = _
  rw [map_sub, detail_pair, (fine_metric n).symm.eq (detail n a b) (inject n _), mixed_detail,
    ← coarse_mass_p, BilinForm.smul_left, p_energy]
  ring

private theorem residual_eq (x : Fine n) :
    x - inject n (project n x) = normal n (eta₁ n x) (eta₂ n x) :=
  sub_eq_iff_eq_add.mpr ((project_decomposition x).trans (add_comm _ _))

theorem electric_defect (x : Fine n) :
    fineMass n x x - coarseMass n (project n x) (project n x) =
      (17/18)*(eta₁ n x + (13/17)*eta₂ n x)^2 + (53/34)*(eta₂ n x)^2 := by
  rw [(nested n).pairing_split mass_adjoint x x, residual_eq, normal_pair]
  ring

theorem global_contractive (x : Fine n) (b : FineCell n → ℝ) :
    coarseMass n (project n x) (project n x) + coarseFluxEnergy (fluxSum n b) ≤
      fineMass n x x + fineFluxEnergy b := by
  have h := magnetic_defect b
  linarith only [electric_contractive n x, h, sq_nonneg (b (.inr true) - b (.inr false))]

theorem gain_one_attained (n : ℕ) :
    0 < fineMass n (inject n (p n)) (inject n (p n)) ∧
    coarseMass n (project n (inject n (p n))) (project n (inject n (p n))) =
      fineMass n (inject n (p n)) (inject n (p n)) := by
  rw [inject_isometry, project_inject, p_energy]
  norm_num

theorem project_common (x : Fine n) (e : Common n) :
    project n x (.inl e) = x (.inl e) + beta n x * p n (.inl e) := rfl

/-- Five fine inputs determine the common correction to all changed rows. -/
theorem beta_source (x : Fine n) : beta n x =
    (2/3)*(x (.inr 0) - (x (.inl (.leftSpoke true)) + x (.inl (.leftSpoke false)))/2) +
      (1/3)*((x (.inr 1) + x (.inr 2))/2) := by
  simp [beta, eta₁, eta₂]
  ring

theorem normal_far (a b : ℝ) :
    normal n a b (.inl (far n)) = -((2/3)*a + (1/3)*b) * p n (.inl (far n)) := by
  simp [normal, detail, inject]
  ring

/-- A one-vector orthogonal refusal witness, with its physical cost and observed coefficient. -/
theorem far_witness (n : ℕ) :
    (∀ c, fineMass n (inject n c) (normal n 1 1) = 0) ∧
    fineMass n (normal n 1 1) (normal n 1 1) = 9/2 ∧
    normal n 1 1 (.inl (far n)) = -p n (.inl (far n)) := by
  refine ⟨normal_orthogonal 1 1, ?_, ?_⟩
  · rw [normal_pair]
    norm_num
  · rw [normal_far]
    ring

def coarseFar (n : ℕ) : Module.Dual ℝ (Coarse n) := LinearMap.proj (.inl (far n))
def fineFar (n : ℕ) : Module.Dual ℝ (Fine n) := LinearMap.proj (.inl (far n))

theorem far_not_copied (R : Fine n → Coarse n)
    (bound : EnergyNonincreasing (coarseMass n) (fineMass n) R) :
    ¬ ∀ x : Fine n, R x (.inl (far n)) = x (.inl (far n)) := by
  have compatible : (fineFar n).comp (inject n) = coarseFar n := rfl
  apply (nested n).not_copies_of_orthogonal compatible (normal_orthogonal (n := n) 1 1) _ bound
  change normal n 1 1 (.inl (far n)) ≠ 0
  rw [(far_witness n).2.2]
  exact neg_ne_zero.mpr (p_far_ne n)

/-- `S⁻¹ αᵀ = (42/53,-6/53)` in the global detail basis. The minus sign in the
edge residual is included in the coefficients of this Riesz correction. -/
private def rowCorrection (n : ℕ) : Fine n :=
  normal n ((-42/53)*p n (.inl (far n))) ((6/53)*p n (.inl (far n)))

private theorem rowCorrection_apply (x : Fine n) :
    fineMass n (rowCorrection n) x = -(p n (.inl (far n))) * beta n x := by
  conv_lhs => rw [project_decomposition x]
  rw [map_add, (fine_metric n).symm.eq (rowCorrection n) (inject n _), rowCorrection,
    normal_orthogonal, zero_add, normal_pair, beta_eq]
  ring

private theorem rowCorrection_energy (n : ℕ) :
    fineMass n (rowCorrection n) (rowCorrection n) = 13 / (1696 * 4^n) := by
  rw [rowCorrection, normal_pair]
  calc
    _ = (26/53)*p n (.inl (far n))^2 := by ring
    _ = 13 / (1696 * 4^n) := by
      rw [p_far, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num [div_pow]
      ring

/-- The actual diagonal dual Gram difference. Each Riesz representative uses the full
native physical mass on its own mesh. -/
theorem far_copy_gap (n : ℕ) :
    let a := riesz (coarse_metric n) (coarseFar n)
    let b := riesz (fine_metric n) (fineFar n)
    fineMass n b b - coarseMass n a a = 13 / (1696 * 4^n) := by
  let a := riesz (coarse_metric n) (coarseFar n)
  let b := riesz (fine_metric n) (fineFar n)
  let v := inject n a + rowCorrection n
  have coarse_lift (c : Coarse n) : coarseMass n a c = coarseFar n c := riesz_apply ..
  have fine_lift (x : Fine n) : fineMass n v x = fineFar n x := by
    change fineMass n (inject n a + rowCorrection n) x = _
    rw [BilinForm.add_left, mass_adjoint, coarse_lift, rowCorrection_apply]
    change project n x (.inl (far n)) + _ = x (.inl (far n))
    rw [project_common]
    ring
  have same : fineMass n b b = fineMass n v v := calc
    _ = fineFar n b := riesz_apply ..
    _ = fineMass n v b := (fine_lift b).symm
    _ = fineMass n b v := (fine_metric n).symm.eq _ _
    _ = fineFar n v := riesz_apply ..
    _ = _ := (fine_lift v).symm
  change fineMass n b b - coarseMass n a a = _
  rw [same, (nested n).dual_gram_gap (show (fineFar n).comp (inject n) = coarseFar n from rfl)
    coarse_lift fine_lift]
  change fineMass n (inject n a + rowCorrection n - inject n a)
    (inject n a + rowCorrection n - inject n a) = _
  rw [add_sub_cancel_left, rowCorrection_energy]

/-- An unchanged coefficient must be copied once any incident face lies outside the halo. -/
def CopiesOutside (r : ℕ) (R : Fine n → Coarse n) : Prop :=
  ∀ (e : Common n) (c : Cell n) (k : Fin 3), (coarseIncidence c k).1 = .inl e →
    r < level c → ∀ x, R x (.inl e) = x (.inl e)

/-- Observation fixes the magnetic map to the sum of child fluxes. No assumption of
electric reproduction or linearity is imposed on a competitor. -/
def AdmitsRadius (n r : ℕ) : Prop :=
  ∃ R : Fine n → Coarse n,
    (∀ x b, coarseMass n (R x) (R x) + coarseFluxEnergy (fluxSum n b) ≤
      fineMass n x x + fineFluxEnergy b) ∧
    (∀ x c, curl (R x) c = fluxSum n (fineCurl x) c) ∧ CopiesOutside r R

/-- Sharp write radius for every member, including every positive column count. -/
theorem admitsRadius_iff (n r : ℕ) : AdmitsRadius n r ↔ 2*n+3 ≤ r := by
  constructor
  · rintro ⟨R, bound, _, copies⟩
    by_contra! outside
    have electric : EnergyNonincreasing (coarseMass n) (fineMass n) R := by
      intro x
      simpa [coarseFluxEnergy, fineFluxEnergy] using bound x 0
    exact far_not_copied R electric (copies (far n) (some .tip) 0 rfl outside)
  · intro hr
    refine ⟨project n, global_contractive, curl_project, ?_⟩
    intro e c k h outside
    exact False.elim ((not_lt_of_ge ((level_bound c).trans hr)) outside)

theorem no_uniform_radius (r : ℕ) : ∃ n, 1 ≤ n ∧ ¬ AdmitsRadius n r := by
  refine ⟨r+1, by omega, ?_⟩
  rw [admitsRadius_iff]
  omega

end
end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.far_copy_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.far_copy_gap

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.admitsRadius_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.admitsRadius_iff

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.no_uniform_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.no_uniform_radius
