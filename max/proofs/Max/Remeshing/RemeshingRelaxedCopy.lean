import Max.BackwardEuler.PassiveFeedback
import Max.Contact.ResidualTarget

/-! # Sharp gain for one copied row with constrained corrections

Split the fine state into the isometric coarse image and its physical orthogonal
detail. The admissible correction lives in a subspace, such as the coarse curl
kernel. The row norm on that subspace determines the cost of an exact copy.
-/

namespace Max.RemeshingRelaxedCopy

open LinearMap (BilinForm)
open PassiveFeedback (productForm productForm_apply)

set_option autoImplicit false

section Ordered

variable {K V D : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
  {M : BilinForm K V} {S : BilinForm K D}
  {allowed : Submodule K V} {row : V →ₗ[K] K} {detail : D →ₗ[K] K}

/-- Relative to the mass adjoint, retain the protected equations and supply the fine row. -/
def CopiesWith (allowed : Submodule K V) (row : V →ₗ[K] K) (detail : D →ₗ[K] K)
    (R : V × D → V) : Prop :=
  ∀ x z, R (x, z) - x ∈ allowed ∧ row (R (x, z) - x) = detail z

/-- The source form is the original mass in orthogonal coarse and detail coordinates. -/
def SquaredGainAtMost (M : BilinForm K V) (S : BilinForm K D) (R : V × D → V) (g : K) :
    Prop :=
  ∀ x, M (R x) (R x) ≤ g * productForm M S x x

private theorem product_psd (hM : M.IsPosSemidef) (hS : S.IsPosSemidef) :
    (productForm M S).IsPosSemidef :=
  ⟨⟨fun x y => by simp only [productForm_apply, hM.isSymm.eq x.1, hS.isSymm.eq x.2]⟩,
    ⟨fun x => add_nonneg (hM.isNonneg.nonneg x.1) (hS.isNonneg.nonneg x.2)⟩⟩

/-- A single fine input consisting of the two row lifts certifies the lower bound.
The obstruction also applies to nonlinear candidate maps. -/
theorem lower_bound (hM : M.IsPosSemidef) (hS : S.IsPosSemidef)
    {r : V} {w : D} (hr : ∀ y ∈ allowed, M r y = row y) (hw : ∀ z, S w z = detail z)
    (positive : 0 < M r r) {R : V × D → V} {g : K}
    (copies : CopiesWith allowed row detail R) (gain : SquaredGainAtMost M S R g) :
    1 + S w w / M r r ≤ g := by
  have h := copies r w
  have rowValue : M r (R (r, w)) = M r r + S w w := by
    have eq := hr _ h.1
    rw [BilinForm.sub_right, h.2, ← hw] at eq
    exact sub_eq_iff_eq_add'.mp eq
  have normBound := gain (r, w)
  simp only [productForm_apply] at normBound
  have sumPositive := add_pos_of_pos_of_nonneg positive (hS.isNonneg.nonneg w)
  have dual : (M r r + S w w) ^ 2 ≤ M r r * (g * (M r r + S w w)) := calc
    _ = M r (R (r, w)) ^ 2 := by rw [rowValue]
    _ ≤ M r r * M (R (r, w)) (R (r, w)) :=
      M.apply_sq_le_of_symm hM.isNonneg.nonneg (BilinForm.isSymm_iff.mp hM.isSymm) _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left normBound positive.le
  rw [pow_two, ← mul_assoc, mul_comm (M r r) g] at dual
  have compared : M r r + S w w ≤ g * M r r := le_of_mul_le_mul_right dual sumPositive
  rw [← div_self positive.ne', ← add_div]
  exact (div_le_iff₀ positive).2 compared

/-- The rank-one correction along the restricted coarse lift attains the bound and
reproduces every injected coarse state. -/
theorem feasible_iff (hM : M.IsPosSemidef) (hS : S.IsPosSemidef)
    {r : V} {w : D} (mem : r ∈ allowed) (hr : ∀ y ∈ allowed, M r y = row y)
    (hw : ∀ z, S w z = detail z) (positive : 0 < M r r) {g : K} :
    (∃ R : V × D →ₗ[K] V, (∀ x, R (x, 0) = x) ∧ CopiesWith allowed row detail R ∧
      SquaredGainAtMost M S R g) ↔ 1 + S w w / M r r ≤ g := by
  constructor
  · rintro ⟨R, _, copies, gain⟩
    exact lower_bound hM hS hr hw positive copies gain
  · intro threshold
    let a := M r r
    let R : V × D →ₗ[K] V := LinearMap.fst K V D +
      (detail.comp (LinearMap.snd K V D)).smulRight (a⁻¹ • r)
    let adjoint : V →ₗ[K] V × D := LinearMap.id.prod ((M r).smulRight (a⁻¹ • w))
    have eval (x : V × D) : R x = x.1 + (detail x.2 * a⁻¹) • r := by
      change x.1 + detail x.2 • (a⁻¹ • r) = _
      rw [smul_smul]
    have adjEval (y : V) : adjoint y = (y, (M r y * a⁻¹) • w) := by
      change (y, M r y • (a⁻¹ • w)) = _
      rw [smul_smul]
    refine ⟨R, fun x => by simp only [eval, map_zero, zero_mul, zero_smul, add_zero], ?_, ?_⟩
    · intro x z
      rw [eval, Prod.fst, Prod.snd, add_sub_cancel_left]
      refine ⟨allowed.smul_mem _ mem, ?_⟩
      rw [map_smul, smul_eq_mul, ← hr _ mem]
      change detail z * a⁻¹ * a = detail z
      rw [mul_assoc, inv_mul_cancel₀ positive.ne', mul_one]
    · have transpose (y : V) (x : V × D) : productForm M S (adjoint y) x = M y (R x) := by
        rw [adjEval, eval, productForm_apply, BilinForm.smul_left, hw,
          BilinForm.add_right, BilinForm.smul_right, hM.isSymm.eq y r]
        ring
      have gNonnegative : 0 ≤ g :=
        (add_nonneg zero_le_one (div_nonneg (hS.isNonneg.nonneg w) positive.le)).trans threshold
      apply (ResidualTarget.energy_bound_iff_adjoint (productForm M S) M
        (product_psd hM hS) hM R adjoint transpose gNonnegative).2
      intro y
      rw [adjEval, productForm_apply, BilinForm.smul_left, BilinForm.smul_right]
      have cauchy : M r y ^ 2 ≤ a * M y y :=
        M.apply_sq_le_of_symm hM.isNonneg.nonneg (BilinForm.isSymm_iff.mp hM.isSymm) _ _
      calc
        _ = M y y + (a⁻¹ ^ 2 * S w w) * M r y ^ 2 := by ring
        _ ≤ M y y + (a⁻¹ ^ 2 * S w w) * (a * M y y) :=
          add_le_add_right (mul_le_mul_of_nonneg_left cauchy
            (mul_nonneg (sq_nonneg _) (hS.isNonneg.nonneg w))) _
        _ = (1 + S w w / a) * M y y := by
          field_simp [show a ≠ 0 from positive.ne']
        _ ≤ g * M y y := mul_le_mul_of_nonneg_right threshold (hM.isNonneg.nonneg y)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If correcting in the allowed subspace cannot change the row, a nonzero detail is
incompatible with that copy at every gain. -/
theorem no_copy_of_zero_restricted_row (zero : ∀ y ∈ allowed, row y = 0)
    {z : D} (nonzero : detail z ≠ 0) (R : V × D → V) :
    ¬ CopiesWith allowed row detail R := by
  intro copies
  obtain ⟨mem, eq⟩ := copies 0 z
  exact nonzero (eq.symm.trans (zero _ mem))

end Ordered

section Controls

private abbrev Plane := ℚ × ℚ
private def unit : BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ
private def planeMass : BilinForm ℚ Plane := productForm unit unit
private def detailRow : ℚ →ₗ[ℚ] ℚ := LinearMap.id
private def curl : Plane →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ
private def edge : Plane →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ + curl

private theorem unit_psd : unit.IsPosSemidef :=
  ⟨⟨mul_comm⟩, ⟨mul_self_nonneg⟩⟩

private theorem plane_psd : planeMass.IsPosSemidef := product_psd unit_psd unit_psd

/-- The full coarse row norm gives the sharp gain when both changes are allowed. -/
theorem unrestricted_control (g : ℚ) :
    (∃ R : Plane × ℚ →ₗ[ℚ] Plane, (∀ x, R (x, 0) = x) ∧
      CopiesWith ⊤ edge detailRow R ∧ SquaredGainAtMost planeMass unit R g) ↔ 3 / 2 ≤ g := by
  have lifted (z : ℚ) : unit 1 z = detailRow z := one_mul z
  have value : 1 + unit 1 1 / planeMass (1, 1) (1, 1) = 3 / 2 := by
    norm_num [planeMass, unit, productForm_apply]
  rw [← value]
  exact feasible_iff (r := (1, 1)) plane_psd unit_psd Submodule.mem_top (fun y _ => by
    change 1 * y.1 + 1 * y.2 = y.1 + y.2
    simp only [one_mul]) lifted (by norm_num [planeMass, unit, productForm_apply])

/-- On the same row and fine metric, keeping curl exact raises the sharp gain to two. -/
theorem fixed_curl_control (g : ℚ) :
    (∃ R : Plane × ℚ →ₗ[ℚ] Plane, (∀ x, R (x, 0) = x) ∧
      CopiesWith (LinearMap.ker curl) edge detailRow R ∧
      SquaredGainAtMost planeMass unit R g) ↔ 2 ≤ g := by
  have restricted (y : Plane) (hy : y ∈ LinearMap.ker curl) : planeMass (1, 0) y = edge y := by
    change 1 * y.1 + 0 * y.2 = y.1 + y.2
    rw [show y.2 = 0 from LinearMap.mem_ker.mp hy]
    simp only [one_mul, zero_mul]
  have lifted (z : ℚ) : unit 1 z = detailRow z := one_mul z
  have value : 1 + unit 1 1 / planeMass (1, 0) (1, 0) = 2 := by
    norm_num [planeMass, unit, productForm_apply]
  rw [← value]
  exact feasible_iff plane_psd unit_psd
    (show (1, 0) ∈ LinearMap.ker curl from LinearMap.mem_ker.mpr rfl) restricted lifted
    (by norm_num [planeMass, unit, productForm_apply])

/-- An exact row with zero restricted lift and nonzero detail cannot be restored. -/
theorem blocked_control :
    ¬ ∃ R : Plane × ℚ → Plane, CopiesWith (LinearMap.ker curl) curl detailRow R := by
  rintro ⟨R, h⟩
  exact no_copy_of_zero_restricted_row (fun _ hy => LinearMap.mem_ker.mp hy)
    (z := 1) (by decide : detailRow 1 ≠ 0) R h

/-- Both coordinate copies separately admit gain two. Their sum forces gain at least three. -/
theorem separate_copies_do_not_imply_joint_control :
    (∀ row : Plane →ₗ[ℚ] ℚ, (row = LinearMap.fst ℚ ℚ ℚ ∨ row = curl) →
      ∃ R : Plane × ℚ →ₗ[ℚ] Plane, (∀ x, R (x, 0) = x) ∧
        CopiesWith ⊤ row detailRow R ∧ SquaredGainAtMost planeMass unit R 2) ∧
    (∀ R : Plane × ℚ → Plane, CopiesWith ⊤ (LinearMap.fst ℚ ℚ ℚ) detailRow R →
      CopiesWith ⊤ curl detailRow R → ¬ SquaredGainAtMost planeMass unit R 2) := by
  constructor
  · intro row which
    have detailLift (z : ℚ) : unit 1 z = detailRow z := one_mul z
    rcases which with rfl | rfl
    · have firstLift (y : Plane) (_ : y ∈ (⊤ : Submodule ℚ Plane)) :
          planeMass (1, 0) y = y.1 := by
        change 1 * y.1 + 0 * y.2 = y.1
        simp
      exact (feasible_iff plane_psd unit_psd Submodule.mem_top firstLift detailLift
        (by norm_num [planeMass, unit, productForm_apply])).2
        (by norm_num [planeMass, unit, productForm_apply])
    · have secondLift (y : Plane) (_ : y ∈ (⊤ : Submodule ℚ Plane)) :
          planeMass (0, 1) y = curl y := by
        change 0 * y.1 + 1 * y.2 = y.2
        simp
      exact (feasible_iff plane_psd unit_psd Submodule.mem_top secondLift detailLift
        (by norm_num [planeMass, unit, productForm_apply])).2
        (by norm_num [planeMass, unit, productForm_apply])
  · intro R first second gain
    have copies : CopiesWith ⊤ edge (2 • detailRow) R := by
      intro x z
      refine ⟨Submodule.mem_top, ?_⟩
      rw [edge, LinearMap.add_apply, (first x z).2, (second x z).2]
      exact (two_mul (detailRow z)).symm
    have coarseLift (y : Plane) (_ : y ∈ (⊤ : Submodule ℚ Plane)) : planeMass (1, 1) y = edge y := by
      change 1 * y.1 + 1 * y.2 = y.1 + y.2
      simp
    have detailLift (z : ℚ) : unit 2 z = (2 • detailRow) z := rfl
    have required := lower_bound plane_psd unit_psd coarseLift detailLift
      (by norm_num [planeMass, unit, productForm_apply]) copies gain
    norm_num [planeMass, unit, productForm_apply] at required

end Controls

end Max.RemeshingRelaxedCopy

/-- info: 'Max.RemeshingRelaxedCopy.lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRelaxedCopy.lower_bound

/-- info: 'Max.RemeshingRelaxedCopy.feasible_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRelaxedCopy.feasible_iff

/-- info: 'Max.RemeshingRelaxedCopy.no_copy_of_zero_restricted_row' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRelaxedCopy.no_copy_of_zero_restricted_row

/-- info: 'Max.RemeshingRelaxedCopy.unrestricted_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRelaxedCopy.unrestricted_control

/-- info: 'Max.RemeshingRelaxedCopy.fixed_curl_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRelaxedCopy.fixed_curl_control

/-- info: 'Max.RemeshingRelaxedCopy.blocked_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRelaxedCopy.blocked_control

/-- info: 'Max.RemeshingRelaxedCopy.separate_copies_do_not_imply_joint_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRelaxedCopy.separate_copies_do_not_imply_joint_control
