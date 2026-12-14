import Max.Remeshing.RemeshingWriteHaloBudget

/-! Gain replay for an exact writable map using its original-mass residual. -/

namespace Max.RemeshingWriteHaloResidual

open LinearMap (BilinForm IsAdjointPair)
open PassiveFeedback (IsMetric productForm)
open RemeshingWriteHalo
open RemeshingWriteHaloBudget (Admissible)

set_option autoImplicit false

variable {K E W B Y : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
  [AddCommGroup B] [Module K B] [AddCommGroup Y] [Module K Y]

section Coordinates

variable {C : Type*} [AddCommGroup C] [Module K C]
  {I : C →ₗ[K] E} {A : E →ₗ[K] C} {D : W →ₗ[K] E} {F : E →ₗ[K] W}
  {curl : C →ₗ[K] B} {exterior : C →ₗ[K] Y}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The old-edge map and a writable closed correction enforce the original rows. -/
theorem writes_admissible (coordinates : DetailCoordinates I A D F) (T : W →ₗ[K] C)
    (closed : curl.comp T = 0) (copies : exterior.comp T = 0) :
    Admissible I A curl exterior (A + T.comp F) := by
  constructor
  · rw [LinearMap.add_comp, coordinates.old_injection, LinearMap.comp_assoc,
      coordinates.extract_injection, LinearMap.comp_zero, add_zero]
  · rw [LinearMap.comp_add, ← LinearMap.comp_assoc, closed, LinearMap.zero_comp, add_zero]
  · rw [LinearMap.comp_add, ← LinearMap.comp_assoc, copies, LinearMap.zero_comp, add_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem split_at_candidate (coordinates : DetailCoordinates I A D F)
    (T : W →ₗ[K] C) (x : E) :
    x = I ((A + T.comp F) x) + (D - I.comp T) (F x) := by
  calc
    x = I (A x) + D (F x) := (coordinates.decompose x).symm
    _ = _ := by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add]
      abel

omit [IsStrictOrderedRing K] in
private theorem energy_nonneg {V : Type*} [AddCommGroup V] [Module K V]
    {M : BilinForm K V} (metric : IsMetric M) (v : V) : 0 ≤ M v v := by
  by_cases zero : v = 0
  · simp [zero]
  · exact (metric.pos v zero).le

variable {Mc : BilinForm K C} {Mf : BilinForm K E}

private theorem gain_of_mixed_bound (mass : NestedMass Mc Mf I) (coordinates : DetailCoordinates I A D F)
    (T : W →ₗ[K] C) {ε : K} (budget : 0 ≤ ε)
    (bound : ∀ c d, let z := (D - I.comp T) d
      (1 + ε) * Mf (I c) z ^ 2 ≤ Mc c c * (ε * Mf z z)) :
    ∀ x, Mc ((A + T.comp F) x) ((A + T.comp F) x) ≤ (1 + ε) * Mf x x := by
  intro x
  let c := (A + T.comp F) x
  let d := F x
  let z := (D - I.comp T) d
  let m := Mf (I c) z
  have hCoarse := energy_nonneg mass.coarseMetric c
  have hFine := energy_nonneg mass.fineMetric z
  have hFactor : 0 ≤ 1 + ε := by positivity
  have mixedBound : (1 + ε) * m ^ 2 ≤ Mc c c * (ε * Mf z z) := bound c d
  have square : (-(2 * (1 + ε) * m)) ^ 2 ≤ (ε * Mc c c + (1 + ε) * Mf z z) ^ 2 := calc
    _ = (4 * (1 + ε)) * ((1 + ε) * m ^ 2) := by ring
    _ ≤ (4 * (1 + ε)) * (Mc c c * (ε * Mf z z)) :=
      mul_le_mul_of_nonneg_left mixedBound (mul_nonneg (by norm_num) hFactor)
    _ ≤ _ := by nlinarith only [sq_nonneg (ε * Mc c c - (1 + ε) * Mf z z)]
  have mixed := le_of_sq_le_sq square
    (add_nonneg (mul_nonneg budget hCoarse) (mul_nonneg hFactor hFine))
  have energy : Mf x x = Mc c c + 2 * m + Mf z z := calc
    _ = Mf (I c + z) (I c + z) := by
      have split : x = I c + z := split_at_candidate coordinates T x
      exact congrArg₂ (fun u v => Mf u v) split split
    _ = _ := by
      simp only [BilinForm.add_left, BilinForm.add_right, mass.isometry, mass.fineMetric.symm.eq z (I c), m]
      ring
  change Mc c c ≤ (1 + ε) * Mf x x
  rw [energy]
  linarith only [mixed]

/-- Solving the residual in the original mass gives the exact budget of the candidate. -/
theorem gain_iff_original_mass_residual {P : E →ₗ[K] C} (mass : NestedMass Mc Mf I)
    (coordinates : DetailCoordinates I A D F) (adjoint : IsAdjointPair Mc Mf I P)
    (T : W →ₗ[K] C) {ε : K} (budget : 0 ≤ ε) :
    (∀ x, Mc ((A + T.comp F) x) ((A + T.comp F) x) ≤ (1 + ε) * Mf x x) ↔
    ∀ d, let z := (D - I.comp T) d
      (1 + ε) * Mc (P z) (P z) ≤ ε * Mf z z := by
  let L := T - P.comp D
  have applied : P + L.comp F = A + T.comp F := by
    rw [RemeshingWriteHaloBudget.write_factor mass coordinates adjoint L,
      show P.comp D + L = T by dsimp [L]; abel]
  rw [← applied, RemeshingWriteHaloBudget.gain_iff_detail mass coordinates adjoint L budget]
  apply forall_congr'
  intro d
  let z := (D - I.comp T) d
  have projected : P z = -L d := by
    have left : P (I (T d)) = T d := LinearMap.congr_fun (mass.leftInverse adjoint) (T d)
    change P (D d - I (T d)) = -(T d - P (D d))
    rw [map_sub, left]
    abel
  have orthogonal : z - I (P z) = orthogonalDetails I P D d := by
    rw [projected, map_neg, orthogonalDetails_apply]
    change (D d - I (T d)) - -I (T d - P (D d)) = _
    rw [map_sub]
    abel
  change _ ↔ (1 + ε) * Mc (P z) (P z) ≤ ε * Mf z z
  rw [mass.pairing_split adjoint z z, orthogonal, projected, BilinForm.neg_left, BilinForm.neg_right, neg_neg]
  change Mc (L d) (L d) ≤ ε * detailSchur Mf I P D d d ↔
    (1 + ε) * Mc (L d) (L d) ≤ ε * (Mc (L d) (L d) + detailSchur Mf I P D d d)
  constructor <;> intro h <;> linarith only [h]

/-- A verified lower mass can be used for the residual solve of the applied map. -/
theorem gain_of_residual_lift {M₀ : BilinForm K C} (mass : NestedMass Mc Mf I)
    (coordinates : DetailCoordinates I A D F) (T lift : W →ₗ[K] C)
    (metric : M₀.IsPosSemidef) (massLower : ∀ c, M₀ c c ≤ Mc c c)
    (residual : ∀ c d, M₀ c (lift d) = Mf (I c) ((D - I.comp T) d))
    {ε : K} (budget : 0 ≤ ε)
    (slack : ∀ d, (1 + ε) * M₀ (lift d) (lift d) ≤
      ε * Mf ((D - I.comp T) d) ((D - I.comp T) d)) :
    ∀ x, Mc ((A + T.comp F) x) ((A + T.comp F) x) ≤ (1 + ε) * Mf x x := by
  apply gain_of_mixed_bound mass coordinates T budget
  intro c d
  let z := (D - I.comp T) d
  change (1 + ε) * Mf (I c) z ^ 2 ≤ Mc c c * (ε * Mf z z)
  have h := M₀.apply_sq_le_of_symm metric.nonneg (BilinForm.isSymm_iff.mp metric.isSymm) c (lift d)
  rw [← residual c d]
  calc
    _ ≤ (1 + ε) * (M₀ c c * M₀ (lift d) (lift d)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = M₀ c c * ((1 + ε) * M₀ (lift d) (lift d)) := by ring
    _ ≤ M₀ c c * (ε * Mf z z) := mul_le_mul_of_nonneg_left (slack d) (metric.nonneg c)
    _ ≤ _ := mul_le_mul_of_nonneg_right (massLower c)
      (mul_nonneg budget (energy_nonneg mass.fineMetric z))

/-- The residual lift and writable rows certify the full remap. -/
theorem physical_writes_of_residual_lift {Bf : Type*} [AddCommGroup Bf] [Module K Bf]
    {M₀ : BilinForm K C}
    {Nc : BilinForm K B} {Nf : BilinForm K Bf} {Ib : B →ₗ[K] Bf}
    {fineCurl : E →ₗ[K] Bf} {flux : Bf →ₗ[K] B}
    (mass : NestedMass Mc Mf I) (magnetic : NestedMass Nc Nf Ib)
    (coordinates : DetailCoordinates I A D F) (fluxAdjoint : IsAdjointPair Nc Nf Ib flux)
    (stokes : curl.comp A = flux.comp fineCurl) (T lift : W →ₗ[K] C)
    (closed : curl.comp T = 0) (copies : exterior.comp T = 0)
    (metric : M₀.IsPosSemidef) (massLower : ∀ c, M₀ c c ≤ Mc c c)
    (residual : ∀ c d, M₀ c (lift d) = Mf (I c) ((D - I.comp T) d))
    {ε : K} (budget : 0 ≤ ε)
    (slack : ∀ d, (1 + ε) * M₀ (lift d) (lift d) ≤
      ε * Mf ((D - I.comp T) d) ((D - I.comp T) d)) :
    let R := A + T.comp F
    R.comp I = LinearMap.id ∧ flux.comp Ib = LinearMap.id ∧
      curl.comp R = flux.comp fineCurl ∧ exterior.comp R = exterior.comp A ∧
      ∀ x b, productForm Mc Nc (R x, flux b) (R x, flux b) ≤
        (1 + ε) * productForm Mf Nf (x, b) (x, b) := by
  have admitted := writes_admissible coordinates T closed copies
  have electric := gain_of_residual_lift mass coordinates T lift metric massLower residual budget slack
  exact ⟨admitted.reproduces, magnetic.leftInverse fluxAdjoint, admitted.circulation.trans stokes,
    admitted.copies, (RemeshingWriteHaloBudget.total_budget_iff_electric magnetic.fineMetric
      (magnetic.energy_nonincreasing fluxAdjoint) budget).mpr electric⟩

end Coordinates

section Coefficients

variable {ι : Type*} [Fintype ι]
  {Mc : BilinForm K (ι → K)} {Mf : BilinForm K E}
  {I : (ι → K) →ₗ[K] E} {A : E →ₗ[K] (ι → K)}
  {D : W →ₗ[K] E} {F : E →ₗ[K] W}

private theorem dot_nonneg (x : ι → K) : 0 ≤ dotProduct x x := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem dot_sq_le (x y : ι → K) :
    dotProduct x y ^ 2 ≤ dotProduct x x * dotProduct y y := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- A scalar lower mass gives a division-free check using the residual coefficients. -/
theorem gain_of_coefficient_residual (mass : NestedMass Mc Mf I) (coordinates : DetailCoordinates I A D F)
    (T H : W →ₗ[K] (ι → K))
    (residual : ∀ c d, dotProduct c (H d) = Mf (I c) ((D - I.comp T) d))
    {a ε : K} (massLower : ∀ c, a * dotProduct c c ≤ Mc c c) (budget : 0 ≤ ε)
    (slack : ∀ d, (1 + ε) * dotProduct (H d) (H d) ≤
      a * ε * Mf ((D - I.comp T) d) ((D - I.comp T) d)) :
    ∀ x, Mc ((A + T.comp F) x) ((A + T.comp F) x) ≤ (1 + ε) * Mf x x := by
  apply gain_of_mixed_bound mass coordinates T budget
  intro c d
  let z := (D - I.comp T) d
  change (1 + ε) * Mf (I c) z ^ 2 ≤ Mc c c * (ε * Mf z z)
  rw [← residual c d]
  calc
    _ ≤ (1 + ε) * (dotProduct c c * dotProduct (H d) (H d)) :=
      mul_le_mul_of_nonneg_left (dot_sq_le c (H d)) (by positivity)
    _ = dotProduct c c * ((1 + ε) * dotProduct (H d) (H d)) := by ring
    _ ≤ dotProduct c c * (a * ε * Mf z z) := mul_le_mul_of_nonneg_left (slack d) (dot_nonneg c)
    _ = (a * dotProduct c c) * (ε * Mf z z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (massLower c)
      (mul_nonneg budget (energy_nonneg mass.fineMetric z))

end Coefficients

end Max.RemeshingWriteHaloResidual

/-- info: 'Max.RemeshingWriteHaloResidual.gain_iff_original_mass_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloResidual.gain_iff_original_mass_residual

/-- info: 'Max.RemeshingWriteHaloResidual.physical_writes_of_residual_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloResidual.physical_writes_of_residual_lift

/-- info: 'Max.RemeshingWriteHaloResidual.gain_of_coefficient_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloResidual.gain_of_coefficient_residual
