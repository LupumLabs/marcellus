import Max.Remeshing.RemeshingJointCopy
import Max.Remeshing.RemeshingWriteHaloBudget

/-! Exact joint gain decisions for a fixed set of original exterior rows. -/

namespace Max.RemeshingWriteHaloJoint

open LinearMap (BilinForm IsAdjointPair)
open Module (Dual)
open PassiveFeedback (productForm)
open RemeshingWriteHalo
open RemeshingWriteHaloBudget (Admissible)

set_option autoImplicit false

variable {K C E W B Y : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup B] [Module K B] [AddCommGroup Y] [Module K Y]
  {Mc : BilinForm K C} {Mf : BilinForm K E}
  {I : C →ₗ[K] E} {A P : E →ₗ[K] C} {D : W →ₗ[K] E} {F : E →ₗ[K] W}
  {curl : C →ₗ[K] B} {exterior : C →ₗ[K] Y}

/-- The copied-row comparison uses dual energies in the curl kernel and the physical detail space. -/
theorem original_budget_iff_dual (mass : NestedMass Mc Mf I)
    (coordinates : DetailCoordinates I A D F) (adjoint : IsAdjointPair Mc Mf I P)
    (globalCurl : curl.comp (P.comp D) = 0) {ε : K} (budget : 0 ≤ ε) :
    (∃ R : E →ₗ[K] C, Admissible I A curl exterior R ∧
      ∀ x, Mc (R x) (R x) ≤ (1 + ε) * Mf x x) ↔
    ∀ y : Dual K Y,
      let S := detailSchur Mf I P D
      let w := riesz (coordinates.detailSchur_metric (P := P) mass) (y.comp (-(exterior.comp (P.comp D))))
      let u := riesz (RemeshingJointCopy.restrictMetric mass.coarseMetric (LinearMap.ker curl))
        (y.comp (exterior.comp (LinearMap.ker curl).subtype))
      S w w ≤ ε * Mc u.val u.val := by
  rw [RemeshingWriteHaloBudget.original_budget_iff_detail mass coordinates adjoint globalCurl budget]
  let J := exterior.comp (LinearMap.ker curl).subtype
  let discrepancy := -(exterior.comp (P.comp D))
  let metric := RemeshingJointCopy.restrictMetric mass.coarseMetric (LinearMap.ker curl)
  change _ ↔ ∀ y : Dual K Y,
    detailSchur Mf I P D (riesz (coordinates.detailSchur_metric (P := P) mass) (y.comp discrepancy))
      (riesz (coordinates.detailSchur_metric (P := P) mass) (y.comp discrepancy)) ≤
      ε * (Mc.restrict (LinearMap.ker curl)) (riesz metric (y.comp J)) (riesz metric (y.comp J))
  rw [← RemeshingJointCopy.budget_iff_dual metric
    (coordinates.detailSchur_metric (P := P) mass) J discrepancy budget]
  constructor
  · rintro ⟨L, closed, copies, gain⟩
    have allowed (d : W) : L d ∈ LinearMap.ker curl :=
      LinearMap.congr_fun closed d
    exact ⟨L.codRestrict (LinearMap.ker curl) allowed, copies, gain⟩
  · rintro ⟨L, copies, gain⟩
    refine ⟨(LinearMap.ker curl).subtype.comp L, ?_, copies, gain⟩
    exact LinearMap.ext fun d => LinearMap.mem_ker.mp (L d).property

/-- Varying the map with the input cannot improve the global gain for a fixed copy mask. -/
theorem arbitrary_budget_iff_linear (mass : NestedMass Mc Mf I)
    (coordinates : DetailCoordinates I A D F) (adjoint : IsAdjointPair Mc Mf I P)
    (globalCurl : curl.comp (P.comp D) = 0) {ε : K} (budget : 0 ≤ ε) :
    (∃ R : E → C, (∀ x, curl (R x) = curl (A x)) ∧
      (∀ x, exterior (R x) = exterior (A x)) ∧
      ∀ x, Mc (R x) (R x) ≤ (1 + ε) * Mf x x) ↔
    ∃ R : E →ₗ[K] C, Admissible I A curl exterior R ∧
      ∀ x, Mc (R x) (R x) ≤ (1 + ε) * Mf x x := by
  constructor
  · rintro ⟨R, circulation, copies, gain⟩
    apply (original_budget_iff_dual mass coordinates adjoint globalCurl budget).mpr
    intro y
    refine RemeshingWriteHaloBudget.dual_bound mass coordinates adjoint globalCurl circulation copies gain y ?_ ?_
    · intro z allowed
      exact riesz_apply (RemeshingJointCopy.restrictMetric mass.coarseMetric (LinearMap.ker curl))
        (y.comp (exterior.comp (LinearMap.ker curl).subtype)) ⟨z, allowed⟩
    · intro d
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg] using
        riesz_apply (coordinates.detailSchur_metric (P := P) mass)
          (y.comp (-(exterior.comp (P.comp D)))) d
  · rintro ⟨R, admitted, gain⟩
    exact ⟨R, LinearMap.congr_fun admitted.circulation, LinearMap.congr_fun admitted.copies, gain⟩

omit [FiniteDimensional K C] [FiniteDimensional K W] in
/-- The checked writes and original signed flux sum give one physical remap. -/
theorem physical_writes_certify {Bf : Type*} [AddCommGroup Bf] [Module K Bf]
    {Nc : BilinForm K B} {Nf : BilinForm K Bf} {Ib : B →ₗ[K] Bf}
    {fineCurl : E →ₗ[K] Bf} {flux : Bf →ₗ[K] B}
    (mass : NestedMass Mc Mf I) (magnetic : NestedMass Nc Nf Ib)
    (coordinates : DetailCoordinates I A D F) (adjoint : IsAdjointPair Mc Mf I P)
    (fluxAdjoint : IsAdjointPair Nc Nf Ib flux)
    (stokes : curl.comp A = flux.comp fineCurl) (globalCurl : curl.comp (P.comp D) = 0)
    (T : W →ₗ[K] C) (closed : curl.comp T = 0) (copies : exterior.comp T = 0)
    {ε : K} (budget : 0 ≤ ε)
    (slack : (ε • detailSchur Mf I P D - Mc.comp (T - P.comp D) (T - P.comp D)).IsPosSemidef) :
    let R := A + T.comp F
    R.comp I = LinearMap.id ∧ flux.comp Ib = LinearMap.id ∧
      curl.comp R = flux.comp fineCurl ∧ exterior.comp R = exterior.comp A ∧
      ∀ x b, productForm Mc Nc (R x, flux b) (R x, flux b) ≤
        (1 + ε) * productForm Mf Nf (x, b) (x, b) := by
  have detail := (RemeshingJointCopy.budget_iff_slack_psd mass.coarseMetric
    (coordinates.detailSchur_metric (P := P) mass) (T - P.comp D) ε).mpr slack
  obtain ⟨admitted, electric⟩ := RemeshingWriteHaloBudget.writes_certify mass coordinates adjoint
    globalCurl T closed copies budget detail
  exact ⟨admitted.reproduces, magnetic.leftInverse fluxAdjoint, admitted.circulation.trans stokes,
    admitted.copies, (RemeshingWriteHaloBudget.total_budget_iff_electric magnetic.fineMetric
      (magnetic.energy_nonincreasing fluxAdjoint) budget).mpr electric⟩

end Max.RemeshingWriteHaloJoint

/-- info: 'Max.RemeshingWriteHaloJoint.original_budget_iff_dual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloJoint.original_budget_iff_dual

/-- info: 'Max.RemeshingWriteHaloJoint.arbitrary_budget_iff_linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloJoint.arbitrary_budget_iff_linear

/-- info: 'Max.RemeshingWriteHaloJoint.physical_writes_certify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloJoint.physical_writes_certify
