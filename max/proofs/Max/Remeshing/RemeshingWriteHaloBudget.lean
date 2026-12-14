import Max.Remeshing.RemeshingWriteHalo
import Max.Remeshing.RemeshingRelaxedCopy

/-! Squared gain of a reproducing linear coarsening in the original masses. -/

namespace Max.RemeshingWriteHaloBudget

open LinearMap (BilinForm IsAdjointPair)
open Module (Dual)
open PassiveFeedback (IsMetric productForm)
open RemeshingWriteHalo

set_option autoImplicit false

variable {K C E W B Y : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup C] [Module K C] [AddCommGroup E] [Module K E]
  [AddCommGroup W] [Module K W] [AddCommGroup B] [Module K B]
  [AddCommGroup Y] [Module K Y]
  {Mc : BilinForm K C} {Mf : BilinForm K E} {S : BilinForm K W}
  {I : C →ₗ[K] E} {A P : E →ₗ[K] C} {D : W →ₗ[K] E} {F : E →ₗ[K] W}

omit [IsStrictOrderedRing K] in
private theorem energy_nonneg {V : Type*} [AddCommGroup V] [Module K V]
    {M : BilinForm K V} (metric : IsMetric M) (v : V) : 0 ≤ M v v := by
  by_cases zero : v = 0
  · simp [zero]
  · exact (metric.pos v zero).le

omit [IsStrictOrderedRing K] in
private theorem metric_psd {V : Type*} [AddCommGroup V] [Module K V]
    {M : BilinForm K V} (metric : IsMetric M) : M.IsPosSemidef :=
  ⟨metric.symm, ⟨energy_nonneg metric⟩⟩

/-- The unchanged coarse block contributes one to the squared gain. -/
theorem sum_gain_iff (coarse : IsMetric Mc) (detail : IsMetric S)
    (L : W →ₗ[K] C) {ε : K} (budget : 0 ≤ ε) :
    (∀ c d, Mc (c + L d) (c + L d) ≤ (1 + ε) * (Mc c c + S d d)) ↔
      ∀ d, Mc (L d) (L d) ≤ ε * S d d := by
  constructor
  · intro bound d
    let a := Mc (L d) (L d)
    let s := S d d
    change a ≤ ε * s
    have hs : 0 ≤ s := energy_nonneg detail d
    by_cases ha : 0 < a
    · have gain := bound ((s / a) • L d) d
      simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left,
        BilinForm.smul_right] at gain
      have cleared := mul_le_mul_of_nonneg_left gain (sq_nonneg a)
      have factored : a * (a + s) * (a + s) ≤ a * (a + s) * ((1 + ε) * s) := by
        change a ^ 2 * ((s / a) * (s / a * a + a) +
          (s / a * a + a)) ≤ a ^ 2 * ((1 + ε) * (s / a * (s / a * a) + s)) at cleared
        convert cleared using 1 <;> field_simp [ha.ne'] <;> ring
      have canceled := le_of_mul_le_mul_left factored (mul_pos ha (add_pos_of_pos_of_nonneg ha hs))
      linarith
    · exact (le_of_not_gt ha).trans (mul_nonneg budget hs)
  · intro bound c d
    have ht := energy_nonneg coarse c
    have hs := energy_nonneg detail d
    have gram := Mc.apply_sq_le_of_symm (energy_nonneg coarse) (BilinForm.isSymm_iff.mp coarse.symm) c (L d)
    have square : (2 * Mc c (L d)) ^ 2 ≤ (ε * Mc c c + S d d) ^ 2 := calc
      _ ≤ 4 * (Mc c c * Mc (L d) (L d)) := by nlinarith only [gram]
      _ ≤ 4 * (Mc c c * (ε * S d d)) := by gcongr; exact bound d
      _ ≤ _ := by nlinarith only [sq_nonneg (ε * Mc c c - S d d)]
    have mixed := le_of_sq_le_sq square (add_nonneg (mul_nonneg budget ht) hs)
    simp only [BilinForm.add_left, BilinForm.add_right, coarse.symm.eq (L d) c]
    nlinarith only [mixed, bound d]

omit [IsStrictOrderedRing K] in
private theorem source_energy (mass : NestedMass Mc Mf I) (coordinates : DetailCoordinates I A D F)
    (adjoint : IsAdjointPair Mc Mf I P) (x : E) :
    Mf x x = Mc (P x) (P x) + detailSchur Mf I P D (F x) (F x) :=
  (sub_eq_iff_eq_add.mp (coordinates.deficit_factor mass adjoint x x)).trans (add_comm _ _)

omit [IsStrictOrderedRing K] in
private theorem orthogonal_input (mass : NestedMass Mc Mf I) (coordinates : DetailCoordinates I A D F)
    (adjoint : IsAdjointPair Mc Mf I P) (c : C) (d : W) :
    let x := I c + orthogonalDetails I P D d
    P x = c ∧ F x = d ∧ Mf x x = Mc c c + detailSchur Mf I P D d d := by
  dsimp only
  have projection (a : C) : P (I a) = a := LinearMap.congr_fun (mass.leftInverse adjoint) a
  have projected : P (I c + orthogonalDetails I P D d) = c := by
    simp only [map_add, orthogonalDetails_apply, map_sub, projection, sub_self, add_zero]
  have injectionDetail : F (I c) = 0 := LinearMap.congr_fun coordinates.extract_injection c
  have extracted : F (I c + orthogonalDetails I P D d) = d := by
    simp only [map_add, injectionDetail, coordinates.extract_orthogonalDetail, zero_add]
  refine ⟨projected, extracted, ?_⟩
  rw [source_energy mass coordinates adjoint, projected, extracted]

/-- The full correction is applied in the projected detail coordinates. -/
theorem gain_iff_detail (mass : NestedMass Mc Mf I) (coordinates : DetailCoordinates I A D F)
    (adjoint : IsAdjointPair Mc Mf I P) (L : W →ₗ[K] C) {ε : K} (budget : 0 ≤ ε) :
    (∀ x, Mc ((P + L.comp F) x) ((P + L.comp F) x) ≤ (1 + ε) * Mf x x) ↔
      ∀ d, Mc (L d) (L d) ≤ ε * detailSchur Mf I P D d d := by
  rw [← sum_gain_iff mass.coarseMetric (coordinates.detailSchur_metric mass) L budget]
  constructor
  · intro gain c d
    obtain ⟨projection, detail, energy⟩ := orthogonal_input mass coordinates adjoint c d
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, projection, detail, energy] using
      gain (I c + orthogonalDetails I P D d)
  · intro gain x
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, source_energy mass coordinates adjoint x] using
      gain (P x) (F x)

/-- The electric part preserves injection, original coarse circulation and every selected copy row. -/
structure Admissible (I : C →ₗ[K] E) (A : E →ₗ[K] C) (curl : C →ₗ[K] B)
    (exterior : C →ₗ[K] Y) (R : E →ₗ[K] C) : Prop where
  reproduces : R.comp I = LinearMap.id
  circulation : curl.comp R = curl.comp A
  copies : exterior.comp R = exterior.comp A

omit [IsStrictOrderedRing K] in
private theorem correction_of_reproduction (mass : NestedMass Mc Mf I)
    (coordinates : DetailCoordinates I A D F) (adjoint : IsAdjointPair Mc Mf I P)
    {R : E →ₗ[K] C} (reproduces : R.comp I = LinearMap.id) :
    R = P + (R.comp (orthogonalDetails I P D)).comp F := by
  ext x
  have left : R (I (P x)) = P x := LinearMap.congr_fun reproduces (P x)
  have split : I (P x) + orthogonalDetails I P D (F x) = x := by
    rw [← coordinates.residual_factor mass adjoint x]
    abel
  change R x = P x + R (orthogonalDetails I P D (F x))
  rw [← left, ← map_add, split]

omit [IsStrictOrderedRing K] in
private theorem cancel_detail (coordinates : DetailCoordinates I A D F)
    {T : C →ₗ[K] Y} {L : W →ₗ[K] C} (adjoint : IsAdjointPair Mc Mf I P)
    (mass : NestedMass Mc Mf I) :
    T.comp (P + L.comp F) = T.comp A ↔ T.comp L = -(T.comp (P.comp D)) := by
  have factor := coordinates.massAdjoint_factor mass adjoint
  constructor
  · intro exactRows
    ext d
    have h := LinearMap.congr_fun exactRows (D d)
    change T (P (D d) + L (F (D d))) = T (A (D d)) at h
    have extracted : F (D d) = d := LinearMap.congr_fun coordinates.extract_detail d
    have old : A (D d) = 0 := LinearMap.congr_fun coordinates.old_detail d
    rw [extracted, old, map_zero, map_add, add_eq_zero_iff_eq_neg'] at h
    exact h
  · intro exactRows
    ext x
    have correction : T (L (F x)) = -T (P (D (F x))) := LinearMap.congr_fun exactRows (F x)
    have project : P x = A x + P (D (F x)) := LinearMap.congr_fun factor x
    change T (P x + L (F x)) = T (A x)
    simp only [project, map_add, correction, add_neg_cancel_right]

omit [IsStrictOrderedRing K] in
/-- An allowed correction is curl-free and supplies the simultaneous exterior discrepancy. -/
theorem admissible_iff_detail (mass : NestedMass Mc Mf I) (coordinates : DetailCoordinates I A D F)
    (adjoint : IsAdjointPair Mc Mf I P) {curl : C →ₗ[K] B} {exterior : C →ₗ[K] Y}
    (globalCurl : curl.comp (P.comp D) = 0) (L : W →ₗ[K] C) :
    Admissible I A curl exterior (P + L.comp F) ↔
      curl.comp L = 0 ∧ exterior.comp L = -(exterior.comp (P.comp D)) := by
  have reproduce : (P + L.comp F).comp I = LinearMap.id := by
    rw [LinearMap.add_comp, mass.leftInverse adjoint, LinearMap.comp_assoc,
      coordinates.extract_injection, LinearMap.comp_zero, add_zero]
  have curl_iff := (cancel_detail (T := curl) (L := L) coordinates adjoint mass)
  rw [globalCurl, neg_zero] at curl_iff
  have copies_iff := (cancel_detail (T := exterior) (L := L) coordinates adjoint mass)
  exact ⟨fun h => ⟨curl_iff.mp h.circulation, copies_iff.mp h.copies⟩,
    fun h => ⟨reproduce, curl_iff.mpr h.1, copies_iff.mpr h.2⟩⟩

omit [IsStrictOrderedRing K] in
/-- In old-edge coordinates the same map adds only the checked projected writes. -/
theorem write_factor (mass : NestedMass Mc Mf I) (coordinates : DetailCoordinates I A D F)
    (adjoint : IsAdjointPair Mc Mf I P) (L : W →ₗ[K] C) :
    P + L.comp F = A + (P.comp D + L).comp F := by
  rw [LinearMap.add_comp, ← add_assoc, ← coordinates.massAdjoint_factor mass adjoint]

theorem original_budget_iff_detail (mass : NestedMass Mc Mf I)
    (coordinates : DetailCoordinates I A D F) (adjoint : IsAdjointPair Mc Mf I P)
    {curl : C →ₗ[K] B} {exterior : C →ₗ[K] Y} (globalCurl : curl.comp (P.comp D) = 0)
    {ε : K} (budget : 0 ≤ ε) :
    (∃ R : E →ₗ[K] C, Admissible I A curl exterior R ∧
      ∀ x, Mc (R x) (R x) ≤ (1 + ε) * Mf x x) ↔
    ∃ L : W →ₗ[K] C, curl.comp L = 0 ∧ exterior.comp L = -(exterior.comp (P.comp D)) ∧
      ∀ d, Mc (L d) (L d) ≤ ε * detailSchur Mf I P D d d := by
  constructor
  · rintro ⟨R, admitted, gain⟩
    let L := R.comp (orthogonalDetails I P D)
    have factor : R = P + L.comp F := correction_of_reproduction mass coordinates adjoint admitted.reproduces
    rw [factor] at admitted gain
    obtain ⟨closed, copied⟩ := (admissible_iff_detail mass coordinates adjoint globalCurl L).mp admitted
    exact ⟨L, closed, copied, (gain_iff_detail mass coordinates adjoint L budget).mp gain⟩
  · rintro ⟨L, closed, copied, gain⟩
    exact ⟨P + L.comp F, (admissible_iff_detail mass coordinates adjoint globalCurl L).mpr ⟨closed, copied⟩,
      (gain_iff_detail mass coordinates adjoint L budget).mpr gain⟩

/-- Verify the writable correction and apply it directly in original edge coordinates. -/
theorem writes_certify (mass : NestedMass Mc Mf I) (coordinates : DetailCoordinates I A D F)
    (adjoint : IsAdjointPair Mc Mf I P) {curl : C →ₗ[K] B} {exterior : C →ₗ[K] Y}
    (globalCurl : curl.comp (P.comp D) = 0) (T : W →ₗ[K] C)
    (closed : curl.comp T = 0) (copies : exterior.comp T = 0)
    {ε : K} (budget : 0 ≤ ε)
    (gain : ∀ d, Mc ((T - P.comp D) d) ((T - P.comp D) d) ≤ ε * detailSchur Mf I P D d d) :
    Admissible I A curl exterior (A + T.comp F) ∧
      ∀ x, Mc ((A + T.comp F) x) ((A + T.comp F) x) ≤ (1 + ε) * Mf x x := by
  let L := T - P.comp D
  have applied : P + L.comp F = A + T.comp F := by
    rw [write_factor mass coordinates adjoint L, show P.comp D + L = T by dsimp [L]; abel]
  rw [← applied]
  refine ⟨(admissible_iff_detail mass coordinates adjoint globalCurl L).mpr ⟨?_, ?_⟩,
    (gain_iff_detail mass coordinates adjoint L budget).mpr gain⟩
  · rw [show L = T - P.comp D from rfl, LinearMap.comp_sub, closed, globalCurl, sub_self]
  · rw [show L = T - P.comp D from rfl, LinearMap.comp_sub, copies, zero_sub]

/-- A strict violation from the two mass solves rules out even nonlinear maps with these fixed rows. -/
theorem dual_bound (mass : NestedMass Mc Mf I) (coordinates : DetailCoordinates I A D F)
    (adjoint : IsAdjointPair Mc Mf I P) {curl : C →ₗ[K] B} {exterior : C →ₗ[K] Y}
    (globalCurl : curl.comp (P.comp D) = 0) {ε : K} {R : E → C}
    (circulation : ∀ x, curl (R x) = curl (A x))
    (copies : ∀ x, exterior (R x) = exterior (A x))
    (gain : ∀ x, Mc (R x) (R x) ≤ (1 + ε) * Mf x x)
    (y : Dual K Y) {u : C} {w : W}
    (coarseLift : ∀ z ∈ LinearMap.ker curl, Mc u z = y (exterior z))
    (detailLift : ∀ d, detailSchur Mf I P D w d = -y (exterior (P (D d)))) :
    detailSchur Mf I P D w w ≤ ε * Mc u u := by
  let original : C × W → E := fun v => I v.1 + orthogonalDetails I P D v.2
  let discrepancy : W →ₗ[K] K := -(y.comp (exterior.comp (P.comp D)))
  have factor := coordinates.massAdjoint_factor mass adjoint
  have keeps : RemeshingRelaxedCopy.CopiesWith (LinearMap.ker curl) (y.comp exterior)
      discrepancy (R ∘ original) := by
    intro c d
    obtain ⟨projection, extracted, _⟩ := orthogonal_input mass coordinates adjoint c d
    have agglomerated : A (original (c, d)) = c - P (D d) := by
      have split := LinearMap.congr_fun factor (original (c, d))
      change P (I c + orthogonalDetails I P D d) =
        A (original (c, d)) + P (D (F (I c + orthogonalDetails I P D d))) at split
      rw [projection, extracted] at split
      exact eq_sub_iff_add_eq.mpr split.symm
    have noCurl : curl (P (D d)) = 0 := LinearMap.congr_fun globalCurl d
    change R (original (c, d)) - c ∈ LinearMap.ker curl ∧
      y (exterior (R (original (c, d)) - c)) = -y (exterior (P (D d)))
    constructor
    · rw [LinearMap.mem_ker, map_sub, circulation, agglomerated, map_sub, noCurl, sub_zero, sub_self]
    · simp only [map_sub, copies, agglomerated]
      abel
  have transformed : RemeshingRelaxedCopy.SquaredGainAtMost Mc (detailSchur Mf I P D)
      (R ∘ original) (1 + ε) := by
    rintro ⟨c, d⟩
    obtain ⟨_, _, energy⟩ := orthogonal_input mass coordinates adjoint c d
    simpa only [original, RemeshingRelaxedCopy.SquaredGainAtMost, Function.comp_apply,
      PassiveFeedback.productForm_apply, energy] using gain (original (c, d))
  by_cases zero : u = 0
  · obtain ⟨allowed, rows⟩ := keeps 0 w
    have eq := coarseLift _ allowed
    change Mc u _ = y (exterior _) at eq
    rw [zero, BilinForm.zero_left] at eq
    change y (exterior _) = -y (exterior (P (D w))) at rows
    rw [detailLift, ← rows, ← eq, zero, BilinForm.zero_left, mul_zero]
  · have positive := mass.coarseMetric.pos u zero
    have lower := RemeshingRelaxedCopy.lower_bound (metric_psd mass.coarseMetric)
      (metric_psd (coordinates.detailSchur_metric mass)) coarseLift detailLift positive keeps transformed
    exact (div_le_iff₀ positive).mp (le_of_add_le_add_left lower)

section Magnetic

variable {Bf : Type*} [AddCommGroup Bf] [Module K Bf]
  {Nc : BilinForm K B} {Nf : BilinForm K Bf} {R : E →ₗ[K] C} {O : Bf →ₗ[K] B}

/-- The original magnetic flux sum has already passed the unit physical budget. -/
theorem total_budget_iff_electric (fineMagnetic : IsMetric Nf)
    (flux : EnergyNonincreasing Nc Nf O) {ε : K} (budget : 0 ≤ ε) :
    (∀ x b, productForm Mc Nc (R x, O b) (R x, O b) ≤
      (1 + ε) * productForm Mf Nf (x, b) (x, b)) ↔
        ∀ x, Mc (R x) (R x) ≤ (1 + ε) * Mf x x := by
  constructor
  · intro total x
    simpa only [PassiveFeedback.productForm_apply, map_zero, BilinForm.zero_left, add_zero] using total x 0
  · intro electric x b
    have relaxed : Nc (O b) (O b) ≤ (1 + ε) * Nf b b := (flux b).trans
      (le_mul_of_one_le_left (energy_nonneg fineMagnetic b) (le_add_of_nonneg_right budget))
    simpa only [PassiveFeedback.productForm_apply, mul_add] using add_le_add (electric x) relaxed

end Magnetic

end Max.RemeshingWriteHaloBudget

/-- info: 'Max.RemeshingWriteHaloBudget.original_budget_iff_detail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloBudget.original_budget_iff_detail

/-- info: 'Max.RemeshingWriteHaloBudget.writes_certify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloBudget.writes_certify

/-- info: 'Max.RemeshingWriteHaloBudget.dual_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloBudget.dual_bound
