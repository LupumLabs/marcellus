import Max.Remeshing.RemeshingWriteHaloJoint

/-! # Minimum original-mass write-halo lifts with one period

Work in the closed coarse space, with its inherited mass. A normalized harmonic cochain
splits a closed cochain into its zero-period part and its period times the representative.
The copied rows determine which periods are feasible. All least lifts below use those rows
on their actual range, so duplicate rows and disconnected exteriors are allowed.
-/

namespace Max.RemeshingWriteHaloPeriod

open LinearMap (BilinForm)
open Module (Dual)
open PassiveFeedback (IsMetric)
open RemeshingJointCopy
open RemeshingWriteHalo (riesz)

set_option autoImplicit false

variable {K V Row D : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup Row] [Module K Row]
  [AddCommGroup D] [Module K D]
  {M : BilinForm K V} {J : V →ₗ[K] Row} {Γ : Dual K V} {h : V}

/-- A closed representative of period one perpendicular to all zero-period cochains. -/
structure IsHarmonic (M : BilinForm K V) (Γ : Dual K V) (h : V) : Prop where
  normalized : Γ h = 1
  orthogonal : ∀ g, Γ g = 0 → M h g = 0

/-- Copy observations achievable by the zero-period part of a closed cochain. -/
abbrev zeroPeriodRows (J : V →ₗ[K] Row) (Γ : Dual K V) := J.domRestrict (LinearMap.ker Γ)

/-- Compatibility at a prescribed period is an image test on the original copied rows. -/
theorem prescribed_feasible_iff (one : Γ h = 1) (b : Row) (t : K) :
    (∃ z, J z = b ∧ Γ z = t) ↔ b - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ) := by
  constructor
  · rintro ⟨z, copies, period⟩
    refine ⟨⟨z - t • h, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
    · rw [map_sub, map_smul, period, one, smul_eq_mul, mul_one, sub_self]
    · change J (z - t • h) = _
      rw [map_sub, map_smul, copies]
  · rintro ⟨g, trace⟩
    refine ⟨(g : V) + t • h, ?_, ?_⟩
    · change J (g : V) = b - t • J h at trace
      rw [map_add, map_smul, trace, sub_add_cancel]
    · rw [map_add, map_smul, LinearMap.mem_ker.mp g.property, one, smul_eq_mul, mul_one, zero_add]

/-- If a zero-period cochain copies the harmonic trace, every period is feasible
for precisely the discrepancies in the zero-period row image. -/
theorem free_period_feasible_iff (one : Γ h = 1)
    (free : J h ∈ LinearMap.range (zeroPeriodRows J Γ)) (b : Row) (t : K) :
    (∃ z, J z = b ∧ Γ z = t) ↔ b ∈ LinearMap.range (zeroPeriodRows J Γ) := by
  rw [prescribed_feasible_iff one]
  have scaled := (LinearMap.range (zeroPeriodRows J Γ)).smul_mem t free
  exact ⟨fun diff => sub_add_cancel b (t • J h) ▸
    (LinearMap.range (zeroPeriodRows J Γ)).add_mem diff scaled,
    fun inRange => (LinearMap.range (zeroPeriodRows J Γ)).sub_mem inRange scaled⟩

theorem zeroPeriodRows_range_of_free (one : Γ h = 1)
    (free : J h ∈ LinearMap.range (zeroPeriodRows J Γ)) :
    LinearMap.range J = LinearMap.range (zeroPeriodRows J Γ) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact (free_period_feasible_iff one free (J z) (Γ z)).mp ⟨z, rfl, rfl⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨(g : V), rfl⟩

private theorem eq_period_of_forced (forced : J h ∉ LinearMap.range (zeroPeriodRows J Γ))
    {b : Row} {s t : K}
    (left : b - s • J h ∈ LinearMap.range (zeroPeriodRows J Γ))
    (right : b - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ)) : s = t := by
  by_contra different
  let G := LinearMap.range (zeroPeriodRows J Γ)
  have scaled : (s - t) • J h ∈ G := by
    rw [sub_smul]
    convert G.sub_mem right left using 1
    abel
  have nonzero := sub_ne_zero.mpr different
  apply forced
  simpa only [smul_smul, inv_mul_cancel₀ nonzero, one_smul] using G.smul_mem (s - t)⁻¹ scaled

/-- A compatible discrepancy fixes exactly one period when the harmonic trace lies
outside the zero-period row image. -/
theorem forced_period_unique (one : Γ h = 1)
    (forced : J h ∉ LinearMap.range (zeroPeriodRows J Γ)) {b : Row}
    (compatible : b ∈ LinearMap.range J) : ∃! t, ∃ z, J z = b ∧ Γ z = t := by
  obtain ⟨z, copies⟩ := compatible
  refine ⟨Γ z, ⟨z, copies, rfl⟩, fun s feasible => ?_⟩
  exact eq_period_of_forced forced ((prescribed_feasible_iff one b s).mp feasible)
    ((prescribed_feasible_iff one b (Γ z)).mp ⟨z, copies, rfl⟩)

/-- Exactly the forced case admits a row multiplier which annihilates all copied
zero-period cochains and detects the harmonic representative. -/
theorem forced_iff_detecting_row :
    J h ∉ LinearMap.range (zeroPeriodRows J Γ) ↔
      ∃ y : Dual K Row, y.comp (zeroPeriodRows J Γ) = 0 ∧ y (J h) ≠ 0 := by
  constructor
  · intro outside
    by_contra absent
    apply outside
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro y annihilates
    rw [Submodule.mem_dualAnnihilator] at annihilates
    by_contra detects
    exact absent ⟨y, LinearMap.ext fun g => annihilates _ (LinearMap.mem_range_self _ g), detects⟩
  · rintro ⟨y, relation, detects⟩ ⟨g, trace⟩
    exact detects (trace ▸ LinearMap.congr_fun relation g)

/-- A combination of copied rows annihilating zero-period cochains reads the forced
period as the observed sum divided by its value on the normalized representative. -/
theorem period_eq_of_detecting_row (one : Γ h = 1) (y : Dual K Row)
    (relation : y.comp (zeroPeriodRows J Γ) = 0) (detects : y (J h) ≠ 0)
    {b : Row} {z : V} (copies : J z = b) : Γ z = y b / y (J h) := by
  obtain ⟨g, trace⟩ := (prescribed_feasible_iff one b (Γ z)).mp ⟨z, copies, rfl⟩
  have zero : y (b - Γ z • J h) = 0 := trace ▸ LinearMap.congr_fun relation g
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at zero
  exact (eq_div_iff detects).mpr zero.symm

theorem combined_rows_iff {B : D →ₗ[K] Row} {T : Dual K D} {L : D →ₗ[K] V} :
    (J.prod Γ).comp L = B.prod T ↔ J.comp L = B ∧ Γ.comp L = T := by
  constructor
  · intro rows
    exact ⟨LinearMap.ext fun d => congrArg Prod.fst (LinearMap.congr_fun rows d),
      LinearMap.ext fun d => congrArg Prod.snd (LinearMap.congr_fun rows d)⟩
  · rintro ⟨copies, periods⟩
    exact LinearMap.ext fun d => Prod.ext (LinearMap.congr_fun copies d) (LinearMap.congr_fun periods d)

theorem combined_compatible_iff (one : Γ h = 1) (B : D →ₗ[K] Row) (T : Dual K D) :
    LinearMap.range (B.prod T) ≤ LinearMap.range (J.prod Γ) ↔
      ∀ d, B d - T d • J h ∈ LinearMap.range (zeroPeriodRows J Γ) := by
  constructor
  · intro compatible d
    obtain ⟨z, rows⟩ := compatible (LinearMap.mem_range_self (B.prod T) d)
    exact (prescribed_feasible_iff one _ _).mp ⟨z, congrArg Prod.fst rows, congrArg Prod.snd rows⟩
  · rintro attainable _ ⟨d, rfl⟩
    obtain ⟨z, copies, period⟩ := (prescribed_feasible_iff one _ _).mpr (attainable d)
    exact ⟨z, Prod.ext copies period⟩

section Metric

variable [LinearOrder K] [FiniteDimensional K V] (hM : IsMetric M)

include hM in
/-- Every nonzero period on the finite-dimensional closed space has a unique
normalized harmonic representative in the original metric. -/
theorem exists_unique_harmonic (Γ : Dual K V) (nonzero : Γ ≠ 0) :
    ∃! h, IsHarmonic M Γ h := by
  let r := riesz hM Γ
  have pairing (x : V) : M r x = Γ x := RemeshingWriteHalo.riesz_apply hM Γ x
  have rn : r ≠ 0 := by
    intro zr
    apply nonzero
    ext x
    rw [LinearMap.zero_apply, ← pairing, zr, BilinForm.zero_left]
  have energy := (hM.pos r rn).ne'
  let h := (M r r)⁻¹ • r
  have harmonic : IsHarmonic M Γ h := by
    constructor
    · change Γ ((M r r)⁻¹ • r) = 1
      rw [map_smul, smul_eq_mul, ← pairing r, inv_mul_cancel₀ energy]
    · intro g zero
      change M ((M r r)⁻¹ • r) g = 0
      rw [BilinForm.smul_left, pairing g, zero, mul_zero]
  refine ⟨h, harmonic, fun z other => ?_⟩
  have zero : Γ (z - h) = 0 := by rw [map_sub, harmonic.normalized, other.normalized, sub_self]
  by_contra different
  have positive := hM.pos (z - h) (sub_ne_zero.mpr different)
  rw [BilinForm.sub_left, other.orthogonal _ zero, harmonic.orthogonal _ zero, sub_self] at positive
  exact (lt_irrefl _) positive

/-- The linear minimum-mass zero-period extension, defined on attainable copied values. -/
noncomputable def zeroPeriodLift (J : V →ₗ[K] Row) (Γ : Dual K V) :
    LinearMap.range (zeroPeriodRows J Γ) →ₗ[K] LinearMap.ker Γ :=
  leastLift (restrictMetric hM (LinearMap.ker Γ)) (zeroPeriodRows J Γ)
    (LinearMap.range (zeroPeriodRows J Γ)).subtype (Submodule.range_subtype _).le

theorem zeroPeriodLift_copies (r : LinearMap.range (zeroPeriodRows J Γ)) :
    J (zeroPeriodLift hM J Γ r) = r := by
  unfold zeroPeriodLift
  exact LinearMap.congr_fun (leastLift_copies (restrictMetric hM (LinearMap.ker Γ))
    (zeroPeriodRows J Γ) _ (Submodule.range_subtype _).le) r

theorem zeroPeriodLift_stationary (r : LinearMap.range (zeroPeriodRows J Γ)) {k : V}
    (period : Γ k = 0) (copies : J k = 0) : M (zeroPeriodLift hM J Γ r) k = 0 := by
  unfold zeroPeriodLift
  exact leastLift_stationary (restrictMetric hM (LinearMap.ker Γ)) (zeroPeriodRows J Γ) _
    (Submodule.range_subtype _).le r ⟨k, LinearMap.mem_ker.mpr period⟩ copies

/-- Lift the residual copied values in the zero-period space and add the specified
multiple of the harmonic cochain. -/
noncomputable def prescribedLift (J : V →ₗ[K] Row) (Γ : Dual K V) (h : V) (b : Row) (t : K)
    (feasible : b - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ)) : V :=
  (zeroPeriodLift hM J Γ ⟨_, feasible⟩ : V) + t • h

theorem prescribedLift_rows (one : Γ h = 1) {b : Row} {t : K}
    (feasible : b - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ)) :
    let v := prescribedLift hM J Γ h b t feasible
    J v = b ∧ Γ v = t := by
  dsimp only [prescribedLift]
  constructor
  · rw [map_add, map_smul, zeroPeriodLift_copies, sub_add_cancel]
  · rw [map_add, map_smul, LinearMap.mem_ker.mp (zeroPeriodLift hM J Γ _).property, one,
      smul_eq_mul, mul_one, zero_add]

include hM in
/-- Simultaneous feasibility for a prescribed *linear* period requires exactly the
zero-period image test on each detail, including all relations among dependent rows. -/
theorem prescribed_map_feasible_iff (one : Γ h = 1) (B : D →ₗ[K] Row) (T : Dual K D) :
    (∃ L : D →ₗ[K] V, J.comp L = B ∧ Γ.comp L = T) ↔
      ∀ d, B d - T d • J h ∈ LinearMap.range (zeroPeriodRows J Γ) := by
  rw [← combined_compatible_iff one B T, ← feasible_iff_compatible hM (J.prod Γ) (B.prod T)]
  exact exists_congr fun _ => combined_rows_iff.symm

private theorem prescribedLift_stationary (harmonic : IsHarmonic M Γ h) {b : Row} {t : K}
    (feasible : b - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ)) {k : V}
    (period : Γ k = 0) (copies : J k = 0) : M (prescribedLift hM J Γ h b t feasible) k = 0 := by
  rw [prescribedLift, BilinForm.add_left, BilinForm.smul_left,
    zeroPeriodLift_stationary hM _ period copies, harmonic.orthogonal _ period, mul_zero, add_zero]

/-- Exact mass of any lift at a specified compatible period. The first summand is the
mass of the unique minimizer and the last is the squared distance from it. -/
theorem prescribedLift_energy_split (harmonic : IsHarmonic M Γ h) {b : Row} {t : K}
    (feasible : b - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ)) {z : V}
    (copies : J z = b) (period : Γ z = t) :
    let v := prescribedLift hM J Γ h b t feasible
    M z z = M v v + M (z - v) (z - v) := by
  obtain ⟨rows, normalized⟩ := prescribedLift_rows hM harmonic.normalized feasible
  apply energy_split_of_stationary hM (J := J.prod Γ) (Prod.ext (copies.trans rows.symm)
    (period.trans normalized.symm))
  intro k homogeneous
  exact prescribedLift_stationary hM harmonic feasible (congrArg Prod.snd homogeneous)
    (congrArg Prod.fst homogeneous)

private theorem eq_prescribed_of_stationary (harmonic : IsHarmonic M Γ h) {b : Row} {t : K}
    (feasible : b - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ)) {z : V}
    (copies : J z = b) (period : Γ z = t) (stationary : ∀ k, J k = 0 → Γ k = 0 → M z k = 0) :
    z = prescribedLift hM J Γ h b t feasible := by
  let v := prescribedLift hM J Γ h b t feasible
  obtain ⟨rows, normalized⟩ := prescribedLift_rows hM harmonic.normalized feasible
  have sameCopies : J (z - v) = 0 := by rw [map_sub, copies, rows, sub_self]
  have samePeriod : Γ (z - v) = 0 := by rw [map_sub, period, normalized, sub_self]
  by_contra different
  have positive := hM.pos (z - v) (sub_ne_zero.mpr different)
  rw [BilinForm.sub_left, stationary _ sameCopies samePeriod,
    prescribedLift_stationary hM harmonic feasible samePeriod sameCopies, sub_self] at positive
  exact (lt_irrefl _) positive

/-- Appending a prescribed period row to the joint solver gives exactly the
zero-period residual lift plus the prescribed harmonic multiple. -/
theorem combined_leastLift_apply (harmonic : IsHarmonic M Γ h)
    (B : D →ₗ[K] Row) (T : Dual K D)
    (compatible : LinearMap.range (B.prod T) ≤ LinearMap.range (J.prod Γ)) (d : D) :
    leastLift hM (J.prod Γ) (B.prod T) compatible d =
      prescribedLift hM J Γ h (B d) (T d) ((combined_compatible_iff harmonic.normalized B T).mp compatible d) := by
  have rows := LinearMap.congr_fun (leastLift_copies hM _ _ compatible) d
  exact eq_prescribed_of_stationary hM harmonic _ (congrArg Prod.fst rows) (congrArg Prod.snd rows)
    (fun k copies period => leastLift_stationary hM _ _ compatible d k (Prod.ext copies period))

/-- When the copies force a period, its prescribed lift is already the copy-only
minimum. The reported compatible scalar can, for example, come from a winding cycle. -/
theorem leastLift_apply_of_forced (harmonic : IsHarmonic M Γ h)
    (forced : J h ∉ LinearMap.range (zeroPeriodRows J Γ))
    (B : D →ₗ[K] Row) (compatible : LinearMap.range B ≤ LinearMap.range J)
    (d : D) (t : K) (feasible : B d - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ)) :
    leastLift hM J B compatible d = prescribedLift hM J Γ h (B d) t feasible := by
  let v := leastLift hM J B compatible d
  have copies : J v = B d := LinearMap.congr_fun (leastLift_copies hM J B compatible) d
  have period := eq_period_of_forced forced
    ((prescribed_feasible_iff harmonic.normalized (B d) (Γ v)).mp ⟨v, copies, rfl⟩) feasible
  exact eq_prescribed_of_stationary hM harmonic feasible copies period
    (fun k hk _ => leastLift_stationary hM J B compatible d k hk)

/-- Zero discrepancy has zero minimum correction, including for an empty copy mask. -/
theorem leastLift_zero_discrepancy (J : V →ₗ[K] Row) (B : D →ₗ[K] Row)
    (compatible : LinearMap.range B ≤ LinearMap.range J) {d : D} (zero : B d = 0) :
    leastLift hM J B compatible d = 0 := by
  let v := leastLift hM J B compatible d
  have copies : J v = 0 := (LinearMap.congr_fun (leastLift_copies hM J B compatible) d).trans zero
  by_contra nonzero
  exact (hM.pos v nonzero).ne' (leastLift_stationary hM J B compatible d v copies)

/-- If the harmonic representative is invisible to all copied rows then the copy-only
minimum has period zero, for every compatible detail. -/
theorem leastLift_zero_period_of_zero_trace (harmonic : IsHarmonic M Γ h) (trace : J h = 0)
    (B : D →ₗ[K] Row) (compatible : LinearMap.range B ≤ LinearMap.range J) (d : D) :
    Γ (leastLift hM J B compatible d) = 0 := by
  let v := leastLift hM J B compatible d
  have zero : Γ (v - Γ v • h) = 0 := by rw [map_sub, map_smul, harmonic.normalized, smul_eq_mul,
    mul_one, sub_self]
  have normal : M v h = 0 := leastLift_stationary hM J B compatible d h trace
  have pair := harmonic.orthogonal _ zero
  rw [BilinForm.sub_right, BilinForm.smul_right, hM.symm.eq h v, normal, zero_sub, neg_eq_zero] at pair
  have pos := hM.pos h (fun hz => one_ne_zero (harmonic.normalized.symm.trans (hz ▸ Γ.map_zero)))
  exact (mul_eq_zero.mp pair).resolve_right pos.ne'

include hM in
omit [FiniteDimensional K V] in
/-- The harmonic energy and zero-period energy are measured by the same coarse mass. -/
theorem IsHarmonic.mass_split (harmonic : IsHarmonic M Γ h) {g : V} (zero : Γ g = 0) (t : K) :
    M (g + t • h) (g + t • h) = M g g + t ^ 2 * M h h := by
  have pair := harmonic.orthogonal _ zero
  simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left,
    BilinForm.smul_right, hM.symm.eq g h, pair]
  ring

/-- At a prescribed period the exact minimum includes the cost of any residual
copied values left after subtracting the harmonic trace. -/
theorem prescribedLift_energy (harmonic : IsHarmonic M Γ h) {b : Row} {t : K}
    (feasible : b - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ)) :
    let g : V := zeroPeriodLift hM J Γ ⟨_, feasible⟩
    let v := prescribedLift hM J Γ h b t feasible
    M v v = M g g + t ^ 2 * M h h :=
  harmonic.mass_split hM (LinearMap.mem_ker.mp (zeroPeriodLift hM J Γ _).property) t

/-- The copy-only minimum in the forced case is the harmonic cost plus the
minimum zero-period cost of the residual copied values. -/
theorem leastLift_energy_of_forced (harmonic : IsHarmonic M Γ h)
    (forced : J h ∉ LinearMap.range (zeroPeriodRows J Γ))
    (B : D →ₗ[K] Row) (compatible : LinearMap.range B ≤ LinearMap.range J)
    (d : D) (t : K) (feasible : B d - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ)) :
    let g : V := zeroPeriodLift hM J Γ ⟨_, feasible⟩
    let v := leastLift hM J B compatible d
    M v v = M g g + t ^ 2 * M h h := by
  dsimp only
  rw [leastLift_apply_of_forced hM harmonic forced B compatible d t feasible]
  exact prescribedLift_energy hM harmonic feasible

variable [IsStrictOrderedRing K]

/-- The protected harmonic cost is strict exactly when the copied discrepancy leaves
a nonzero residual for the zero-period solve. -/
theorem prescribed_harmonic_bound_strict_iff (harmonic : IsHarmonic M Γ h) {b : Row} {t : K}
    (feasible : b - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ)) :
    let v := prescribedLift hM J Γ h b t feasible
    t ^ 2 * M h h < M v v ↔ b ≠ t • J h := by
  let r : LinearMap.range (zeroPeriodRows J Γ) := ⟨b - t • J h, feasible⟩
  let g : V := zeroPeriodLift hM J Γ r
  have cost := prescribedLift_energy hM harmonic feasible
  change _ < M (prescribedLift hM J Γ h b t feasible) _ ↔ _
  rw [cost]
  change _ < M g g + _ ↔ _
  constructor
  · intro strict equal
    have zero : r = 0 := Subtype.ext (sub_eq_zero.mpr equal)
    have gzero : g = 0 := by simp [g, zero]
    simp [gzero] at strict
  · intro different
    have nonzero : g ≠ 0 := by
      intro zero
      have copies : J g = b - t • J h := zeroPeriodLift_copies hM r
      rw [zero, map_zero] at copies
      exact different (sub_eq_zero.mp copies.symm)
    exact lt_add_of_pos_left _ (hM.pos g nonzero)

/-- Coefficient of the cheapest harmonic correction when its copied values admit a
zero-period lift `w` and the discrepancy admits a zero-period lift `u`. -/
def freeCoefficient (M : BilinForm K V) (h u w : V) : K :=
  M u w / (M h h + M w w)

include hM in
omit [FiniteDimensional K V] in
theorem freeCoefficient_denominator_pos (one : Γ h = 1) (w : V) :
    0 < M h h + M w w := by
  have hpos := hM.pos h (fun zero => one_ne_zero (one.symm.trans (zero ▸ Γ.map_zero)))
  by_cases zero : w = 0
  · simpa [zero] using hpos
  · exact add_pos hpos (hM.pos w zero)

include hM in
omit [FiniteDimensional K V] [IsStrictOrderedRing K] in
private theorem free_direction_pairing (harmonic : IsHarmonic M Γ h) {u w : V}
    (up : Γ u = 0) (wp : Γ w = 0) (t : K) :
    M ((u - t • w) + t • h) (h - w) = t * (M h h + M w w) - M u w := by
  simp only [BilinForm.add_left, BilinForm.sub_left, BilinForm.sub_right, BilinForm.smul_left,
    hM.symm.eq u h, hM.symm.eq w h, harmonic.orthogonal u up, harmonic.orthogonal w wp]
  ring

omit [IsStrictOrderedRing K] in
private theorem prescribedLift_of_free (b w : LinearMap.range (zeroPeriodRows J Γ))
    (trace : (w : Row) = J h) (t : K) :
    let feasible := (LinearMap.range (zeroPeriodRows J Γ)).sub_mem b.property
      ((LinearMap.range (zeroPeriodRows J Γ)).smul_mem t (trace ▸ w.property))
    prescribedLift hM J Γ h b t feasible =
      ((zeroPeriodLift hM J Γ b : V) - t • (zeroPeriodLift hM J Γ w : V)) + t • h := by
  dsimp only [prescribedLift]
  have feasible : (b : Row) - t • J h ∈ LinearMap.range (zeroPeriodRows J Γ) := by
    rw [← trace]
    exact (b - t • w).property
  have residual : (⟨(b : Row) - t • J h, feasible⟩ : LinearMap.range (zeroPeriodRows J Γ)) =
      b - t • w := Subtype.ext (by change (b : Row) - t • J h = (b : Row) - t • (w : Row); rw [trace])
  rw [residual, map_sub, map_smul]
  rfl

/-- In the free case two minimum zero-period solves give the unconstrained minimum
on every detail. The closed least lift is linear in the original detail coordinates. -/
theorem leastLift_apply_of_free (harmonic : IsHarmonic M Γ h)
    (free : J h ∈ LinearMap.range (zeroPeriodRows J Γ))
    (B : D →ₗ[K] Row) (compatible : LinearMap.range B ≤ LinearMap.range J) (d : D) :
    let b : LinearMap.range (zeroPeriodRows J Γ) := ⟨B d, zeroPeriodRows_range_of_free
      harmonic.normalized free ▸ compatible (LinearMap.mem_range_self B d)⟩
    let u : V := zeroPeriodLift hM J Γ b
    let w : V := zeroPeriodLift hM J Γ ⟨J h, free⟩
    let t := freeCoefficient M h u w
    leastLift hM J B compatible d = (u - t • w) + t • h := by
  let b : LinearMap.range (zeroPeriodRows J Γ) := ⟨B d, zeroPeriodRows_range_of_free
    harmonic.normalized free ▸ compatible (LinearMap.mem_range_self B d)⟩
  let trace : LinearMap.range (zeroPeriodRows J Γ) := ⟨J h, free⟩
  let u : V := zeroPeriodLift hM J Γ b
  let w : V := zeroPeriodLift hM J Γ trace
  let v := leastLift hM J B compatible d
  let s := Γ v
  have up : Γ u = 0 := LinearMap.mem_ker.mp (zeroPeriodLift hM J Γ b).property
  have wp : Γ w = 0 := LinearMap.mem_ker.mp (zeroPeriodLift hM J Γ trace).property
  have copies : J v = B d := LinearMap.congr_fun (leastLift_copies hM J B compatible) d
  have stationary := leastLift_stationary hM J B compatible d
  have realized : v = (u - s • w) + s • h :=
    (eq_prescribed_of_stationary hM harmonic _ copies rfl (fun k hk _ => stationary k hk)).trans
      (prescribedLift_of_free hM b trace rfl s)
  have direction : J (h - w) = 0 := by
    rw [map_sub, show J w = J h from zeroPeriodLift_copies hM trace, sub_self]
  have normal : M v (h - w) = 0 := stationary _ direction
  rw [realized, free_direction_pairing hM harmonic up wp] at normal
  have coefficient : s = freeCoefficient M h u w :=
    (eq_div_iff (freeCoefficient_denominator_pos hM harmonic.normalized w).ne').mpr
      (sub_eq_zero.mp normal)
  change v = (u - freeCoefficient M h u w • w) + freeCoefficient M h u w • h
  rw [← coefficient]
  exact realized

include hM in
omit [FiniteDimensional K V] in
/-- The free harmonic solve saves the squared cross pairing divided by the sum of
the harmonic and zero-period trace energies. -/
theorem free_minimum_energy (harmonic : IsHarmonic M Γ h) (u w : LinearMap.ker Γ) :
    let t := freeCoefficient M h u w
    let v := ((u : V) - t • (w : V)) + t • h
    M v v = M u u - (M u w) ^ 2 / (M h h + M w w) := by
  let t := freeCoefficient M h u w
  have zero : Γ ((u : V) - t • (w : V)) = 0 :=
    LinearMap.mem_ker.mp ((LinearMap.ker Γ).sub_mem u.property ((LinearMap.ker Γ).smul_mem t w.property))
  change M (((u : V) - t • (w : V)) + t • h) _ = _
  rw [harmonic.mass_split hM zero, BilinForm.sub_left, BilinForm.sub_right,
    BilinForm.smul_left, BilinForm.sub_right, BilinForm.smul_right, BilinForm.smul_right,
    hM.symm.eq (w : V) u]
  dsimp only [t, freeCoefficient]
  field_simp [(freeCoefficient_denominator_pos hM harmonic.normalized (w : V)).ne']
  ring

include hM in
omit [FiniteDimensional K V] in
/-- A freely chosen period strictly improves a feasible least zero-period lift exactly
when the two zero-period solves have nonzero mass pairing. -/
theorem free_minimum_strict_iff (harmonic : IsHarmonic M Γ h) (u w : LinearMap.ker Γ) :
    let t := freeCoefficient M h u w
    let v := ((u : V) - t • (w : V)) + t • h
    M v v < M u u ↔ M u w ≠ 0 := by
  dsimp only
  rw [free_minimum_energy hM harmonic]
  constructor
  · intro strict zero
    simp [zero] at strict
  · intro nonzero
    exact sub_lt_self _ (div_pos (sq_pos_of_ne_zero nonzero)
      (freeCoefficient_denominator_pos hM harmonic.normalized (w : V)))

/-- The exact copy-only minimum energy from the two zero-period solves. -/
noncomputable def freeEnergy (J : V →ₗ[K] Row) (Γ : Dual K V) (h : V)
    (free : J h ∈ LinearMap.range (zeroPeriodRows J Γ)) (b : LinearMap.range (zeroPeriodRows J Γ)) : K :=
  let u : V := zeroPeriodLift hM J Γ b
  let w : V := zeroPeriodLift hM J Γ ⟨J h, free⟩
  M u u - (M u w) ^ 2 / (M h h + M w w)

theorem leastLift_energy_of_free (harmonic : IsHarmonic M Γ h)
    (free : J h ∈ LinearMap.range (zeroPeriodRows J Γ))
    (B : D →ₗ[K] Row) (compatible : LinearMap.range B ≤ LinearMap.range J) (d : D) :
    let b : LinearMap.range (zeroPeriodRows J Γ) := ⟨B d, zeroPeriodRows_range_of_free
      harmonic.normalized free ▸ compatible (LinearMap.mem_range_self B d)⟩
    let v := leastLift hM J B compatible d
    M v v = freeEnergy hM J Γ h free b := by
  dsimp only
  rw [leastLift_apply_of_free hM harmonic free B compatible d]
  exact free_minimum_energy hM harmonic _ _

variable [FiniteDimensional K D] {S : BilinForm K D}

/-- An explicitly prescribed period contributes one row to the joint primal and dual
budget test. The detail mass and coarse Riesz solve still use the original metrics. -/
theorem prescribed_budget_iff_dual (hS : IsMetric S) (J : V →ₗ[K] Row) (Γ : Dual K V)
    (B : D →ₗ[K] Row) (T : Dual K D) {ε : K} (budget : 0 ≤ ε) :
    (∃ L : D →ₗ[K] V, J.comp L = B ∧ Γ.comp L = T ∧
      ∀ d, M (L d) (L d) ≤ ε * S d d) ↔
    ∀ y : Dual K (Row × K),
      let w := riesz hS (y.comp (B.prod T))
      let u := riesz hM (y.comp (J.prod Γ))
      S w w ≤ ε * M u u := by
  rw [← budget_iff_dual hM hS (J.prod Γ) (B.prod T) budget]
  constructor
  · rintro ⟨L, copies, periods, bound⟩
    exact ⟨L, combined_rows_iff.mpr ⟨copies, periods⟩, bound⟩
  · rintro ⟨L, rows, bound⟩
    exact ⟨L, (combined_rows_iff.mp rows).1, (combined_rows_iff.mp rows).2, bound⟩

/-- The minimum joint lift gives the equivalent primal certificate as a semidefinite
slack in the unchanged detail mass. -/
theorem prescribed_budget_iff_slack (hS : IsMetric S) (J : V →ₗ[K] Row) (Γ : Dual K V)
    (B : D →ₗ[K] Row) (T : Dual K D)
    (compatible : LinearMap.range (B.prod T) ≤ LinearMap.range (J.prod Γ)) {ε : K} (budget : 0 ≤ ε) :
    (∃ L : D →ₗ[K] V, J.comp L = B ∧ Γ.comp L = T ∧
      ∀ d, M (L d) (L d) ≤ ε * S d d) ↔
    let L := leastLift hM (J.prod Γ) (B.prod T) compatible
    (ε • S - M.comp L L).IsPosSemidef :=
  (prescribed_budget_iff_dual hM hS J Γ B T budget).trans
    ((leastLift_budget_iff_dual hM hS _ _ compatible budget).symm.trans
      (budget_iff_slack_psd hM hS _ ε))

end Metric

section OriginalGain

open RemeshingWriteHalo
open RemeshingWriteHaloBudget (Admissible)

variable {Face E : Type*} [AddCommGroup Face] [Module K Face] [AddCommGroup E] [Module K E]
  {curl : V →ₗ[K] Face}

/-- The negative projected detail is a feasible closed lift of the exterior discrepancy. -/
theorem closed_discrepancy_compatible (exterior : V →ₗ[K] Row) {Q : D →ₗ[K] V}
    (closed : curl.comp Q = 0) :
    LinearMap.range (-(exterior.comp Q)) ≤ LinearMap.range (exterior.domRestrict (LinearMap.ker curl)) := by
  rintro _ ⟨d, rfl⟩
  refine ⟨⟨-Q d, LinearMap.mem_ker.mpr ?_⟩, map_neg exterior (Q d)⟩
  rw [map_neg, show curl (Q d) = 0 from LinearMap.congr_fun closed d, neg_zero]

variable [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V] [FiniteDimensional K D]
  {Mf : BilinForm K E} {I : V →ₗ[K] E} {A P : E →ₗ[K] V} {det : D →ₗ[K] E} {F : E →ₗ[K] D}

omit [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V] [FiniteDimensional K D] in
/-- Signed subedge telescoping identifies the fine cycle with the old-edge integral.
It vanishes on the original detail columns, so their signed defect is minus the
period of their coarse mass projection. -/
theorem signed_period_defect_eq (coordinates : DetailCoordinates I A det F)
    {finePeriod : Dual K E} {coarsePeriod : Dual K V} (nested : finePeriod = coarsePeriod.comp A) :
    finePeriod.comp det - coarsePeriod.comp (P.comp det) = -(coarsePeriod.comp (P.comp det)) := by
  rw [nested, LinearMap.comp_assoc, coordinates.old_detail, LinearMap.comp_zero, zero_sub]

omit [IsStrictOrderedRing K] [FiniteDimensional K V] [FiniteDimensional K D] in
/-- On a physical writer in projected detail coordinates, preservation of the signed
cycle on every fine input fixes the lift's period to the signed fine-to-coarse defect. -/
theorem preserves_signed_period_iff_detail (mass : NestedMass M Mf I)
    (coordinates : DetailCoordinates I A det F) (adjoint : LinearMap.IsAdjointPair M Mf I P)
    {finePeriod : Dual K E} {coarsePeriod : Dual K V} (nested : finePeriod = coarsePeriod.comp A)
    (L : D →ₗ[K] V) :
    coarsePeriod.comp (P + L.comp F) = finePeriod ↔
      coarsePeriod.comp L = finePeriod.comp det - coarsePeriod.comp (P.comp det) := by
  constructor
  · intro preserves
    ext d
    have row := LinearMap.congr_fun preserves (det d)
    change coarsePeriod (P (det d) + L (F (det d))) = finePeriod (det d) at row
    rw [show F (det d) = d from LinearMap.congr_fun coordinates.extract_detail d, map_add] at row
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans row)
  · intro periods
    have target := periods.trans (signed_period_defect_eq coordinates nested)
    ext x
    have period : coarsePeriod (L (F x)) = -coarsePeriod (P (det (F x))) := LinearMap.congr_fun target (F x)
    have projected : P x = A x + P (det (F x)) :=
      LinearMap.congr_fun (coordinates.massAdjoint_factor mass adjoint) x
    change coarsePeriod (P x + L (F x)) = finePeriod x
    rw [projected, map_add, map_add, period, add_neg_cancel_right, nested, LinearMap.comp_apply]

omit [FiniteDimensional K V] [FiniteDimensional K D] in
/-- An actual writer reproduces, preserves face circulation, copies the exterior,
preserves the specified signed fine cycle, and meets the physical squared-gain budget
exactly when a closed detail lift meets the joint copy and signed-defect equations. -/
theorem original_signed_period_budget_iff_detail (mass : NestedMass M Mf I)
    (coordinates : DetailCoordinates I A det F) (adjoint : LinearMap.IsAdjointPair M Mf I P)
    (exterior : V →ₗ[K] Row) {finePeriod : Dual K E} {coarsePeriod : Dual K V}
    (nested : finePeriod = coarsePeriod.comp A) (closed : curl.comp (P.comp det) = 0)
    {ε : K} (budget : 0 ≤ ε) :
    (∃ R : E →ₗ[K] V, Admissible I A curl exterior R ∧ coarsePeriod.comp R = finePeriod ∧
      ∀ x, M (R x) (R x) ≤ (1 + ε) * Mf x x) ↔
    ∃ L : D →ₗ[K] LinearMap.ker curl,
      (exterior.domRestrict (LinearMap.ker curl)).comp L = -(exterior.comp (P.comp det)) ∧
      (coarsePeriod.domRestrict (LinearMap.ker curl)).comp L =
        finePeriod.comp det - coarsePeriod.comp (P.comp det) ∧
      ∀ d, M (L d) (L d) ≤ ε * detailSchur Mf I P det d d := by
  have observations : (exterior.prod coarsePeriod).comp A = (exterior.comp A).prod finePeriod := by
    rw [nested, LinearMap.prod_comp]
  have admitted (R : E →ₗ[K] V) : Admissible I A curl (exterior.prod coarsePeriod) R ↔
      Admissible I A curl exterior R ∧ coarsePeriod.comp R = finePeriod := by
    constructor
    · intro a
      obtain ⟨copies, cycle⟩ := combined_rows_iff.mp (a.copies.trans observations)
      exact ⟨⟨a.reproduces, a.circulation, copies⟩, cycle⟩
    · rintro ⟨a, cycle⟩
      exact ⟨a.reproduces, a.circulation, (combined_rows_iff.mpr ⟨a.copies, cycle⟩).trans observations.symm⟩
  have discrepancy : -((exterior.prod coarsePeriod).comp (P.comp det)) =
      (-(exterior.comp (P.comp det))).prod (finePeriod.comp det - coarsePeriod.comp (P.comp det)) := by
    rw [signed_period_defect_eq coordinates nested]
    rfl
  refine Iff.trans ?_ ((RemeshingWriteHaloBudget.original_budget_iff_detail
    (exterior := exterior.prod coarsePeriod) mass coordinates adjoint closed budget).trans ?_)
  · apply exists_congr
    intro R
    rw [admitted]
    exact and_assoc.symm
  · rw [discrepancy]
    constructor
    · rintro ⟨L, closedLift, rows, bound⟩
      obtain ⟨copies, cycle⟩ := combined_rows_iff.mp rows
      exact ⟨L.codRestrict (LinearMap.ker curl) (fun d => LinearMap.congr_fun closedLift d),
        copies, cycle, bound⟩
    · rintro ⟨L, copies, cycle, bound⟩
      exact ⟨(LinearMap.ker curl).subtype.comp L,
        LinearMap.ext fun d => LinearMap.mem_ker.mp (L d).property,
        combined_rows_iff.mpr ⟨copies, cycle⟩, bound⟩

omit [FiniteDimensional K V] [FiniteDimensional K D] in
/-- With every coarse row released, a multiple of the unit-period harmonic
field realizes the least energy for each prescribed signed detail defect. -/
theorem original_signed_period_budget_iff_full_release (mass : NestedMass M Mf I)
    (coordinates : DetailCoordinates I A det F) (adjoint : LinearMap.IsAdjointPair M Mf I P)
    {finePeriod : Dual K E} {coarsePeriod : Dual K V}
    (nested : finePeriod = coarsePeriod.comp A) (closed : curl.comp (P.comp det) = 0)
    {h : LinearMap.ker curl}
    (harmonic : IsHarmonic (M.restrict (LinearMap.ker curl))
      (coarsePeriod.domRestrict (LinearMap.ker curl)) h) {ε : K} (budget : 0 ≤ ε) :
    (∃ R : E →ₗ[K] V, Admissible I A curl (0 : V →ₗ[K] K) R ∧
      coarsePeriod.comp R = finePeriod ∧ ∀ x, M (R x) (R x) ≤ (1 + ε) * Mf x x) ↔
    ∀ d, (coarsePeriod (P (det d))) ^ 2 * M h h ≤ ε * detailSchur Mf I P det d d := by
  rw [original_signed_period_budget_iff_detail mass coordinates adjoint (0 : V →ₗ[K] K)
    nested closed budget, signed_period_defect_eq coordinates nested]
  let Γ := coarsePeriod.domRestrict (LinearMap.ker curl)
  let target := -(coarsePeriod.comp (P.comp det))
  have target_sq (d : D) : (target d) ^ 2 = (coarsePeriod (P (det d))) ^ 2 := by
    simp [target]
  constructor
  · rintro ⟨L, _, cycle, bound⟩ d
    let g := L d - target d • h
    have period : Γ (L d) = target d := LinearMap.congr_fun cycle d
    have zero : Γ g = 0 := by
      rw [show g = L d - target d • h from rfl, map_sub, map_smul, harmonic.normalized,
        smul_eq_mul, mul_one, period, sub_self]
    have energy := harmonic.mass_split (restrictMetric mass.coarseMetric _) zero (target d)
    rw [show g + target d • h = L d from sub_add_cancel _ _, target_sq] at energy
    have nonnegative : 0 ≤ M (g : V) (g : V) := by
      by_cases zero : (g : V) = 0
      · simp [zero]
      · exact (mass.coarseMetric.pos _ zero).le
    change M (L d) (L d) = M g g + (coarsePeriod (P (det d))) ^ 2 * M h h at energy
    exact ((le_add_of_nonneg_left nonnegative).trans_eq energy.symm).trans (bound d)
  · intro bound
    refine ⟨target.smulRight h, ?_, ?_, ?_⟩
    · ext d
      change (0 : K) = -0
      exact neg_zero.symm
    · apply LinearMap.ext
      intro d
      change Γ (target d • h) = target d
      rw [map_smul, harmonic.normalized, smul_eq_mul, mul_one]
    · intro d
      change M (target d • (h : V)) (target d • (h : V)) ≤ ε * detailSchur Mf I P det d d
      simp only [BilinForm.smul_left, BilinForm.smul_right]
      rw [← mul_assoc, ← pow_two, target_sq]
      exact bound d

/-- Exact original-mass budget test for a writer that preserves the fine signed
period. Each multiplier tests the actual exterior discrepancy and signed period defect
together against those same rows on the closed coarse space. -/
theorem original_signed_period_budget_iff_dual (mass : NestedMass M Mf I)
    (coordinates : DetailCoordinates I A det F) (adjoint : LinearMap.IsAdjointPair M Mf I P)
    (exterior : V →ₗ[K] Row) {finePeriod : Dual K E} {coarsePeriod : Dual K V}
    (nested : finePeriod = coarsePeriod.comp A) (closed : curl.comp (P.comp det) = 0)
    {ε : K} (budget : 0 ≤ ε) :
    (∃ R : E →ₗ[K] V, Admissible I A curl exterior R ∧ coarsePeriod.comp R = finePeriod ∧
      ∀ x, M (R x) (R x) ≤ (1 + ε) * Mf x x) ↔
    ∀ y : Dual K (Row × K),
      let target := (-(exterior.comp (P.comp det))).prod
        (finePeriod.comp det - coarsePeriod.comp (P.comp det))
      let w := riesz (coordinates.detailSchur_metric (P := P) mass) (y.comp target)
      let u := riesz (restrictMetric mass.coarseMetric (LinearMap.ker curl))
        (y.comp ((exterior.prod coarsePeriod).domRestrict (LinearMap.ker curl)))
      detailSchur Mf I P det w w ≤ ε * M u.val u.val :=
  (original_signed_period_budget_iff_detail mass coordinates adjoint exterior nested closed budget).trans
    (prescribed_budget_iff_dual (restrictMetric mass.coarseMetric (LinearMap.ker curl))
      (coordinates.detailSchur_metric (P := P) mass) _ _ _ _ budget)

/-- Sharp squared-gain decision in the original fine and coarse masses. The least lift
on the closed space uses just the requested exterior copies. -/
theorem original_budget_iff_minimum (mass : NestedMass M Mf I)
    (coordinates : DetailCoordinates I A det F) (adjoint : LinearMap.IsAdjointPair M Mf I P)
    (exterior : V →ₗ[K] Row) (closed : curl.comp (P.comp det) = 0) {ε : K} (budget : 0 ≤ ε) :
    (∃ R : E →ₗ[K] V, Admissible I A curl exterior R ∧
      ∀ x, M (R x) (R x) ≤ (1 + ε) * Mf x x) ↔
    let metric := restrictMetric mass.coarseMetric (LinearMap.ker curl)
    let L := leastLift metric (exterior.domRestrict (LinearMap.ker curl)) (-(exterior.comp (P.comp det)))
      (closed_discrepancy_compatible exterior closed)
    ∀ d, M (L d) (L d) ≤ ε * detailSchur Mf I P det d d := by
  exact (RemeshingWriteHaloJoint.original_budget_iff_dual mass coordinates adjoint closed budget).trans
    (leastLift_budget_iff_dual (restrictMetric mass.coarseMetric (LinearMap.ker curl))
      (coordinates.detailSchur_metric (P := P) mass) _ _ (closed_discrepancy_compatible exterior closed)
      budget).symm

/-- If copies detect the hole, a submitted compatible period on each detail gives the
exact sharp-gain test, including any residual zero-period energy beyond harmonic cost. -/
theorem original_budget_iff_forced (mass : NestedMass M Mf I)
    (coordinates : DetailCoordinates I A det F) (adjoint : LinearMap.IsAdjointPair M Mf I P)
    (exterior : V →ₗ[K] Row) (closed : curl.comp (P.comp det) = 0)
    {Γ : Dual K (LinearMap.ker curl)} {h : LinearMap.ker curl}
    (harmonic : IsHarmonic (M.restrict (LinearMap.ker curl)) Γ h)
    (forced : exterior h ∉ LinearMap.range (zeroPeriodRows (exterior.domRestrict (LinearMap.ker curl)) Γ))
    (t : D → K) (feasible : ∀ d, -(exterior (P (det d))) - t d • exterior h ∈
      LinearMap.range (zeroPeriodRows (exterior.domRestrict (LinearMap.ker curl)) Γ))
    {ε : K} (budget : 0 ≤ ε) :
    (∃ R : E →ₗ[K] V, Admissible I A curl exterior R ∧
      ∀ x, M (R x) (R x) ≤ (1 + ε) * Mf x x) ↔
    ∀ d,
      let g : LinearMap.ker curl := zeroPeriodLift (restrictMetric mass.coarseMetric (LinearMap.ker curl))
        (exterior.domRestrict (LinearMap.ker curl)) Γ ⟨_, feasible d⟩
      M g g + (t d) ^ 2 * M h h ≤ ε * detailSchur Mf I P det d d := by
  rw [original_budget_iff_minimum mass coordinates adjoint exterior closed budget]
  apply forall_congr'
  intro d
  exact iff_of_eq (congrArg (· ≤ ε * detailSchur Mf I P det d d)
    (leastLift_energy_of_forced (restrictMetric mass.coarseMetric (LinearMap.ker curl)) harmonic forced _
      (closed_discrepancy_compatible exterior closed) d (t d) (feasible d)))

/-- When the copied harmonic trace is attainable at period zero, the two zero-period
solves give an exact physical squared-gain test, with the full residual detail mass. -/
theorem original_budget_iff_free (mass : NestedMass M Mf I)
    (coordinates : DetailCoordinates I A det F) (adjoint : LinearMap.IsAdjointPair M Mf I P)
    (exterior : V →ₗ[K] Row) (closed : curl.comp (P.comp det) = 0)
    {Γ : Dual K (LinearMap.ker curl)} {h : LinearMap.ker curl}
    (harmonic : IsHarmonic (M.restrict (LinearMap.ker curl)) Γ h)
    (free : exterior h ∈ LinearMap.range (zeroPeriodRows (exterior.domRestrict (LinearMap.ker curl)) Γ))
    {ε : K} (budget : 0 ≤ ε) :
    (∃ R : E →ₗ[K] V, Admissible I A curl exterior R ∧
      ∀ x, M (R x) (R x) ≤ (1 + ε) * Mf x x) ↔
    ∀ d,
      let J := exterior.domRestrict (LinearMap.ker curl)
      let B := -(exterior.comp (P.comp det))
      let b : LinearMap.range (zeroPeriodRows J Γ) := ⟨B d, zeroPeriodRows_range_of_free
        harmonic.normalized free ▸ closed_discrepancy_compatible exterior closed (LinearMap.mem_range_self B d)⟩
      freeEnergy (restrictMetric mass.coarseMetric (LinearMap.ker curl)) J Γ h free b ≤
        ε * detailSchur Mf I P det d d := by
  rw [original_budget_iff_minimum mass coordinates adjoint exterior closed budget]
  apply forall_congr'
  intro d
  exact iff_of_eq (congrArg (· ≤ ε * detailSchur Mf I P det d d)
    (leastLift_energy_of_free (restrictMetric mass.coarseMetric (LinearMap.ker curl)) harmonic free _
      (closed_discrepancy_compatible exterior closed) d))

end OriginalGain

end Max.RemeshingWriteHaloPeriod

/-- info: 'Max.RemeshingWriteHaloPeriod.leastLift_apply_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.leastLift_apply_of_free

/-- info: 'Max.RemeshingWriteHaloPeriod.leastLift_apply_of_forced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.leastLift_apply_of_forced

/-- info: 'Max.RemeshingWriteHaloPeriod.combined_leastLift_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.combined_leastLift_apply

/-- info: 'Max.RemeshingWriteHaloPeriod.prescribed_budget_iff_dual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.prescribed_budget_iff_dual

/-- info: 'Max.RemeshingWriteHaloPeriod.prescribed_budget_iff_slack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.prescribed_budget_iff_slack

/-- info: 'Max.RemeshingWriteHaloPeriod.original_signed_period_budget_iff_full_release' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.original_signed_period_budget_iff_full_release

/-- info: 'Max.RemeshingWriteHaloPeriod.original_budget_iff_forced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.original_budget_iff_forced

/-- info: 'Max.RemeshingWriteHaloPeriod.original_budget_iff_free' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.original_budget_iff_free

/-- info: 'Max.RemeshingWriteHaloPeriod.signed_period_defect_eq' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.signed_period_defect_eq

/-- info: 'Max.RemeshingWriteHaloPeriod.preserves_signed_period_iff_detail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.preserves_signed_period_iff_detail

/-- info: 'Max.RemeshingWriteHaloPeriod.original_signed_period_budget_iff_detail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.original_signed_period_budget_iff_detail

/-- info: 'Max.RemeshingWriteHaloPeriod.original_signed_period_budget_iff_dual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.original_signed_period_budget_iff_dual
