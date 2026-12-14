import Max.Arithmetic.ExclusionCompleteness
import Max.BackwardEuler.PassiveFeedback
import Max.Contact.ResidualTarget

/-! Supported target factors and certified errors in the original residual coordinates. -/

namespace Max.LocalResidualTarget

set_option autoImplicit false

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)

variable {K I R Z : Type*} [Field K] [AddCommGroup I] [Module K I]
  [AddCommGroup R] [Module K R] [AddCommGroup Z] [Module K Z]

/-- The part of the target left over after applying the supported factor. -/
def remainder (D : I →ₗ[K] R) (T : I →ₗ[K] Z) (W : R →ₗ[K] Z) : I →ₗ[K] Z :=
  T - W.comp D

@[simp] theorem remainder_apply (D : I →ₗ[K] R) (T : I →ₗ[K] Z) (W : R →ₗ[K] Z)
    (x : I) : remainder D T W x = T x - W (D x) := rfl

/-- The state slack formed from the original residual and target metrics. -/
def slack (B : BilinForm K R) (C : BilinForm K Z) (D : I →ₗ[K] R) (T : I →ₗ[K] Z)
    (W : R →ₗ[K] Z) (g : K) : BilinForm K I :=
  g • B.compl₁₂ D D - C.compl₁₂ (remainder D T W) (remainder D T W)

@[simp] theorem slack_apply (B : BilinForm K R) (C : BilinForm K Z)
    (D : I →ₗ[K] R) (T : I →ₗ[K] Z) (W : R →ₗ[K] Z) (g : K) (x y : I) :
    slack B C D T W g x y = g * B (D x) (D y) - C (remainder D T W x) (remainder D T W y) := rfl

/-- The correction subtracts the factor applied to the residual `D estimate - b`. -/
def corrected (D : I →ₗ[K] R) (T : I →ₗ[K] Z) (W : R →ₗ[K] Z)
    (b : R) (estimate : I) (direct : Z) : Z :=
  direct + T estimate - W (D estimate - b)

variable {D : I →ₗ[K] R} {T : I →ₗ[K] Z} {P : R →ₗ[K] R} {W : R →ₗ[K] Z}

theorem corrected_error_eq {b : R} {y : I} (solution : D y = b) (estimate : I) (direct : Z) :
    corrected D T W b estimate direct - (direct + T y) =
      remainder D T W estimate - remainder D T W y := by
  simp only [corrected, remainder_apply, map_sub, solution]
  abel

theorem target_only_error_eq {b : R} {y : I} (solution : D y = b) (direct : Z) :
    direct + W b - (direct + T y) = -remainder D T W y := by
  simp only [remainder_apply, solution]
  abel

theorem remainder_eq_of_invisible (support : W.comp P = W) {x : I} (invisible : P (D x) = 0) :
    remainder D T W x = T x := by
  have zero : W (D x) = 0 := by
    rw [← LinearMap.congr_fun support (D x), LinearMap.comp_apply, invisible, map_zero]
  rw [remainder_apply, zero, sub_zero]

/-- A supported factor with squared tail gain at most `g` in the admitted metrics. -/
structure HasTail [LinearOrder K] (B : BilinForm K R) (C : BilinForm K Z)
    (D : I →ₗ[K] R) (T : I →ₗ[K] Z) (P : R →ₗ[K] R) (W : R →ₗ[K] Z) (g : K) : Prop where
  residualMetric : IsMetric B
  targetMetric : IsMetric C
  support : W.comp P = W
  gainNonneg : 0 ≤ g
  bound : ∀ x, C (remainder D T W x) (remainder D T W x) ≤ g * B (D x) (D x)

variable [LinearOrder K] {B : BilinForm K R} {C : BilinForm K Z} {g : K}

theorem HasTail.invisible_bound (tail : HasTail B C D T P W g) {x : I}
    (invisible : P (D x) = 0) : C (T x) (T x) ≤ g * B (D x) (D x) := by
  simpa only [remainder_eq_of_invisible tail.support invisible] using tail.bound x

/-- A single invisible original residual can refute the advertised gain for every supported factor. -/
theorem obstructed_by_invisible {x : I} (invisible : P (D x) = 0)
    (exceeds : g * B (D x) (D x) < C (T x) (T x)) : ¬ ∃ W, HasTail B C D T P W g := by
  rintro ⟨W, tail⟩
  exact (not_lt_of_ge (tail.invisible_bound invisible)) exceeds

theorem HasTail.annihilates_kernel (tail : HasTail B C D T P W g)
    {x : I} (hidden : D x = 0) : T x = 0 := by
  have zero := ResidualTarget.annihilates_kernel_of_bound B C tail.targetMetric.pos tail.bound hidden
  simpa only [remainder_apply, hidden, map_zero, sub_zero] using zero

/-- The tail certifies target uniqueness, conditional on compatibility of the original load. -/
theorem HasTail.unique_target_iff_compatible (tail : HasTail B C D T P W g) (b : R) :
    (∃! value, ∃ y, D y = b ∧ T y = value) ↔ b ∈ LinearMap.range D := by
  obtain ⟨F, factor⟩ := ExclusionCompleteness.exists_factor_of_ker_le D T (fun _ h =>
    LinearMap.mem_ker.mpr (tail.annihilates_kernel (LinearMap.mem_ker.mp h)))
  exact ResidualTarget.unique_target_iff_compatible factor b

theorem HasTail.corrected_error_le (tail : HasTail B C D T P W g) {b : R} {y : I}
    (solution : D y = b) (estimate : I) (direct : Z) :
    C (corrected D T W b estimate direct - (direct + T y))
      (corrected D T W b estimate direct - (direct + T y)) ≤
    g * B (D estimate - b) (D estimate - b) := by
  rw [corrected_error_eq solution]
  exact ResidualTarget.target_error_le B C tail.bound solution estimate

theorem HasTail.target_only_error_le (tail : HasTail B C D T P W g) {b : R} {y : I}
    (solution : D y = b) (direct : Z) :
    C (direct + W b - (direct + T y)) (direct + W b - (direct + T y)) ≤ g * B b b := by
  rw [target_only_error_eq solution, BilinForm.neg_left, BilinForm.neg_right, neg_neg]
  simpa only [solution] using tail.bound y

private theorem metric_psd {M : Type*} [AddCommGroup M] [Module K M]
    {A : BilinForm K M} (metric : IsMetric A) : A.IsPosSemidef where
  isSymm := metric.symm
  isNonneg := ⟨fun x => by
    by_cases zero : x = 0
    · simp [zero]
    · exact (metric.pos x zero).le⟩

variable [IsStrictOrderedRing K]

/-- For symmetric forms, the state slack encodes the quadratic inequality. -/
theorem slack_psd_iff (hB : B.IsSymm) (hC : C.IsSymm) :
    (slack B C D T W g).IsPosSemidef ↔
      ∀ x, C (remainder D T W x) (remainder D T W x) ≤ g * B (D x) (D x) := by
  constructor
  · intro psd x
    exact sub_nonneg.mp (by simpa only [slack_apply] using psd.isNonneg.nonneg x)
  · intro bound
    refine ⟨⟨fun x y => ?_⟩, ⟨fun x => ?_⟩⟩
    · simp only [slack_apply, hB.eq (D x) (D y), hC.eq (remainder D T W x) (remainder D T W y)]
    · rw [slack_apply]
      exact sub_nonneg.mpr (bound x)

/-- Positive semidefiniteness of the original state slack proves the direct tail bound. -/
theorem HasTail.of_direct (hB : IsMetric B) (hC : IsMetric C)
    (support : W.comp P = W) (nonnegative : 0 ≤ g)
    (psd : (slack B C D T W g).IsPosSemidef) : HasTail B C D T P W g :=
  ⟨hB, hC, support, nonnegative, (slack_psd_iff hB.symm hC.symm).mp psd⟩

theorem HasTail.to_direct (tail : HasTail B C D T P W g) :
    (slack B C D T W g).IsPosSemidef :=
  (slack_psd_iff tail.residualMetric.symm tail.targetMetric.symm).mpr tail.bound

/-- The adjoint identity is checked only against actual original residuals `D x`. -/
theorem HasTail.of_dual (hB : IsMetric B) (hC : IsMetric C)
    (support : W.comp P = W) (nonnegative : 0 ≤ g) (V : Z →ₗ[K] R)
    (adjoint : ∀ z x, B (V z) (D x) = C z (remainder D T W x))
    (gram : ∀ z, B (V z) (V z) ≤ g * C z z) : HasTail B C D T P W g := by
  have residualPSD := metric_psd hB
  have targetPSD := metric_psd hC
  refine ⟨hB, hC, support, nonnegative, fun x => ?_⟩
  let z := remainder D T W x
  change C z z ≤ g * B (D x) (D x)
  have residualNonneg := residualPSD.isNonneg.nonneg (D x)
  rcases eq_or_lt_of_le (targetPSD.isNonneg.nonneg z) with zero | positive
  · rw [← zero]
    exact mul_nonneg nonnegative residualNonneg
  have square : C z z ^ 2 ≤ C z z * (g * B (D x) (D x)) := calc
    _ = B (V z) (D x) ^ 2 := by rw [adjoint]
    _ ≤ B (V z) (V z) * B (D x) (D x) :=
      B.apply_sq_le_of_symm residualPSD.isNonneg.nonneg (BilinForm.isSymm_iff.mp hB.symm) _ _
    _ ≤ (g * C z z) * B (D x) (D x) := mul_le_mul_of_nonneg_right (gram z) residualNonneg
    _ = _ := by ac_rfl
  exact le_of_mul_le_mul_left (by simpa only [pow_two] using square) positive

private theorem energy_add_le (hC : C.IsPosSemidef) (u v : Z) {a b : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : C u u ≤ a ^ 2) (hv : C v v ≤ b ^ 2) :
    C (u + v) (u + v) ≤ (a + b) ^ 2 := by
  have square : C u v ^ 2 ≤ (a * b) ^ 2 := calc
    _ ≤ C u u * C v v :=
      C.apply_sq_le_of_symm hC.isNonneg.nonneg (BilinForm.isSymm_iff.mp hC.isSymm) _ _
    _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hu hv (hC.isNonneg.nonneg v) (sq_nonneg a)
    _ = _ := (mul_pow a b 2).symm
  have cross : C u v ≤ a * b := by
    by_cases nonnegative : 0 ≤ C u v
    · exact (sq_le_sq₀ nonnegative (mul_nonneg ha hb)).mp square
    · exact (le_of_not_ge nonnegative).trans (mul_nonneg ha hb)
  rw [BilinForm.add_left, BilinForm.add_right, BilinForm.add_right, hC.isSymm.eq v u,
    pow_two, add_mul, mul_add, mul_add]
  exact add_le_add (add_le_add (by simpa only [pow_two] using hu) cross)
    (add_le_add (by simpa only [mul_comm b a] using cross) (by simpa only [pow_two] using hv))

/-- A submitted output spends a separate discrepancy budget measured from the checked correction. -/
theorem HasTail.reported_error_le (tail : HasTail B C D T P W g)
    {b : R} {y : I} (solution : D y = b) (estimate : I) (direct reported : Z)
    {δ radius : K} (δNonneg : 0 ≤ δ) (radiusNonneg : 0 ≤ radius)
    (discrepancy : C (reported - corrected D T W b estimate direct)
      (reported - corrected D T W b estimate direct) ≤ δ ^ 2)
    (residual : g * B (D estimate - b) (D estimate - b) ≤ radius ^ 2) :
    C (reported - (direct + T y)) (reported - (direct + T y)) ≤ (δ + radius) ^ 2 := by
  have combined := energy_add_le (metric_psd tail.targetMetric) _ _ δNonneg radiusNonneg discrepancy
    ((tail.corrected_error_le solution estimate direct).trans residual)
  simpa only [sub_add_sub_cancel] using combined

/-- A surrogate spends separate budgets on the true residual norm and on the factor's
sensitivity to replacing that residual. -/
theorem HasTail.reported_surrogate_error_le {ε : K} (tail : HasTail B C D T P W (ε ^ 2))
    {b : R} {y : I} (solution : D y = b) (estimate : I) (direct reported : Z) (surrogate : R)
    {η ω Λ ρ : K} (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) (ω0 : 0 ≤ ω) (Λ0 : 0 ≤ Λ) (ρ0 : 0 ≤ ρ)
    (normBound : B surrogate surrogate ≤ η ^ 2)
    (surrogateError : B (D estimate - b - surrogate) (D estimate - b - surrogate) ≤ ω ^ 2)
    (evaluation : ∀ r, C (W r) (W r) ≤ Λ ^ 2 * B r r)
    (discrepancy : let raw := direct + T estimate - W surrogate
      C (reported - raw) (reported - raw) ≤ ρ ^ 2) :
    C (reported - (direct + T y)) (reported - (direct + T y)) ≤
      (ε * (η + ω) + Λ * ω + ρ) ^ 2 := by
  let r := D estimate - b
  let raw := direct + T estimate - W surrogate
  let checked := corrected D T W b estimate direct
  let exactValue := direct + T y
  have residual : B r r ≤ (η + ω) ^ 2 := by
    have combined := energy_add_le (metric_psd tail.residualMetric) surrogate (r - surrogate)
      η0 ω0 normBound surrogateError
    rwa [show surrogate + (r - surrogate) = r by abel] at combined
  have tailError : C (checked - exactValue) (checked - exactValue) ≤ (ε * (η + ω)) ^ 2 :=
    (tail.corrected_error_le solution estimate direct).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left residual (sq_nonneg ε))
  have evaluateError : C (raw - checked) (raw - checked) ≤ (Λ * ω) ^ 2 := by
    have shift : raw - checked = W (r - surrogate) := by
      simp only [raw, checked, r, corrected, map_sub]
      abel
    rw [shift, mul_pow]
    exact (evaluation (r - surrogate)).trans (mul_le_mul_of_nonneg_left surrogateError (sq_nonneg Λ))
  have tailRadius := mul_nonneg ε0 (add_nonneg η0 ω0)
  have evalRadius := mul_nonneg Λ0 ω0
  have both : C (raw - exactValue) (raw - exactValue) ≤ (ε * (η + ω) + Λ * ω) ^ 2 := by
    have combined := energy_add_le (metric_psd tail.targetMetric)
      (raw - checked) (checked - exactValue) evalRadius tailRadius evaluateError tailError
    rwa [sub_add_sub_cancel, add_comm (Λ * ω)] at combined
  have combined := energy_add_le (metric_psd tail.targetMetric)
    (reported - raw) (raw - exactValue) ρ0 (add_nonneg tailRadius evalRadius) discrepancy both
  rwa [sub_add_sub_cancel, add_comm ρ] at combined

/-- A residual-metric orthogonal projection onto the invisible compatible residuals yields
a supported factor whenever the invisible directions obey the advertised gain. -/
theorem exists_supported_tail_iff_invisible (hB : IsMetric B) (hC : IsMetric C)
    (idempotent : P.comp P = P)
    (Q : LinearMap.range D →ₗ[K] LinearMap.range D)
    (omitted : ∀ r, P (Q r : R) = 0) (fixed : ∀ r : LinearMap.range D, P (r : R) = 0 → Q r = r)
    (orthogonal : ∀ r, B (Q r : R) ((r : R) - (Q r : R)) = 0) (nonnegative : 0 ≤ g) :
    (∃ W, HasTail B C D T P W g) ↔
      ∀ x, P (D x) = 0 → C (T x) (T x) ≤ g * B (D x) (D x) := by
  refine ⟨fun ⟨_, tail⟩ _ invisible => tail.invisible_bound invisible, fun bound => ?_⟩
  obtain ⟨F, factor⟩ := ExclusionCompleteness.exists_factor_of_ker_le D T (by
    intro x hx
    have hidden := LinearMap.mem_ker.mp hx
    have le := bound x (by rw [hidden, map_zero])
    rw [hidden, BilinForm.zero_left, mul_zero] at le
    exact LinearMap.mem_ker.mpr (by
      by_contra nonzero
      exact (not_lt_of_ge le) (hC.pos _ nonzero)))
  let QD := (LinearMap.range D).subtype.comp (Q.comp D.rangeRestrict)
  let retainedTarget := T - F.comp QD
  obtain ⟨retained, agrees⟩ := ExclusionCompleteness.exists_factor_of_ker_le
    (P.comp D) retainedTarget (by
      intro x hx
      have projected : QD x = D x :=
        congrArg (fun r : LinearMap.range D => (r : R)) (fixed (D.rangeRestrict x) hx)
      change T x - F (QD x) = 0
      rw [projected]
      exact sub_eq_zero.mpr (LinearMap.congr_fun factor x).symm)
  let W := retained.comp P
  have support : W.comp P = W := by
    change (retained.comp P).comp P = retained.comp P
    rw [LinearMap.comp_assoc, idempotent]
  refine ⟨W, hB, hC, support, nonnegative, fun x => ?_⟩
  obtain ⟨y, hy⟩ := (Q (D.rangeRestrict x)).property
  change D y = QD x at hy
  have agreesAt : W (D x) = T x - F (QD x) := LinearMap.congr_fun agrees x
  have remainderEq : remainder D T W x = T y := by
    rw [remainder_apply, agreesAt, sub_sub_cancel, ← hy]
    exact LinearMap.congr_fun factor y
  have invisible : P (D y) = 0 := by rw [hy]; exact omitted (D.rangeRestrict x)
  have cross : B (QD x) (D x - QD x) = 0 := orthogonal (D.rangeRestrict x)
  have split : B (D x) (D x) = B (QD x) (QD x) + B (D x - QD x) (D x - QD x) := calc
    _ = B (QD x + (D x - QD x)) (QD x + (D x - QD x)) := by
      have sum : QD x + (D x - QD x) = D x := by abel
      rw [sum]
    _ = _ := by
      simp only [BilinForm.add_left, BilinForm.add_right, hB.symm.eq (D x - QD x) (QD x),
        cross, add_zero, zero_add]
  rw [remainderEq]
  refine (bound y invisible).trans (mul_le_mul_of_nonneg_left ?_ nonnegative)
  rw [hy, split]
  exact le_add_of_nonneg_right ((metric_psd hB).isNonneg.nonneg _)

end Max.LocalResidualTarget

/-- info: 'Max.LocalResidualTarget.HasTail.of_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.HasTail.of_direct

/-- info: 'Max.LocalResidualTarget.HasTail.of_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.HasTail.of_dual

/-- info: 'Max.LocalResidualTarget.HasTail.unique_target_iff_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.HasTail.unique_target_iff_compatible

/-- info: 'Max.LocalResidualTarget.HasTail.reported_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.HasTail.reported_error_le

/-- info: 'Max.LocalResidualTarget.HasTail.reported_surrogate_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.HasTail.reported_surrogate_error_le

/-- info: 'Max.LocalResidualTarget.obstructed_by_invisible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.obstructed_by_invisible

/-- info: 'Max.LocalResidualTarget.exists_supported_tail_iff_invisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.exists_supported_tail_iff_invisible
