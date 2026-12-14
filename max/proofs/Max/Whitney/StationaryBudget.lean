import Max.Whitney.StationaryRelation

/-! # Budget verdicts as the semidefinite port relation

Over an ordered field, for a positive semidefinite form `B`, the port relation
`StationaryRelation.Rel` carries the budget verdicts of `ExclusionCompleteness`.

* `isLeast_of_rel`: the stationary value `φ p` of a realized pair is the least energy on the fiber
  `T u = p`;
* `rel_iff_isMin`: in any dimension a field is stationary against some port covector if and only
  if it minimizes the energy on its trace fiber;
* `blocked_iff_unreachable`: in any dimension a datum is blocked if and only if it is unreachable;
* `exists_rel_iff`: if `ker T` is finite-dimensional, a datum is realized if and only if it is
  reachable;
* `tight_iff_rel`: the conclusion of `ExclusionCompleteness.exists_tight` at a datum holds if and
  only if the datum is realized;
* `admitted_iff_value_le`: a realized pair decides admission at a budget `β` by `φ p ≤ β`.
  `verdict_of_rel`: otherwise, for `β ≥ 0`, its field is an excluding adjoint with work
  covector `φ`. `value_above_admitted_budget` shows the comparison decides nothing for an
  indefinite form;
* `exists_tight_of_ker`, `verdict_exists_of_ker` and `exclusion_iff_of_ker`: the conclusions of
  `ExclusionCompleteness.exists_tight`, `verdict_exists` and `exclusion_iff` with
  `[FiniteDimensional K V]` weakened to a finite-dimensional `ker T`.

`ExclusionCompleteness.InfiniteDim.excluded_without_certificate` uses the coordinate sum on
`ℕ →₀ ℚ`, whose kernel is infinite-dimensional by
`StationaryRelation.InfiniteDim.not_finiteDimensional_ker`, so it does not contradict the last
item.
-/

namespace Max.StationaryBudget

set_option autoImplicit false

open LinearMap (BilinForm)
open Module (Dual)
open StationaryRelation (Rel Blocked value_eq_energy)

variable {K V P : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddCommGroup P] [Module K P] {B : BilinForm K V} {T : V →ₗ[K] P} {p : P}

/-- For a positive semidefinite form the stationary value of a realized pair is the least energy
on its trace fiber. -/
theorem isLeast_of_rel (hB : B.IsPosSemidef) {φ : Dual K P} (h : Rel B T p φ) :
    IsLeast {e | ∃ u, T u = p ∧ B u u = e} (φ p) := by
  obtain ⟨v, rfl, s⟩ := h
  have least := (StationaryRelation.stationary_isLeast_iff hB.isSymm s).mpr
    fun k _ => hB.isNonneg.nonneg k
  rw [value_eq_energy s]
  exact ⟨⟨v, rfl, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact least u hu⟩

/-- For a positive semidefinite form, in any dimension, a field is stationary against some port
covector if and only if it minimizes the energy on its trace fiber. -/
theorem rel_iff_isMin (hB : B.IsPosSemidef) (v : V) :
    (∃ φ : Dual K P, ∀ u, B v u = φ (T u)) ↔ ∀ u, T u = T v → B v v ≤ B u u :=
  ⟨fun ⟨_, s⟩ => (StationaryRelation.stationary_isLeast_iff hB.isSymm s).mpr
    fun k _ => hB.isNonneg.nonneg k, ExclusionCompleteness.exists_multiplier_of_isMin hB⟩

/-- For a positive semidefinite form, in any dimension, a datum is blocked if and only if it is
unreachable. An interior mode with a reaction has zero energy, so its reaction vanishes on every
reachable datum. -/
theorem blocked_iff_unreachable (hB : B.IsPosSemidef) : Blocked B T p ↔ p ∉ LinearMap.range T := by
  refine ⟨?_, StationaryRelation.blocked_of_unreachable B⟩
  rintro ⟨w, φ, trace, s, pairing⟩ ⟨v, rfl⟩
  have zero : B w w = 0 := by rw [s, trace, map_zero]
  have bound := WorkCurlBudget.pairing_sq_le_energy hB w v
  rw [WorkCurlBudget.energy, zero, zero_mul] at bound
  have flat : B w v = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm bound (sq_nonneg _))
  exact pairing (by rw [← s, flat])

/-- For a positive semidefinite form with a finite-dimensional `ker T`, a datum is realized if
and only if it is reachable. -/
theorem exists_rel_iff (hB : B.IsPosSemidef) [FiniteDimensional K (LinearMap.ker T)] :
    (∃ φ, Rel B T p φ) ↔ p ∈ LinearMap.range T := by
  refine ⟨fun ⟨_, v, hv, _⟩ => ⟨v, hv⟩, fun hp => ?_⟩
  rcases StationaryRelation.stationary_or_blocked (T := T) (p := p) hB.isSymm with h | h
  · exact h
  · exact absurd hp ((blocked_iff_unreachable hB).mp h)

/-- The certificate of `ExclusionCompleteness.exists_tight` at a datum exists if and only if the
datum is realized, for a positive semidefinite form in any dimension. -/
theorem tight_iff_rel (hB : B.IsPosSemidef) :
    (∃ (v : V) (y : Dual K P), T v = p ∧ (∀ u, B v u = y (T u)) ∧ y p = B v v ∧
      IsLeast {e : K | ∃ u, T u = p ∧ B u u = e} (B v v)) ↔ ∃ φ, Rel B T p φ := by
  refine ⟨fun ⟨v, y, work, s, _⟩ => ⟨y, v, work, s⟩, fun ⟨φ, v, work, s⟩ => ?_⟩
  have value : φ p = B v v := work ▸ value_eq_energy s
  exact ⟨v, φ, work, s, value, value ▸ isLeast_of_rel hB ⟨v, work, s⟩⟩

/-- The conclusion of `ExclusionCompleteness.exists_tight` with a finite-dimensional `ker T` in
place of a finite-dimensional field space. -/
theorem exists_tight_of_ker (hB : B.IsPosSemidef) [FiniteDimensional K (LinearMap.ker T)]
    (hp : p ∈ LinearMap.range T) :
    ∃ (v : V) (y : Dual K P), T v = p ∧ (∀ u, B v u = y (T u)) ∧ y p = B v v ∧
      IsLeast {e : K | ∃ u, T u = p ∧ B u u = e} (B v v) :=
  (tight_iff_rel hB).mpr ((exists_rel_iff hB).mpr hp)

/-- A realized pair decides admission: some field of trace `p` has energy at most `β` if and
only if `φ p ≤ β`. -/
theorem admitted_iff_value_le (hB : B.IsPosSemidef) {φ : Dual K P} (h : Rel B T p φ) (β : K) :
    (∃ v, T v = p ∧ B v v ≤ β) ↔ φ p ≤ β := by
  obtain ⟨⟨v, hv, eq⟩, lower⟩ := isLeast_of_rel hB h
  exact ⟨fun ⟨u, hu, le⟩ => (lower ⟨u, hu, rfl⟩).trans le, fun le => ⟨v, hv, eq ▸ le⟩⟩

/-- For a positive semidefinite form, a realized pair gives a verdict certificate at a
nonnegative budget. Its field is admitted if `φ p ≤ β`, and otherwise it is an excluding adjoint
with work covector `φ`. The construction does not use the sign of `B`. The hypothesis is required
because an excluding certificate rules out admission only for a positive semidefinite form
(`ExclusionCompleteness.excludes`); `value_above_admitted_budget` is an indefinite pair whose
value exceeds a budget that is admitted. -/
theorem verdict_of_rel (_psd : B.IsPosSemidef) {φ : Dual K P} (h : Rel B T p φ) {β : K}
    (hβ : 0 ≤ β) : ExclusionCompleteness.Verdict B T p β := by
  obtain ⟨v, work, s⟩ := h
  have value : φ p = B v v := work ▸ value_eq_energy s
  by_cases le : φ p ≤ β
  · exact .admitted v work (value ▸ le)
  · have above : β < B v v := value ▸ lt_of_not_ge le
    refine .excluded v φ s ?_
    rw [value, sq]
    exact mul_lt_mul_of_pos_right above (hβ.trans_lt above)

/-- The conclusion of `ExclusionCompleteness.verdict_exists` with a finite-dimensional `ker T`
in place of a finite-dimensional field space. A reachable datum takes its verdict from its
realized pair, an unreachable one from a separating covector. -/
theorem verdict_exists_of_ker (hB : B.IsPosSemidef) [FiniteDimensional K (LinearMap.ker T)]
    {β : K} (hβ : 0 ≤ β) : ExclusionCompleteness.Verdict B T p β := by
  by_cases hp : p ∈ LinearMap.range T
  · obtain ⟨φ, h⟩ := (exists_rel_iff hB).mpr hp
    exact verdict_of_rel hB h hβ
  · obtain ⟨η, zero, pairing⟩ := ExclusionCompleteness.exists_separator T hp
    exact .unreachable η zero pairing

/-- The conclusion of `ExclusionCompleteness.exclusion_iff` with a finite-dimensional `ker T` in
place of a finite-dimensional field space. -/
theorem exclusion_iff_of_ker (hB : B.IsPosSemidef) [FiniteDimensional K (LinearMap.ker T)]
    {β : K} (hβ : 0 ≤ β) :
    (¬ ∃ v, T v = p ∧ B v v ≤ β) ↔
      ∃ (q : V) (y : Dual K P), (∀ u, B q u = y (T u)) ∧ β * B q q < (y p) ^ 2 := by
  refine ⟨fun none => ?_, fun ⟨_, _, balance, strict⟩ =>
    ExclusionCompleteness.excludes hB balance strict⟩
  cases verdict_exists_of_ker (T := T) (p := p) hB hβ with
  | admitted v work energy => exact absurd ⟨v, work, energy⟩ none
  | excluded q y balance strict => exact ⟨q, y, balance, strict⟩
  | unreachable η zero pairing =>
    exact ⟨0, η, ExclusionCompleteness.unreachable_excludes zero pairing⟩

/-- Positive semidefiniteness cannot be dropped from `admitted_iff_value_le` or
`verdict_of_rel`. In the spring pencil at shift `2` the unit datum is realized with value `2`,
above the budget `1`, yet the field `(1, 1)` has unit trace and energy `-2`. -/
theorem value_above_admitted_budget :
    (∀ φ, Rel (StationaryRelation.pencil StationaryRelation.Spring.stiffness
        StationaryRelation.Spring.mass 2) StationaryRelation.Spring.x 1 φ → φ 1 = 2) ∧
      (∃ φ, Rel (StationaryRelation.pencil StationaryRelation.Spring.stiffness
        StationaryRelation.Spring.mass 2) StationaryRelation.Spring.x 1 φ) ∧
      ∃ u : ℚ × ℚ, StationaryRelation.Spring.x u = 1 ∧
        StationaryRelation.pencil StationaryRelation.Spring.stiffness
          StationaryRelation.Spring.mass 2 u u ≤ 1 := by
  refine ⟨fun φ h => ?_, ⟨_, StationaryRelation.Spring.rel_of_ne (by norm_num) 1⟩,
    (1, 1), rfl, ?_⟩
  · rw [StationaryRelation.Spring.value (by norm_num) h]
    norm_num
  · rw [StationaryRelation.Spring.form_apply]
    norm_num

/--
info: 'Max.StationaryBudget.value_above_admitted_budget' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms value_above_admitted_budget

/--
info: 'Max.StationaryBudget.blocked_iff_unreachable' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blocked_iff_unreachable

/--
info: 'Max.StationaryBudget.tight_iff_rel' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tight_iff_rel

/--
info: 'Max.StationaryBudget.verdict_exists_of_ker' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verdict_exists_of_ker

/--
info: 'Max.StationaryBudget.exclusion_iff_of_ker' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exclusion_iff_of_ker

end Max.StationaryBudget
