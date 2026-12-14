import Max.Whitney.WorkCurlBudget
import Max.Whitney.WorkCurlCondensation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Completeness of the three exact verdicts

Over an ordered field, fix a positive semidefinite form `B`, a work map `T`, a datum `b` and a
budget `β ≥ 0`. Three certificates are considered:

* admission: a field `v` with `T v = b` and `B v v ≤ β`;
* exclusion: an equilibrated adjoint `(q, y)` with `β * B q q < (y b)^2`;
* unreachability: a covector `η` with `η ∘ T = 0` and `η b ≠ 0`.

On a finite-dimensional space at least one exists (`verdict_exists`), and
`verdict_exists_reachable` reports exclusion together with reachability. Admission rules out the
other two (`not_admitted_and_excluded`, `not_admitted_and_unreachable`). A separating covector
with the zero adjoint is an exclusion certificate at every budget (`unreachable_excludes`). On a
finite-dimensional space failure of admission is equivalent to an exclusion
certificate (`exclusion_iff`). In any dimension a minimizer above the budget is its own excluding
adjoint (`exists_excluding_of_isMin`). On `ℕ →₀ ℚ` a minimizer can fail to exist and an
excluded budget can lack a certificate (`InfiniteDim.no_minimizer`,
`InfiniteDim.excluded_without_certificate`). At a negative budget an excluded datum can lack a
certificate in dimension one (`NegativeBudget.excluded_without_certificate`).

`Rows` passes to a product of patches with jump rows `D`. If the fields with zero jumps form a
finite-dimensional space, certificates are complete for those fields at a nonnegative budget,
glued or not (`Rows.exclusion_iff_ker`). When in addition the rows cut out exactly the copied
global fields, they are complete for the global problem, whose space may be
infinite-dimensional (`Rows.exclusion_iff`).

These are existence statements in exact arithmetic. None bounds the size of a certificate.
-/

namespace Max.ExclusionCompleteness

set_option autoImplicit false

open LinearMap (BilinForm)

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

/-- A map that vanishes on the kernel of `T` factors through `T`, in any dimension. -/
theorem exists_factor_of_ker_le (T : V →ₗ[K] W) (φ : V →ₗ[K] U)
    (le : LinearMap.ker T ≤ LinearMap.ker φ) : ∃ y : W →ₗ[K] U, y ∘ₗ T = φ := by
  let onRange : LinearMap.range T →ₗ[K] U :=
    ((LinearMap.ker T).liftQ φ le) ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨y, hy⟩ := LinearMap.exists_extend onRange
  refine ⟨y, LinearMap.ext fun v => ?_⟩
  have key : T.quotKerEquivRange.symm ⟨T v, LinearMap.mem_range_self T v⟩ =
      (LinearMap.ker T).mkQ v := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  calc
    (y ∘ₗ T) v =
        (y ∘ₗ (LinearMap.range T).subtype) ⟨T v, LinearMap.mem_range_self T v⟩ := rfl
    _ = onRange ⟨T v, LinearMap.mem_range_self T v⟩ := by rw [hy]
    _ = φ v := by
      simp only [onRange, LinearMap.comp_apply, LinearEquiv.coe_coe, key]
      rfl

/-- A datum outside the range of `T` is separated from it by a covector, in any dimension. -/
theorem exists_separator (T : V →ₗ[K] W) {b : W} (hb : b ∉ LinearMap.range T) :
    ∃ η : W →ₗ[K] K, η ∘ₗ T = 0 ∧ η b ≠ 0 := by
  obtain ⟨η, pairing, map⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
  refine ⟨η, LinearMap.ext fun v => ?_, pairing⟩
  have image := Submodule.mem_map_of_mem (f := η) (LinearMap.mem_range_self T v)
  rw [map] at image
  exact (Submodule.mem_bot K).mp image

/-- Unreachability has a certificate exactly when it holds. -/
theorem unreachable_iff (T : V →ₗ[K] W) (b : W) :
    b ∉ LinearMap.range T ↔ ∃ η : W →ₗ[K] K, η ∘ₗ T = 0 ∧ η b ≠ 0 := by
  refine ⟨exists_separator T, ?_⟩
  rintro ⟨η, zero, pairing⟩ ⟨v, rfl⟩
  exact pairing (LinearMap.congr_fun zero v)

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]
  {B : BilinForm K V} {T : V →ₗ[K] W} {b : W} {β : K}

/-- For a positive semidefinite form, a minimizer on its work fiber is stationary on the kernel
of the work map, in any dimension. -/
theorem stationary_of_isMin (hB : B.IsPosSemidef) {v : V}
    (least : ∀ u, T u = T v → B v v ≤ B u u) {k : V} (hk : T k = 0) : B v k = 0 := by
  have nonneg : 0 ≤ B k k := hB.isNonneg.nonneg k
  have expand (t : K) : B (v + t • k) (v + t • k) = B v v + 2 * t * B v k + t ^ 2 * B k k := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB.isSymm.eq k v]
    ring
  set t := -B v k / (B k k + 1)
  have ht : t * (B k k + 1) = -B v k := div_mul_cancel₀ _ (by linarith)
  have hc : B v k = -(t * (B k k + 1)) := by rw [ht, neg_neg]
  have le := least (v + t • k) (by rw [map_add, map_smul, hk, smul_zero, add_zero])
  rw [expand, hc] at le
  have sq : t ^ 2 * (B k k + 2) ≤ 0 := by nlinarith
  have zero : t = 0 := by nlinarith [sq_nonneg t]
  rw [zero, zero_mul] at ht
  exact neg_eq_zero.mp ht.symm

/-- For a positive semidefinite form, a minimizer on its work fiber has a work multiplier, in any
dimension. -/
theorem exists_multiplier_of_isMin (hB : B.IsPosSemidef) {v : V}
    (least : ∀ u, T u = T v → B v v ≤ B u u) : ∃ y : W →ₗ[K] K, ∀ u, B v u = y (T u) := by
  obtain ⟨y, hy⟩ := exists_factor_of_ker_le T (B v) fun k hk =>
    LinearMap.mem_ker.mpr (stationary_of_isMin hB least (LinearMap.mem_ker.mp hk))
  exact ⟨y, fun u => (LinearMap.congr_fun hy u).symm⟩

/-- For a positive semidefinite form, a minimizer on the fiber of `b` with energy above a
nonnegative budget is its own excluding adjoint, in any dimension. Its pairing with the datum is
its energy. -/
theorem exists_excluding_of_isMin (hB : B.IsPosSemidef) {v : V} (work : T v = b)
    (least : ∀ u, T u = b → B v v ≤ B u u) (hβ : 0 ≤ β) (above : β < B v v) :
    ∃ y : W →ₗ[K] K, (∀ u, B v u = y (T u)) ∧ y b = B v v ∧ β * B v v < (y b) ^ 2 := by
  obtain ⟨y, balance⟩ := exists_multiplier_of_isMin hB fun u hu => least u (hu.trans work)
  have pairing : y b = B v v := by rw [← work, ← balance]
  refine ⟨y, balance, pairing, ?_⟩
  rw [pairing, sq]
  exact mul_lt_mul_of_pos_right above (hβ.trans_lt above)

/-- On a finite-dimensional space with a positive semidefinite, possibly singular, form, a
reachable datum has a feasible field of least energy on its fiber, with a work multiplier. -/
theorem exists_stationary [FiniteDimensional K V] (hB : B.IsPosSemidef)
    (hb : b ∈ LinearMap.range T) :
    ∃ (v : V) (y : W →ₗ[K] K), T v = b ∧ (∀ u, B v u = y (T u)) ∧
      ∀ u, T u = b → B v v ≤ B u u := by
  obtain ⟨s⟩ := WorkCurlCondensation.exists_stationarySection_rangeRestrict T hB
  let v := s.lift ⟨b, hb⟩
  have work : T v = b := congrArg Subtype.val (s.project ⟨b, hb⟩)
  have least (u : V) (hu : T u = b) : B v v ≤ B u u := by
    have same : T.rangeRestrict u = ⟨b, hb⟩ := Subtype.ext hu
    have := s.minimal hB u
    rwa [same, WorkCurlCondensation.StationarySection.reducedForm_apply] at this
  obtain ⟨y, balance⟩ := exists_multiplier_of_isMin hB fun u hu => least u (hu.trans work)
  exact ⟨v, y, work, balance, least⟩

/-- On a finite-dimensional space with a positive semidefinite form, the minimum energy on a
reachable work fiber is attained. -/
theorem exists_isLeast [FiniteDimensional K V] (hB : B.IsPosSemidef)
    (hb : b ∈ LinearMap.range T) :
    ∃ e, IsLeast {e : K | ∃ v, T v = b ∧ B v v = e} e := by
  obtain ⟨v, -, work, -, least⟩ := exists_stationary hB hb
  exact ⟨B v v, ⟨v, work, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact least u hu⟩

/-- A tight certificate. On a finite-dimensional space with a positive semidefinite form and a
reachable datum, one field is feasible, of least energy on the fiber and its own adjoint, and its
pairing with the datum equals that least energy. -/
theorem exists_tight [FiniteDimensional K V] (hB : B.IsPosSemidef)
    (hb : b ∈ LinearMap.range T) :
    ∃ (v : V) (y : W →ₗ[K] K), T v = b ∧ (∀ u, B v u = y (T u)) ∧ y b = B v v ∧
      IsLeast {e : K | ∃ u, T u = b ∧ B u u = e} (B v v) := by
  obtain ⟨v, y, work, balance, least⟩ := exists_stationary hB hb
  exact ⟨v, y, work, balance, by rw [← work, ← balance], ⟨v, work, rfl⟩,
    by rintro _ ⟨u, hu, rfl⟩; exact least u hu⟩

/-- Soundness of exclusion for a positive semidefinite form, at any budget and in any
dimension. -/
theorem excludes (hB : B.IsPosSemidef) {q : V} {y : W →ₗ[K] K}
    (balance : ∀ u, B q u = y (T u)) (strict : β * B q q < (y b) ^ 2) :
    ¬ ∃ v, T v = b ∧ B v v ≤ β := by
  rintro ⟨v, work, le⟩
  have bound := WorkCurlBudget.lower_product (C := LinearMap.id) hB balance work
  exact strict.not_ge (bound.trans ((mul_le_mul_of_nonneg_left le
    (hB.isNonneg.nonneg q)).trans_eq (mul_comm _ _)))

/-- A separating covector with the zero adjoint is an exclusion certificate at every budget: the
zero adjoint balances against `η` and has energy zero. So every unreachability certificate gives
an exclusion certificate of zero energy. -/
theorem unreachable_excludes {η : W →ₗ[K] K} (zero : η ∘ₗ T = 0) (pairing : η b ≠ 0) :
    (∀ u, B 0 u = η (T u)) ∧ β * B 0 0 < (η b) ^ 2 := by
  refine ⟨fun u => ?_, ?_⟩
  · rw [map_zero, LinearMap.zero_apply]
    exact (LinearMap.congr_fun zero u).symm
  · rw [map_zero, mul_zero]
    exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 pairing).symm

/-- Completeness of exclusion on a finite-dimensional space, for a positive semidefinite form at
a nonnegative budget: failure of admission has an exclusion certificate. The statement gives
existence only; the proof uses a stationary feasible field for a reachable datum and the zero
adjoint with a separating covector otherwise. -/
theorem exists_excluding [FiniteDimensional K V] (hB : B.IsPosSemidef) (hβ : 0 ≤ β)
    (none : ¬ ∃ v, T v = b ∧ B v v ≤ β) :
    ∃ (q : V) (y : W →ₗ[K] K), (∀ u, B q u = y (T u)) ∧ β * B q q < (y b) ^ 2 := by
  by_cases hb : b ∈ LinearMap.range T
  · obtain ⟨v, -, work, -, least⟩ := exists_stationary hB hb
    have above : β < B v v := lt_of_not_ge fun le => none ⟨v, work, le⟩
    obtain ⟨y, balance, -, strict⟩ := exists_excluding_of_isMin hB work least hβ above
    exact ⟨v, y, balance, strict⟩
  · obtain ⟨η, zero, pairing⟩ := exists_separator T hb
    exact ⟨0, η, unreachable_excludes zero pairing⟩

/-- On a finite-dimensional space, for a positive semidefinite form at a nonnegative budget,
failure of admission is equivalent to an exclusion certificate. -/
theorem exclusion_iff [FiniteDimensional K V] (hB : B.IsPosSemidef) (hβ : 0 ≤ β) :
    (¬ ∃ v, T v = b ∧ B v v ≤ β) ↔
      ∃ (q : V) (y : W →ₗ[K] K), (∀ u, B q u = y (T u)) ∧ β * B q q < (y b) ^ 2 :=
  ⟨exists_excluding hB hβ, fun ⟨_, _, balance, strict⟩ => excludes hB balance strict⟩

/-- Three kinds of certificate. For an unreachable datum `excluded` and `unreachable` can both
hold (`unreachable_excludes`). -/
inductive Verdict (B : BilinForm K V) (T : V →ₗ[K] W) (b : W) (β : K) : Prop
  | admitted (v : V) (work : T v = b) (energy : B v v ≤ β)
  | excluded (q : V) (y : W →ₗ[K] K) (balance : ∀ u, B q u = y (T u))
      (strict : β * B q q < (y b) ^ 2)
  | unreachable (η : W →ₗ[K] K) (zero : η ∘ₗ T = 0) (pairing : η b ≠ 0)

/-- On a finite-dimensional space, for a positive semidefinite form at a nonnegative budget, some
verdict holds. The proof returns `excluded` only for a reachable datum, but the statement does not
record that choice, and an unreachable datum also has an `excluded` certificate
(`unreachable_excludes`). `verdict_exists_reachable` records reachability. -/
theorem verdict_exists [FiniteDimensional K V] (hB : B.IsPosSemidef) (hβ : 0 ≤ β) :
    Verdict B T b β := by
  by_cases hb : b ∈ LinearMap.range T
  · by_cases admit : ∃ v, T v = b ∧ B v v ≤ β
    · obtain ⟨v, work, energy⟩ := admit
      exact .admitted v work energy
    · obtain ⟨q, y, balance, strict⟩ := exists_excluding hB hβ admit
      exact .excluded q y balance strict
  · obtain ⟨η, zero, pairing⟩ := exists_separator T hb
    exact .unreachable η zero pairing

/-- `verdict_exists` with reachability recorded. On a finite-dimensional space, for a positive
semidefinite form at a nonnegative budget, the datum is admitted, or it is reachable and has an
exclusion certificate, or it has a separating covector. -/
theorem verdict_exists_reachable [FiniteDimensional K V] (hB : B.IsPosSemidef) (hβ : 0 ≤ β) :
    (∃ v, T v = b ∧ B v v ≤ β) ∨
    (b ∈ LinearMap.range T ∧ ∃ (q : V) (y : W →ₗ[K] K),
      (∀ u, B q u = y (T u)) ∧ β * B q q < (y b) ^ 2) ∨
    ∃ η : W →ₗ[K] K, η ∘ₗ T = 0 ∧ η b ≠ 0 := by
  by_cases admit : ∃ v, T v = b ∧ B v v ≤ β
  · exact Or.inl admit
  by_cases hb : b ∈ LinearMap.range T
  · exact Or.inr (Or.inl ⟨hb, exists_excluding hB hβ admit⟩)
  · exact Or.inr (Or.inr (exists_separator T hb))

/-- For a positive semidefinite form, admission and exclusion certificates never coexist. -/
theorem not_admitted_and_excluded (hB : B.IsPosSemidef) {v q : V} {y : W →ₗ[K] K}
    (work : T v = b) (energy : B v v ≤ β) (balance : ∀ u, B q u = y (T u))
    (strict : β * B q q < (y b) ^ 2) : False :=
  excludes hB balance strict ⟨v, work, energy⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- An unreachability certificate rules out admission at every budget. -/
theorem not_admitted_and_unreachable {v : V} {η : W →ₗ[K] K} (work : T v = b)
    (zero : η ∘ₗ T = 0) (pairing : η b ≠ 0) : False :=
  pairing (work ▸ LinearMap.congr_fun zero v)

/-- For a positive semidefinite form and a reachable datum, every exclusion certificate at any
budget has positive energy, so `WorkCurlBudget.lower_bound` applies to it. -/
theorem excluding_energy_pos (hB : B.IsPosSemidef) (hb : b ∈ LinearMap.range T) {q : V}
    {y : W →ₗ[K] K} (balance : ∀ u, B q u = y (T u))
    (strict : β * B q q < (y b) ^ 2) : 0 < B q q := by
  obtain ⟨v, rfl⟩ := hb
  refine lt_of_le_of_ne (hB.isNonneg.nonneg q) fun zero => ?_
  have bound := WorkCurlBudget.pairing_sq_le_energy hB q v
  rw [balance] at bound
  simp only [WorkCurlBudget.energy, ← zero, zero_mul] at bound
  rw [← zero, mul_zero] at strict
  exact strict.not_ge bound

end Ordered

/-! ## Patch products -/

namespace Rows

variable {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [LinearOrder K] [IsStrictOrderedRing K]

/-- Soundness on the jump kernel, for a positive semidefinite form at any budget. A certificate
with reactions on the rows excludes every product field with zero jumps, whether or not it copies
a global field. -/
theorem excludes_ker (D : X →ₗ[K] Y) (𝒜 : BilinForm K X) (ℬ : X →ₗ[K] W)
    (psd : 𝒜.IsPosSemidef) {q : X} {y : W →ₗ[K] K} {μ : Y →ₗ[K] K}
    (balance : ∀ x, 𝒜 q x = y (ℬ x) + μ (D x)) {b : W} {β : K}
    (strict : β * 𝒜 q q < (y b) ^ 2) : ¬ ∃ x, D x = 0 ∧ ℬ x = b ∧ 𝒜 x x ≤ β := by
  rintro ⟨x, jump, work, le⟩
  have bound := WorkCurlBudget.pairing_sq_le_energy psd q x
  rw [balance, jump, work, map_zero, add_zero] at bound
  exact strict.not_ge (bound.trans ((mul_le_mul_of_nonneg_left le
    (psd.isNonneg.nonneg q)).trans_eq (mul_comm _ _)))

/-- Soundness on a product of patches, for a positive semidefinite form at any budget. The rows
need only annihilate copied fields, not cut them out. `WhitneyPatchGraphSoundness.Rows.excludes`
restates it with a global work equal to the pulled-back work and a global energy equal to the
pulled-back energy on the diagonal. -/
theorem excludes (R : V →ₗ[K] X) (D : X →ₗ[K] Y) (𝒜 : BilinForm K X) (ℬ : X →ₗ[K] W)
    (rows : D ∘ₗ R = 0) (psd : 𝒜.IsPosSemidef) {q : X} {y : W →ₗ[K] K} {μ : Y →ₗ[K] K}
    (balance : ∀ x, 𝒜 q x = y (ℬ x) + μ (D x)) {b : W} {β : K}
    (strict : β * 𝒜 q q < (y b) ^ 2) : ¬ ∃ v, ℬ (R v) = b ∧ 𝒜 (R v) (R v) ≤ β :=
  fun ⟨v, work, le⟩ => excludes_ker D 𝒜 ℬ psd balance strict
    ⟨R v, LinearMap.congr_fun rows v, work, le⟩

/-- Completeness on the jump kernel. If the fields with zero jumps form a finite-dimensional
space and the form is positive semidefinite, every exclusion over those fields at a nonnegative
budget has a certificate with zero-jump adjoint, one covector on the work space and one on the
rows. No gluing is assumed. -/
theorem exists_excluding_ker (D : X →ₗ[K] Y) (𝒜 : BilinForm K X) (ℬ : X →ₗ[K] W)
    [FiniteDimensional K (LinearMap.ker D)] (psd : 𝒜.IsPosSemidef) {b : W} {β : K}
    (hβ : 0 ≤ β) (none : ¬ ∃ x, D x = 0 ∧ ℬ x = b ∧ 𝒜 x x ≤ β) :
    ∃ (q : X) (y : W →ₗ[K] K) (μ : Y →ₗ[K] K), D q = 0 ∧
      (∀ x, 𝒜 q x = y (ℬ x) + μ (D x)) ∧ β * 𝒜 q q < (y b) ^ 2 := by
  let N := LinearMap.ker D
  let pullback : BilinForm K N := 𝒜.compl₁₂ N.subtype N.subtype
  have pulled : pullback.IsPosSemidef :=
    { eq := fun u v => psd.isSymm.eq (u : X) v
      nonneg := fun u => psd.isNonneg.nonneg (u : X) }
  obtain ⟨q, y, balance, strict⟩ :=
    exists_excluding (B := pullback) (T := ℬ ∘ₗ N.subtype) pulled hβ
      fun ⟨x, work, le⟩ => none ⟨x, LinearMap.mem_ker.mp x.2, work, le⟩
  have vanish : LinearMap.ker D ≤ LinearMap.ker (𝒜 q - y ∘ₗ ℬ) := fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
    exact balance ⟨x, hx⟩
  obtain ⟨μ, hμ⟩ := exists_factor_of_ker_le D (𝒜 q - y ∘ₗ ℬ) vanish
  refine ⟨q, y, μ, LinearMap.mem_ker.mp q.2, fun x => ?_, strict⟩
  have := LinearMap.congr_fun hμ x
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply] at this
  rw [this]
  ring

/-- If the fields with zero jumps form a finite-dimensional space and the form is positive
semidefinite, exclusion over those fields at a nonnegative budget is equivalent to a certificate
with reactions on the rows. -/
theorem exclusion_iff_ker (D : X →ₗ[K] Y) (𝒜 : BilinForm K X) (ℬ : X →ₗ[K] W)
    [FiniteDimensional K (LinearMap.ker D)] (psd : 𝒜.IsPosSemidef) {b : W} {β : K}
    (hβ : 0 ≤ β) :
    (¬ ∃ x, D x = 0 ∧ ℬ x = b ∧ 𝒜 x x ≤ β) ↔
      ∃ (q : X) (y : W →ₗ[K] K) (μ : Y →ₗ[K] K),
        (∀ x, 𝒜 q x = y (ℬ x) + μ (D x)) ∧ β * 𝒜 q q < (y b) ^ 2 := by
  refine ⟨fun none => ?_, fun ⟨_, _, _, balance, strict⟩ =>
    excludes_ker D 𝒜 ℬ psd balance strict⟩
  obtain ⟨q, y, μ, -, balance, strict⟩ := exists_excluding_ker D 𝒜 ℬ psd hβ none
  exact ⟨q, y, μ, balance, strict⟩

/-- Completeness on a product of patches. `R` copies a global field into the patches and `D`
holds the declared jump rows. If the rows cut out exactly the copied fields, the fields with zero
jumps form a finite-dimensional space and the form is positive semidefinite, every true exclusion
at a nonnegative budget has a certificate with conforming adjoint, one covector on the original
work space and one covector on the jump rows. The global space may be infinite-dimensional. -/
theorem exists_excluding (R : V →ₗ[K] X) (D : X →ₗ[K] Y) (𝒜 : BilinForm K X)
    (ℬ : X →ₗ[K] W) [FiniteDimensional K (LinearMap.ker D)]
    (glued : LinearMap.range R = LinearMap.ker D) (psd : 𝒜.IsPosSemidef) {b : W} {β : K}
    (hβ : 0 ≤ β) (none : ¬ ∃ v, ℬ (R v) = b ∧ 𝒜 (R v) (R v) ≤ β) :
    ∃ (q : X) (y : W →ₗ[K] K) (μ : Y →ₗ[K] K), D q = 0 ∧
      (∀ x, 𝒜 q x = y (ℬ x) + μ (D x)) ∧ β * 𝒜 q q < (y b) ^ 2 :=
  exists_excluding_ker D 𝒜 ℬ psd hβ fun ⟨x, jump, work, le⟩ => by
    obtain ⟨v, rfl⟩ : x ∈ LinearMap.range R := glued ▸ LinearMap.mem_ker.mpr jump
    exact none ⟨v, work, le⟩

/-- If the rows cut out exactly the copied fields, the fields with zero jumps form a
finite-dimensional space and the form is positive semidefinite, exclusion at a nonnegative budget
is equivalent to a certificate with reactions on the jump rows. `Rows.exists_excluding` gives a
conforming adjoint; `Rows.excludes` does not need one. -/
theorem exclusion_iff (R : V →ₗ[K] X) (D : X →ₗ[K] Y) (𝒜 : BilinForm K X) (ℬ : X →ₗ[K] W)
    [FiniteDimensional K (LinearMap.ker D)] (glued : LinearMap.range R = LinearMap.ker D)
    (psd : 𝒜.IsPosSemidef) {b : W} {β : K} (hβ : 0 ≤ β) :
    (¬ ∃ v, ℬ (R v) = b ∧ 𝒜 (R v) (R v) ≤ β) ↔
      ∃ (q : X) (y : W →ₗ[K] K) (μ : Y →ₗ[K] K),
        (∀ x, 𝒜 q x = y (ℬ x) + μ (D x)) ∧ β * 𝒜 q q < (y b) ^ 2 := by
  have rows : D ∘ₗ R = 0 := LinearMap.ext fun v => by
    have mem : R v ∈ LinearMap.ker D := glued ▸ LinearMap.mem_range_self R v
    exact LinearMap.mem_ker.mp mem
  refine ⟨fun none => ?_, fun ⟨_, _, _, balance, strict⟩ =>
    excludes R D 𝒜 ℬ rows psd balance strict⟩
  obtain ⟨q, y, μ, -, balance, strict⟩ := exists_excluding R D 𝒜 ℬ glued psd hβ none
  exact ⟨q, y, μ, balance, strict⟩

end Rows

/-! ## Why gluing is needed for completeness -/

namespace Unglued

/-- Two copies of one coordinate with no jump row. -/
def R : ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.prod LinearMap.id LinearMap.id

/-- No declared seam. -/
def D : ℚ × ℚ →ₗ[ℚ] ℚ := 0

/-- Energy only on the first copy, work only on the second. -/
def energy : BilinForm ℚ (ℚ × ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ)

def load : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ

theorem energy_apply (x z : ℚ × ℚ) : energy x z = x.1 * z.1 := rfl

/-- Every copied field with unit work has energy one, so budget `1/2` is truly excluded. Yet
without a jump row no certificate passes the strict test at budget `1/2`: balance on the first
copy forces the adjoint to have zero energy, and balance on the second forces `y 1 = 0`. The
product field `(0, 1)` has zero jumps, unit work and zero energy. -/
theorem excluded_without_certificate :
    (¬ ∃ v : ℚ, load (R v) = 1 ∧ energy (R v) (R v) ≤ 1 / 2) ∧
    (¬ ∃ (q : ℚ × ℚ) (y : ℚ →ₗ[ℚ] ℚ) (μ : ℚ →ₗ[ℚ] ℚ),
        (∀ x, energy q x = y (load x) + μ (D x)) ∧ (1 / 2 : ℚ) * energy q q < (y 1) ^ 2) ∧
    D (0, 1) = 0 ∧ load (0, 1) = 1 ∧ energy (0, 1) (0, 1) = 0 := by
  refine ⟨?_, ?_, rfl, rfl, by rw [energy_apply, mul_zero]⟩
  · rintro ⟨v, work, le⟩
    have hv : v = 1 := work
    subst hv
    norm_num [energy_apply, R] at le
  · rintro ⟨q, y, μ, balance, strict⟩
    have first := balance (1, 0)
    have second := balance (0, 1)
    simp only [energy_apply, load, D, LinearMap.snd_apply, LinearMap.zero_apply, map_zero,
      add_zero, mul_one, mul_zero] at first second
    rw [energy_apply, first, ← second] at strict
    norm_num at strict

end Unglued

/-! ## Why the budget must be nonnegative -/

namespace NegativeBudget

/-- Zero energy, zero work, datum `0` and budget `-1`. Every energy is `0`, so the budget is
excluded, yet no certificate passes the strict test: its energy `B q q` and its pairing `y 0` are
both `0`. -/
theorem excluded_without_certificate :
    (0 : BilinForm ℚ ℚ).IsPosSemidef ∧
    (¬ ∃ v : ℚ, (0 : ℚ →ₗ[ℚ] ℚ) v = 0 ∧ (0 : BilinForm ℚ ℚ) v v ≤ -1) ∧
    ¬ ∃ (q : ℚ) (y : ℚ →ₗ[ℚ] ℚ), (∀ u, (0 : BilinForm ℚ ℚ) q u = y ((0 : ℚ →ₗ[ℚ] ℚ) u)) ∧
      (-1 : ℚ) * (0 : BilinForm ℚ ℚ) q q < (y 0) ^ 2 := by
  refine ⟨LinearMap.BilinForm.isPosSemidef_zero, ?_, ?_⟩
  · rintro ⟨v, -, le⟩
    norm_num at le
  · rintro ⟨q, y, -, strict⟩
    simp at strict

end NegativeBudget

/-! ## Why finite dimension is needed for completeness -/

namespace InfiniteDim

/-- Finitely supported rational sequences. -/
abbrev Seq := ℕ →₀ ℚ

/-- The coordinate dot product. -/
noncomputable def energy : BilinForm ℚ Seq :=
  Finsupp.lsum ℚ fun i => LinearMap.id.smulRight (Finsupp.lapply i)

/-- The sum of the coordinates. -/
noncomputable def load : Seq →ₗ[ℚ] ℚ := Finsupp.lsum ℚ fun _ => LinearMap.id

theorem energy_apply (v w : Seq) : energy v w = v.sum fun i a => a * w i := by
  simp only [energy, Finsupp.lsum_apply, Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
    smul_eq_mul]

theorem energy_eq_sum (v w : Seq) {s : Finset ℕ} (hv : v.support ⊆ s) :
    energy v w = ∑ i ∈ s, v i * w i := by
  rw [energy_apply, Finsupp.sum_of_support_subset v hv (fun i a => a * w i) fun _ _ => zero_mul _]

theorem energy_posSemidef : energy.IsPosSemidef := by
  classical
  refine ⟨⟨fun v w => ?_⟩, ⟨fun v => ?_⟩⟩
  · rw [energy_eq_sum v w Finset.subset_union_left,
      energy_eq_sum w v (Finset.subset_union_right (s₁ := v.support))]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [energy_apply]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem energy_single (i : ℕ) (q : Seq) : energy q (Finsupp.single i 1) = q i := by
  rw [energy_posSemidef.isSymm.eq, energy_apply, Finsupp.sum_single_index (zero_mul _), one_mul]

theorem load_single (i : ℕ) : load (Finsupp.single i 1) = 1 := by
  simp [load, Finsupp.lsum_single]

/-- Unit work is reachable and budget `0` is excluded, since only the zero field has zero energy.
Yet no certificate passes the strict test at budget `0`: balance on the coordinate `i` reads
`q i = y 1`, and `q` vanishes off a finite set, so `y 1 = 0`. -/
theorem excluded_without_certificate :
    energy.IsPosSemidef ∧ (∃ v, load v = 1) ∧ (¬ ∃ v, load v = 1 ∧ energy v v ≤ 0) ∧
      ¬ ∃ (q : Seq) (y : ℚ →ₗ[ℚ] ℚ), (∀ u, energy q u = y (load u)) ∧
        0 * energy q q < (y 1) ^ 2 := by
  refine ⟨energy_posSemidef, ⟨_, load_single 0⟩, ?_, ?_⟩
  · rintro ⟨v, work, le⟩
    have zero : energy v v = 0 := le_antisymm le (energy_posSemidef.isNonneg.nonneg v)
    rw [energy_apply] at zero
    have each := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).mp zero
    have empty : v.support = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      Finsupp.mem_support_iff.mp hi (mul_self_eq_zero.mp (each i hi))
    rw [Finsupp.support_eq_empty.mp empty, map_zero] at work
    exact zero_ne_one work
  · rintro ⟨q, y, balance, strict⟩
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset q.support
    have pairing := balance (Finsupp.single i 1)
    rw [energy_single, load_single, Finsupp.notMem_support_iff.mp hi] at pairing
    rw [← pairing, zero_mul] at strict
    norm_num at strict

/-- No field of unit work has least energy: such a field would be its own excluding adjoint at
budget `0` (`exists_excluding_of_isMin`), against `excluded_without_certificate`. -/
theorem no_minimizer : ¬ ∃ v, load v = 1 ∧ ∀ u, load u = 1 → energy v v ≤ energy u u := by
  rintro ⟨v, work, least⟩
  obtain ⟨-, -, excluded, none⟩ := excluded_without_certificate
  have above : (0 : ℚ) < energy v v := lt_of_not_ge fun le => excluded ⟨v, work, le⟩
  obtain ⟨y, balance, -, strict⟩ :=
    exists_excluding_of_isMin energy_posSemidef work least le_rfl above
  exact none ⟨v, y, balance, strict⟩

end InfiniteDim

end Max.ExclusionCompleteness

/-- info: 'Max.ExclusionCompleteness.exists_factor_of_ker_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.exists_factor_of_ker_le

/-- info: 'Max.ExclusionCompleteness.unreachable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.unreachable_iff

/-- info: 'Max.ExclusionCompleteness.stationary_of_isMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.stationary_of_isMin

/-- info: 'Max.ExclusionCompleteness.exists_excluding_of_isMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.exists_excluding_of_isMin

/-- info: 'Max.ExclusionCompleteness.exclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.exclusion_iff

/-- info: 'Max.ExclusionCompleteness.verdict_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.verdict_exists

/-- info: 'Max.ExclusionCompleteness.verdict_exists_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.verdict_exists_reachable

/-- info: 'Max.ExclusionCompleteness.exists_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.exists_tight

/-- info: 'Max.ExclusionCompleteness.Rows.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.Rows.excludes

/-- info: 'Max.ExclusionCompleteness.Rows.exclusion_iff_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.Rows.exclusion_iff_ker

/-- info: 'Max.ExclusionCompleteness.Rows.exclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.Rows.exclusion_iff

/-- info: 'Max.ExclusionCompleteness.Unglued.excluded_without_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.Unglued.excluded_without_certificate

/-- info: 'Max.ExclusionCompleteness.NegativeBudget.excluded_without_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.NegativeBudget.excluded_without_certificate

/-- info: 'Max.ExclusionCompleteness.InfiniteDim.excluded_without_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.InfiniteDim.excluded_without_certificate

/-- info: 'Max.ExclusionCompleteness.InfiniteDim.no_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExclusionCompleteness.InfiniteDim.no_minimizer
