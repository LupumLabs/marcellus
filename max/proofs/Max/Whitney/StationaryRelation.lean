import Max.Arithmetic.ExclusionCompleteness
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Port relations of indefinite forms

A budget verdict compares a budget with a least energy. A stationary field has least energy on
its trace fiber only when the form is nonnegative on interior fields (`stationary_isLeast_iff`),
and a pencil `K - ω M` can lose that above an interior resonance (`Spring`). This file keeps what
survives the loss of sign: the set of port pairs `(p, φ)` realized by a stationary field.

Fix a form `B` and a trace `T`; the interior is `ker T`.

* `reciprocity`: for symmetric `B` the relation is isotropic, so the stationary value `φ p`
  depends only on `p` (`value_unique`);
* `maximal`: for symmetric `B` and a finite-dimensional interior the relation is its own
  orthogonal. `InfiniteDim.maximal_fails` refutes this for an infinite-dimensional interior;
* `exists_covector_iff` and `stationary_or_blocked`: under the same hypotheses a datum has a
  stationary field if and only if every reaction of an interior mode annihilates it, and
  otherwise it is blocked. `blocked_of_unreachable`: an unreachable datum is blocked by the zero
  mode. `InfiniteDim.alternative_fails` refutes both for an infinite-dimensional interior;
* `exists_reaction_iff`, `glued_iff_reaction` and `product_iff_reaction`: stationarity tested on
  the fields with zero jumps is stationarity on all fields with a reaction on the jumps. These
  need no sign, symmetry or dimension hypothesis;
* `perturbation` and `foster`: the exact change of the stationary value under a change of form;
* `stationary_isLeast_iff`: over an ordered field, for symmetric `B`, a stationary field has least
  energy on its trace fiber if and only if `B` is nonnegative on interior fields;
* `nonresonant_of_diagonal`: a diagonal certificate whose weights are nonzero, of any sign, rules
  out interior resonance. `Diagonal.negatives_eq`: over an ordered field two diagonal
  certificates of one form and trace have the same number of negative weights;
* `foster_coherent_of_definite`: the mass pairing in `foster_antitone` is nonnegative when the
  stiffness is symmetric, the mass is positive semidefinite and the interior pencil is positive
  definite at the larger shift. `Spring.coherence_fails` shows that nonresonance at both shifts
  does not suffice.
-/

namespace Max.StationaryRelation

set_option autoImplicit false

open LinearMap (BilinForm)
open Module (Dual)

variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup P] [Module K P]

/-- The port pair `(p, φ)` is realized: some field with trace `p` is stationary against the
port covector `φ`. -/
def Rel (B : BilinForm K V) (T : V →ₗ[K] P) (p : P) (φ : Dual K P) : Prop :=
  ∃ v, T v = p ∧ ∀ u, B v u = φ (T u)

section Identities

variable {B : BilinForm K V} {T : V →ₗ[K] P}

/-- Two stationary fields of two forms. The cross pairings differ by the form difference. With
equal forms this is reciprocity, and with equal traces it is the change of the stationary value.
Only the second form needs symmetry. -/
theorem perturbation {B₁ B₂ : BilinForm K V} (h₂ : B₂.IsSymm) {v₁ v₂ : V} {φ₁ φ₂ : Dual K P}
    (s₁ : ∀ u, B₁ v₁ u = φ₁ (T u)) (s₂ : ∀ u, B₂ v₂ u = φ₂ (T u)) :
    φ₁ (T v₂) - φ₂ (T v₁) = B₁ v₁ v₂ - B₂ v₁ v₂ := by
  rw [← s₁, ← s₂, h₂.eq v₂ v₁]

/-- Reciprocity: the relation of a symmetric form is isotropic for the port pairing. -/
theorem reciprocity (hB : B.IsSymm) {p p' : P} {φ φ' : Dual K P}
    (h : Rel B T p φ) (h' : Rel B T p' φ') : φ p' = φ' p := by
  obtain ⟨v, rfl, s⟩ := h
  obtain ⟨v', rfl, s'⟩ := h'
  have := perturbation hB s s'
  rwa [sub_self, sub_eq_zero] at this

/-- For symmetric `B` the stationary value at a datum does not depend on the field or covector
realizing it. -/
theorem value_unique (hB : B.IsSymm) {p : P} {φ φ' : Dual K P}
    (h : Rel B T p φ) (h' : Rel B T p φ') : φ p = φ' p :=
  reciprocity hB h h'

/-- The stationary value is the energy of any stationary field. -/
theorem value_eq_energy {v : V} {φ : Dual K P} (s : ∀ u, B v u = φ (T u)) : φ (T v) = B v v :=
  (s v).symm

/-- For symmetric `B`, around a stationary field the energy on the same trace fiber splits
exactly. The correction is the energy of an interior field and carries no sign. -/
theorem energy_split (hB : B.IsSymm) {v u : V} {φ : Dual K P} (s : ∀ w, B v w = φ (T w))
    (trace : T u = T v) : B u u = B v v + B (u - v) (u - v) := by
  have cross : B v u = B v v := by rw [s u, s v, trace]
  simp only [map_sub, LinearMap.sub_apply, hB.eq u v, cross]
  ring

end Identities

section Reaction

variable {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- Stationarity tested only on the fields with zero jump `D u = 0` is stationarity on every
field, with a reaction covector `μ` on the jumps. No sign, symmetry or dimension is assumed. -/
theorem exists_reaction_iff (A : BilinForm K X) (ℬ : X →ₗ[K] P) (D : X →ₗ[K] Y) (x : X)
    (φ : Dual K P) :
    (∀ u, D u = 0 → A x u = φ (ℬ u)) ↔ ∃ μ : Dual K Y, ∀ u, A x u = φ (ℬ u) + μ (D u) := by
  constructor
  · intro stationary
    obtain ⟨μ, hμ⟩ := ExclusionCompleteness.exists_factor_of_ker_le D (A x - φ ∘ₗ ℬ)
      fun u hu => LinearMap.mem_ker.mpr (by
        rw [LinearMap.sub_apply, LinearMap.comp_apply,
          stationary u (LinearMap.mem_ker.mp hu), sub_self])
    refine ⟨μ, fun u => ?_⟩
    have := LinearMap.congr_fun hμ u
    rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply] at this
    rw [this]
    ring
  · rintro ⟨μ, balance⟩ u hu
    rw [balance, hu, map_zero, add_zero]

end Reaction

section Solve

variable {U : Type*} [AddCommGroup U] [Module K U]

/-- A linear system with a trace condition and stationarity against a finite-dimensional test
space is solvable when every certificate of inconsistency vanishes. A certificate is a port
covector `ψ` and a test vector `u` that annihilate the system map. -/
theorem exists_solution [FiniteDimensional K U] (B : BilinForm K V) (T : V →ₗ[K] P)
    (ι : U →ₗ[K] V) (p : P) (α : Dual K U)
    (compat : ∀ (ψ : Dual K P) (u : U), (∀ v, ψ (T v) + B v (ι u) = 0) → ψ p + α u = 0) :
    ∃ v, T v = p ∧ ∀ u, B v (ι u) = α u := by
  let L : V →ₗ[K] P × Dual K U := T.prod (B.compl₂ ι)
  by_contra none
  have out : (p, α) ∉ LinearMap.range L := by
    rintro ⟨v, hv⟩
    exact none ⟨v, congrArg Prod.fst hv, fun u => LinearMap.congr_fun (congrArg Prod.snd hv) u⟩
  obtain ⟨η, zero, pairing⟩ := ExclusionCompleteness.exists_separator L out
  obtain ⟨u, hu⟩ := (Module.evalEquiv K U).surjective (η ∘ₗ LinearMap.inr K P (Dual K U))
  have second : ∀ β : Dual K U, η (0, β) = β u := fun β => by
    have := LinearMap.congr_fun hu β
    simpa using this.symm
  have split : ∀ (x : P) (β : Dual K U), η (x, β) = η (x, 0) + β u := fun x β => by
    rw [← second β, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  apply pairing
  rw [split]
  refine compat (η ∘ₗ LinearMap.inl K P (Dual K U)) u fun v => ?_
  have := LinearMap.congr_fun zero v
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [← this]
  exact (split (T v) (B.compl₂ ι v)).symm

end Solve

section Maximal

variable {B : BilinForm K V}

/-- Port alternative. For symmetric `B` with a finite-dimensional interior `ker T`, a datum has a
stationary field if and only if every reaction of an interior mode annihilates it. -/
theorem exists_covector_iff (hB : B.IsSymm) (T : V →ₗ[K] P)
    [FiniteDimensional K (LinearMap.ker T)] (p : P) :
    (∃ φ, Rel B T p φ) ↔ ∀ φ, Rel B T 0 φ → φ p = 0 := by
  constructor
  · rintro ⟨φ, h⟩ φ₀ h₀
    rw [reciprocity hB h₀ h, map_zero]
  · intro orth
    obtain ⟨v, hv, s⟩ := exists_solution B T (LinearMap.ker T).subtype p 0 fun ψ k h => by
      have rel : Rel B T 0 (-ψ) := ⟨k, LinearMap.mem_ker.mp k.2, fun w => by
        have := h w
        rw [Submodule.subtype_apply] at this
        rw [hB.eq (k : V) w, LinearMap.neg_apply]
        linear_combination this⟩
      have := orth _ rel
      rw [LinearMap.neg_apply, neg_eq_zero] at this
      rw [this, LinearMap.zero_apply, add_zero]
    have le : LinearMap.ker T ≤ LinearMap.ker (B v) := fun k hk =>
      LinearMap.mem_ker.mpr (s ⟨k, hk⟩)
    obtain ⟨φ, hφ⟩ := ExclusionCompleteness.exists_factor_of_ker_le T (B v) le
    exact ⟨φ, v, hv, fun u => (LinearMap.congr_fun hφ u).symm⟩

/-- Maximality. For symmetric `B` with a finite-dimensional interior `ker T`, a port pair that is
reciprocal to every realized pair is realized. With `reciprocity` the relation equals its own
orthogonal for the port pairing. The space of fields and the port space may be
infinite-dimensional. -/
theorem maximal (hB : B.IsSymm) (T : V →ₗ[K] P) [FiniteDimensional K (LinearMap.ker T)]
    {p' : P} {φ' : Dual K P} (orth : ∀ p φ, Rel B T p φ → φ p' = φ' p) : Rel B T p' φ' := by
  obtain ⟨φ, v₀, trace, s₀⟩ := (exists_covector_iff hB T p').mpr fun φ h => by
    rw [orth 0 φ h, map_zero]
  -- `Φ w` lists the pairings of `w` with interior fields; `χ` is the defect of `v₀`.
  let Φ : V →ₗ[K] Dual K (LinearMap.ker T) := B.flip.compl₂ (LinearMap.ker T).subtype
  let χ : Dual K V := B v₀ - φ' ∘ₗ T
  have le : LinearMap.ker Φ ≤ LinearMap.ker χ := fun w hw => by
    have flat (k : LinearMap.ker T) : B k w = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hw) k
    obtain ⟨ψ, hψ⟩ := ExclusionCompleteness.exists_factor_of_ker_le T (B w) fun k hk =>
      LinearMap.mem_ker.mpr (by rw [hB.eq]; exact flat ⟨k, hk⟩)
    have rel : Rel B T (T w) ψ := ⟨w, rfl, fun u => (LinearMap.congr_fun hψ u).symm⟩
    have cross := reciprocity hB ⟨v₀, trace, s₀⟩ rel
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, s₀, cross, orth _ _ rel,
      sub_self]
  obtain ⟨y, hy⟩ := ExclusionCompleteness.exists_factor_of_ker_le Φ χ le
  obtain ⟨k, hk⟩ := (Module.evalEquiv K (LinearMap.ker T)).surjective y
  have defect (u : V) : χ u = B k u := by
    rw [← LinearMap.congr_fun hy u, LinearMap.comp_apply, ← hk]
    rfl
  refine ⟨v₀ - k, by rw [map_sub, LinearMap.mem_ker.mp k.2, sub_zero, trace], fun u => ?_⟩
  have := defect u
  rw [LinearMap.sub_apply, LinearMap.comp_apply] at this
  rw [map_sub, LinearMap.sub_apply, ← this]
  ring

/-- The relation is Lagrangian for symmetric `B` with a finite-dimensional interior: membership
is reciprocity against the relation itself. -/
theorem rel_iff_reciprocal (hB : B.IsSymm) (T : V →ₗ[K] P)
    [FiniteDimensional K (LinearMap.ker T)] (p' : P) (φ' : Dual K P) :
    Rel B T p' φ' ↔ ∀ p φ, Rel B T p φ → φ p' = φ' p :=
  ⟨fun h' _ _ h => reciprocity hB h h', maximal hB T⟩

end Maximal

/-- A blocking certificate: an interior mode whose reaction pairs with the datum. -/
def Blocked (B : BilinForm K V) (T : V →ₗ[K] P) (p : P) : Prop :=
  ∃ (w : V) (φ : Dual K P), T w = 0 ∧ (∀ u, B w u = φ (T u)) ∧ φ p ≠ 0

section Verdict

variable {B : BilinForm K V} {T : V →ₗ[K] P} {p : P}

/-- For symmetric `B` a stationary field and a blocking certificate never coexist. -/
theorem not_stationary_and_blocked (hB : B.IsSymm) :
    ¬ ((∃ φ, Rel B T p φ) ∧ Blocked B T p) := by
  rintro ⟨⟨φ, h⟩, w, φ₀, trace, s, pairing⟩
  apply pairing
  rw [reciprocity hB (⟨w, trace, s⟩ : Rel B T 0 φ₀) h, map_zero]

/-- For symmetric `B` with a finite-dimensional interior, every datum has a stationary field or a
blocking certificate. -/
theorem stationary_or_blocked (hB : B.IsSymm) [FiniteDimensional K (LinearMap.ker T)] :
    (∃ φ, Rel B T p φ) ∨ Blocked B T p := by
  by_cases stationary : ∃ φ, Rel B T p φ
  · exact Or.inl stationary
  · right
    by_contra none
    refine stationary ((exists_covector_iff hB T p).mpr fun φ h => ?_)
    obtain ⟨w, trace, s⟩ := h
    by_contra pairing
    exact none ⟨w, φ, trace, s, pairing⟩

/-- An unreachable datum is blocked by the zero mode, for any `B`. -/
theorem blocked_of_unreachable (B : BilinForm K V) (hp : p ∉ LinearMap.range T) :
    Blocked B T p := by
  obtain ⟨η, zero, pairing⟩ := ExclusionCompleteness.exists_separator T hp
  refine ⟨0, η, map_zero T, fun u => ?_, pairing⟩
  rw [map_zero, LinearMap.zero_apply]
  exact (LinearMap.congr_fun zero u).symm

end Verdict

section Nonresonant

variable {B : BilinForm K V} {T : V →ₗ[K] P}

/-- No nonzero interior field is orthogonal to every interior field. -/
def Nonresonant (B : BilinForm K V) (T : V →ₗ[K] P) : Prop :=
  ∀ k, T k = 0 → (∀ k', T k' = 0 → B k k' = 0) → k = 0

/-- Off resonance a reaction at zero datum vanishes on the range of the trace. -/
theorem reaction_vanishes (nr : Nonresonant B T) {φ : Dual K P} (h : Rel B T 0 φ) :
    φ ∘ₗ T = 0 := by
  obtain ⟨w, trace, s⟩ := h
  have zero : w = 0 := nr w trace fun k' hk' => by rw [s, hk', map_zero]
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.comp_apply, ← s, zero, map_zero, LinearMap.zero_apply]

/-- Off resonance, for symmetric `B` with a finite-dimensional interior, every reachable datum
has a stationary field. -/
theorem exists_covector_of_nonresonant (hB : B.IsSymm) [FiniteDimensional K (LinearMap.ker T)]
    (nr : Nonresonant B T) {p : P} (hp : p ∈ LinearMap.range T) : ∃ φ, Rel B T p φ := by
  obtain ⟨v, rfl⟩ := hp
  exact (exists_covector_iff hB T (T v)).mpr fun φ h =>
    LinearMap.congr_fun (reaction_vanishes nr h) v

/-- Off resonance the stationary field of a datum is unique. -/
theorem field_unique (nr : Nonresonant B T) {v₁ v₂ : V} {φ₁ φ₂ : Dual K P}
    (s₁ : ∀ u, B v₁ u = φ₁ (T u)) (s₂ : ∀ u, B v₂ u = φ₂ (T u)) (trace : T v₁ = T v₂) :
    v₁ = v₂ := by
  refine sub_eq_zero.mp (nr (v₁ - v₂) (by rw [map_sub, trace, sub_self]) fun k' hk' => ?_)
  rw [map_sub, LinearMap.sub_apply, s₁, s₂, hk', map_zero, map_zero, sub_self]

/-- A diagonal certificate on interior fields: covectors `f` with dual interior vectors `e`, such
that the covectors separate interior fields and `B = Σ w i f i ⊗ f i` on interior fields. The
weights carry no sign condition. -/
structure Diagonal (B : BilinForm K V) (T : V →ₗ[K] P) (ι : Type*) [Fintype ι] [DecidableEq ι]
    where
  f : ι → Dual K V
  w : ι → K
  e : ι → V
  interior : ∀ j, T (e j) = 0
  dual : ∀ i j, f i (e j) = if i = j then 1 else 0
  diagonal : ∀ k k', T k = 0 → T k' = 0 → B k k' = ∑ i, w i * (f i k * f i k')
  separates : ∀ k, T k = 0 → (∀ i, f i k = 0) → k = 0

/-- A diagonal certificate with nonzero weights of any sign rules out interior resonance. -/
theorem nonresonant_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Diagonal B T ι)
    (weights : ∀ i, d.w i ≠ 0) : Nonresonant B T := by
  intro k hk orth
  refine d.separates k hk fun j => ?_
  have zero := orth (d.e j) (d.interior j)
  rw [d.diagonal k (d.e j) hk (d.interior j)] at zero
  have product : d.w j * d.f j k = 0 := by simpa [d.dual] using zero
  exact (mul_eq_zero.mp product).resolve_left (weights j)

namespace Diagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The dual vectors of a certificate are linearly independent. -/
theorem linearIndependent (d : Diagonal B T ι) : LinearIndependent K d.e := by
  refine LinearIndependent.of_comp (LinearMap.pi d.f) ?_
  have coords : ⇑(LinearMap.pi d.f) ∘ d.e = ⇑(Pi.basisFun K ι) := by
    funext j i
    simp [d.dual, Pi.single_apply]
  rw [coords]
  exact (Pi.basisFun K ι).linearIndependent

/-- Every interior field lies in the span of the dual vectors. -/
theorem mem_span (d : Diagonal B T ι) {k : V} (hk : T k = 0) :
    k ∈ Submodule.span K (Set.range d.e) := by
  have zero : k - ∑ j, d.f j k • d.e j = 0 :=
    d.separates _ (by simp [map_sub, map_sum, d.interior, hk]) fun i => by
      simp [map_sub, map_sum, d.dual]
  rw [sub_eq_zero] at zero
  rw [zero]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Diagonal

end Nonresonant

section Inertia

variable [LinearOrder K] [IsStrictOrderedRing K] {B : BilinForm K V} {T : V →ₗ[K] P}
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

namespace Diagonal

/-- Sylvester's law in certificate form, one inequality. The dual vectors with negative weight in
`d` and those with nonnegative weight in `d'` span subspaces on which `B` is negative definite and
nonnegative. These meet only in zero and lie in the span of the dual vectors of `d'`. -/
theorem negatives_le (d : Diagonal B T ι) (d' : Diagonal B T ι') :
    (Finset.univ.filter fun i => d.w i < 0).card ≤
      (Finset.univ.filter fun j => d'.w j < 0).card := by
  classical
  let v : {i // d.w i < 0} → V := fun i => d.e i
  let v' : {j // 0 ≤ d'.w j} → V := fun j => d'.e j
  have negative : ∀ x ∈ Submodule.span K (Set.range v),
      T x = 0 ∧ ∀ i, 0 ≤ d.w i → d.f i x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨j, hj⟩, rfl⟩ := hx
      refine ⟨d.interior j, fun i hi => ?_⟩
      rw [d.dual, if_neg]
      rintro rfl
      exact hj.not_ge hi
    | zero => exact ⟨map_zero T, fun i _ => map_zero _⟩
    | add x y _ _ hx hy =>
      exact ⟨by rw [map_add, hx.1, hy.1, add_zero],
        fun i hi => by rw [map_add, hx.2 i hi, hy.2 i hi, add_zero]⟩
    | smul a x _ hx =>
      exact ⟨by rw [map_smul, hx.1, smul_zero], fun i hi => by rw [map_smul, hx.2 i hi, smul_zero]⟩
  have nonneg : ∀ x ∈ Submodule.span K (Set.range v'), ∀ j, d'.w j < 0 → d'.f j x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨i, hi⟩, rfl⟩ := hx
      intro j hj
      rw [d'.dual, if_neg]
      rintro rfl
      exact hj.not_ge hi
    | zero => exact fun j _ => map_zero _
    | add x y _ _ hx hy => exact fun j hj => by rw [map_add, hx j hj, hy j hj, add_zero]
    | smul a x _ hx => exact fun j hj => by rw [map_smul, hx j hj, smul_zero]
  have disjoint : Disjoint (Submodule.span K (Set.range v)) (Submodule.span K (Set.range v')) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨trace, zeros⟩ := negative x hx
    have terms : ∀ i ∈ Finset.univ, d.w i * (d.f i x * d.f i x) ≤ 0 := fun i _ => by
      by_cases hi : d.w i < 0
      · exact mul_nonpos_of_nonpos_of_nonneg hi.le (mul_self_nonneg _)
      · rw [zeros i (not_lt.mp hi), mul_zero, mul_zero]
    have upper : B x x ≤ 0 := by
      rw [d.diagonal x x trace trace]
      exact Finset.sum_nonpos terms
    have lower : 0 ≤ B x x := by
      rw [d'.diagonal x x trace trace]
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hj : d'.w j < 0
      · rw [nonneg x hx' j hj, mul_zero, mul_zero]
      · exact mul_nonneg (not_lt.mp hj) (mul_self_nonneg _)
    have zero := le_antisymm upper lower
    rw [d.diagonal x x trace trace] at zero
    refine d.separates x trace fun i => ?_
    by_cases hi : d.w i < 0
    · have each := (Finset.sum_eq_zero_iff_of_nonpos terms).mp zero i (Finset.mem_univ _)
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp each).resolve_left hi.ne)
    · exact zeros i (not_lt.mp hi)
  have indep := (d.linearIndependent.comp _ Subtype.val_injective).sum_type
    (d'.linearIndependent.comp _ Subtype.val_injective) disjoint
  have inside : Submodule.span K (Set.range (Sum.elim v v')) ≤
      Submodule.span K (Set.range d'.e) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i | j, rfl⟩
    · exact d'.mem_span (d.interior i.1)
    · exact Submodule.subset_span ⟨j.1, rfl⟩
  haveI : FiniteDimensional K (Submodule.span K (Set.range d'.e)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have card := (finrank_span_eq_card indep).symm.trans_le
    ((Submodule.finrank_mono inside).trans (finrank_range_le_card d'.e))
  rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype] at card
  have split := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j => d'.w j < 0)
  simp only [not_lt, Finset.card_univ] at split
  omega

/-- Sylvester's law in certificate form. Two diagonal certificates of one form and trace have the
same number of negative weights. -/
theorem negatives_eq (d : Diagonal B T ι) (d' : Diagonal B T ι') :
    (Finset.univ.filter fun i => d.w i < 0).card =
      (Finset.univ.filter fun j => d'.w j < 0).card :=
  le_antisymm (negatives_le d d') (negatives_le d' d)

end Diagonal

end Inertia

section Glue

variable {V₁ V₂ P₁ P₂ S : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂] [AddCommGroup S] [Module K S]
  (B₁ : BilinForm K V₁) (B₂ : BilinForm K V₂) (p₁ : V₁ →ₗ[K] P₁) (s₁ : V₁ →ₗ[K] S)
  (p₂ : V₂ →ₗ[K] P₂) (s₂ : V₂ →ₗ[K] S)

/-- Stationarity of two systems glued on a seam. The fields agree on the seam and are tested
only against pairs that agree on the seam. -/
def Glued (x₁ : P₁) (x₂ : P₂) (φ₁ : Dual K P₁) (φ₂ : Dual K P₂) : Prop :=
  ∃ v₁ v₂, s₁ v₁ = s₂ v₂ ∧ p₁ v₁ = x₁ ∧ p₂ v₂ = x₂ ∧
    ∀ u₁ u₂, s₁ u₁ = s₂ u₂ → B₁ v₁ u₁ + B₂ v₂ u₂ = φ₁ (p₁ u₁) + φ₂ (p₂ u₂)

/-- Gluing is composition of relations. A glued stationary pair is a pair of stationary fields
of the separate systems, each tested against all of its own fields, with a common seam trace and
opposite seam reactions. The reaction always exists. No sign, symmetry or dimension is
assumed. -/
theorem glued_iff_reaction (x₁ : P₁) (x₂ : P₂) (φ₁ : Dual K P₁) (φ₂ : Dual K P₂) :
    Glued B₁ B₂ p₁ s₁ p₂ s₂ x₁ x₂ φ₁ φ₂ ↔
      ∃ (s : S) (σ : Dual K S), Rel B₁ (p₁.prod s₁) (x₁, s) (φ₁.coprod σ) ∧
        Rel B₂ (p₂.prod s₂) (x₂, s) (φ₂.coprod (-σ)) := by
  constructor
  · rintro ⟨v₁, v₂, seam, h₁, h₂, stationary⟩
    let A : BilinForm K (V₁ × V₂) := B₁.compl₁₂ (LinearMap.fst K V₁ V₂) (LinearMap.fst K V₁ V₂) +
      B₂.compl₁₂ (LinearMap.snd K V₁ V₂) (LinearMap.snd K V₁ V₂)
    obtain ⟨σ, balance⟩ := (exists_reaction_iff A (p₁.prodMap p₂) (s₁.coprod (-s₂)) (v₁, v₂)
      (φ₁.coprod φ₂)).mp fun u hu => by
        have agree : s₁ u.1 = s₂ u.2 := by
          rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero] at hu
          exact hu
        simpa [A] using stationary u.1 u.2 agree
    refine ⟨s₁ v₁, σ, ⟨v₁, Prod.ext h₁ rfl, fun u => ?_⟩, ⟨v₂, Prod.ext h₂ seam.symm, fun u => ?_⟩⟩
    · simpa [A] using balance (u, 0)
    · simpa [A, sub_eq_add_neg] using balance (0, u)
  · rintro ⟨s, σ, ⟨v₁, e₁, t₁⟩, v₂, e₂, t₂⟩
    have a₁ : s₁ v₁ = s := congrArg Prod.snd e₁
    have a₂ : s₂ v₂ = s := congrArg Prod.snd e₂
    refine ⟨v₁, v₂, a₁.trans a₂.symm, congrArg Prod.fst e₁, congrArg Prod.fst e₂,
      fun u₁ u₂ agree => ?_⟩
    have r₁ : B₁ v₁ u₁ = φ₁ (p₁ u₁) + σ (s₁ u₁) := t₁ u₁
    have r₂ : B₂ v₂ u₂ = φ₂ (p₂ u₂) + -σ (s₂ u₂) := t₂ u₂
    rw [r₁, r₂, agree]
    ring

end Glue

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  [∀ i, Module K (X i)] {Y : Type*} [AddCommGroup Y] [Module K Y]

private theorem sum_apply_single {M : Type*} [AddCommMonoid M] [Module K M]
    (f : ∀ i, X i →ₗ[K] M) (i : ι) (v : X i) : ∑ j, f j (Pi.single i v j) = f i v := by
  rw [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero],
    Pi.single_eq_same]

/-- Gluing a finite product of patches. Patch `i` has a form `A i`, a port map `ℬ i` and a
contribution `D i` to the jump rows. Stationarity of `x` tested on the product fields with zero
total jump is stationarity of every patch against all of its own fields, with the port covector
`φ` and the reaction `μ ∘ D i`. No sign, symmetry or dimension is assumed. -/
theorem product_iff_reaction (A : ∀ i, BilinForm K (X i)) (ℬ : ∀ i, X i →ₗ[K] P)
    (D : ∀ i, X i →ₗ[K] Y) (x : ∀ i, X i) (φ : Dual K P) :
    (∀ u : ∀ i, X i, ∑ i, D i (u i) = 0 → ∑ i, A i (x i) (u i) = φ (∑ i, ℬ i (u i))) ↔
      ∃ μ : Dual K Y, ∀ i v, A i (x i) v = φ (ℬ i v) + μ (D i v) := by
  let 𝒜 : BilinForm K (∀ i, X i) := ∑ i, (A i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)
  have h𝒜 (u : ∀ i, X i) : 𝒜 x u = ∑ i, A i (x i) (u i) := by simp [𝒜, LinearMap.sum_apply]
  have hℬ (u : ∀ i, X i) : (∑ i, ℬ i ∘ₗ LinearMap.proj i) u = ∑ i, ℬ i (u i) := by
    simp [LinearMap.sum_apply]
  have hD (u : ∀ i, X i) : (∑ i, D i ∘ₗ LinearMap.proj i) u = ∑ i, D i (u i) := by
    simp [LinearMap.sum_apply]
  have iff := exists_reaction_iff 𝒜 (∑ i, ℬ i ∘ₗ LinearMap.proj i)
    (∑ i, D i ∘ₗ LinearMap.proj i) x φ
  simp only [h𝒜, hℬ, hD] at iff
  rw [iff]
  constructor
  · rintro ⟨μ, balance⟩
    refine ⟨μ, fun i v => ?_⟩
    have := balance (Pi.single i v)
    rwa [sum_apply_single (fun j => A j (x j)), sum_apply_single ℬ, sum_apply_single D] at this
  · rintro ⟨μ, balance⟩
    refine ⟨μ, fun u => ?_⟩
    simp only [balance, Finset.sum_add_distrib, map_sum]

end Product

section Pencil

variable {T : V →ₗ[K] P}

/-- The stiffness form shifted by a multiple of the mass form. -/
def pencil (Kf M : BilinForm K V) (ω : K) : BilinForm K V := Kf - ω • M

theorem pencil_apply (Kf M : BilinForm K V) (ω : K) (x y : V) :
    pencil Kf M ω x y = Kf x y - ω * M x y := rfl

theorem pencil_isSymm {Kf M : BilinForm K V} (hK : Kf.IsSymm) (hM : M.IsSymm) (ω : K) :
    (pencil Kf M ω).IsSymm :=
  hK.sub (hM.smul ω)

/-- The two-shift identity behind Foster's reactance theorem. Stationary fields of one datum at
two shifts have values that differ by the shift difference times their mass pairing. -/
theorem foster {Kf M : BilinForm K V} (hK : Kf.IsSymm) (hM : M.IsSymm) {ω₁ ω₂ : K} {p : P}
    {v₁ v₂ : V} {φ₁ φ₂ : Dual K P} (t₁ : T v₁ = p) (t₂ : T v₂ = p)
    (s₁ : ∀ u, pencil Kf M ω₁ v₁ u = φ₁ (T u)) (s₂ : ∀ u, pencil Kf M ω₂ v₂ u = φ₂ (T u)) :
    φ₁ p - φ₂ p = (ω₂ - ω₁) * M v₁ v₂ := by
  have := perturbation (pencil_isSymm hK hM ω₂) s₁ s₂
  rw [t₁, t₂, pencil_apply, pencil_apply] at this
  rw [this]
  ring

end Pencil

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K] {B : BilinForm K V} {T : V →ₗ[K] P}

/-- For symmetric forms the value falls with the shift whenever the two stationary fields have a
nonnegative mass pairing. `Spring.value_rises_across_resonance` shows the pairing hypothesis
cannot be dropped. -/
theorem foster_antitone {Kf M : BilinForm K V} (hK : Kf.IsSymm) (hM : M.IsSymm) {ω₁ ω₂ : K}
    {p : P} {v₁ v₂ : V} {φ₁ φ₂ : Dual K P} (t₁ : T v₁ = p) (t₂ : T v₂ = p)
    (s₁ : ∀ u, pencil Kf M ω₁ v₁ u = φ₁ (T u)) (s₂ : ∀ u, pencil Kf M ω₂ v₂ u = φ₂ (T u))
    (le : ω₁ ≤ ω₂) (coherent : 0 ≤ M v₁ v₂) : φ₂ p ≤ φ₁ p := by
  rw [← sub_nonneg, foster hK hM t₁ t₂ s₁ s₂]
  exact mul_nonneg (sub_nonneg.mpr le) coherent

/-- For symmetric stiffness and positive semidefinite mass, an enclosure of the value change
between two certified shifts from the two mass energies alone, with no sign on the pencil. -/
theorem foster_enclosure {Kf M : BilinForm K V} (hK : Kf.IsSymm) (hM : M.IsPosSemidef)
    {ω₁ ω₂ : K} {p : P} {v₁ v₂ : V} {φ₁ φ₂ : Dual K P} (t₁ : T v₁ = p) (t₂ : T v₂ = p)
    (s₁ : ∀ u, pencil Kf M ω₁ v₁ u = φ₁ (T u)) (s₂ : ∀ u, pencil Kf M ω₂ v₂ u = φ₂ (T u)) :
    (φ₁ p - φ₂ p) ^ 2 ≤ (ω₂ - ω₁) ^ 2 * (M v₁ v₁ * M v₂ v₂) := by
  rw [foster hK hM.isSymm t₁ t₂ s₁ s₂, mul_pow]
  exact mul_le_mul_of_nonneg_left (WorkCurlBudget.pairing_sq_le_energy hM v₁ v₂) (sq_nonneg _)

/-- The stationary value is the least energy on its trace fiber if and only if the form is
nonnegative on interior fields. This is the line between budget verdicts and port relations. -/
theorem stationary_isLeast_iff (hB : B.IsSymm) {v : V} {φ : Dual K P}
    (s : ∀ w, B v w = φ (T w)) :
    (∀ u, T u = T v → B v v ≤ B u u) ↔ ∀ k, T k = 0 → 0 ≤ B k k := by
  constructor
  · intro least k hk
    have trace : T (v + k) = T v := by rw [map_add, hk, add_zero]
    have := least (v + k) trace
    rwa [energy_split hB s trace, add_sub_cancel_left, le_add_iff_nonneg_right] at this
  · intro interior u trace
    rw [energy_split hB s trace, le_add_iff_nonneg_right]
    exact interior (u - v) (by rw [map_sub, trace, sub_self])

/-- A saddle. One interior field of negative energy makes the energy unbounded below on the
trace fiber of any stationary field. The stationary value is still fixed by `value_unique`. -/
theorem unbounded_below_of_negative (hB : B.IsSymm) {v k : V} {φ : Dual K P}
    (s : ∀ w, B v w = φ (T w)) (interior : T k = 0) (negative : B k k < 0) (bound : K) :
    ∃ u, T u = T v ∧ B u u < bound := by
  let t : K := 1 + |B v v - bound| / (-B k k)
  have pos : 0 < -B k k := neg_pos.mpr negative
  have one_le : 1 ≤ t := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) pos.le)
  have trace : T (v + t • k) = T v := by rw [map_add, map_smul, interior, smul_zero, add_zero]
  refine ⟨v + t • k, trace, ?_⟩
  rw [energy_split hB s trace, add_sub_cancel_left]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have scaled : t * -B k k = -B k k + |B v v - bound| := by
    simp only [t]
    rw [add_mul, one_mul, div_mul_cancel₀ _ pos.ne']
  have gap : B v v - bound ≤ |B v v - bound| := le_abs_self _
  have square : t * -B k k ≤ t * (t * -B k k) :=
    le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans one_le) pos.le) one_le
  linarith

omit [IsStrictOrderedRing K] in
/-- A form that is positive definite on interior fields is nonresonant. -/
theorem nonresonant_of_definite (definite : ∀ k, T k = 0 → k ≠ 0 → 0 < B k k) :
    Nonresonant B T := fun k hk orth => by
  by_contra ne
  exact (definite k hk ne).ne' (orth k hk)

/-- Foster monotonicity without a pairing hypothesis. For symmetric stiffness and positive
semidefinite mass, if the interior pencil is nonnegative at the larger shift, the value does not
rise. The stationary field at the larger shift is a minimizer there by `stationary_isLeast_iff`.
-/
theorem foster_antitone_of_semidefinite {Kf M : BilinForm K V} (hK : Kf.IsSymm)
    (hM : M.IsPosSemidef) {ω₁ ω₂ : K} {p : P} {v₁ v₂ : V} {φ₁ φ₂ : Dual K P} (t₁ : T v₁ = p)
    (t₂ : T v₂ = p) (s₁ : ∀ u, pencil Kf M ω₁ v₁ u = φ₁ (T u))
    (s₂ : ∀ u, pencil Kf M ω₂ v₂ u = φ₂ (T u)) (le : ω₁ ≤ ω₂)
    (interior : ∀ k, T k = 0 → 0 ≤ pencil Kf M ω₂ k k) : φ₂ p ≤ φ₁ p := by
  have least := (stationary_isLeast_iff (pencil_isSymm hK hM.isSymm ω₂) s₂).mpr interior v₁
    (t₁.trans t₂.symm)
  have shift : pencil Kf M ω₂ v₁ v₁ = pencil Kf M ω₁ v₁ v₁ - (ω₂ - ω₁) * M v₁ v₁ := by
    rw [pencil_apply, pencil_apply]
    ring
  have mass := mul_nonneg (sub_nonneg.mpr le) (hM.isNonneg.nonneg v₁)
  have e₁ : φ₁ p = pencil Kf M ω₁ v₁ v₁ := t₁ ▸ value_eq_energy s₁
  have e₂ : φ₂ p = pencil Kf M ω₂ v₂ v₂ := t₂ ▸ value_eq_energy s₂
  linarith

/-- The pairing hypothesis of `foster_antitone` holds across a strict shift when the stiffness is
symmetric, the mass is positive semidefinite and the interior pencil is nonnegative at the larger
shift. -/
theorem foster_coherent_of_semidefinite {Kf M : BilinForm K V} (hK : Kf.IsSymm)
    (hM : M.IsPosSemidef) {ω₁ ω₂ : K} {p : P} {v₁ v₂ : V} {φ₁ φ₂ : Dual K P} (t₁ : T v₁ = p)
    (t₂ : T v₂ = p) (s₁ : ∀ u, pencil Kf M ω₁ v₁ u = φ₁ (T u))
    (s₂ : ∀ u, pencil Kf M ω₂ v₂ u = φ₂ (T u)) (lt : ω₁ < ω₂)
    (interior : ∀ k, T k = 0 → 0 ≤ pencil Kf M ω₂ k k) : 0 ≤ M v₁ v₂ := by
  have fall := foster_antitone_of_semidefinite hK hM t₁ t₂ s₁ s₂ lt.le interior
  have gap := foster hK hM.isSymm t₁ t₂ s₁ s₂
  exact nonneg_of_mul_nonneg_right (by linarith) (sub_pos.mpr lt)

/-- The pairing hypothesis of `foster_antitone` holds when the stiffness is symmetric, the mass is
positive semidefinite and the interior pencil is positive definite at the larger shift. No
hypothesis is placed on the smaller shift. At equal shifts the field is unique by
`field_unique`. -/
theorem foster_coherent_of_definite {Kf M : BilinForm K V} (hK : Kf.IsSymm)
    (hM : M.IsPosSemidef) {ω₁ ω₂ : K} {p : P} {v₁ v₂ : V} {φ₁ φ₂ : Dual K P} (t₁ : T v₁ = p)
    (t₂ : T v₂ = p) (s₁ : ∀ u, pencil Kf M ω₁ v₁ u = φ₁ (T u))
    (s₂ : ∀ u, pencil Kf M ω₂ v₂ u = φ₂ (T u)) (le : ω₁ ≤ ω₂)
    (definite : ∀ k, T k = 0 → k ≠ 0 → 0 < pencil Kf M ω₂ k k) : 0 ≤ M v₁ v₂ := by
  rcases le.lt_or_eq with lt | rfl
  · refine foster_coherent_of_semidefinite hK hM t₁ t₂ s₁ s₂ lt fun k hk => ?_
    by_cases zero : k = 0
    · simp [zero]
    · exact (definite k hk zero).le
  · rw [field_unique (nonresonant_of_definite definite) s₁ s₂ (t₁.trans t₂.symm)]
    exact hM.isNonneg.nonneg v₂

end Ordered

/-! ## A pencil with one resonance

Coordinates are a port displacement `x` and an interior displacement `z`. The stiffness is
`(x - z)^2` and the mass is `z^2`, so the interior resonates at shift `1`. -/

namespace Spring

/-- Port coordinate. -/
def x : Dual ℚ (ℚ × ℚ) := LinearMap.fst ℚ ℚ ℚ

/-- Interior coordinate. -/
def z : Dual ℚ (ℚ × ℚ) := LinearMap.snd ℚ ℚ ℚ

/-- One spring between the port and the interior mass. -/
def stiffness : BilinForm ℚ (ℚ × ℚ) := LinearMap.BilinForm.linMulLin (x - z) (x - z)

/-- Unit mass on the interior coordinate. -/
def mass : BilinForm ℚ (ℚ × ℚ) := LinearMap.BilinForm.linMulLin z z

theorem form_apply (ω : ℚ) (a b : ℚ × ℚ) :
    pencil stiffness mass ω a b = (a.1 - a.2) * (b.1 - b.2) - ω * (a.2 * b.2) := by
  simp [pencil_apply, stiffness, mass, x, z]

theorem stiffness_isSymm : stiffness.IsSymm :=
  ⟨fun a b => by simp [stiffness, mul_comm]⟩

theorem mass_isSymm : mass.IsSymm :=
  ⟨fun a b => by simp [mass, mul_comm]⟩

theorem mass_isPosSemidef : mass.IsPosSemidef :=
  LinearMap.BilinForm.isPosSemidef_def.mpr
    ⟨mass_isSymm, ⟨fun a => by simpa [mass] using mul_self_nonneg (z a)⟩⟩

/-- Away from the resonance the field `(p, p / (1 - ω))` is stationary with value
`ω p^2 / (ω - 1)`. -/
theorem stationary_field {ω : ℚ} (hω : ω ≠ 1) (p : ℚ) (u : ℚ × ℚ) :
    pencil stiffness mass ω (p, p / (1 - ω)) u =
      ((ω * p / (ω - 1)) • (LinearMap.id : Dual ℚ ℚ)) (x u) := by
  have h₁ : ω - 1 ≠ 0 := sub_ne_zero.mpr hω
  have h₂ : 1 - ω ≠ 0 := sub_ne_zero.mpr hω.symm
  rw [form_apply]
  simp only [x, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
  field_simp
  ring

/-- Away from the resonance every port datum is stationary with value `ω p^2 / (ω - 1)`. -/
theorem rel_of_ne {ω : ℚ} (hω : ω ≠ 1) (p : ℚ) :
    Rel (pencil stiffness mass ω) x p ((ω * p / (ω - 1)) • LinearMap.id) :=
  ⟨(p, p / (1 - ω)), rfl, stationary_field hω p⟩

/-- The stationary value at unit datum. -/
theorem value {ω : ℚ} (hω : ω ≠ 1) {φ : Dual ℚ ℚ} (h : Rel (pencil stiffness mass ω) x 1 φ) :
    φ 1 = ω / (ω - 1) := by
  rw [value_unique (pencil_isSymm stiffness_isSymm mass_isSymm ω) h (rel_of_ne hω 1)]
  simp

/-- Counterexample to monotonicity. The mass is positive semidefinite and the shift rises from
`1/2` to `2`, yet the value rises from `-1` to `2` across the resonance. -/
theorem value_rises_across_resonance {φ₁ φ₂ : Dual ℚ ℚ}
    (h₁ : Rel (pencil stiffness mass (1 / 2)) x 1 φ₁)
    (h₂ : Rel (pencil stiffness mass 2) x 1 φ₂) : φ₁ 1 = -1 ∧ φ₂ 1 = 2 ∧ φ₁ 1 < φ₂ 1 := by
  rw [value (by norm_num) h₁, value (by norm_num) h₂]
  norm_num

/-- At the resonance the interior mode has reaction `-1` on the port. -/
theorem resonant_mode (c : ℚ) :
    Rel (pencil stiffness mass 1) x 0 ((-c) • LinearMap.id) := by
  refine ⟨(0, c), rfl, fun u => ?_⟩
  rw [form_apply]
  simp only [x, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
  ring

/-- At the resonance the reaction at zero datum is not unique, though its value is. -/
theorem resonant_multivalued :
    ∃ φ φ' : Dual ℚ ℚ, Rel (pencil stiffness mass 1) x 0 φ ∧
      Rel (pencil stiffness mass 1) x 0 φ' ∧ φ ≠ φ' := by
  refine ⟨_, _, resonant_mode 0, resonant_mode 1, fun eq => ?_⟩
  have := LinearMap.congr_fun eq 1
  norm_num at this

/-- At the resonance every nonzero port datum is blocked and has no stationary field. -/
theorem resonant_blocked {p : ℚ} (hp : p ≠ 0) :
    Blocked (pencil stiffness mass 1) x p ∧ ¬ ∃ φ, Rel (pencil stiffness mass 1) x p φ := by
  have blocked : Blocked (pencil stiffness mass 1) x p := by
    obtain ⟨w, trace, s⟩ := resonant_mode 1
    exact ⟨w, _, trace, s, by simpa using hp⟩
  exact ⟨blocked, fun stationary => not_stationary_and_blocked
    (pencil_isSymm stiffness_isSymm mass_isSymm 1) ⟨stationary, blocked⟩⟩

/-- The pencil is resonant exactly at shift `1`. -/
theorem nonresonant_iff (ω : ℚ) : Nonresonant (pencil stiffness mass ω) x ↔ ω ≠ 1 := by
  constructor
  · rintro nr rfl
    have zero := nr (0, 1) rfl fun k' hk' => by
      have port : k'.1 = 0 := hk'
      rw [form_apply]
      dsimp only
      rw [port]
      ring
    exact one_ne_zero (congrArg Prod.snd zero)
  · intro hω k hk orth
    have port : k.1 = 0 := hk
    have zero := orth (0, 1) rfl
    rw [form_apply] at zero
    dsimp only at zero
    rw [port] at zero
    have product : k.2 * (1 - ω) = 0 := by linear_combination zero
    exact Prod.ext port ((mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr hω.symm))

/-- Below the resonance the interior pencil is positive definite, so
`foster_coherent_of_definite` applies to any two shifts below `1`. -/
theorem interior_definite {ω : ℚ} (hω : ω < 1) (k : ℚ × ℚ) (hk : x k = 0) (ne : k ≠ 0) :
    0 < pencil stiffness mass ω k k := by
  have port : k.1 = 0 := hk
  have interior : k.2 ≠ 0 := fun h => ne (Prod.ext port h)
  rw [form_apply, port]
  nlinarith [mul_self_pos.mpr interior]

/-- Nonresonance at both shifts does not give the pairing hypothesis of `foster_antitone`. The
shifts `1/2` and `2` are nonresonant, the mass is positive semidefinite (`mass_isPosSemidef`), and
the stationary fields `(1, 2)` and `(1, -1)` of unit datum have mass pairing `-2`. -/
theorem coherence_fails :
    ¬ ∀ (ω₁ ω₂ : ℚ) (v₁ v₂ : ℚ × ℚ) (φ₁ φ₂ : Dual ℚ ℚ), ω₁ ≤ ω₂ →
      Nonresonant (pencil stiffness mass ω₁) x → Nonresonant (pencil stiffness mass ω₂) x →
      x v₁ = x v₂ → (∀ u, pencil stiffness mass ω₁ v₁ u = φ₁ (x u)) →
      (∀ u, pencil stiffness mass ω₂ v₂ u = φ₂ (x u)) → 0 ≤ mass v₁ v₂ := by
  intro claim
  have pairing := claim (1 / 2) 2 (1, 1 / (1 - 1 / 2)) (1, 1 / (1 - 2)) _ _ (by norm_num)
    ((nonresonant_iff _).mpr (by norm_num)) ((nonresonant_iff _).mpr (by norm_num)) rfl
    (stationary_field (ω := 1 / 2) (by norm_num) 1) (stationary_field (ω := 2) (by norm_num) 1)
  norm_num [mass, z] at pairing

/-- Above the resonance the energy on the unit fiber has no lower bound, so it has no least
value. The port value there is `2` by `value`. -/
theorem saddle_above_resonance (bound : ℚ) :
    ∃ u : ℚ × ℚ, x u = 1 ∧ pencil stiffness mass 2 u u < bound := by
  obtain ⟨v, trace, s⟩ := rel_of_ne (ω := 2) (by norm_num) 1
  obtain ⟨u, hu, lt⟩ := unbounded_below_of_negative
    (pencil_isSymm stiffness_isSymm mass_isSymm 2) (k := (0, 1)) s rfl
    (by rw [form_apply]; norm_num) bound
  exact ⟨u, hu.trans trace, lt⟩

end Spring

/-! ## An infinite-dimensional interior

Finitely supported rational sequences with the coordinate dot product and the coordinate sum as
trace, from `ExclusionCompleteness.InfiniteDim`. The interior is infinite-dimensional, and
`maximal`, `exists_covector_iff` and `stationary_or_blocked` all fail. -/

namespace InfiniteDim

open ExclusionCompleteness.InfiniteDim (energy load energy_single load_single energy_posSemidef)

/-- A realized covector vanishes at `1`: balance on a coordinate off the support of the field
reads `0 = φ 1`. -/
theorem value_one_eq_zero {p : ℚ} {φ : Dual ℚ ℚ} (h : Rel energy load p φ) : φ 1 = 0 := by
  obtain ⟨v, -, s⟩ := h
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset v.support
  have := s (Finsupp.single i 1)
  rwa [energy_single, load_single, Finsupp.notMem_support_iff.mp hi, eq_comm] at this

/-- Maximality fails. The form is symmetric, the pair `(1, 0)` is reciprocal to every realized
pair, and it is not realized. -/
theorem maximal_fails :
    energy.IsSymm ∧ (∀ p φ, Rel energy load p φ → φ 1 = (0 : Dual ℚ ℚ) p) ∧
      ¬ Rel energy load 1 0 := by
  refine ⟨energy_posSemidef.isSymm, fun p φ h => by
    rw [value_one_eq_zero h, LinearMap.zero_apply], ?_⟩
  rintro ⟨v, work, s⟩
  have zero : v = 0 := Finsupp.ext fun i => by
    have := s (Finsupp.single i 1)
    rwa [energy_single, LinearMap.zero_apply] at this
  rw [zero, map_zero] at work
  exact zero_ne_one work

/-- The port alternative fails. Every reaction at zero datum annihilates `1`, yet `1` has no
stationary field and no blocking certificate. -/
theorem alternative_fails :
    (∀ φ, Rel energy load 0 φ → φ 1 = 0) ∧ (¬ ∃ φ, Rel energy load 1 φ) ∧
      ¬ Blocked energy load 1 := by
  refine ⟨fun φ h => value_one_eq_zero h, ?_, ?_⟩
  · rintro ⟨φ, h⟩
    have zero : φ = 0 := LinearMap.ext_ring (value_one_eq_zero h)
    exact maximal_fails.2.2 (zero ▸ h)
  · rintro ⟨w, φ, trace, s, pairing⟩
    exact pairing (value_one_eq_zero ⟨w, trace, s⟩)

/-- The interior of the coordinate sum is infinite-dimensional, as `maximal` and
`maximal_fails` together require. -/
theorem not_finiteDimensional_ker : ¬ FiniteDimensional ℚ (LinearMap.ker load) := fun _ =>
  maximal_fails.2.2 (maximal maximal_fails.1 load maximal_fails.2.1)

end InfiniteDim

/--
info: 'Max.StationaryRelation.maximal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms maximal

/--
info: 'Max.StationaryRelation.exists_covector_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_covector_iff

/--
info: 'Max.StationaryRelation.glued_iff_reaction' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms glued_iff_reaction

/--
info: 'Max.StationaryRelation.product_iff_reaction' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms product_iff_reaction

/--
info: 'Max.StationaryRelation.Diagonal.negatives_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Diagonal.negatives_eq

/--
info: 'Max.StationaryRelation.foster_coherent_of_definite' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms foster_coherent_of_definite

/--
info: 'Max.StationaryRelation.Spring.coherence_fails' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Spring.coherence_fails

/--
info: 'Max.StationaryRelation.Spring.saddle_above_resonance' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Spring.saddle_above_resonance

/--
info: 'Max.StationaryRelation.InfiniteDim.maximal_fails' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InfiniteDim.maximal_fails

/--
info: 'Max.StationaryRelation.InfiniteDim.alternative_fails' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InfiniteDim.alternative_fails

end Max.StationaryRelation
