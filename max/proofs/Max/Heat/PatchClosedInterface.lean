import Max.Heat.PatchTraceRankBudget

/-! A closed interface leaves a constant direction outside the image of the private
row annihilator. This consumes one more mixed row in the trace rank budget. -/

namespace Max.PatchClosedInterface

open Module LinearMap Max.PatchTraceRankBudget

set_option autoImplicit false

section Rank

variable {𝕜 U V W Z : Type*} [Field 𝕜]
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [AddCommGroup Z] [Module 𝕜 Z]

/-- A direction missing from the restriction image spans a line disjoint from that image. -/
theorem restrictedAnnihilator_disjoint_line
    (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (H : Submodule 𝕜 W)
    {c : ((commonRows L R).comap H.subtype).dualAnnihilator}
    (missing : c ∉ range (restrictRowAnnihilator L R H)) :
    Disjoint (range (restrictRowAnnihilator L R H)) (𝕜 ∙ c) :=
  Submodule.disjoint_span_singleton_of_notMem
    (K := 𝕜) (s := range (restrictRowAnnihilator L R H)) (x := c) missing

/-- The private annihilator and the missing line both fit in the mixed dual
annihilator of the supported common residuals. -/
theorem privateAnnihilator_rank_add_one_le [FiniteDimensional 𝕜 W]
    (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (H : Submodule 𝕜 W)
    (support : commonRows L R ≤ H) (span : H ⊔ privateRows L R = ⊤)
    {c : ((commonRows L R).comap H.subtype).dualAnnihilator}
    (missing : c ∉ range (restrictRowAnnihilator L R H)) :
    finrank 𝕜 (privateRows L R).dualAnnihilator + finrank 𝕜 (commonRows L R) + 1 ≤
      finrank 𝕜 H := by
  let image := range (restrictRowAnnihilator L R H)
  let line : Submodule 𝕜 ((commonRows L R).comap H.subtype).dualAnnihilator := 𝕜 ∙ c
  have nonzero : c ≠ 0 := fun h => missing (h ▸ image.zero_mem)
  have disjoint : Disjoint image line := restrictedAnnihilator_disjoint_line L R H missing
  have lineRank : finrank 𝕜 line = 1 := finrank_span_singleton (K := 𝕜) (v := c) nonzero
  have bound := Submodule.finrank_add_finrank_le_of_disjoint
    (K := 𝕜) (V := ((commonRows L R).comap H.subtype).dualAnnihilator)
    (s := image) (t := line) disjoint
  rw [finrank_range_of_inj (restrictRowAnnihilator_injective L R H span), lineRank] at bound
  have annihilator := Subspace.finrank_add_finrank_dualAnnihilator_eq
    ((commonRows L R).comap H.subtype)
  rw [(Submodule.comapSubtypeEquivOfLe support).finrank_eq] at annihilator
  omega

/-- A missing line strengthens the full-row trace rank budget by one dimension. -/
theorem trace_rank_budget_with_missing_line [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z]
    (L : U →ₗ[𝕜] W) (R : V →ₗ[𝕜] W) (B : Z →ₗ[𝕜] W) (H : Submodule 𝕜 W)
    (support : commonRows L R ≤ H) (span : H ⊔ privateRows L R = ⊤)
    (full : privateRows L R ⊔ range B = ⊤)
    {c : ((commonRows L R).comap H.subtype).dualAnnihilator}
    (missing : c ∉ range (restrictRowAnnihilator L R H)) :
    finrank 𝕜 Z + finrank 𝕜 (commonRows L R) + 1 ≤
      finrank 𝕜 (attainableTrace L R B) + finrank 𝕜 H := by
  have budget := privateAnnihilator_rank_add_one_le L R H support span missing
  have rank := attainableTrace_rank_identity L R B full
  omega

end Rank

section Physical

variable {U V W I J : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Algebraic data of a closed separator. The mixed basis records its interior nodal
rows and both endpoints of each shared edge belong to that basis. The relative
potential is one on the mixed vertices and has zero gradient along the left-private
edges. Disjoint volume support gives the private cross-mass identity. -/
structure ClosedInterface (L : U →ₗ[ℝ] W) (R : V →ₗ[ℝ] W) (B : (J → ℝ) →ₗ[ℝ] W)
    (H : Submodule ℝ W) (I : Type*) where
  mixedBasis : Basis I ℝ H
  commonSupport : commonRows L R ≤ H
  sharedHead : J → I
  sharedTail : J → I
  gradient : Module.Dual ℝ W →ₗ[ℝ] ((U × V) × (J → ℝ))
  mass : ((U × V) × (J → ℝ)) → ((U × V) × (J → ℝ)) → ℝ
  gradientInjective : Function.Injective gradient
  positiveMass : ∀ e, e ≠ 0 → 0 < mass e e
  assembly : ∀ a (e : (U × V) × (J → ℝ)),
    a (L e.1.1 + R e.1.2 + B e.2) = mass (gradient a) e
  privateCrossMass : ∀ (u : U) (v : V), mass ((0, v), 0) ((u, 0), 0) = 0
  sharedIncidence : ∀ a e, (gradient a).2 e =
    a (mixedBasis (sharedHead e)).val - a (mixedBasis (sharedTail e)).val
  potential : Module.Dual ℝ W
  ownerLeftGradientZero : (gradient potential).1.1 = 0
  mixedValue : ∀ i, potential (mixedBasis i).val = 1

namespace ClosedInterface

variable {L : U →ₗ[ℝ] W} {R : V →ₗ[ℝ] W} {B : (J → ℝ) →ₗ[ℝ] W} {H : Submodule ℝ W}
  (g : ClosedInterface L R B H I)

include g

/-- The shared gradient is zero when all mixed vertices have the same value. -/
theorem sharedGradient_eq_zero_of_constant (a : Module.Dual ℝ W) (value : ℝ)
    (values : ∀ i, a (g.mixedBasis i).val = value) : (g.gradient a).2 = 0 := by
  funext e
  change (g.gradient a).2 e = 0
  rw [g.sharedIncidence, values, values, sub_self]

/-- The owner potential kills every left-private column by the assembly identity. -/
theorem ownerPotential_annihilates_left (u : U) : g.potential (L u) = 0 := by
  have shared := g.sharedGradient_eq_zero_of_constant g.potential 1 g.mixedValue
  have shape : g.gradient g.potential = ((0, (g.gradient g.potential).1.2), 0) :=
    Prod.ext (Prod.ext g.ownerLeftGradientZero rfl) shared
  have pairing := g.assembly g.potential ((u, 0), 0)
  rw [shape, g.privateCrossMass] at pairing
  simpa only [map_zero, add_zero] using pairing

/-- The owner potential restricts to the constant direction in the mixed
annihilator of the common residuals. -/
def constantDirection : ((commonRows L R).comap H.subtype).dualAnnihilator := by
  refine ⟨H.subtype.dualMap g.potential, (Submodule.mem_dualAnnihilator _).mpr ?_⟩
  intro h hh
  obtain ⟨u, hu⟩ := (show h.val ∈ commonRows L R from hh).1
  change g.potential h.val = 0
  rw [← hu]
  exact g.ownerPotential_annihilates_left u

theorem constantDirection_on_mixed (i : I) : g.constantDirection.val (g.mixedBasis i) = 1 :=
  g.mixedValue i

theorem constantDirection_ne_zero [Nonempty I] : g.constantDirection ≠ 0 := by
  intro zero
  obtain ⟨i⟩ := ‹Nonempty I›
  have h := congrArg (fun a : ((commonRows L R).comap H.subtype).dualAnnihilator =>
    a.val (g.mixedBasis i)) zero
  rw [g.constantDirection_on_mixed] at h
  exact one_ne_zero h

/-- A private annihilator constant on the interface has zero global mass energy
when tested against its own gradient. -/
theorem privateAnnihilator_eq_zero_of_constant {a : Module.Dual ℝ W}
    (annihilates : a ∈ (privateRows L R).dualAnnihilator) (value : ℝ)
    (values : ∀ i, a (g.mixedBasis i).val = value) : a = 0 := by
  have shared := g.sharedGradient_eq_zero_of_constant a value values
  have row_mem : L (g.gradient a).1.1 + R (g.gradient a).1.2 + B (g.gradient a).2 ∈
      privateRows L R := by
    rw [shared, map_zero, add_zero]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  have zero : g.mass (g.gradient a) (g.gradient a) = 0 :=
    (g.assembly a (g.gradient a)).symm.trans
      ((Submodule.mem_dualAnnihilator _).mp annihilates _ row_mem)
  have gradient_zero : g.gradient a = 0 := by
    by_contra h
    exact (ne_of_gt (g.positiveMass _ h)) zero
  exact g.gradientInjective (gradient_zero.trans g.gradient.map_zero.symm)

theorem constantDirection_missing [Nonempty I] :
    g.constantDirection ∉ range (restrictRowAnnihilator L R H) := by
  rintro ⟨a, restricted⟩
  have values (i : I) : a.val (g.mixedBasis i).val = 1 := by
    have h := congrArg (fun c : ((commonRows L R).comap H.subtype).dualAnnihilator =>
      c.val (g.mixedBasis i)) restricted
    exact h.trans (g.constantDirection_on_mixed i)
  have zero : a = 0 := Subtype.ext (g.privateAnnihilator_eq_zero_of_constant a.property 1 values)
  exact g.constantDirection_ne_zero (by simpa only [zero, map_zero] using restricted.symm)

/-- The physical constant direction supplies a line disjoint from the private annihilator image. -/
theorem constantLine_disjoint [Nonempty I] :
    Disjoint (range (restrictRowAnnihilator L R H)) (ℝ ∙ g.constantDirection) :=
  restrictedAnnihilator_disjoint_line L R H g.constantDirection_missing

theorem mixed_sup_privateRows : H ⊔ privateRows L R = ⊤ := by
  apply mixed_sup_privateRows_of_mass L R B H g.gradient g.mass g.gradientInjective
    g.positiveMass g.assembly
  intro a ha
  exact g.sharedGradient_eq_zero_of_constant a 0 fun i =>
    (Submodule.mem_dualAnnihilator _).mp ha _ (g.mixedBasis i).property

theorem trace_rank_budget [FiniteDimensional ℝ W] [Fintype J] [Nonempty I] :
    finrank ℝ (J → ℝ) + finrank ℝ (commonRows L R) + 1 ≤
      finrank ℝ (attainableTrace L R B) + finrank ℝ H := by
  have full := assembledRows_eq_top_of_mass L R B g.gradient g.mass g.gradientInjective
    g.positiveMass g.assembly
  exact trace_rank_budget_with_missing_line L R B H g.commonSupport g.mixed_sup_privateRows
    full g.constantDirection_missing

/-- With four mixed vertices and six shared edges, the trace needs three
dimensions in addition to the dimension of the common residual. -/
theorem trace_rank_lower_bound_four [FiniteDimensional ℝ W] [Fintype I] [Fintype J]
    (mixedFour : Fintype.card I = 4) (sharedSix : Fintype.card J = 6) :
    3 + finrank ℝ (commonRows L R) ≤ finrank ℝ (attainableTrace L R B) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have budget := g.trace_rank_budget
  rw [Module.finrank_eq_card_basis g.mixedBasis, mixedFour,
    Module.finrank_fintype_fun_eq_card, sharedSix] at budget
  omega

/-- A closed four-vertex interface with six shared edges has disjoint private
row images at attainable trace rank at most three. -/
theorem disjoint_privateRanges_of_closed_four [FiniteDimensional ℝ W] [Fintype I] [Fintype J]
    (mixedFour : Fintype.card I = 4) (sharedSix : Fintype.card J = 6)
    (lowRank : finrank ℝ (attainableTrace L R B) ≤ 3) : Disjoint (range L) (range R) := by
  have bound := g.trace_rank_lower_bound_four mixedFour sharedSix
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega :
    finrank ℝ (commonRows L R) = 0))

end ClosedInterface

end Physical

end Max.PatchClosedInterface
