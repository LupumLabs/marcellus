import Max.Whitney.WorkCurlBudget
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint work and curl control at a motion wall

The work coordinates lie in one fixed space with a single ordered target.
Joint continuity refers to the assembled physical tables in those coordinates.
The transfer lemmas take that compatibility as input. The representatives on
different parameter fibers may be chosen independently.
-/

namespace Max.JointGaugeWall

open Set Metric
set_option autoImplicit false
noncomputable section

variable {S V W : Type*}

/-- An exact ordered-work equation together with a closed squared-energy budget. -/
def Feasible (T : S → V → W) (E : S → V → ℝ) (b : W) (β : ℝ)
    (s : S) (v : V) : Prop := T s v = b ∧ E s v ≤ β

/-- Projecting a closed relation along a compact set of coefficients is closed,
including when the parameter space has no countable neighborhood basis. -/
theorem isClosed_exists_mem_compact [TopologicalSpace S] [TopologicalSpace V]
    {K : Set V} (hK : IsCompact K) {P : S → V → Prop}
    (hP : IsClosed {p : S × V | P p.1 p.2}) :
    IsClosed {s | ∃ v ∈ K, P s v} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : IsClosed {p : S × K | P p.1 p.2.val} :=
    hP.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext s
  constructor
  · rintro ⟨v, hv, hp⟩
    exact ⟨(s, ⟨v, hv⟩), hp, rfl⟩
  · rintro ⟨⟨_, v⟩, hp, rfl⟩
    exact ⟨v, v.property, hp⟩

section ContinuousTables

variable [TopologicalSpace S] [TopologicalSpace V] [TopologicalSpace W] [T2Space W]
  {T : S → V → W} {E : S → V → ℝ} {b : W} {β : ℝ}

theorem feasible_graph_closed
    (hT : Continuous (Function.uncurry T)) (hE : Continuous (Function.uncurry E)) :
    IsClosed {p : S × V | Feasible T E b β p.1 p.2} :=
  (isClosed_eq hT continuous_const).inter (isClosed_le hE continuous_const)

/-- Chamber bounds need only hold on the parameter set being extended; every
closure point then admits a witness in the very same compact set. -/
theorem feasible_on_closure_of_compact_witnesses
    (hT : Continuous (Function.uncurry T)) (hE : Continuous (Function.uncurry E))
    {K : Set V} (hK : IsCompact K) {D : Set S}
    (chambers : ∀ s ∈ D, ∃ v ∈ K, Feasible T E b β s v) :
    ∀ s ∈ closure D, ∃ v ∈ K, Feasible T E b β s v :=
  closure_minimal chambers (isClosed_exists_mem_compact hK (feasible_graph_closed hT hE))

end ContinuousTables

section UniformGauge

variable [NormedAddCommGroup V] [NormedAddCommGroup W]
  {T : S → V → W} {E : S → V → ℝ} {b : W} {β κ : ℝ}

/-- A possibly moving gauge may decrease energy. The joint estimate is only
needed on its image, and no continuity of the representative map is used. -/
theorem bounded_gauge_witness (rep : S → V → V) (hκ : 0 < κ)
    (work : ∀ s v, T s (rep s v) = T s v)
    (energy : ∀ s v, E s (rep s v) ≤ E s v)
    (joint : ∀ s v, κ * ‖rep s v‖ ^ 2 ≤ E s (rep s v) + ‖T s (rep s v)‖ ^ 2)
    {s : S} {v : V} (hv : Feasible T E b β s v) :
    Feasible T E b β s (rep s v) ∧ ‖rep s v‖ ≤ Real.sqrt ((β + ‖b‖ ^ 2) / κ) := by
  have hw := (work s v).trans hv.1
  have he := (energy s v).trans hv.2
  refine ⟨⟨hw, he⟩, Real.le_sqrt_of_sq_le ((le_div_iff₀ hκ).mpr ?_)⟩
  simpa only [mul_comm κ, hw] using (joint s v).trans (add_le_add_left he _)

/-- The explicit gauge bound yields a compact witness at each motion wall.
Proper coefficient spaces include all finite-dimensional real normed spaces. -/
theorem feasible_on_closure_of_joint_gauge [TopologicalSpace S] [ProperSpace V]
    (hT : Continuous (Function.uncurry T)) (hE : Continuous (Function.uncurry E))
    (rep : S → V → V) (hκ : 0 < κ)
    (work : ∀ s v, T s (rep s v) = T s v)
    (energy : ∀ s v, E s (rep s v) ≤ E s v)
    (joint : ∀ s v, κ * ‖rep s v‖ ^ 2 ≤ E s (rep s v) + ‖T s (rep s v)‖ ^ 2)
    {D : Set S} (chambers : ∀ s ∈ D, ∃ v, Feasible T E b β s v) :
    ∀ s ∈ closure D, ∃ v, Feasible T E b β s v ∧ ‖v‖ ≤ Real.sqrt ((β + ‖b‖ ^ 2) / κ) := by
  let R := Real.sqrt ((β + ‖b‖ ^ 2) / κ)
  have hK := isCompact_closedBall (0 : V) R
  have bounded : ∀ s ∈ D, ∃ v ∈ closedBall (0 : V) R, Feasible T E b β s v := by
    intro s hs
    obtain ⟨v, hv⟩ := chambers s hs
    obtain ⟨hf, hb⟩ := bounded_gauge_witness rep hκ work energy joint hv
    exact ⟨rep s v, mem_closedBall_zero_iff.mpr hb, hf⟩
  intro s hs
  obtain ⟨v, hv, hf⟩ := feasible_on_closure_of_compact_witnesses hT hE hK bounded s hs
  exact ⟨v, hf, mem_closedBall_zero_iff.mp hv⟩

/-- In particular the full admitted locus contains all its boundary points. -/
theorem isClosed_admission_of_joint_gauge [TopologicalSpace S] [ProperSpace V]
    (hT : Continuous (Function.uncurry T)) (hE : Continuous (Function.uncurry E))
    (rep : S → V → V) (hκ : 0 < κ)
    (work : ∀ s v, T s (rep s v) = T s v)
    (energy : ∀ s v, E s (rep s v) ≤ E s v)
    (joint : ∀ s v, κ * ‖rep s v‖ ^ 2 ≤ E s (rep s v) + ‖T s (rep s v)‖ ^ 2) :
    IsClosed {s | ∃ v, Feasible T E b β s v} := by
  apply isClosed_of_closure_subset
  intro s hs
  obtain ⟨v, hv, _⟩ := feasible_on_closure_of_joint_gauge hT hE rep hκ work energy joint
    (D := {s | ∃ v, Feasible T E b β s v}) (fun _ h => h) s hs
  exact ⟨v, hv⟩

end UniformGauge

/-- Homogeneous extension of a unit-sphere lower bound on a subspace. -/
private theorem quadratic_bound_on_subspace [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : Submodule ℝ V) (J : V → ℝ) (κ : ℝ) (hzero : 0 ≤ J 0)
    (scale : ∀ (r : ℝ) v, J (r • v) = r ^ 2 * J v)
    (unit : ∀ u ∈ H, ‖u‖ = 1 → κ ≤ J u) (v : V) (hv : v ∈ H) :
    κ * ‖v‖ ^ 2 ≤ J v := by
  by_cases hz : v = 0
  · simpa [hz] using hzero
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hz]
  have recover : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
  calc
    κ * ‖v‖ ^ 2 ≤ J u * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (unit _ (H.smul_mem _ hv) hu) (sq_nonneg _)
    _ = J v := by rw [mul_comm, ← scale, recover]

private theorem joint_scale [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →ₗ[ℝ] W) (E : V → ℝ)
    (scale : ∀ (r : ℝ) v, E (r • v) = r ^ 2 * E v) (r : ℝ) (v : V) :
    E (r • v) + ‖T (r • v)‖ ^ 2 = r ^ 2 * (E v + ‖T v‖ ^ 2) := by
  rw [scale, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

section QualitativeGauge

variable [TopologicalSpace S] [CompactSpace S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Compact normalized gauge vectors turn the qualitative absence of a common
invisible direction into a single positive joint coercivity constant. A
closed fixed-point graph allows a moving linear gauge. -/
theorem uniform_joint_bound_of_trivial_gauge_kernel
    (Q : S → V →ₗ[ℝ] V) (T : S → V →ₗ[ℝ] W) (E : S → V → ℝ)
    (closedGauge : IsClosed {p : S × V | Q p.1 p.2 = p.2})
    (hT : Continuous (fun p : S × V => T p.1 p.2)) (hE : Continuous (Function.uncurry E))
    (nonneg : ∀ s v, 0 ≤ E s v)
    (scale : ∀ s (r : ℝ) v, E s (r • v) = r ^ 2 * E s v)
    (kernel : ∀ s v, Q s v = v → E s v = 0 → T s v = 0 → v = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s v, Q s v = v → κ * ‖v‖ ^ 2 ≤ E s v + ‖T s v‖ ^ 2 := by
  let K := (univ ×ˢ sphere (0 : V) 1) ∩ {p : S × V | Q p.1 p.2 = p.2}
  let J := fun p : S × V => E p.1 p.2 + ‖T p.1 p.2‖ ^ 2
  have hK : IsCompact K := (isCompact_univ.prod (isCompact_sphere _ _)).inter_right closedGauge
  have hJ : Continuous J := hE.add (hT.norm.pow 2)
  have posJ : ∀ p ∈ K, 0 < J p := by
    intro p hp
    have hm : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1.2
    have hn := nonneg p.1 p.2
    by_contra! hz
    change E p.1 p.2 + ‖T p.1 p.2‖ ^ 2 ≤ 0 at hz
    have he : E p.1 p.2 = 0 := by nlinarith [sq_nonneg ‖T p.1 p.2‖]
    have ht : ‖T p.1 p.2‖ = 0 := by nlinarith [sq_nonneg ‖T p.1 p.2‖]
    have hv := kernel p.1 p.2 hp.2 he (norm_eq_zero.mp ht)
    simp [hv] at hm
  obtain ⟨κ, hκ, low⟩ := hK.exists_forall_le' hJ.continuousOn posJ
  refine ⟨κ, hκ, ?_⟩
  intro s v hv
  exact quadratic_bound_on_subspace ((Q s).eqLocus LinearMap.id) (fun u => J (s, u)) κ
    (by simpa [J] using nonneg s 0) (joint_scale (T s) (E s) (scale s))
    (fun u hfix hu => low (s, u) ⟨⟨mem_univ _, mem_sphere_zero_iff_norm.mpr hu⟩, hfix⟩) v hv

/-- Physical specialization. The bilinear curl metric is checked on assembled
curl coordinates. A retraction preserving physical curl and every work row
may remove joint-null directions. On the chosen gauge the two null tests
must have trivial intersection. -/
theorem physical_curl_wall_of_trivial_joint_kernel
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (C : V →ₗ[ℝ] X) (B : S → LinearMap.BilinForm ℝ X)
    (T : S → V →ₗ[ℝ] W) (Q : S → V →ₗ[ℝ] V) (b : W) (β : ℝ)
    (hT : Continuous (fun p : S × V => T p.1 p.2))
    (hE : Continuous (fun p : S × V => WorkCurlBudget.energy (B p.1) (C p.2)))
    (closedGauge : IsClosed {p : S × V | Q p.1 p.2 = p.2})
    (retract : ∀ s v, Q s (Q s v) = Q s v)
    (curl : ∀ s v, C (Q s v) = C v) (work : ∀ s v, T s (Q s v) = T s v)
    (metric_nonneg : ∀ s x, 0 ≤ WorkCurlBudget.energy (B s) x)
    (metric_zero : ∀ s x, WorkCurlBudget.energy (B s) x = 0 → x = 0)
    (joint_kernel : ∀ s v, Q s v = v → C v = 0 → T s v = 0 → v = 0)
    {D : Set S} (chambers : ∀ s ∈ D, ∃ v, T s v = b ∧ WorkCurlBudget.energy (B s) (C v) ≤ β) :
    ∃ R : ℝ, ∀ s ∈ closure D, ∃ v,
      (T s v = b ∧ WorkCurlBudget.energy (B s) (C v) ≤ β) ∧ ‖v‖ ≤ R := by
  let E := fun s v => WorkCurlBudget.energy (B s) (C v)
  have hscale : ∀ s (r : ℝ) v, E s (r • v) = r ^ 2 * E s v := by
    intro s r v
    simp only [E, WorkCurlBudget.energy, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨κ, hκ, bound⟩ := uniform_joint_bound_of_trivial_gauge_kernel Q T E closedGauge hT hE
    (fun s v => metric_nonneg s (C v)) hscale
    (fun s v hf he ht => joint_kernel s v hf (metric_zero s _ he) ht)
  exact ⟨_, feasible_on_closure_of_joint_gauge hT hE (fun s v => Q s v) hκ work
    (fun s v => by simp only [E, curl, le_refl]) (fun s v => bound s _ (retract s v)) chambers⟩

end QualitativeGauge

/-- A fixed joint nullspace suffices even if individual curl-free directions
perform work. In finite dimension a single complementary gauge exists, and
the compact-motion argument supplies its uniform bound. -/
theorem physical_curl_wall_of_fixed_joint_kernel
    [TopologicalSpace S] [CompactSpace S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (C : V →ₗ[ℝ] X) (B : S → LinearMap.BilinForm ℝ X)
    (T : S → V →ₗ[ℝ] W) (N : Submodule ℝ V) (b : W) (β : ℝ)
    (hT : Continuous (fun p : S × V => T p.1 p.2))
    (hE : Continuous (fun p : S × V => WorkCurlBudget.energy (B p.1) (C p.2)))
    (metric_nonneg : ∀ s x, 0 ≤ WorkCurlBudget.energy (B s) x)
    (metric_zero : ∀ s x, WorkCurlBudget.energy (B s) x = 0 → x = 0)
    (fixed : ∀ s, LinearMap.ker C ⊓ LinearMap.ker (T s) = N)
    {D : Set S} (chambers : ∀ s ∈ D, ∃ v, T s v = b ∧ WorkCurlBudget.energy (B s) (C v) ≤ β) :
    ∃ R : ℝ, ∀ s ∈ closure D, ∃ v,
      (T s v = b ∧ WorkCurlBudget.energy (B s) (C v) ≤ β) ∧ ‖v‖ ≤ R := by
  obtain ⟨H, hNH⟩ := N.exists_isCompl
  let P := H.projection N hNH.symm
  have residual (s : S) (v : V) : C (v - P v) = 0 ∧ T s (v - P v) = 0 := by
    change v - P v ∈ LinearMap.ker C ⊓ LinearMap.ker (T s)
    rw [fixed s, ← Submodule.projection_eq_self_sub_projection hNH.symm]
    exact Submodule.projection_apply_mem _ _
  apply physical_curl_wall_of_trivial_joint_kernel C B T (fun _ => P) b β hT hE
    (isClosed_eq (P.continuous_of_finiteDimensional.comp continuous_snd) continuous_snd)
    (fun _ v => Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ v))
    _ _ metric_nonneg metric_zero _ chambers
  · intro s v
    exact (sub_eq_zero.mp (by simpa only [map_sub] using (residual s v).1)).symm
  · intro s v
    exact (sub_eq_zero.mp (by simpa only [map_sub] using (residual s v).2)).symm
  · intro s v hv hc ht
    have hn : v ∈ N := (fixed s) ▸ (show v ∈ LinearMap.ker C ⊓ LinearMap.ker (T s) from ⟨hc, ht⟩)
    exact hv.symm.trans (Submodule.projection_apply_of_mem_right hNH.symm hn)


/-- Coercivity on one fixed subspace at a single parameter persists with a
uniform positive constant in an open neighborhood. -/
private theorem local_quadratic_bound [TopologicalSpace S] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (s₀ : S) (H : Submodule ℝ V)
    (J : S → V → ℝ) (cont : Continuous (Function.uncurry J))
    (zero : ∀ s, 0 ≤ J s 0) (scale : ∀ s (r : ℝ) v, J s (r • v) = r ^ 2 * J s v)
    (pos : ∀ v ∈ H, ‖v‖ = 1 → 0 < J s₀ v) :
    ∃ U : Set S, IsOpen U ∧ s₀ ∈ U ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ s ∈ U, ∀ v ∈ H, κ * ‖v‖ ^ 2 ≤ J s v := by
  let K := sphere (0 : V) 1 ∩ (H : Set V)
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right H.closed_of_finiteDimensional
  have c₀ : Continuous (J s₀) := cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a, ha, hbound⟩ := hK.exists_forall_le' c₀.continuousOn
    (fun v hv => pos v hv.2 (mem_sphere_zero_iff_norm.mp hv.1))
  let bad := {s | ∃ v ∈ K, J s v ≤ a / 2}
  have hbad : IsClosed bad := isClosed_exists_mem_compact hK (isClosed_le cont continuous_const)
  refine ⟨badᶜ, hbad.isOpen_compl, ?_, a / 2, by positivity, ?_⟩
  · rintro ⟨v, hv, hlow⟩
    linarith [hbound v hv]
  · intro s hs
    exact quadratic_bound_on_subspace H (J s) _ (zero s) (scale s) fun v hv hu =>
      le_of_lt (lt_of_not_ge fun h => hs ⟨v, ⟨mem_sphere_zero_iff_norm.mpr hu, hv⟩, h⟩)

/-- A wall-local rank criterion. The wall's joint nullity may not exceed
the chamber nullities used to approach it. The joint kernel may rotate; no
continuous choice of gauges and no compactness of the motion space is needed.
The returned radius also controls chamber representatives near this wall. -/
theorem physical_curl_wall_of_joint_nullity
    [TopologicalSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {X : Type*} [AddCommGroup X] [Module ℝ X]
    (C : V →ₗ[ℝ] X) (B : S → LinearMap.BilinForm ℝ X) (T : S → V →ₗ[ℝ] W)
    (b : W) (β : ℝ) (s₀ : S)
    (hT : Continuous (fun p : S × V => T p.1 p.2))
    (hE : Continuous (fun p : S × V => WorkCurlBudget.energy (B p.1) (C p.2)))
    (nonneg : ∀ s x, 0 ≤ WorkCurlBudget.energy (B s) x)
    (metric_zero : ∀ x, WorkCurlBudget.energy (B s₀) x = 0 → x = 0)
    {D : Set S} (wall : s₀ ∈ closure D)
    (nullity : ∀ s ∈ D, Module.finrank ℝ (LinearMap.ker C ⊓ LinearMap.ker (T s₀) : Submodule ℝ V)
      ≤ Module.finrank ℝ (LinearMap.ker C ⊓ LinearMap.ker (T s) : Submodule ℝ V))
    (chambers : ∀ s ∈ D, ∃ v, T s v = b ∧ WorkCurlBudget.energy (B s) (C v) ≤ β) :
    ∃ U : Set S, IsOpen U ∧ s₀ ∈ U ∧ s₀ ∈ closure (D ∩ U) ∧
      ∃ R : ℝ, ∀ s ∈ closure (D ∩ U), ∃ v,
      (T s v = b ∧ WorkCurlBudget.energy (B s) (C v) ≤ β) ∧ ‖v‖ ≤ R := by
  let N := fun s => LinearMap.ker C ⊓ LinearMap.ker (T s)
  let E := fun s v => WorkCurlBudget.energy (B s) (C v)
  let J := fun s v => E s v + ‖T s v‖ ^ 2
  obtain ⟨H, hNH⟩ := (N s₀).exists_isCompl
  have pos : ∀ v ∈ H, ‖v‖ = 1 → 0 < J s₀ v := by
    intro v hv hu
    by_contra! h
    change E s₀ v + ‖T s₀ v‖ ^ 2 ≤ 0 at h
    have he : E s₀ v = 0 := by nlinarith [nonneg s₀ (C v), sq_nonneg ‖T s₀ v‖]
    have ht : ‖T s₀ v‖ = 0 := by nlinarith [he]
    have hn : v ∈ N s₀ := ⟨metric_zero _ he, norm_eq_zero.mp ht⟩
    have hz : v = 0 := (Submodule.disjoint_def.mp hNH.disjoint) v hn hv
    simp [hz] at hu
  have scale (s : S) (r : ℝ) (v : V) : J s (r • v) = r ^ 2 * J s v := by
    apply joint_scale (T s) (E s) _ r v
    intro t u
    simp only [E, WorkCurlBudget.energy, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨U, hopen, hwall, κ, hκ, localBound⟩ := local_quadratic_bound s₀ H J
    (hE.add (hT.norm.pow 2)) (fun s => by simp [J, E, WorkCurlBudget.energy]) scale pos
  let R := Real.sqrt ((β + ‖b‖ ^ 2) / κ)
  have near : ∀ s ∈ D ∩ U, ∃ v ∈ closedBall (0 : V) R, Feasible (fun s v => T s v) E b β s v := by
    rintro s ⟨hs, hu⟩
    have disj : Disjoint H (N s) := by
      apply Submodule.disjoint_def.mpr
      intro v hv hn
      have hc : C v = 0 := hn.1
      have ht : T s v = 0 := hn.2
      have bound := localBound s hu v hv
      simp [J, E, hc, ht, WorkCurlBudget.energy] at bound
      by_contra hnz
      exact (not_lt_of_ge bound) (mul_pos hκ (sq_pos_of_pos (norm_pos_iff.mpr hnz)))
    have dim : Module.finrank ℝ V ≤ Module.finrank ℝ H + Module.finrank ℝ (N s) :=
      (Submodule.finrank_add_eq_of_isCompl hNH.symm).symm.le.trans (Nat.add_le_add_left (nullity s hs) _)
    have compl := (Submodule.isCompl_iff_disjoint H (N s) dim).mpr disj
    obtain ⟨v, hw, he⟩ := chambers s hs
    obtain ⟨u, k, hsum, _⟩ := Submodule.existsUnique_add_of_isCompl compl v
    have ck : C (k : V) = 0 := k.property.1
    have tk : T s (k : V) = 0 := k.property.2
    have cu : C (u : V) = C v := by simpa [ck] using congrArg C hsum
    have tu : T s (u : V) = b := (by simpa [tk] using congrArg (T s) hsum : T s (u : V) = T s v).trans hw
    have eu : E s (u : V) ≤ β := by simpa [E, cu] using he
    have bound := localBound s hu (u : V) u.property
    refine ⟨u, mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le ((le_div_iff₀ hκ).mpr ?_)), tu, eu⟩
    simpa only [J, tu, mul_comm κ] using bound.trans (add_le_add_left eu _)
  refine ⟨U, hopen, hwall, hopen.closure_inter ⟨wall, hwall⟩, R, ?_⟩
  intro s hs
  obtain ⟨v, hv, hf⟩ := feasible_on_closure_of_compact_witnesses hT hE
    (isCompact_closedBall (0 : V) R) near s hs
  exact ⟨v, hf, mem_closedBall_zero_iff.mp hv⟩

/-- Rank of the ordered work rows restricted to curl-free coefficients plus
joint nullity exhausts the fixed curl kernel. -/
theorem kernel_work_rank_add_joint_nullity
    {X : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup X] [Module ℝ X]
    (C : V →ₗ[ℝ] X) (T : V →ₗ[ℝ] W) :
    Module.finrank ℝ (T.comp C.ker.subtype).range +
      Module.finrank ℝ (C.ker ⊓ T.ker : Submodule ℝ V) = Module.finrank ℝ C.ker := by
  have hk : (T.comp C.ker.subtype).ker = (C.ker ⊓ T.ker).comap C.ker.subtype := by
    ext v
    exact ⟨fun h => ⟨v.property, h⟩, fun h => h.2⟩
  have eqv := Submodule.comapSubtypeEquivOfLe (show C.ker ⊓ T.ker ≤ C.ker from inf_le_left)
  have dim := ((LinearEquiv.ofEq _ _ hk).trans eqv).finrank_eq
  rw [← dim]
  exact (T.comp C.ker.subtype).finrank_range_add_finrank_ker

/-- Exact signed work and the closed budget pass to a motion wall whenever
kernel-work rank does not drop there along the admitted chamber set. -/
theorem physical_curl_wall_of_kernel_work_rank
    [TopologicalSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {X : Type*} [AddCommGroup X] [Module ℝ X]
    (C : V →ₗ[ℝ] X) (B : S → LinearMap.BilinForm ℝ X) (T : S → V →ₗ[ℝ] W)
    (b : W) (β : ℝ) (s₀ : S)
    (hT : Continuous (fun p : S × V => T p.1 p.2))
    (hE : Continuous (fun p : S × V => WorkCurlBudget.energy (B p.1) (C p.2)))
    (nonneg : ∀ s x, 0 ≤ WorkCurlBudget.energy (B s) x)
    (metric_zero : ∀ x, WorkCurlBudget.energy (B s₀) x = 0 → x = 0)
    {D : Set S} (wall : s₀ ∈ closure D)
    (rank : ∀ s ∈ D, Module.finrank ℝ ((T s).comp C.ker.subtype).range ≤
      Module.finrank ℝ ((T s₀).comp C.ker.subtype).range)
    (chambers : ∀ s ∈ D, ∃ v, T s v = b ∧ WorkCurlBudget.energy (B s) (C v) ≤ β) :
    ∃ v, T s₀ v = b ∧ WorkCurlBudget.energy (B s₀) (C v) ≤ β := by
  obtain ⟨_, _, _, hwall, _, bounded⟩ :=
    physical_curl_wall_of_joint_nullity C B T b β s₀ hT hE nonneg metric_zero wall
      (fun s hs => by
        have hoff := kernel_work_rank_add_joint_nullity C (T s)
        have hon := kernel_work_rank_add_joint_nullity C (T s₀)
        have hr := rank s hs
        omega) chambers
  obtain ⟨v, hv, _⟩ := bounded s₀ hwall
  exact ⟨v, hv⟩

namespace Controls

abbrev Coeff := ℝ × ℝ
private abbrev xCoord := LinearMap.fst ℝ ℝ ℝ
private abbrev yCoord := LinearMap.snd ℝ ℝ ℝ

/-- A constant-rank work row rotates through the fixed curl row at the wall. -/
def tiltWork (s : ℝ) : Coeff →ₗ[ℝ] ℝ := s • xCoord + yCoord

theorem tiltWork_apply (s : ℝ) (v : Coeff) : tiltWork s v = s * v.1 + v.2 := rfl

theorem tiltWork_continuous : Continuous (fun p : ℝ × Coeff => tiltWork p.1 p.2) := by
  simp only [tiltWork_apply]
  fun_prop

/-- The work rank is exactly one everywhere, and the fixed curl kernel is
the one-dimensional horizontal axis. At zero even the work range stays full. -/
theorem tilt_ranks (s : ℝ) :
    Module.finrank ℝ (LinearMap.range (tiltWork s)) = 1 ∧
    Module.finrank ℝ (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) = 1 := by
  have full : LinearMap.range (tiltWork s) = ⊤ :=
    LinearMap.range_eq_top.mpr fun z => ⟨(0, z), by simp [tiltWork_apply]⟩
  constructor
  · rw [full, finrank_top, Module.finrank_self]
  · have hr : LinearMap.range (LinearMap.snd ℝ ℝ ℝ) = ⊤ :=
      LinearMap.range_eq_top.mpr fun z => ⟨(0, z), rfl⟩
    have rn := (LinearMap.snd ℝ ℝ ℝ).finrank_range_add_finrank_ker
    rw [hr, finrank_top, Module.finrank_prod, Module.finrank_self] at rn
    omega

/-- Complete threshold classification, including zero and the wall equality.
For any budget strictly between zero and one the punctured chamber has strict
slack, yet the wall is infeasible. -/
theorem tilt_admission_iff (s β : ℝ) :
    (∃ v : Coeff, tiltWork s v = 1 ∧ v.2 ^ 2 ≤ β) ↔ 0 ≤ β ∧ (s ≠ 0 ∨ 1 ≤ β) := by
  constructor
  · rintro ⟨v, hw, he⟩
    refine ⟨(sq_nonneg _).trans he, or_iff_not_imp_left.mpr ?_⟩
    intro hs
    have hzero : s = 0 := not_ne_iff.mp hs
    have hy : v.2 = 1 := by simpa [tiltWork_apply, hzero] using hw
    simpa [hy] using he
  · rintro ⟨hβ, hs | hβ'⟩
    · exact ⟨(s⁻¹, 0), by simp [tiltWork_apply, hs], by simpa using hβ⟩
    · exact ⟨(0, 1), by simp [tiltWork_apply], by simpa using hβ'⟩

/-- At budget one half the entire punctured chamber has strict slack. The
same work target exceeds that budget for every coefficient at the wall. -/
theorem tilt_strict_slack_lost_at_wall :
    (∀ s : ℝ, s ≠ 0 → ∃ v : Coeff, tiltWork s v = 1 ∧ v.2 ^ 2 < 1 / 2) ∧
    (∀ v : Coeff, tiltWork 0 v = 1 → 1 / 2 < v.2 ^ 2) := by
  constructor
  · intro s hs
    exact ⟨(s⁻¹, 0), by simp [tiltWork_apply, hs], by norm_num⟩
  · intro v hw
    have hy : v.2 = 1 := by simpa [tiltWork_apply] using hw
    norm_num [hy]

/-- Polynomial data can admit every parameter with exactly the same curl while
all representing fields acquire a pole. -/
def poleWork (s : ℝ) : Coeff →ₗ[ℝ] Coeff :=
  (s ^ 2 • xCoord - s • yCoord).prod yCoord

theorem poleWork_apply (s : ℝ) (v : Coeff) :
    poleWork s v = (s ^ 2 * v.1 - s * v.2, v.2) := rfl

theorem poleWork_continuous : Continuous (fun p : ℝ × Coeff => poleWork p.1 p.2) := by
  simp only [poleWork_apply]
  fun_prop

theorem pole_all_admitted (s : ℝ) :
    poleWork s (s⁻¹, 1) = (0, 1) ∧ ((s⁻¹, 1) : Coeff).2 ^ 2 = 1 := by
  by_cases hs : s = 0
  · simp [poleWork_apply, hs]
  · simp [poleWork_apply, pow_two, hs]

theorem pole_forced_coordinate {s : ℝ} (hs : s ≠ 0) {v : Coeff}
    (hw : poleWork s v = (0, 1)) : v.1 = s⁻¹ := by
  have hy : v.2 = 1 := congrArg Prod.snd hw
  have hx : s ^ 2 * v.1 - s * v.2 = 0 := congrArg Prod.fst hw
  rw [hy, mul_one] at hx
  apply (mul_left_cancel₀ hs)
  rw [mul_inv_cancel₀ hs]
  apply (mul_left_cancel₀ hs)
  nlinarith

/-- For every proposed norm bound there is a parameter in the compact interval
`[0,1]` where every exact lift exceeds it. -/
theorem pole_no_bounded_selection (R : ℝ) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∀ v, poleWork s v = (0, 1) → R < ‖v‖ := by
  let a := |R| + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [abs_nonneg R]
  refine ⟨a⁻¹, ⟨inv_pos.mpr ha, inv_le_one_of_one_le₀ ha1⟩, ?_⟩
  intro v hv
  have hx := pole_forced_coordinate (inv_ne_zero ha.ne') hv
  rw [inv_inv] at hx
  calc
    R < a := by dsimp [a]; linarith [le_abs_self R]
    _ = ‖v.1‖ := by simp [hx, abs_of_pos ha, Real.norm_eq_abs]
    _ ≤ ‖v‖ := norm_fst_le v

/-- Continuous piecewise-polynomial work with opposite one-sided lifts. The
ordered target fixes the second coefficient to one. -/
def signWork (s : ℝ) : Coeff →ₗ[ℝ] Coeff :=
  (|s| • xCoord - s • yCoord).prod yCoord

theorem signWork_apply (s : ℝ) (v : Coeff) :
    signWork s v = (|s| * v.1 - s * v.2, v.2) := rfl

theorem signWork_continuous : Continuous (fun p : ℝ × Coeff => signWork p.1 p.2) := by
  simp only [signWork_apply]
  fun_prop

/-- A norm-one bounded selection meets the budget one for the physical curl
coordinate `x`; work sees the curl-free direction `(0,1)` at every parameter. -/
theorem sign_bounded_selection :
    ∃ f : ℝ → Coeff, ∀ s, signWork s (f s) = (0, 1) ∧ (f s).1 ^ 2 ≤ 1 ∧ ‖f s‖ ≤ 1 := by
  refine ⟨fun s => (if 0 ≤ s then 1 else -1, 1), fun s => ?_⟩
  by_cases hs : 0 ≤ s
  · simp [hs, signWork_apply, abs_of_nonneg hs]
  · simp [hs, signWork_apply, abs_of_neg (lt_of_not_ge hs)]

theorem sign_visible_kernel (s : ℝ) :
    ((0, 1) : Coeff).1 = 0 ∧ signWork s (0, 1) ≠ 0 := by
  simp [signWork_apply]

/-- The identity gauge has joint constant one although curl has a visible
kernel. Thus even the positive theorem's assumptions allow this control. -/
theorem sign_uniform_joint_bound (s : ℝ) (v : Coeff) :
    ‖v‖ ^ 2 ≤ v.1 ^ 2 + ‖signWork s v‖ ^ 2 := by
  have hsnd : ‖v.2‖ ≤ ‖signWork s v‖ := norm_snd_le (signWork s v)
  rw [Prod.norm_def]
  rcases le_total ‖v.1‖ ‖v.2‖ with h | h
  · rw [max_eq_right h]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hsnd).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Any work-exact section on the compact interval `[-1,1]` is discontinuous
at zero, including sections that use budget slack at the event. -/
theorem sign_no_continuous_field {f : ℝ → Coeff}
    (work : ∀ s ∈ Icc (-1 : ℝ) 1, signWork s (f s) = (0, 1)) : ¬ ContinuousAt f 0 := by
  intro hc
  have wall {D : Set ℝ} {z : ℝ} (limit : 0 ∈ closure D)
      (eqs : EqOn (fun s => (f s).1) (fun _ => z) D) : (f 0).1 = z := by
    haveI := mem_closure_iff_nhdsWithin_neBot.mp limit
    exact tendsto_nhds_unique_of_eventuallyEq hc.fst.continuousWithinAt
      tendsto_const_nhds (eqs.eventuallyEq_of_mem self_mem_nhdsWithin)
  have eqn (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : |s| * (f s).1 = s := by
    have hx : |s| * (f s).1 - s * (f s).2 = 0 := congrArg Prod.fst (work s hs)
    have hy : (f s).2 = 1 := congrArg Prod.snd (work s hs)
    simpa [hy] using sub_eq_zero.mp hx
  have right : (f 0).1 = 1 := by
    apply wall (D := Ioo 0 1) (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
    intro s hs
    have hx := eqn s ⟨by linarith [hs.1], hs.2.le⟩
    rw [abs_of_pos hs.1] at hx
    exact mul_left_cancel₀ hs.1.ne' (by simpa using hx : s * (f s).1 = s * 1)
  have left : (f 0).1 = -1 := by
    apply wall (D := Ioo (-1) 0) (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]; exact ⟨by norm_num, le_rfl⟩)
    intro s hs
    have hx := eqn s ⟨hs.1.le, by linarith [hs.2]⟩
    rw [abs_of_neg hs.2] at hx
    apply mul_left_cancel₀ hs.2.ne
    linarith
  linarith

end Controls

end
end Max.JointGaugeWall

/-- info: 'Max.JointGaugeWall.isClosed_exists_mem_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.isClosed_exists_mem_compact

/-- info: 'Max.JointGaugeWall.feasible_on_closure_of_compact_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.feasible_on_closure_of_compact_witnesses

/-- info: 'Max.JointGaugeWall.bounded_gauge_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.bounded_gauge_witness

/-- info: 'Max.JointGaugeWall.feasible_on_closure_of_joint_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.feasible_on_closure_of_joint_gauge

/-- info: 'Max.JointGaugeWall.isClosed_admission_of_joint_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.isClosed_admission_of_joint_gauge

/-- info: 'Max.JointGaugeWall.uniform_joint_bound_of_trivial_gauge_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.uniform_joint_bound_of_trivial_gauge_kernel

/-- info: 'Max.JointGaugeWall.physical_curl_wall_of_trivial_joint_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.physical_curl_wall_of_trivial_joint_kernel

/-- info: 'Max.JointGaugeWall.physical_curl_wall_of_fixed_joint_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.physical_curl_wall_of_fixed_joint_kernel

/-- info: 'Max.JointGaugeWall.physical_curl_wall_of_joint_nullity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.physical_curl_wall_of_joint_nullity

/-- info: 'Max.JointGaugeWall.kernel_work_rank_add_joint_nullity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.kernel_work_rank_add_joint_nullity

/-- info: 'Max.JointGaugeWall.physical_curl_wall_of_kernel_work_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.physical_curl_wall_of_kernel_work_rank

/-- info: 'Max.JointGaugeWall.Controls.tilt_ranks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.Controls.tilt_ranks

/-- info: 'Max.JointGaugeWall.Controls.tilt_admission_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.Controls.tilt_admission_iff

/-- info: 'Max.JointGaugeWall.Controls.tilt_strict_slack_lost_at_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.Controls.tilt_strict_slack_lost_at_wall

/-- info: 'Max.JointGaugeWall.Controls.pole_all_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.Controls.pole_all_admitted

/-- info: 'Max.JointGaugeWall.Controls.pole_no_bounded_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.Controls.pole_no_bounded_selection

/-- info: 'Max.JointGaugeWall.Controls.sign_bounded_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.Controls.sign_bounded_selection

/-- info: 'Max.JointGaugeWall.Controls.sign_visible_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.Controls.sign_visible_kernel

/-- info: 'Max.JointGaugeWall.Controls.sign_uniform_joint_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.Controls.sign_uniform_joint_bound

/-- info: 'Max.JointGaugeWall.Controls.sign_no_continuous_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.JointGaugeWall.Controls.sign_no_continuous_field
