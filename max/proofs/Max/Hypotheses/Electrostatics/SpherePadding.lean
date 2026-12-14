import Max.Hypotheses.Electrostatics.SphereSampling

/-! # Adding nodes while preserving spherical moments

Unisolvency represents each new evaluation by signed weights on the old
nodes. Subtracting that contribution preserves all the old moments.
Small enough extra weights leave every original weight positive.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
noncomputable section

open Filter Topology

variable {ι κ V : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {w : ι → ℝ} {k N : ℕ}

/-- Any functional that depends only on restriction to the unit sphere
is a signed combination of the node evaluations. -/
theorem Unisolvent.represent (grid : Unisolvent p k) (L : Module.Dual ℝ (space V k))
    (well : ∀ f : space V k, (∀ a, ‖a‖ = 1 → f.val a = 0) → L f = 0) :
    ∃ a : ι → ℝ, ∀ f : space V k, ∑ i, a i * f.val (p i) = L f := by
  classical
  let E := (LinearMap.funLeft ℝ ℝ p).domRestrict (space V k)
  have h : L ∈ LinearMap.range E.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro f hf
    exact well f (grid f.val f.property (fun i => congrFun (LinearMap.mem_ker.mp hf) i))
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun i => φ (Pi.single i 1), fun f => ?_⟩
  have rep := LinearMap.congr_fun hφ f
  rw [LinearMap.dualMap_apply] at rep
  refine Eq.trans ?_ rep
  rw [← Finset.univ_sum_single (E f), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change φ (Pi.single i 1) * f.val (p i) = φ (Pi.single i (f.val (p i)))
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- Spherical point evaluation factors through any unisolvent array. -/
theorem Unisolvent.signed_formula (grid : Unisolvent p k) {x : V} (hx : ‖x‖ = 1) :
    ∃ a : ι → ℝ, ∀ f ∈ space V k, ∑ i, a i * f (p i) = f x := by
  obtain ⟨a, ha⟩ := grid.represent ((LinearMap.proj x).domRestrict (space V k))
    (fun _ h => h x hx)
  exact ⟨a, fun f hf => ha ⟨f, hf⟩⟩

/-- The correction is linear in the extra weights. They may be chosen
independently in a neighborhood of zero. -/
theorem Unisolvent.padding_map (grid : Unisolvent p k) (hw : ∀ i, 0 < w i)
    (r : κ → V) (unit : ∀ j, ‖r j‖ = 1) :
    ∃ A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ),
      (∀ u, ∀ f ∈ space V k, (∑ i, (w i - A u i) * f (p i)) +
        (∑ j, u j * f (r j)) = ∑ i, w i * f (p i)) ∧
      ∀ᶠ u in 𝓝 0, ∀ i, 0 < w i - A u i := by
  choose a ha using fun j => grid.signed_formula (unit j)
  let A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun u i => ∑ j, u j * a j i
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc] }
  refine ⟨A, fun u f hf => ?_, ?_⟩
  · have h : (∑ i, A u i * f (p i)) = ∑ j, u j * f (r j) := by
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, ha _ f hf]
    simp only [sub_mul, Finset.sum_sub_distrib, h, sub_add_cancel]
  · apply eventually_all.mpr
    intro i
    have hc := (continuous_apply i).comp A.continuous_of_finiteDimensional
    have h0 : A 0 i < w i := by simpa using hw i
    exact ((hc.tendsto 0).eventually (gt_mem_nhds h0)).mono fun _ h => sub_pos.mpr h

/-- Enlarge to any prescribed size while retaining the entire original
support and all its moments through degree `k`. -/
theorem Unisolvent.pad_to (grid : Unisolvent p k) (hp : Function.Injective p)
    (unit : ∀ i, ‖p i‖ = 1) (hw : ∀ i, 0 < w i) (many : {x : V | ‖x‖ = 1}.Infinite)
    (size : Fintype.card ι ≤ N) :
    ∃ q : Fin N → V, Function.Injective q ∧ (∀ i, ‖q i‖ = 1) ∧
      Set.range p ⊆ Set.range q ∧ Unisolvent q k ∧
      ∃ v : Fin N → ℝ, (∀ i, 0 < v i) ∧ ∑ i, v i = ∑ i, w i ∧
        ∀ f ∈ space V k, ∑ i, v i * f (q i) = ∑ i, w i * f (p i) := by
  let a := Set.Infinite.natEmbedding _ (many.sdiff (Set.finite_range p))
  let r := fun j : Fin (N - Fintype.card ι) => (a j).val
  have hr : Function.Injective r := fun _ _ h => Fin.ext (a.injective (Subtype.ext h))
  have hu : ∀ j, ‖r j‖ = 1 := fun j => (a j).property.1
  have hpr : ∀ i j, p i ≠ r j := fun i j h => (a j).property.2 ⟨i, h⟩
  obtain ⟨A, preserve, pos⟩ := grid.padding_map hw r hu
  have hc : Continuous (fun t : ℝ => fun _ : Fin (N - Fintype.card ι) => t) :=
    continuous_pi fun _ => continuous_id
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht'⟩ := (ht.and (hc.continuousWithinAt.eventually pos)).exists
  let u := fun _ : Fin (N - Fintype.card ι) => t
  let b := Sum.elim (w - A u) u
  let c := Sum.elim p r
  let e : Fin N ≃ ι ⊕ Fin (N - Fintype.card ι) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le size])).symm
  have sub : Set.range p ⊆ Set.range (c ∘ e) :=
    Set.range_subset_iff.mpr fun i => ⟨e.symm (Sum.inl i), by simp [c]⟩
  have hq : Unisolvent (c ∘ e) k := by
    intro f hf hz
    apply grid f hf
    intro i
    obtain ⟨j, he⟩ := sub (Set.mem_range_self i)
    exact he ▸ hz j
  have he : ∀ f ∈ space V k, ∑ i, b (e i) * f (c (e i)) = ∑ i, w i * f (p i) := by
    intro f hf
    rw [Equiv.sum_comp e (fun j => b j * f (c j)), Fintype.sum_sum_type]
    exact preserve u f hf
  refine ⟨c ∘ e, (hp.sumElim hr hpr).comp e.injective, ?_, sub, hq, b ∘ e, ?_, ?_, he⟩
  · intro i
    change ‖c (e i)‖ = 1
    cases e i with
    | inl j => exact unit j
    | inr j => exact hu j
  · intro i
    change 0 < b (e i)
    cases e i with
    | inl j => exact ht' j
    | inr _ => exact ht
  · simpa only [Function.comp_apply, mul_one] using he _ (const_mem 1)

/-- The square grids supply arbitrarily many distinct unit nodes. -/
theorem Grid.infinite_sphere (e : OrthonormalBasis (Fin 3) ℝ V) :
    {x : V | ‖x‖ = 1}.Infinite := by
  intro h
  letI : Fintype {x : V // ‖x‖ = 1} := h.fintype
  let m := Fintype.card {x : V // ‖x‖ = 1}
  let f : Fin (m + 1) → {x : V // ‖x‖ = 1} :=
    fun i => ⟨Grid.node e (i, 0), Grid.norm_node e _⟩
  have hf : Function.Injective f := fun _ _ he =>
    congrArg Prod.fst (Grid.injective e m (congrArg Subtype.val he))
  have hb : m + 1 ≤ m := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  exact Nat.not_succ_le_self m hb

end
end Max.Hypotheses.Electrostatics.SpherePolynomial
