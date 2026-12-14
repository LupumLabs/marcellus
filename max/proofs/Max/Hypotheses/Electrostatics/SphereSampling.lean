import Max.Hypotheses.Electrostatics.SphereLattice

/-! # Sharp sample size on the two-sphere

The square array saturates the dimension bound. Any unisolvent array
of that size also admits interpolation of arbitrary real data.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false

open Module

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {n : ℕ}

theorem restrictions_finrank (hV : finrank ℝ V = 3) (n : ℕ) :
    finrank ℝ (restrictions V n) = (n + 1) ^ 2 := by
  obtain ⟨hfin, hle⟩ := restrictions_dimension hV n
  let e := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  apply le_antisymm hle
  simpa only [Grid.Index, Fintype.card_prod, Fintype.card_fin, sq,
    Subspace.dual_finrank_eq] using (Grid.independent e n).fintype_card_le_finrank

omit [FiniteDimensional ℝ V] in
theorem Grid.injective (e : OrthonormalBasis (Fin 3) ℝ V) (n : ℕ) :
    Function.Injective (node e (n := n)) := by
  intro i j h
  apply (independent e n).injective
  have he : (⟨node e i, norm_node e i⟩ : {x : V // ‖x‖ = 1}) = ⟨node e j, norm_node e j⟩ :=
    Subtype.ext h
  rw [evaluation, evaluation, he]

theorem Grid.unisolvent (e : OrthonormalBasis (Fin 3) ℝ V) (n : ℕ) :
    Unisolvent (node e (n := n)) n := by
  have hd : finrank ℝ V = 3 := by rw [finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  haveI := (restrictions_dimension hd n).1
  have htop := (independent e n).span_eq_top_of_card_eq_finrank (by
    simp only [Index, Fintype.card_prod, Fintype.card_fin, Subspace.dual_finrank_eq,
      restrictions_finrank hd n, sq])
  intro f hf hz x hx
  let g : restrictions V n := ⟨fun a => f a.val, f, hf, rfl⟩
  have hker : Submodule.span ℝ (Set.range (evaluation e (n := n))) ≤
      LinearMap.ker (Dual.eval ℝ (restrictions V n) g) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hz)
  rw [htop] at hker
  let ev : Dual ℝ (restrictions V n) :=
    (LinearMap.proj ⟨x, hx⟩).domRestrict (restrictions V n)
  exact hker (show ev ∈ ⊤ from Submodule.mem_top)

omit [FiniteDimensional ℝ V] in
private theorem Unisolvent.injective (grid : Unisolvent p n) (unit : ∀ i, ‖p i‖ = 1) :
    Function.Injective ((LinearMap.funLeft ℝ ℝ (fun i => ⟨p i, unit i⟩)).domRestrict
      (restrictions V n)) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr ?_
  rintro ⟨_, f, hf, rfl⟩ hz
  exact Subtype.ext (funext fun x => grid f hf (fun i => congrFun hz i) x.val x.property)

variable [Fintype ι]

theorem Unisolvent.card_bound (grid : Unisolvent p n) (unit : ∀ i, ‖p i‖ = 1)
    (hV : finrank ℝ V = 3) : (n + 1) ^ 2 ≤ Fintype.card ι := by
  simpa only [restrictions_finrank hV n, finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective (grid.injective unit)

theorem Unisolvent.interpolate (grid : Unisolvent p n) (unit : ∀ i, ‖p i‖ = 1)
    (hV : finrank ℝ V = 3) (card : Fintype.card ι = (n + 1) ^ 2) (y : ι → ℝ) :
    ∃ f ∈ space V n, ∀ i, f (p i) = y i := by
  haveI := (restrictions_dimension hV n).1
  have hd : finrank ℝ (restrictions V n) = finrank ℝ (ι → ℝ) := by
    rw [restrictions_finrank hV, finrank_pi, card]
  obtain ⟨⟨_, f, hf, rfl⟩, hy⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (grid.injective unit) y
  exact ⟨f, hf, fun i => congrFun hy i⟩

theorem exists_unisolvent (hV : finrank ℝ V = 3) (n : ℕ) :
    ∃ m ≤ (n + 1) ^ 2, ∃ p : Fin m → V, Function.Injective p ∧
      (∀ i, ‖p i‖ = 1) ∧ Unisolvent p n := by
  let e := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let t := (Fintype.equivFin (Grid.Index n)).symm
  refine ⟨_, by simp [Grid.Index, sq], Grid.node e ∘ t, (Grid.injective e n).comp t.injective,
    fun i => Grid.norm_node e _, ?_⟩
  intro f hf hz
  apply Grid.unisolvent e n f hf
  intro i
  obtain ⟨j, rfl⟩ := t.surjective i
  exact hz j

end Max.Hypotheses.Electrostatics.SpherePolynomial
