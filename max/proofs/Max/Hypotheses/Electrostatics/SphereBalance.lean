import Max.Hypotheses.Electrostatics.SphereBalanceKernel
import Max.Hypotheses.Electrostatics.SphereSampling

/-! # Positive cubature containing an interpolation grid

Restrict evaluations to the kernel of the target functional. A nonzero
kernel element must take both signs. Balancing on this kernel therefore
works with any nonempty finite set, at the cost of at most the dimension
of the moment space in additional nodes.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
noncomputable section

open Module

namespace Balance

variable {ι X : Type*} [Fintype ι] [Nonempty ι] [Nonempty X]
  {S : Submodule ℝ (X → ℝ)} [FiniteDimensional ℝ S]

/-- A strictly positive normalized functional admits a positive formula
containing all the prescribed nodes, without a prior quadrature rule. -/
theorem exists_quadrature (μ : Dual ℝ S) (h1 : 1 ∈ S)
    (mass : μ ⟨1, h1⟩ = 1)
    (strict : ∀ f : S, (∀ x, 0 ≤ f.val x) → f ≠ 0 → 0 < μ f) (p : ι → X) :
    ∃ m ≤ Fintype.card ι + finrank ℝ S, ∃ q : Fin m → X, Function.Injective q ∧
      Set.range p ⊆ Set.range q ∧ ∃ v : Fin m → ℝ, (∀ i, 0 < v i) ∧
      ∑ i, v i = 1 ∧ ∀ f : S, ∑ i, v i * f.val (q i) = μ f := by
  let E : X → Dual ℝ (LinearMap.ker μ) := fun x =>
    ((LinearMap.proj x).domRestrict S).domRestrict (LinearMap.ker μ)
  let e := (finBasis ℝ (Dual ℝ (LinearMap.ker μ))).equivFun
  haveI : Free ℝ (LinearMap.ker μ) := Free.of_divisionRing ℝ (LinearMap.ker μ)
  have sign : ∀ l : Dual ℝ _, l ≠ 0 → ∃ x, 0 < l (e (E x)) := by
    intro l hl
    obtain ⟨g, hg⟩ := (evalEquiv ℝ (LinearMap.ker μ)).surjective (l.comp e.toLinearMap)
    have he (x) : g.val.val x = l (e (E x)) := LinearMap.congr_fun hg (E x)
    have hn : g ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hg
      apply hl
      refine LinearMap.ext fun y => ?_
      obtain ⟨a, rfl⟩ := e.surjective y
      exact LinearMap.congr_fun hg.symm a
    by_contra! h
    have hm := strict (-g.val) (fun x => neg_nonneg.mpr ((he x).trans_le (h x)))
      (neg_ne_zero.mpr (Submodule.coe_eq_zero.not.mpr hn))
    rw [map_neg, LinearMap.mem_ker.mp g.property, neg_zero] at hm
    exact lt_irrefl _ hm
  obtain ⟨m, hm, q, hq, hsub, v, hv, hv1, hb⟩ := exists_balanced (e ∘ E) sign p
  have hr : LinearMap.range μ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun r => ⟨r • (⟨1, h1⟩ : S), ?_⟩
    rw [map_smul, mass, smul_eq_mul, mul_one]
  have hd := μ.finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_self, add_comm] at hd
  rw [finrank_pi, Fintype.card_fin] at hm
  have hdim : finrank ℝ (Dual ℝ (LinearMap.ker μ)) + 1 = finrank ℝ S :=
    (congrArg (· + 1) (Subspace.dual_finrank_eq (K := ℝ) (V := LinearMap.ker μ))).trans hd
  rw [hdim] at hm
  refine ⟨m, hm, q, hq, hsub, v, hv, hv1, fun f => ?_⟩
  have hk : ∑ i, v i • E (q i) = 0 := by
    apply e.injective
    simpa only [map_sum, map_smul, map_zero, Function.comp_apply] using hb
  let g : LinearMap.ker μ := ⟨f - μ f • (⟨1, h1⟩ : S), by
    rw [LinearMap.mem_ker, map_sub, map_smul, mass, smul_eq_mul, mul_one, sub_self]⟩
  have h := LinearMap.congr_fun hk g
  rw [LinearMap.sum_apply, LinearMap.zero_apply] at h
  change ∑ i, v i * (f.val (q i) - μ f * 1) = 0 at h
  simpa only [mul_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv1,
    one_mul, sub_eq_zero] using h

end Balance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- A polynomial interpreted as a function on the sphere. -/
def restrict {f : V → ℝ} (hf : f ∈ space V n) : restrictions V n :=
  ⟨fun x => f x.val, f, hf, rfl⟩

/-- Positive degree-`n` quadrature with independent degree-`k` unisolvency.
The support includes every point of the square interpolation grid. -/
theorem exists_positive_quadrature [FiniteDimensional ℝ V]
    (e : OrthonormalBasis (Fin 3) ℝ V) (k : ℕ) (μ : Dual ℝ (restrictions V n))
    (mass : μ (restrict (const_mem 1)) = 1)
    (strict : ∀ f : restrictions V n, (∀ x, 0 ≤ f.val x) → f ≠ 0 → 0 < μ f) :
    ∃ m ≤ (k + 1) ^ 2 + (n + 1) ^ 2, ∃ p : Fin m → V, Function.Injective p ∧
      (∀ i, ‖p i‖ = 1) ∧ Set.range (Grid.node e (n := k)) ⊆ Set.range p ∧
      Unisolvent p k ∧ ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ f : V → ℝ, ∀ hf : f ∈ space V n, ∑ i, w i * f (p i) = μ (restrict hf) := by
  have hd : finrank ℝ V = 3 := by rw [finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  haveI := (restrictions_dimension hd n).1
  let grid := fun i : Grid.Index k =>
    (⟨Grid.node e i, Grid.norm_node e i⟩ : {x : V // ‖x‖ = 1})
  haveI : Nonempty {x : V // ‖x‖ = 1} := ⟨grid (0, 0)⟩
  obtain ⟨m, hm, q, hq, hs, w, hw, hw1, he⟩ :=
    Balance.exists_quadrature μ (restrict (const_mem 1)).property mass strict grid
  have hsub : Set.range (Grid.node e (n := k)) ⊆ Set.range (Subtype.val ∘ q) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hs (Set.mem_range_self i)
    exact ⟨j, congrArg Subtype.val hj⟩
  refine ⟨m, ?_, Subtype.val ∘ q, Subtype.val_injective.comp hq, fun i => (q i).property,
    hsub, ?_, w, hw, hw1, fun f hf => he (restrict hf)⟩
  · simpa only [Grid.Index, Fintype.card_prod, Fintype.card_fin, restrictions_finrank hd, sq]
      using hm
  · intro f hf hz
    apply Grid.unisolvent e k f hf
    intro i
    obtain ⟨j, hj⟩ := hsub (Set.mem_range_self i)
    exact hj ▸ hz j

end
end Max.Hypotheses.Electrostatics.SpherePolynomial
