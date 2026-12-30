import Max.Hypotheses.PolyMax.Realization.Cluster
import Max.Hypotheses.PolyMax.Realization.Inversion.Model

/-! # Two clusters from one family of signed strengths -/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Inversion Filter Topology

set_option autoImplicit false
noncomputable section

variable {D N : ℕ} {p : Fin N → Space} {a : ℝ}

/-- Inversion along the shared axis preserves both sampling circles. -/
theorem Covered.invert (cover : Covered p D) (ha : 0 < a) (h1 : a < 1) :
    Covered (J a ∘ p) D := by
  intro k hk
  let j : Fin 3 := if Even k then 2 else 0
  have hj : j ≠ 1 := by unfold j; split <;> decide
  let f : {l // p l j = 0} → {l // (J a ∘ p) l j = 0} :=
    fun l => ⟨l.val, J_coord_zero ha h1 j hj l.property⟩
  exact (cover k hk).trans (Fintype.card_le_of_injective f
    fun _ _ e => Subtype.ext (congrArg (fun x : {l // (J a ∘ p) l j = 0} => x.val) e))

/-- Both charts use exactly the same charge transformation. The
parameter for the nested polynomial precedes the choice of charts. -/
theorem pair_clusters (D : ℕ) :
    ∃ t : ℝ, ∀ {N : ℕ} {a : ℝ}, 0 < a → a < 1 →
      ∀ {p u : ℝ → Fin N → Space} {w : ℝ → Fin N → ℝ},
        ContinuousAt p 0 → (∀ᶠ s in 𝓝 0, ∀ i, ‖p s i‖ = 1) →
        ∀ F : LimitProfile D t (fun s => Kelvin.potential (u s) (w s)),
          (∀ᶠ s in 𝓝 0, u s = J a ∘ p s) → F.mass = 0 →
          ∀ {U V : Set Space}, U ∈ 𝓝 (a • e) → V ∈ 𝓝 (a⁻¹ • e) →
          ∀ᶠ s in 𝓝[>] (0 : ℝ), Cluster (p s) (weights a (p s) (w s)) D U ∧
            Cluster (p s) (weights a (p s) (w s)) D V := by
  obtain ⟨t, realize⟩ := clusters D
  refine ⟨t, ?_⟩
  intro N a ha h1 p u w cont unit F sites mass U V hu hv
  have left := realize ((chart_J ha h1).model ha h1 cont unit F sites mass) (U := U)
    (by change U ∈ 𝓝 (J a 0); rwa [J_zero ha h1])
  have right := realize ((chart_K ha h1).model ha h1 cont unit F sites mass) (U := V)
    (by change V ∈ 𝓝 (K a 0); rwa [K_zero ha h1])
  exact left.and right

theorem fixed_pair (ha : 0 < a) (h1 : a < 1) (unit : ∀ i, ‖p i‖ = 1)
    (families : ∀ t : ℝ, ∃ F : Family D N t, F.p = J a ∘ p ∧ F.mass = 0)
    {U V : Set Space} (hu : U ∈ 𝓝 (a • e)) (hv : V ∈ 𝓝 (a⁻¹ • e)) :
    ∃ q : Fin N → ℝ, Cluster p q D U ∧ Cluster p q D V := by
  obtain ⟨t, realize⟩ := pair_clusters D
  obtain ⟨F, sites, mass⟩ := families t
  obtain ⟨s, first, second⟩ := (realize ha h1 (p := fun _ => p) (u := fun _ => F.p)
    continuousAt_const (Eventually.of_forall fun _ => unit) F.data
    (Eventually.of_forall fun _ => sites) mass hu hv).exists
  exact ⟨weights a p (F.charges s), first, second⟩

/-- At any pair of reciprocal centers on the common axis the two
selected families can be made arbitrarily small *simultaneously*. -/
theorem Covered.pair (cover : Covered p D) (hp : Function.Injective p)
    (unit : ∀ i, ‖p i‖ = 1) (ha : 0 < a) (h1 : a < 1)
    {U V : Set Space} (hu : U ∈ 𝓝 (a • e)) (hv : V ∈ 𝓝 (a⁻¹ • e)) :
    ∃ q : Fin N → ℝ, Cluster p q D U ∧ Cluster p q D V := by
  exact fixed_pair ha h1 unit ((cover.invert ha h1).signed
    ((J_injective ha h1).comp hp) (fun i => J_unit ha h1 (unit i))) hu hv

end
end Max.Hypotheses.PolyMax.Realization
