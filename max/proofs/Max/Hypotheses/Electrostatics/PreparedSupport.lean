import Max.Hypotheses.Electrostatics.ExteriorRadius
import Max.Hypotheses.Electrostatics.SphereIsotropy
import Max.Hypotheses.Electrostatics.SpherePaddingArea
import Max.Hypotheses.Electrostatics.TopDirections

/-! # Fixed positive supports with a prescribed top moment

Choose the support before the direction. First realize the moment by a
signed correction. Then perturb inside its exact fiber for regularity.
-/

namespace Max.Hypotheses.Electrostatics.OneCharge

set_option autoImplicit false
noncomputable section

open Filter Topology Module MeasureTheory SpherePolynomial

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {D N : ℕ}

structure Prepared (p : ι → V) (q : ι → ℝ) : Prop where
  normalized : Normalized q
  center : Equilibrium p q 0
  flat : jacobian p q 0 = 0
  regular : ∀ x, x ≠ 0 → Equilibrium p q x → Nondegenerate p q x

theorem Prepared.singular_iff [Nontrivial V] (h : Prepared p q) (x : V) :
    (Equilibrium p q x ∧ ¬ Nondegenerate p q x) ↔ x = 0 := by
  refine ⟨fun he => by_contra fun hx => he.2 (h.regular x hx he.1), ?_⟩
  rintro rfl
  refine ⟨h.center, fun he => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply hv
  apply he.2.1
  rw [fderiv_field he.1.1, h.flat]
  rfl

variable [FiniteDimensional ℝ V]

/-- Arbitrarily small cuts leave just the two local counting obligations. -/
theorem Prepared.compare [Nonempty ι] [DecidableEq ι] (h : Prepared p q)
    (distinct : Function.Injective p) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Set.Ioo 0 ε, ∀ (R L : ℕ) (j : ι),
      (∃ᶠ r in 𝓝 q, Normalized r ∧ Selected p r (Metric.ball 0 ρ) R) →
      (∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (∀ x ∈ Metric.ball 0 ρ, Equilibrium p (decrement j δ q) x →
          Nondegenerate p (decrement j δ q) x) ∧
        {x ∈ Metric.ball 0 ρ | Equilibrium p (decrement j δ q) x}.ncard ≤ L) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ r, Normalized r ∧ Morse p r ∧
        (∀ i, 0 < decrement j δ r i) ∧ Morse p (decrement j δ r) ∧
        {x | Equilibrium p (decrement j δ r) x}.ncard + R ≤
          {x | Equilibrium p r x}.ncard + L := by
  obtain ⟨ρ, hρ, inside, outside⟩ := regular_cut h.regular hε
  exact ⟨ρ, hρ, fun _ _ j rich => assemble distinct h.normalized.1 Metric.isOpen_ball
    inside outside rich j⟩

variable [MeasurableSpace V] [BorelSpace V]

/-- The lower moments match normalized area. Only degree D may change. -/
def Realizes (p : ι → V) (q : ι → ℝ) (L : topDirections V D) (t : ℝ) : Prop :=
  ∀ f : V → ℝ, ∀ hf : f ∈ space V D,
    ∑ i, q i * f (p i) = (⨍ x, f x.val ∂(volume : Measure V).toSphere) + t * L.val (restrict hf)

theorem Realizes.lower {L : topDirections V D} {t : ℝ} (h : Realizes p q L t)
    (f : V → ℝ) (hf : f ∈ space V (D - 1)) :
    ∑ i, q i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere := by
  rw [h f (mono (Nat.sub_le D 1) hf), vanishes_lower L hf, mul_zero, add_zero]

/-- Every point of this moment fiber has the same degenerate zero,
regardless of how the other equilibria move. -/
theorem Realizes.center {L : topDirections V D} {t : ℝ} (h : Realizes p q L t)
    (dim : finrank ℝ V = 3) (hd : 3 ≤ D) (unit : ∀ i, ‖p i‖ = 1) :
    Equilibrium p q 0 ∧ jacobian p q 0 = 0 ∧ ¬ Morse p q := by
  have away (i) : 0 ≠ p i := fun hz => by simpa [← hz] using unit i
  have eq : Equilibrium p q 0 :=
    ⟨away, field_zero_of_area_quadrature unit (by omega) h.lower⟩
  have flat := jacobian_zero_of_area_quadrature dim unit (by omega) h.lower
  refine ⟨eq, flat, fun morse => ?_⟩
  have inj := (morse 0 eq).2.1
  rw [fderiv_field away, flat] at inj
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (inj rfl)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem positive_near (positive : ∀ i, 0 < q i) :
    ∀ᶠ r in 𝓝 q, ∀ i, 0 < r i :=
  eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (positive i))

theorem prepare (dim : finrank ℝ V = 3) (hd : 3 ≤ D)
    (unit : ∀ i, ‖p i‖ = 1) (grid : Unisolvent p (2 * D + 3)) (base : Normalized q)
    (area : ∀ f ∈ space V D, ∑ i, q i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere)
    (L : topDirections V D) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ r, Prepared p r ∧ Realizes p r L t := by
  obtain ⟨a, ha⟩ := grid.lift_direction L
  have hc : Continuous (fun t : ℝ => q + t • a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have lim : Tendsto (fun t : ℝ => q + t • a) (𝓝 0) (𝓝 q) := by simpa using hc.tendsto 0
  filter_upwards [lim.eventually (positive_near base.1)] with t ht
  let w := q + t • a
  have near : ∀ᶠ h : variations p D in 𝓝 0, ∀ i, 0 < (w + h.val) i := by
    have hcont : Continuous (fun h : variations p D => w + h.val) :=
      continuous_const.add continuous_subtype_val
    have lim : Tendsto (fun h : variations p D => w + h.val) (𝓝 0) (𝓝 w) := by
      simpa using hcont.tendsto 0
    exact lim.eventually (positive_near ht)
  obtain ⟨h, reg, positive⟩ :=
    ((grid.regular_off_center unit (by omega) w).and_eventually near).exists
  let r := w + h.val
  have value : Realizes p r L t := by
    intro f hf
    simp only [r, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, area f hf, ha f hf, h.property f hf, add_zero]
  have mass := (value.lower _ (const_mem 1)).trans (area _ (const_mem 1)).symm
  simp only [mul_one, base.2] at mass
  obtain ⟨eq, flat, _⟩ := value.center dim hd unit
  exact ⟨r, ⟨⟨positive, mass⟩, eq, flat, reg⟩, value⟩

theorem exists_prepared_support (e : OrthonormalBasis (Fin 3) ℝ V) (hd : 3 ≤ D)
    (size : (2 * D + 4) ^ 2 + (D + 1) ^ 2 ≤ N) :
    ∃ p : Fin N → V, Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧
      Unisolvent p (2 * D + 3) ∧ ∀ L : topDirections V D,
        ∀ᶠ t : ℝ in 𝓝 0, ∃ q, Prepared p q ∧ Realizes p q L t := by
  have dim : finrank ℝ V = 3 := by rw [finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  obtain ⟨p, hp, unit, _, grid, w, hw, mass, area⟩ :=
    exists_area_quadrature_exact (k := 2 * D + 3) (n := D) e (by omega) size
  exact ⟨p, hp, unit, grid, prepare dim hd unit grid ⟨hw, mass⟩ area⟩

end
end Max.Hypotheses.Electrostatics.OneCharge
