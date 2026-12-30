import Max.Hypotheses.PolyMax.Realization.Unit.Count

/-! # Cubic growth with fixed unit charges

For each even cardinality the two lists of signs are chosen before the
target neighborhoods. The rational sites may vary. In the concentrated
case the neighborhoods and the sites can all approach a common pole.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Inversion UnitCharges Filter Topology

set_option autoImplicit false
noncomputable section

variable {D N L M : ℕ} {p : Fin N → Space} {U V : Set Space}

structure UnitPair (p : Fin N → Space) (q : Fin N → ℝ) (D : ℕ) (U V : Set Space) : Prop
    extends RationalSites p where
  flat : ∀ i, p i 0 = 0 ∨ p i 2 = 0
  square : ∀ i, q i ^ 2 = 1
  neutral : ∑ i, q i = 0
  dipole : (∑ i, q i • p i) ≠ 0
  finite : {x | Equilibrium p q x}.Finite
  regular : ∀ x, Equilibrium p q x → Nondegenerate p q x
  inner : Cluster p q D U
  outer : Cluster p q D V
  count : unitCount D ≤ {x | Equilibrium p q x}.ncard

private theorem package {σ : Split N L M} (hl : 3 ≤ L) (hm : 3 ≤ M)
    (r : RegularPlacement σ p) (left : Cluster p (signs σ) D U)
    (right : Cluster p (signs σ) D V) (sep : Disjoint U V) :
    UnitPair p (signs σ) D U V := by
  refine ⟨⟨r.inj, r.unit, r.toPlacement.span hl hm, r.rational⟩, fun i => ?_,
    square σ, neutral σ, r.dipole, r.finite, r.regular, left, right, r.count left right sep⟩
  by_cases h : (0 : Fin 3) = side σ i
  · right
    exact r.plane i _ (by decide) (by rw [← h]; decide)
  · exact Or.inl (r.plane i _ (by decide) h)

private theorem split_even (ev : Even N) (size : 4*L ≤ N) :
    ∃ M, L ≤ M ∧ Nonempty (Split N L M) := by
  obtain ⟨k, rfl⟩ := ev
  refine ⟨k-L, by omega, ⟨Fintype.equivOfCardEq ?_⟩⟩
  simp only [Fintype.card_fin, Fintype.card_sum]
  omega

/-- The two clusters can be separated by an arbitrarily wide annulus. -/
theorem unit_separated (hd : 3 ≤ D) (ev : Even N) (size : 4*D+8 ≤ N) :
    ∃ q : Fin N → ℝ, ∀ r : ℝ, 0 < r → ∀ R : ℝ,
      ∃ p, UnitPair p q D {x | 0 < ‖x‖ ∧ ‖x‖ < min r 1} {x | max 1 R < ‖x‖} := by
  obtain ⟨M, hm, ⟨σ⟩⟩ := split_even (L := D+2) ev (by omega)
  refine ⟨signs σ, ?_⟩
  intro r hr R
  have rp : 0 < max 1 R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have small : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < min r 1 ∧ a < (max 1 R)⁻¹ :=
    ((eventually_lt_nhds (lt_min hr zero_lt_one)).and
      (eventually_lt_nhds (inv_pos.mpr rp))).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, pair, ha, ar, far⟩ := ((separated (D := D) σ (by omega) (by omega)).and
    ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and small)).exists
  have pos : 0 < a := ha
  let U := {x : Space | 0 < ‖x‖ ∧ ‖x‖ < min r 1}
  let V := {x : Space | max 1 R < ‖x‖}
  have hu : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hv : IsOpen V := isOpen_lt continuous_const continuous_norm
  have u : a • e ∈ U := by simpa only [U, Set.mem_setOf_eq, norm_axis pos] using And.intro pos ar
  have v : a⁻¹ • e ∈ V := by
    change max 1 R < ‖a⁻¹ • e‖
    rw [norm_axis (inv_pos.mpr pos)]
    exact (lt_inv_comm₀ rp pos).mpr far
  obtain ⟨p, good, _, left, right⟩ := pair.realize (by omega) (by omega) hu hv u v
  refine ⟨p, package (by omega) (by omega) good left right ?_⟩
  exact Set.disjoint_left.mpr fun _ hx hy =>
    (lt_min_iff.mp hx.2).2.not_ge ((le_max_left _ _).trans (le_of_lt hy))

/-- All sites can lie in a prescribed open cap. Each side of the unit
sphere contains a full cluster arbitrarily close to the pole. -/
theorem unit_concentrated (hd : 3 ≤ D) (ev : Even N) (size : 4*D+4 ≤ N) :
    ∃ q : Fin N → ℝ, ∀ b : ℝ, b < 1 → ∀ r : ℝ, 0 < r →
      ∃ p, (∀ i, b < p i 1) ∧
        UnitPair p q D (Metric.ball e r ∩ {x | ‖x‖ < 1}) (Metric.ball e r ∩ {x | 1 < ‖x‖}) := by
  obtain ⟨M, hm, ⟨σ⟩⟩ := split_even (L := D+1) ev (by omega)
  refine ⟨signs σ, ?_⟩
  intro b hb r hr
  have near : ∀ᶠ a in 𝓝 (1 : ℝ), a • e ∈ Metric.ball e r ∧ a⁻¹ • e ∈ Metric.ball e r := by
    have c : ContinuousAt (fun a : ℝ => a • e) 1 := by fun_prop
    have d : ContinuousAt (fun a : ℝ => a⁻¹ • e) 1 := by fun_prop (disch := norm_num)
    exact (c.eventually (Metric.isOpen_ball.mem_nhds (by simpa using hr))).and
      (d.eventually (Metric.isOpen_ball.mem_nhds (by simpa using hr)))
  obtain ⟨a, pair, ha, pos, h, k⟩ := ((concentrated (D := D) σ (by omega) (by omega) hb).and
    ((show ∀ᶠ a in 𝓝[<] (1 : ℝ), a < 1 from self_mem_nhdsWithin).and
      (((eventually_gt_nhds zero_lt_one).and near).filter_mono
      nhdsWithin_le_nhds))).exists
  have lt : a < 1 := ha
  let U := Metric.ball e r ∩ {x | ‖x‖ < 1}
  let V := Metric.ball e r ∩ {x | 1 < ‖x‖}
  have hu : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_norm continuous_const)
  have hv : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have u : a • e ∈ U := ⟨h, by simpa only [Set.mem_setOf_eq, norm_axis pos] using lt⟩
  have v : a⁻¹ • e ∈ V := ⟨k, by
    simpa only [Set.mem_setOf_eq, norm_axis (inv_pos.mpr pos)] using (one_lt_inv₀ pos).mpr lt⟩
  obtain ⟨p, good, cap, left, right⟩ := pair.realize (by omega) (by omega) hu hv u v
  exact ⟨p, cap, package (by omega) (by omega) good left right
    (Set.disjoint_left.mpr fun _ hx hy => (show _ < (1 : ℝ) from hx.2).not_gt hy.2)⟩

end
end Max.Hypotheses.PolyMax.Realization
