import Max.Hypotheses.PolyMax.Cauchy.Bound

/-! # Prescribing all projective vanishing orders

Fix the poles. Any choice of nonnegative integer orders away from them,
including an order at infinity, of total size `n - 1`, is attained by
some choice of nonzero signed weights. The sharp upper bound forces all
weights to be nonzero and precludes any further vanishing.
-/

namespace Max.Hypotheses.PolyMax.Cauchy

open Axial Finset
open scoped ENat

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {m z : ℕ} {s : Finset ℝ} {k : ℝ → ℕ}

private abbrev Orders (s : Finset ℝ) (k : ℝ → ℕ) (z : ℕ) :=
  (Σ x : s, Fin (k x)) ⊕ Fin z

private def constraints (a : ι → ℝ) (m : ℕ) (s : Finset ℝ) (k : ℝ → ℕ) (z : ℕ) :
    (ι → ℝ) →ₗ[ℝ] (Orders s k z → ℝ) where
  toFun c := Sum.elim (fun r => reciprocalSum univ a c (m + r.2.val) r.1)
    (fun j => iteratedDeriv j.val (atInfinity univ a c m) 0)
  map_add' c d := by
    ext (r | j)
    · simp [reciprocalSum, add_mul, sum_add_distrib]
    · have e : atInfinity univ a (c + d) m =
          atInfinity univ a c m + atInfinity univ a d m := by
        funext x
        simp [atInfinity, add_mul, sum_add_distrib]
      simp only [Sum.elim_inr, Pi.add_apply, e,
        iteratedDeriv_add (analytic_infinity univ a c m).contDiffAt
          (analytic_infinity univ a d m).contDiffAt]
  map_smul' t c := by
    ext (r | j)
    · simp [reciprocalSum, mul_sum, mul_assoc]
    · have e : atInfinity univ a (t • c) m = fun x => t * atInfinity univ a c m x := by
        funext x
        simp [atInfinity, mul_sum, mul_assoc]
      simp only [Sum.elim_inr, e, iteratedDeriv_const_mul_field, RingHom.id_apply,
        Pi.smul_apply, smul_eq_mul]

private theorem realise (hm : 0 < m) (away : ∀ x ∈ s, ∀ i, x ≠ a i)
    (size : z + (∑ x ∈ s, k x) + 1 = Fintype.card ι) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ z ≤ analyticOrderAt (atInfinity univ a c m) 0 ∧
      ∀ x ∈ s, ↑(k x) ≤ analyticOrderAt (reciprocalSum univ a c m) x := by
  let L := constraints a m s k z
  have less : ¬ Function.Injective L := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum, Fintype.card_sigma,
      Fintype.card_fin] at le
    simp only [Fintype.card_fin] at le
    rw [← sum_subtype s (fun _ => Iff.rfl) k] at le
    omega
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at less
  push Not at less
  obtain ⟨c, van, nz⟩ := less
  refine ⟨c, nz, ?_, ?_⟩
  · rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analytic_infinity _ _ _ _)]
    exact fun j hj => congrFun van (.inr ⟨j, hj⟩)
  intro x hx
  have off (i) (_ : i ∈ (univ : Finset ι)) := away x hx i
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analytic_sum off _ _)]
  exact fun j hj => (iterated_sum_eq_zero_iff hm off c j).mpr
    (congrFun van (.inl ⟨⟨x, hx⟩, ⟨j, hj⟩⟩))

/-- Prescribe the exact orders of the scalar signed reciprocal sum at
any pole-free finite sample and at infinity. All other finite orders are
zero off the poles. The weights can have either sign. -/
theorem prescribe_orders (ha : Function.Injective a) (hm : 0 < m) (even : Even m)
    (away : ∀ x ∈ s, ∀ i, x ≠ a i)
    (size : z + (∑ x ∈ s, k x) + 1 = Fintype.card ι) :
    ∃ c : ι → ℝ, (∀ i, c i ≠ 0) ∧ analyticOrderAt (atInfinity univ a c m) 0 = ↑z ∧
      ∀ x, (∀ i, x ≠ a i) →
        analyticOrderAt (reciprocalSum univ a c m) x = ↑(if x ∈ s then k x else 0) := by
  classical
  obtain ⟨c, nz, inf, fit⟩ := realise hm away size
  let I := univ.filter fun i => c i ≠ 0
  have ne : I.Nonempty := by
    by_contra h
    apply nz
    ext i
    by_contra p
    exact h ⟨i, mem_filter.mpr ⟨mem_univ _, p⟩⟩
  have nonzero (i) (hi : i ∈ I) := (mem_filter.mp hi).2
  have eq : reciprocalSum I a c m = reciprocalSum univ a c m := by
    funext x
    exact sum_filter_of_ne fun i _ h => left_ne_zero_of_mul h
  have eq' : atInfinity I a c m = atInfinity univ a c m := by
    funext x
    exact sum_filter_of_ne fun i _ h => left_ne_zero_of_mul h
  have bd (t : Finset ℝ) (ht : ∀ x ∈ t, ∀ i, x ≠ a i) :
      analyticOrderAt (atInfinity univ a c m) 0 +
        ∑ x ∈ t, analyticOrderAt (reciprocalSum univ a c m) x ≤ ((I.card - 1 : ℕ) : ℕ∞) := by
    rw [← eq', ← eq]
    exact Cauchy.projective_order_bound ne ha.injOn nonzero hm even t fun x hx i _ => ht x hx i
  have lo : ↑(∑ x ∈ s, k x) ≤ ∑ x ∈ s, analyticOrderAt (reciprocalSum univ a c m) x := by
    rw [Nat.cast_sum]
    exact sum_le_sum fit
  have total : z + (∑ x ∈ s, k x) ≤ I.card - 1 := by
    refine ENat.coe_le_coe.mp ?_
    rw [Nat.cast_add]
    exact (add_le_add inf lo).trans (bd s away)
  have pos := card_pos.mpr ne
  have full : I = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  have exactSize : I.card - 1 = z + (∑ x ∈ s, k x) := by rw [full, card_univ]; omega
  rw [exactSize] at bd
  simp only [Nat.cast_add] at bd
  refine ⟨c, fun i => nonzero i (by rw [full]; exact mem_univ _), le_antisymm ?_ inf,
    exact_orders (D := {x | ∀ i, x ≠ a i}) away fit ?_⟩
  · exact (ENat.add_le_add_iff_right (ENat.coe_ne_top _)).mp
      ((add_le_add_right lo _).trans (bd s away))
  intro t ht
  exact (ENat.add_le_add_iff_left (ENat.coe_ne_top _)).mp
    ((add_le_add_left inf _).trans (bd t ht))

end
end Max.Hypotheses.PolyMax.Cauchy
