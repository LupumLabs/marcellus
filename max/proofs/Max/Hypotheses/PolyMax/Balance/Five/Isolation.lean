import Max.Hypotheses.PolyMax.Balance.Five.Geometry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! # Relative isolation and the lifted distance coordinates

Modulo a common positive factor, a neighborhood of the base vector in
the distance lift comes from a neighborhood of the off-span point.
The nonlinear coordinate change has derivative twice the identity.
This transfers isolation even at singular roots.
-/

namespace Max.Hypotheses.PolyMax.Balance.Five

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Inverse-cube weights written in squared-distance coordinates. -/
def radial (q r : ι → ℝ) (i : ι) : ℝ := q i / r i ^ (3 / 2 : ℝ)

variable {p : ι → V} {q : ι → ℝ} {x u : V}

omit [InnerProductSpace ℝ V] in
theorem radial_square : radial q (square p x) = weight p q x := by
  funext i
  rw [radial, square, ← Real.rpow_natCast_mul dist_nonneg,
    show (↑(2 : ℕ) : ℝ) * (3 / 2) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast, weight]

omit [InnerProductSpace ℝ V] in
private theorem radial_scale {c : ℝ} (hc : 0 < c) :
    weight p q x = (c ^ (3 / 2 : ℝ)) • radial q (c • square p x) := by
  rw [← radial_square]
  funext i
  rw [Pi.smul_apply, smul_eq_mul, radial, radial, Pi.smul_apply, smul_eq_mul,
    Real.mul_rpow hc.le (show 0 ≤ square p x i from sq_nonneg _)]
  have pos := Real.rpow_pos_of_pos hc (3 / 2)
  field_simp

variable [FiniteDimensional ℝ V]

private theorem shift_open (x u : V) :
    map (fun v => shift x u (x + v)) (𝓝 0) = 𝓝 0 := by
  haveI := FiniteDimensional.complete ℝ V
  let f (v : V) := (2 : ℝ) • v + ⟪v, v⟫ • u
  have h := hasStrictFDerivAt_id (𝕜 := ℝ) (0 : V)
  have deriv : HasStrictFDerivAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ V) 0 := by
    refine ((h.const_smul (2 : ℝ)).add ((h.inner ℝ h).smul_const u)).congr_fderiv ?_
    ext
    simp [fderivInnerCLM_apply]
  have surj : Function.Surjective ((2 : ℝ) • ContinuousLinearMap.id ℝ V) := by
    intro y
    refine ⟨(2 : ℝ)⁻¹ • y, ?_⟩
    simp
  have eq := deriv.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)
  simpa [shift, f, real_inner_self_eq_norm_sq] using eq

variable [Fintype ι]

/-- A nearby lifted profile whose radial weights annihilate all
displacements has to agree projectively with the base profile. -/
theorem lift_isolated (hx : Exceptional p q x) (hu : ∀ i, ⟪x - p i, u⟫ = 1)
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x) :
    ∀ᶠ z : V × ℝ in 𝓝 (0, 1),
      (∀ y, combine p y (radial q (lift p x z)) = 0) → z.1 = 0 := by
  have around : ∀ᶠ w : V in 𝓝 0, ∃ y, shift x u y = w ∧
      (∀ i, y ≠ p i) ∧ (Equilibrium p q y → y = x) := by
    rw [← shift_open x u, eventually_map]
    have lim : Tendsto (fun v : V => x + v) (𝓝 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : V)))
    have away : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
      eventually_all.mpr fun i => isOpen_ne.mem_nhds (hx.1.1 i)
    filter_upwards [lim.eventually away, lim.eventually iso] with v hv h
    exact ⟨x + v, rfl, hv, h⟩
  have lim : Tendsto (fun z : V × ℝ => z.2⁻¹ • z.1) (𝓝 (0, 1)) (𝓝 0) := by
    simpa using ((continuousAt_snd (p := ((0 : V), (1 : ℝ)))).inv₀ one_ne_zero).smul
      (continuousAt_fst (p := ((0 : V), (1 : ℝ)))) |>.tendsto
  have positive : ∀ᶠ z : V × ℝ in 𝓝 (0, 1), 0 < z.2 :=
    continuousAt_snd.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [lim.eventually around, positive] with z hz pos
  obtain ⟨y, eq, away, hy⟩ := hz
  have scale : lift p x z = z.2 • square p y := by
    rw [← expansion hu y, eq, ← map_smul]
    congr 1
    symm
    exact Prod.ext (smul_inv_smul₀ (ne_of_gt pos) z.1) (mul_one _)
  intro rel
  have e : Equilibrium p q y := by
    refine ⟨away, ?_⟩
    change combine p y (weight p q y) = 0
    rw [radial_scale pos, ← scale, map_smul, rel, smul_zero]
  rw [hy e, shift, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), smul_zero,
    zero_smul, zero_add] at eq
  exact (smul_eq_zero.mp eq.symm).resolve_left (inv_ne_zero (ne_of_gt pos))

/-- A kernel direction would give arbitrarily small exceptional
motions unless its spatial part vanishes. -/
theorem kernel_zero (hx : Exceptional p q x) (hu : ∀ i, ⟪x - p i, u⟫ = 1)
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    {v : V} {c : ℝ} (eq : lift p x (v, c) = 0) : v = 0 := by
  let f (t : ℝ) := ((0, 1) : V × ℝ) + t • (v, c)
  have near : Tendsto f (𝓝[≠] 0) (𝓝 (0, 1)) := by
    have cont : Continuous f := by unfold f; fun_prop
    simpa [f] using cont.continuousWithinAt (x := 0) (s := {(0 : ℝ)}ᶜ) |>.tendsto
  obtain ⟨t, h, ne⟩ := ((near.eventually (lift_isolated hx hu iso)).and
    (show ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 from self_mem_nhdsWithin)).exists
  have id : lift p x (0, 1) = square p x := by ext; simp [lift]
  have e : lift p x (f t) = square p x := by
    unfold f
    rw [map_add, map_smul, eq, smul_zero, add_zero, id]
  have zero := h (fun y => by rw [e, radial_square, combine_zero hx])
  change (0 : V) + t • v = 0 at zero
  exact (smul_eq_zero.mp (by simpa using zero : t • v = 0)).resolve_left ne

/-- Relative isolation suffices to guarantee linear independence of
the lifted coordinates. -/
theorem lift_injective [Nonempty ι] (hx : Exceptional p q x) (hu : ∀ i, ⟪x - p i, u⟫ = 1)
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x) :
    Function.Injective (lift p x) := by
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  rintro ⟨v, c⟩ h
  have e : lift p x (v, c) = 0 := h
  have hv := kernel_zero hx hu iso e
  let i := Classical.arbitrary ι
  have hc : c * square p x i = 0 := by simpa [hv, lift] using congrFun e i
  exact Prod.ext hv ((mul_eq_zero.mp hc).resolve_right
    (pow_ne_zero 2 (dist_ne_zero.mpr (hx.1.1 i))))

end
end Max.Hypotheses.PolyMax.Balance.Five
