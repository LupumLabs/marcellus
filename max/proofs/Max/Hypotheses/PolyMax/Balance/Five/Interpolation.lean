import Max.Hypotheses.PolyMax.Balance.Five.Isolation
import Max.Hypotheses.PolyMax.Balance.PowerKernel

/-! # Excluding interpolating lines of exceptional weights

If every normalized profile on the line lies in the range of the lift,
pull them back by a left inverse. Near the base point this yields a
continuous family of realizations. Isolation forces the line to be
constant.
-/

namespace Max.Hypotheses.PolyMax.Balance.Five

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x u : V} {s : ι → ℝ}

omit [InnerProductSpace ℝ V] in
private theorem radial_row {t : ℝ} (pos : ∀ i, 0 < 1 + t * s i) :
    radial q (PowerKernel.row (2 / 3) (square p x) s t) =
      weight p q x + t • (fun i => weight p q x i * s i) := by
  rw [← radial_square]
  funext i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, radial, PowerKernel.row, PowerKernel.value,
    Real.mul_rpow (show 0 ≤ square p x i from sq_nonneg _) (Real.rpow_nonneg (pos i).le _),
    ← Real.rpow_mul (pos i).le, show -(2 / 3 : ℝ) * (3 / 2) = -1 by norm_num,
    Real.rpow_neg_one, div_mul_eq_div_div, div_inv_eq_mul, radial]
  ring

variable [Fintype ι] [FiniteDimensional ℝ V]

/-- An isolated off-span exceptional point excludes an entire
nonconstant line of affine relations in its lifted distance space. -/
theorem slope_zero (hq : ∀ i, q i ≠ 0)
    (hx : Exceptional p q x) (hu : ∀ i, ⟪x - p i, u⟫ = 1)
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    {j : ι} (fixed : s j = 0)
    (rel : ∀ y, combine p y (fun i => weight p q x i * s i) = 0)
    (rows : ∀ t, PowerKernel.row (2 / 3) (square p x) s t ∈ LinearMap.range (lift p x)) :
    s = 0 := by
  letI : Nonempty ι := ⟨j⟩
  obtain ⟨L, hL⟩ := (lift p x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (lift_injective hx hu iso))
  have left (w : V × ℝ) : L (lift p x w) = w := LinearMap.congr_fun hL w
  let r := PowerKernel.row (2 / 3) (square p x) s
  let z (t : ℝ) := L (r t)
  have lift_z (t : ℝ) : lift p x (z t) = r t := by
    obtain ⟨w, eq⟩ := rows t
    change lift p x (L (r t)) = r t
    rw [show r t = lift p x w from eq.symm, left]
  have base : r 0 = lift p x (0, 1) := by ext; simp [r, PowerKernel.row, PowerKernel.value, lift]
  have cont : ContinuousAt r 0 := by
    apply continuousAt_pi.mpr
    intro i
    simp only [r, PowerKernel.row, PowerKernel.value]
    exact continuousAt_const.mul
      ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
        (.inl (by simp)))
  have near : Tendsto z (𝓝[≠] 0) (𝓝 (0, 1)) := by
    have h : ContinuousAt z 0 := L.continuous_of_finiteDimensional.continuousAt.comp cont
    have h₀ : z 0 = (0, 1) := by unfold z; rw [base, left]
    exact h₀ ▸ h.continuousWithinAt.tendsto
  have positive : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i, 0 < 1 + t * s i := by
    apply eventually_all.mpr
    intro i
    have ht : Continuous fun t : ℝ => 1 + t * s i := by fun_prop
    exact ht.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds (by simp))
  obtain ⟨t, ⟨h, pos⟩, ne⟩ := (((near.eventually (lift_isolated hx hu iso)).and positive).and
    (show ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 from self_mem_nhdsWithin)).exists
  have eq : radial q (r t) = weight p q x + t • (fun i => weight p q x i * s i) :=
    radial_row pos
  have zero : (z t).1 = 0 := h (fun y => by
    rw [lift_z, eq, map_add, map_smul, rel, combine_zero hx, smul_zero, zero_add])
  have hj := congrFun (lift_z t) j
  have hc : (z t).2 = 1 := by
    apply mul_right_cancel₀ (show square p x j ≠ 0 from
      pow_ne_zero 2 (dist_ne_zero.mpr (hx.1.1 j)))
    simpa [lift, zero, r, PowerKernel.row, PowerKernel.value, fixed] using hj
  rw [← lift_z, show z t = (0, 1) from Prod.ext zero hc,
    show lift p x (0, 1) = square p x by ext; simp [lift], radial_square] at eq
  have mul : (fun i => weight p q x i * s i) = 0 :=
    (smul_eq_zero.mp (left_eq_add.mp eq)).resolve_left ne
  funext i
  exact (mul_eq_zero.mp (congrFun mul i)).resolve_left
    (div_ne_zero (hq i) (pow_ne_zero 3 (dist_ne_zero.mpr (hx.1.1 i))))

end
end Max.Hypotheses.PolyMax.Balance.Five
