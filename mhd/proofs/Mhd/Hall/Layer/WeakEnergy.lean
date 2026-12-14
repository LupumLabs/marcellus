import Mhd.Hall.Layer.CellTransfer

/-!
# Initial energy controls the whole weak orbit

Each low-pass load has conserved inverse-form energy. On tests in the range of
the inverse the cutoff error tends to zero, even before the state is known to
have finite energy. Injectivity and symmetry make these tests dense.
-/

noncomputable section

namespace Mhd.HallLayer.CellLift

open SpectralCut Filter
open CellFilter (HasEnergy)
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H →L[ℂ] H} {g d r e : ℝ}

/-- Cauchy-Schwarz for the positive form, including degenerate forms. -/
theorem potential_energy (hK : K.toLinearMap.IsPositive) (f : H) :
    HasEnergy K (K f) (√(energy K.toLinearMap f)) := by
  let form : PreInnerProductSpace.Core ℂ H := {
    inner := fun x y ↦ ⟪x, K y⟫_ℂ
    conj_inner_symm := fun x y ↦ (inner_conj_symm (K x) y).trans (hK.isSymmetric x y)
    re_inner_nonneg := hK.re_inner_nonneg_right
    add_left := fun x y z ↦ inner_add_left x y (K z)
    smul_left := fun x y c ↦ inner_smul_left x (K y) c
  }
  intro y
  rw [show ⟪K f, y⟫_ℂ = ⟪f, K y⟫_ℂ from hK.isSymmetric f y]
  exact InnerProductSpace.Core.norm_inner_le_norm (c := form) f y

private theorem cancel (hK : K.toLinearMap.IsPositive) (g : ℝ) (x y : H) (hy : K y = x) :
    ⟪x, (Complex.I * (g : ℂ)) • x⟫_ℂ +
      ⟪(Complex.I * (g : ℂ)) • y, K x⟫_ℂ = 0 := by
  have h : ⟪y, K x⟫_ℂ = ⟪x, x⟫_ℂ :=
    (hK.isSymmetric y x).symm.trans (congrArg (⟪·, x⟫_ℂ) hy)
  rw [inner_smul_right, inner_smul_left, h, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, neg_mul, add_neg_cancel]

private theorem flow_load {u : ℝ → H} (hu : WeakFlow K g u)
    (hK : K.toLinearMap.IsPositive) (q : CellFilter.Filter K r) (t : ℝ) :
    energy K.toLinearMap (q.F (u t)) = energy K.toLinearMap (q.F (u 0)) := by
  have hd (s : ℝ) : HasDerivAt (fun a ↦ ⟪q.F (u a), K (q.F (u a))⟫_ℂ) 0 s := by
    have df := (q.T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hu s)
    have dv := (q.F.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hu s)
    change HasDerivAt (fun a ↦ q.T (K (u a))) (q.T ((Complex.I * (g : ℂ)) • u s)) s at df
    change HasDerivAt (fun a ↦ q.F (K (u a))) (q.F ((Complex.I * (g : ℂ)) • u s)) s at dv
    simp only [q.T_commute, ← q.F_eq, map_smul] at df
    simp only [q.F_commute, map_smul] at dv
    simpa only [cancel hK g _ _ (q.F_eq (u s)).symm] using df.inner ℂ dv
  exact congrArg Complex.re (is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) t 0)

private theorem midpoint_load {u : ℕ → H} {d : ℕ → ℝ} (hu : WeakSchedule K d u)
    (hK : K.toLinearMap.IsPositive) (q : CellFilter.Filter K r) (n : ℕ) :
    energy K.toLinearMap (q.F (u n)) = energy K.toLinearMap (q.F (u 0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans ?_ ih
    let x := q.F (u (n + 1))
    let y := q.F (u n)
    let z := q.T (u (n + 1)) + q.T (u n)
    have hz : K z = x + y := by simp only [z, x, y, map_add, ← q.F_eq]
    have step : x - y = (Complex.I * ((d n / 2 : ℝ) : ℂ)) • z := by
      have h := congrArg q.T (hu n)
      simp only [map_sub, map_smul, map_add, q.T_commute, ← q.F_eq] at h
      rw [h, smul_smul, mul_assoc, ← div_eq_mul_inv, Complex.ofReal_div, Complex.ofReal_ofNat]
    have h : ⟪x + y, K (x - y)⟫_ℂ + ⟪x - y, K (x + y)⟫_ℂ = 0 := by
      rw [step, map_smul, hz]
      exact cancel hK (d n / 2) _ _ hz
    simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
      inner_sub_right] at h
    have eq : ⟪x, K x⟫_ℂ = ⟪y, K y⟫_ℂ := by linear_combination h / 2
    exact congrArg Complex.re eq

variable [CompleteSpace H]

private theorem propagate (hK : K.toLinearMap.IsPositive) (hinj : Function.Injective K)
    {x y : H} (he : 0 ≤ e) (hx : HasEnergy K x e)
    (same : ∀ {r : ℝ} (q : CellFilter.Filter K r),
      energy K.toLinearMap (q.F y) = energy K.toLinearMap (q.F x)) :
    HasEnergy K y e := by
  have dense : DenseRange K := by
    change Dense (K.range : Set H)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
      hK.isSymmetric.orthogonal_range, LinearMap.ker_eq_bot.mpr hinj,
      Submodule.bot_orthogonal_eq_top]
  intro z
  refine dense.induction_on z ?_ fun f ↦ ?_
  · apply isClosed_le
    · fun_prop
    · simp only [energy, ContinuousLinearMap.coe_coe]
      fun_prop
  -- The tail estimate is available on K y, regardless of the regularity of y.
  have ht : Tendsto (fun r : ℝ ↦ 2 / r * √(energy K.toLinearMap y) * ‖f‖ +
      e * √(energy K.toLinearMap (K f))) atTop (𝓝 (e * √(energy K.toLinearMap (K f)))) := by
    have lim : Tendsto (fun r : ℝ ↦ 2 / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [zero_mul, zero_add] using
      (((lim.mul_const √(energy K.toLinearMap y)).mul_const ‖f‖).add_const
        (e * √(energy K.toLinearMap (K f))))
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  let q := CellFilter.low hK hr
  have tail := (q.bounds (K y) _ (Real.sqrt_nonneg _) (potential_energy hK y)).1
  have bound : √(energy K.toLinearMap (q.F y)) ≤ e := by
    rw [same q]
    exact Real.sqrt_le_iff.mpr ⟨he, (q.bounds x e he hx).2.1⟩
  refine (norm_le_norm_sub_add _ ⟪q.V y, K f⟫_ℂ).trans (add_le_add ?_ ?_)
  · have move (v : H) : ⟪v, K f⟫_ℂ = ⟪K v, f⟫_ℂ := (hK.isSymmetric v f).symm
    rw [move, move, ← inner_sub_left, ← q.V_commute]
    exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right tail (norm_nonneg _))
  · rw [q.V_eq]
    exact (potential_energy hK (q.F y) (K f)).trans
      (mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _))

/-- The initial dual energy estimate propagates to every real time. -/
theorem WeakFlow.hasEnergy {u : ℝ → H} (hu : WeakFlow K g u)
    (hK : K.toLinearMap.IsPositive) (hinj : Function.Injective K)
    (he : 0 ≤ e) (h0 : HasEnergy K (u 0) e) (t : ℝ) : HasEnergy K (u t) e :=
  propagate hK hinj he h0 (fun q ↦ flow_load hu hK q t)

/-- Midpoint propagation uses exactly the same initial energy budget at each step. -/
theorem WeakSchedule.hasEnergy {u : ℕ → H} {d : ℕ → ℝ} (hu : WeakSchedule K d u)
    (hK : K.toLinearMap.IsPositive) (hinj : Function.Injective K)
    (he : 0 ≤ e) (h0 : HasEnergy K (u 0) e) (n : ℕ) : HasEnergy K (u n) e :=
  propagate hK hinj he h0 (fun q ↦ midpoint_load hu hK q n)

theorem WeakSteps.hasEnergy {u : ℕ → H} (hu : WeakSteps K d u)
    (hK : K.toLinearMap.IsPositive) (hinj : Function.Injective K)
    (he : 0 ≤ e) (h0 : HasEnergy K (u 0) e) (n : ℕ) : HasEnergy K (u n) e :=
  WeakSchedule.hasEnergy hu hK hinj he h0 n

end Mhd.HallLayer.CellLift
