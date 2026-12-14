import Max.Hypotheses.Electrostatics.KernelSphereEnergyLayers
import Max.Hypotheses.Electrostatics.KernelSupport

/-! # Small outer mass forces full inner rank

The difference of two successive spherical kernels reproduces a single
harmonic layer. Its diagonal gives the exact cost of that layer when
inverting a radial multiplier on a nonnegative test polynomial.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open MeasureTheory Module Finset SphereEnergy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m n b D : ℕ}

namespace SphereEnergy

/-- Reproducing vector of a single layer. -/
def layerKernel (dim : finrank ℝ V = 3) (x : UnitNode V) : (n : ℕ) → restrictions V n
  | 0 => kernel dim 0 x
  | n+1 => kernel dim (n+1) x - up (Nat.le_succ n) (kernel dim n x)

private theorem layerKernel_inner (dim : finrank ℝ V = 3) (x y : UnitNode V) (n : ℕ) :
    inner ℝ (layerKernel dim x n) (layerKernel dim y n) = (layerKernel dim y n).val x := by
  cases n with
  | zero => rw [layerKernel, reproduce]
  | succ n =>
    have eq (a : restrictions V n) :
        inner ℝ (up (Nat.le_succ n) a) (layerKernel dim y (n+1)) = 0 := by
      rw [real_inner_comm, layerKernel, inner_sub_left, reproduce, inner_up, reproduce]
      exact sub_self _
    rw [layerKernel, inner_sub_left, eq, sub_zero, reproduce]

private theorem layerKernel_diag (dim : finrank ℝ V = 3) (x : UnitNode V) (n : ℕ) :
    ‖layerKernel dim x n‖ ^ 2 = 2 * (n : ℝ) + 1 := by
  rw [← real_inner_self_eq_norm_sq, layerKernel_inner]
  cases n with
  | zero => simp [layerKernel, diagonal]
  | succ n =>
    rw [layerKernel]
    change (kernel dim (n+1) x).val x - (kernel dim n x).val x = _
    rw [diagonal, diagonal, Nat.cast_succ]
    ring

theorem layerKernel_bound (dim : finrank ℝ V = 3) (x y : UnitNode V) (n : ℕ) :
    |(layerKernel dim x n).val y| ≤ 2 * (n : ℝ) + 1 := by
  rw [← layerKernel_inner]
  apply (abs_real_inner_le_norm _ _).trans
  nlinarith only [layerKernel_diag dim x n, layerKernel_diag dim y n,
    sq_nonneg (‖layerKernel dim x n‖ - ‖layerKernel dim y n‖)]

private theorem area_rule (dim : finrank ℝ V = 3) (D : ℕ) :
    ∃ k, ∃ p : Fin k → UnitNode V, ∃ w : Fin k → ℝ, (∀ i, 0 < w i) ∧
      (∀ f g : restrictions V D, inner ℝ f g = ∑ i, w i * (f.val (p i) * g.val (p i))) ∧
      ∀ g : restrictions V D, areaMoment V D g = ∑ i, w i * g.val (p i) := by
  let e := (stdOrthonormalBasis ℝ V).reindex (finCongr dim)
  obtain ⟨k, _, p, _, hp, _, _, w, hw, _, rule⟩ := exists_area_quadrature e 0 (D+D)
  refine ⟨k, fun i => ⟨p i, hp i⟩, w, hw, ?_, ?_⟩
  · rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩
    exact (rule _ (mul_mem hf hg)).symm
  · rintro ⟨_, g, hg, rfl⟩
    exact (rule g (mono (Nat.le_add_right D D) hg)).symm

/-- Pointwise bound for the degree-n projection of any nonnegative polynomial. -/
theorem layer_projection_bound (dim : finrank ℝ V = 3) (x : UnitNode V) (hn : n ≤ D)
    (g : restrictions V D) (pos : ∀ z, 0 ≤ g.val z) :
    |inner ℝ (up hn (layerKernel dim x n)) g| ≤ (2 * (n : ℝ) + 1) * areaMoment V D g := by
  obtain ⟨k,p,w,hw,pair,area⟩ := area_rule dim D
  rw [pair, area, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_mul, abs_of_pos (hw i), abs_of_nonneg (pos (p i)), mul_left_comm _ (w i)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (layerKernel_bound dim x (p i) n) (pos _)) (hw i).le

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {r : ℝ}

private theorem outer_step_bound (dim : finrank ℝ V = 3) (hw : ∀ i, 0 ≤ w i)
    (hn : n+1 ≤ D) (g : restrictions V D) (pos : ∀ z, 0 ≤ g.val z) :
    inner ℝ (up hn (step dim x w (n+1))) g ≤
      (∑ i, w i) * ((2 * ↑(n+1 : ℕ) + 1) * areaMoment V D g) := by
  have eq : step dim x w (n+1) = ∑ i, w i • layerKernel dim (x i) (n+1) := by
    simp only [step, moment, layerKernel, map_sum, map_smul, smul_sub, sum_sub_distrib]
  rw [eq, map_sum, sum_inner, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [map_smul, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (layer_projection_bound dim _ hn g pos)) (hw i)

private theorem inner_zero (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (g : restrictions V D) :
    inner ℝ (up (Nat.zero_le D) (moment dim y v 0)) g =
      (1 - ∑ i, w i) * areaMoment V D g := by
  have eq : up (Nat.zero_le D) (moment dim y v 0) = (1 - ∑ i, w i) • one V D := by
    rw [← eq_sub_of_add_eq' (rule_mass dim rad rule), ← modes_zero dim y v, modes,
      dif_pos (Nat.zero_le _), step]
  rw [eq, real_inner_smul_left]
  obtain ⟨k,p,a,_,pair,area⟩ := area_rule dim D
  rw [pair, area]
  congr 1
  exact sum_congr rfl fun i _ => by change _ * (1 * _) = _; rw [one_mul]

/-- Lower bound obtained by restoring the inverse radial factors successively. -/
private theorem lower (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (layers : Multipliers T r (2*m))
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hD : D ≤ 2*m)
    (g : restrictions V D) (pos : ∀ z, 0 ≤ g.val z) (hn : n ≤ D) :
    (1 - (∑ i, w i) * ∑ j ∈ range (n+1), (2*j+1 : ℝ) * (r^j)⁻¹) * areaMoment V D g ≤
      inner ℝ (up hn (moment dim y v n)) g := by
  induction n with
  | zero => simp [inner_zero dim rad rule]
  | succ n ih =>
    have low := ih (by omega)
    have top := outer_step_bound (x := x) dim hw hn g pos
    rw [step_balance dim layers rule (by omega), map_smul, real_inner_smul_left, step,
      map_sub, inner_sub_left] at top
    have h := mul_le_mul_of_nonneg_left top (inv_pos.mpr (pow_pos rad.radius.1 (n+1))).le
    rw [← mul_assoc, mul_neg, inv_mul_cancel₀ (pow_pos rad.radius.1 (n+1)).ne', neg_mul,
      one_mul] at h
    rw [sum_range_succ]
    change -(_ - inner ℝ (up (show n ≤ D by omega) (moment dim y v n)) g) ≤ _ at h
    linarith only [low, h]

end SphereEnergy

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {r : ℝ}

/-- Sum of the inverse radial multipliers through degree 2b, with multiplicities. -/
def inverseDimension (r : ℝ) (b : ℕ) : ℝ :=
  ∑ j ∈ range (2*b+1), (2*j+1 : ℝ) * (r^j)⁻¹

/-- A lower bound for the ordinary inner moment on nonnegative polynomials.
Only the outer weights need a sign for this estimate. -/
theorem inner_moment_lower (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (layers : Multipliers T r (2*m))
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hb : b ≤ m)
    {g : V → ℝ} (hg : g ∈ space V (2*b)) (pos : ∀ z, ‖z‖ = 1 → 0 ≤ g z) :
    (1 - (∑ i, w i) * inverseDimension r b) *
      (⨍ z, g z.val ∂(volume : Measure V).toSphere) ≤ ∑ i, v i * g (y i).val := by
  have h := SphereEnergy.lower dim rad layers rule hw (by omega) (restrict hg)
    (fun z => pos _ z.property) le_rfl
  refine h.trans_eq ?_
  exact inner_moment dim y v (restrict hg)

/-- Below the inverse-kernel threshold every degree-b polynomial vanishing at
the inner sites vanishes identically on the sphere. -/
theorem small_mass_unisolvent (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (layers : Multipliers T r (2*m))
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hb : b ≤ m)
    (small : (∑ i, w i) * inverseDimension r b < 1) :
    Unisolvent (fun i => (y i).val) b := by
  intro f hf hz z hnorm
  have deg : f^2 ∈ space V (2*b) := mono (by omega) (pow_mem hf 2)
  have h := inner_moment_lower dim rad layers rule hw hb deg (fun _ _ => sq_nonneg _)
  simp only [Pi.pow_apply, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sum_const_zero] at h
  apply square_detects hf _ ⟨z,hnorm⟩
  apply le_antisymm (nonpos_of_mul_nonpos_right h (sub_pos.mpr small))
  rw [average_eq, smul_eq_mul]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

theorem small_mass_active_unisolvent (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (layers : Multipliers T r (2*m))
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (hb : b ≤ m)
    (small : (∑ i, w i) * inverseDimension r b < 1) :
    Unisolvent (fun i : Band.support y v => i.val.val) b := by
  obtain ⟨u, _, merged⟩ := rule.merge hv
  exact small_mass_unisolvent dim rad layers merged hw hb small

/-- Repeated sites and sites of zero total weight contribute no extra rank. -/
theorem small_mass_support (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (layers : Multipliers T r (2*m))
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (hb : b ≤ m)
    (small : (∑ i, w i) * inverseDimension r b < 1) :
    (b+1)^2 ≤ (Band.support y v).card := by
  have h := small_mass_active_unisolvent dim rad layers rule hw hv hb small
  simpa only [Fintype.card_coe] using h.card_bound (fun i => i.val.property) dim

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
