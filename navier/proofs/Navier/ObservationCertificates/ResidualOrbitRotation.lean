import Navier.ObservationCertificates.ResidualOrbit
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Niven
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! A rational contracting orbit with a quadratic sign certificate and no finite cone
certificate in the same three real coordinates. -/

namespace Navier.ObservationCertificates.ResidualOrbitRotation

open scoped BigOperators
open ResidualOrbit

noncomputable section

/-- The natural three-coordinate representation of a real axis and a rotating plane. -/
def rotate (q : Circle) : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ) where
  toFun v := (v.1, (q : ℂ) * v.2)
  map_add' v w := by simp [mul_add]
  map_smul' c v := by simp [Complex.real_smul, mul_left_comm]

theorem rotate_apply (q : Circle) (v : ℝ × ℂ) :
    rotate q v = (v.1, (q : ℂ) * v.2) := rfl

theorem scaled_pow_apply (q : Circle) (decay : ℝ) (n : ℕ) (v : ℝ × ℂ) :
    ((decay • rotate q) ^ n) v = decay ^ n • rotate (q ^ n) v := by
  induction n with
  | zero => simp [rotate]
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, ih, LinearMap.smul_apply, map_smul, smul_smul]
    simp [rotate, mul_assoc]
    constructor <;> ring

/-- The signed output compares the rotating real coordinate to the invariant axis. -/
def rotationOutput : (ℝ × ℂ) →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (LinearMap.snd ℝ ℝ ℂ) - LinearMap.fst ℝ ℝ ℂ

/-- A quadratic invariant with a designated nonnegative real axis. -/
def Quadratic (v : ℝ × ℂ) : Prop :=
  0 ≤ v.1 ∧ Complex.normSq v.2 ≤ v.1 ^ 2

theorem quadratic_safe {v : ℝ × ℂ} (h : Quadratic v) : v.2.re ≤ v.1 := by
  have hn : ‖v.2‖ ≤ v.1 := by
    apply le_of_pow_le_pow_left₀ two_ne_zero h.1
    rw [Complex.sq_norm]
    exact h.2
  exact (Complex.re_le_norm _).trans hn

theorem quadratic_step (q : Circle) {decay : ℝ} (hd : 0 ≤ decay)
    {v : ℝ × ℂ} (h : Quadratic v) : Quadratic (decay • rotate q v) := by
  change 0 ≤ decay * v.1 ∧
    Complex.normSq (decay • ((q : ℂ) * v.2)) ≤ (decay * v.1) ^ 2
  refine ⟨mul_nonneg hd h.1, ?_⟩
  rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mul,
    Circle.normSq_coe, one_mul, mul_pow]
  simpa [pow_two] using mul_le_mul_of_nonneg_left h.2 (sq_nonneg decay)

private theorem dense_powers {q : Circle} (hq : ¬ IsOfFinOrder q) :
    DenseRange (fun n : ℕ => q ^ n) := by
  rw [← denseRange_zpow_iff_pow]
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  letI : Fact (0 < p) := ⟨hp⟩
  have surj : Function.Surjective (@AddCircle.toCircle p) := by
    intro z
    obtain ⟨a, ha⟩ := (AddCircle.homeomorphCircle hp.ne').surjective z
    exact ⟨a, (AddCircle.homeomorphCircle_apply hp.ne' a).symm.trans ha⟩
  obtain ⟨a, rfl⟩ := surj q
  have ha : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff']
    intro n hn hz
    apply hq (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩)
    rw [← AddCircle.toCircle_nsmul, hz, AddCircle.toCircle_zero]
  simpa only [Function.comp_def, AddCircle.toCircle_zsmul] using
    surj.denseRange.comp (AddCircle.denseRange_zsmul_iff.mpr ha) AddCircle.continuous_toCircle

private theorem norm_le_of_safe_powers {q : Circle} (hq : ¬ IsOfFinOrder q)
    (v : ℝ × ℂ) (h : ∀ n : ℕ, (rotate (q ^ n) v).2.re ≤ v.1) :
    ‖v.2‖ ≤ v.1 := by
  have allRotations (z : Circle) : ((z : ℂ) * v.2).re ≤ v.1 := by
    exact (dense_powers hq).induction_on z (isClosed_le (by fun_prop) continuous_const) h
  by_cases hz : v.2 = 0
  · simpa [hz] using allRotations 1
  let u : Circle := ⟨v.2 / (‖v.2‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    simp [norm_ne_zero_iff.mpr hz]⟩
  have hu : (u : ℂ) * (‖v.2‖ : ℂ) = v.2 := by
    exact div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  calc
    ‖v.2‖ = (((u⁻¹ : Circle) : ℂ) * v.2).re := by
      conv_rhs =>
        rw [← hu, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul,
          Complex.ofReal_re]
    _ ≤ v.1 := allRotations u⁻¹

/-- Nonnegative combinations of a fixed finite family. -/
def Generated {ι : Type*} [Fintype ι] (g : ι → ℝ × ℂ) (v : ℝ × ℂ) : Prop :=
  ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ combination g a = v

private theorem generated_pos_smul {ι : Type*} [Fintype ι] {g : ι → ℝ × ℂ}
    {v : ℝ × ℂ} {c : ℝ} (hc : 0 ≤ c) (h : Generated g v) : Generated g (c • v) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨fun i => c * a i, fun i => mul_nonneg hc (ha i), ?_⟩
  simp [combination, mul_smul, Finset.smul_sum]

private theorem generated_self {ι : Type*} [Fintype ι] (g : ι → ℝ × ℂ) (i : ι) :
    Generated g (g i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => by by_cases hj : j = i <;> simp [hj], ?_⟩
  simp_rw [combination, ite_smul, one_smul, zero_smul]
  simp

/-- A boundary ray in a cone inside the norm cone requires a generator on that ray. -/
private theorem generator_on_ray {ι : Type*} [Fintype ι] {g : ι → ℝ × ℂ}
    (hg : ∀ i, ‖(g i).2‖ ≤ (g i).1) (z : Circle) (h : Generated g (1, (z : ℂ))) :
    ∃ i, 0 < (g i).1 ∧ (g i).2 = ((g i).1 : ℂ) * (z : ℂ) := by
  obtain ⟨a, ha, hsum⟩ := h
  let gap : (ℝ × ℂ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℂ -
    Complex.reCLM.toLinearMap.comp ((LinearMap.snd ℝ ℝ ℂ).comp (rotate z⁻¹))
  have gap_eval (v : ℝ × ℂ) : gap v = v.1 - (((z⁻¹ : Circle) : ℂ) * v.2).re := rfl
  have hnorm (i : ι) : ‖((z⁻¹ : Circle) : ℂ) * (g i).2‖ ≤ (g i).1 := by
    simpa [norm_mul, Circle.norm_coe] using hg i
  have hgap (i : ι) : 0 ≤ gap (g i) := by
    rw [gap_eval]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (hnorm i))
  have parts (f : (ℝ × ℂ) →ₗ[ℝ] ℝ) : ∑ i, a i * f (g i) = f (1, (z : ℂ)) := by
    simpa only [combination, map_sum, map_smul, smul_eq_mul] using congrArg f hsum
  have tSum : ∑ i, a i * (g i).1 = 1 := parts (LinearMap.fst ℝ ℝ ℂ)
  have positivePart : ∃ i, 0 < a i * (g i).1 := by
    by_contra! h
    have := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => h i)
    linarith
  obtain ⟨i, hit⟩ := positivePart
  have hit₁ : 0 < a i := pos_of_mul_pos_left hit ((norm_nonneg _).trans (hg i))
  have hit₂ : 0 < (g i).1 := pos_of_mul_pos_right hit (ha i)
  have zeroGap : ∑ i, a i * gap (g i) = 0 := by
    rw [parts, gap_eval, ← Circle.coe_mul, inv_mul_cancel]
    simp
  have gapZero : gap (g i) = 0 := by
    have hall := (Fintype.sum_eq_zero_iff_of_nonneg (fun j => mul_nonneg (ha j) (hgap j))).mp
      zeroGap
    exact (mul_eq_zero.mp (congrFun hall i)).resolve_left hit₁.ne'
  let w : ℂ := ((z⁻¹ : Circle) : ℂ) * (g i).2
  have hre : w.re = (g i).1 := (sub_eq_zero.mp (gap_eval (g i) ▸ gapZero)).symm
  have him : w.im = 0 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg w) (hnorm i) 2
    rw [← hre] at hsq
    nlinarith [Complex.sq_norm_sub_sq_re w]
  have hw : w = ((g i).1 : ℂ) := Complex.ext (by simpa using hre) (by simpa using him)
  refine ⟨i, hit₂, ?_⟩
  calc
    (g i).2 = (z : ℂ) * w := by
      simp [w]
    _ = ((g i).1 : ℂ) * (z : ℂ) := by rw [hw, mul_comm]

/-- Even a positive block length cannot give a finite cone for an infinite-order rotation. -/
theorem no_finite_cone {ι : Type*} [Fintype ι] {q : Circle} (hq : ¬ IsOfFinOrder q)
    {period : ℕ} (hp : 0 < period) {decay : ℝ} (hd : 0 < decay)
    (g : ι → ℝ × ℂ) (start : Circle) (height : ℝ) (hh : 0 < height)
    (entry : Generated g (height • (1, (start : ℂ))))
    (advance : ∀ v, Generated g v → Generated g (decay • rotate (q ^ period) v))
    (safe : ∀ v, Generated g v → v.2.re ≤ v.1) : False := by
  classical
  let block := q ^ period
  have hb : ¬ IsOfFinOrder block := by
    rintro b
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp b
    apply hq (isOfFinOrder_iff_pow_eq_one.mpr ⟨period * n, Nat.mul_pos hp hn, ?_⟩)
    rwa [pow_mul]
  have step (v : ℝ × ℂ) (hv : Generated g v) : Generated g (rotate block v) := by
    simpa only [smul_smul, one_smul, inv_mul_cancel₀ hd.ne'] using
      generated_pos_smul (inv_nonneg.mpr hd.le) (advance v hv)
  have orbit (v : ℝ × ℂ) (hv : Generated g v) (n : ℕ) :
      Generated g (rotate (block ^ n) v) := by
    induction n with
    | zero => simpa [rotate] using hv
    | succ n ih => simpa [rotate, pow_succ', mul_assoc] using step _ ih
  have generatorBound (i : ι) : ‖(g i).2‖ ≤ (g i).1 :=
    norm_le_of_safe_powers hb _ (fun n => safe _ (orbit _ (generated_self g i) n))
  have hstart : Generated g (1, (start : ℂ)) := by
    simpa only [smul_smul, one_smul, inv_mul_cancel₀ hh.ne'] using
      generated_pos_smul (inv_nonneg.mpr hh.le) entry
  have rays (n : ℕ) := generator_on_ray generatorBound (block ^ n * start)
    (by simpa [rotate] using orbit _ hstart n)
  choose idx hpos hdir using rays
  have hinj : Function.Injective idx := by
    intro n m hnm
    apply (injective_pow_iff_not_isOfFinOrder.mpr hb)
    apply mul_right_cancel (b := start)
    apply Circle.coe_injective
    have hm := hdir m
    rw [← hnm, hdir n] at hm
    exact mul_left_cancel₀ (by exact_mod_cast (hpos n).ne') hm
  exact (Finite.of_injective idx hinj).false

/-- The rational unit rotation with real and imaginary parts 3/5 and 4/5. -/
def rationalRotation : Circle :=
  ⟨⟨3 / 5, 4 / 5⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    have hs : ‖(⟨3 / 5, 4 / 5⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg (⟨3 / 5, 4 / 5⟩ : ℂ)]⟩

theorem rationalRotation_infinite_order : ¬ IsOfFinOrder rationalRotation := by
  intro h
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hint (z : Circle) (hz : z ^ n = 1) : IsIntegral ℤ (z : ℂ) := by
    apply IsIntegral.of_pow hn
    simpa only [← Circle.coe_pow, hz, Circle.coe_one] using (isIntegral_one : IsIntegral ℤ (1 : ℂ))
  have hval : (rationalRotation : ℂ) + ((rationalRotation⁻¹ : Circle) : ℂ) = (6 / 5 : ℚ) := by
    rw [Circle.coe_inv_eq_conj]
    apply Complex.ext <;> norm_num [rationalRotation]
  have hsum := (hint _ hpow).add (hint rationalRotation⁻¹ (by rw [inv_pow, hpow, inv_one]))
  obtain ⟨k, hk⟩ := (IsIntegral.exists_int_iff_exists_rat hsum).mp ⟨6 / 5, hval⟩
  rw [hval] at hk
  have hre := congrArg Complex.re hk
  have hreal : (6 : ℝ) / 5 = (k : ℝ) := by simpa using hre
  have hmul : (5 : ℤ) * k = 6 := by
    exact_mod_cast (show (5 : ℝ) * (k : ℝ) = 6 by linarith)
  omega

/-- The rational rotating orbit admits the quadratic certificate. -/
theorem rational_rotation_quadratic {decay : ℝ} (hd : 0 ≤ decay) (n : ℕ) :
    Quadratic (((decay • rotate rationalRotation) ^ n) (1, 1)) := by
  induction n with
  | zero => simp [Quadratic]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact quadratic_step rationalRotation hd ih

theorem rational_rotation_sign {decay : ℝ} (hd : 0 ≤ decay) (n : ℕ) :
    0 ≤ decay ^ n * (1 - (((rationalRotation ^ n : Circle) : ℂ).re)) := by
  have h := quadratic_safe (rational_rotation_quadratic hd n)
  rw [scaled_pow_apply] at h
  rw [rotate_apply, mul_one] at h
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one] at h
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at h
  rwa [mul_sub, mul_one, sub_nonneg]

/-- Every positive block period still requires infinitely many rays in the natural
representation. This obstruction concerns this realization. -/
theorem no_rational_rotation_block {ι : Type*} [Fintype ι] {decay : ℝ} (hd : 0 < decay)
    {entryTime period : ℕ} (periodPos : 0 < period) :
    IsEmpty (BlockOrbitWitness (decay • rotate rationalRotation) rotationOutput
      (1, 1) entryTime period ι) := by
  constructor
  intro witness
  let T := decay • rotate rationalRotation
  refine no_finite_cone rationalRotation_infinite_order periodPos (pow_pos hd period)
    witness.generators (rationalRotation ^ entryTime) (decay ^ entryTime) (pow_pos hd entryTime)
    ?_ ?_ ?_
  · refine ⟨witness.entryCoefficients, witness.entry_nonneg, ?_⟩
    simpa only [scaled_pow_apply, rotate_apply, mul_one] using witness.entry_eq.symm
  · intro v hv
    obtain ⟨a, ha, hsum⟩ := hv
    refine ⟨fun j => ∑ i, a i * witness.blockCoefficients i j, fun j =>
      Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (witness.block_nonneg i j)), ?_⟩
    rw [← map_combination (T ^ period) _ _ _ witness.block_eq, hsum]
    exact scaled_pow_apply rationalRotation decay period v
  · intro v hv
    obtain ⟨a, ha, hsum⟩ := hv
    have phaseZero (i : ι) : rotationOutput (witness.generators i) ≤ 0 := by
      simpa using witness.residue_safe ⟨0, periodPos⟩ i
    apply sub_nonpos.mp
    change rotationOutput v ≤ 0
    rw [← hsum]
    simp only [combination, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (ha i) (phaseZero i))

end

end Navier.ObservationCertificates.ResidualOrbitRotation
