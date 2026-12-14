import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The analytic Fourier class on a three-torus with side lengths `L`.

Coefficients are indexed by integer modes; the physical wave vector is
`kappa L l = 2π l / L`. The weighted norm is `∑ exp(ρ |kappa l|) |z l|`. Completeness is proved
on the scaled side: the class is a closed subset of `ℓ¹` cut out by reality, zero mean and
solenoidality, and `scale` carries a summable coefficient field isometrically into `ℓ¹`. -/

namespace Navier.Stokes3Analytic

/-- Integer Fourier modes. -/
abbrev Mode := Fin 3 → ℤ

/-- Positive torus side lengths. -/
structure Lengths where
  L : Fin 3 → ℝ
  positive : ∀ i, 0 < L i

/-- Physical wave vector of a mode. -/
noncomputable def kappa (L : Lengths) (l : Mode) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => 2 * Real.pi * (l i : ℝ) / L.L i

theorem kappa_apply (L : Lengths) (l : Mode) (i : Fin 3) :
    kappa L l i = 2 * Real.pi * (l i : ℝ) / L.L i := rfl

theorem kappa_add (L : Lengths) (l m : Mode) : kappa L (l + m) = kappa L l + kappa L m := by
  ext i
  simp only [kappa_apply, PiLp.add_apply, Pi.add_apply, Int.cast_add]
  ring

theorem kappa_zero (L : Lengths) : kappa L 0 = 0 := by
  ext i
  simp [kappa_apply]

theorem kappa_neg (L : Lengths) (l : Mode) : kappa L (-l) = -kappa L l := by
  ext i
  simp only [kappa_apply, PiLp.neg_apply, Pi.neg_apply, Int.cast_neg]
  ring

theorem norm_kappa_add_le (L : Lengths) (l m : Mode) :
    ‖kappa L (l + m)‖ ≤ ‖kappa L l‖ + ‖kappa L m‖ := by
  rw [kappa_add]
  exact norm_add_le _ _

/-- Analytic weight `exp(ρ |kappa l|)`. -/
noncomputable def weight (ρ : ℝ) (L : Lengths) (l : Mode) : ℝ := Real.exp (ρ * ‖kappa L l‖)

theorem weight_pos (ρ : ℝ) (L : Lengths) (l : Mode) : 0 < weight ρ L l := Real.exp_pos _

theorem one_le_weight {ρ : ℝ} (radius : 0 ≤ ρ) (L : Lengths) (l : Mode) : 1 ≤ weight ρ L l :=
  Real.one_le_exp (mul_nonneg radius (norm_nonneg _))

theorem weight_neg (ρ : ℝ) (L : Lengths) (l : Mode) : weight ρ L (-l) = weight ρ L l := by
  simp [weight, kappa_neg]

theorem weight_add_le {ρ : ℝ} (radius : 0 ≤ ρ) (L : Lengths) (l m : Mode) :
    weight ρ L (l + m) ≤ weight ρ L l * weight ρ L m := by
  rw [weight, weight, weight, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_kappa_add_le L l m) radius

/-- Velocity Fourier coefficients. -/
abbrev Coeff := Mode → EuclideanSpace ℂ (Fin 3)

/-- Coefficients of a real field: `z (-l) = conj (z l)` componentwise. -/
def IsReal (z : Coeff) : Prop := ∀ l i, z (-l) i = starRingEnd ℂ (z l i)

/-- Zero spatial mean. -/
def MeanZero (z : Coeff) : Prop := z 0 = 0

/-- Physical divergence freedom, with `kappa` rather than the integer mode. -/
def Solenoidal (L : Lengths) (z : Coeff) : Prop :=
  ∀ l, ∑ i, ((kappa L l i : ℝ) : ℂ) * z l i = 0

/-- Weighted `ℓ¹` norm; meaningful under `InX`. -/
noncomputable def normRho (ρ : ℝ) (L : Lengths) (z : Coeff) : ℝ := ∑' l, weight ρ L l * ‖z l‖

/-- Finite weighted `ℓ¹` norm. -/
def InX (ρ : ℝ) (L : Lengths) (z : Coeff) : Prop := Summable fun l => weight ρ L l * ‖z l‖

/-- First weighted moment. -/
noncomputable def H (ρ : ℝ) (L : Lengths) (z : Coeff) : ℝ :=
  ∑' l, weight ρ L l * ‖kappa L l‖ * ‖z l‖

/-- Finite first weighted moment. -/
def InH (ρ : ℝ) (L : Lengths) (z : Coeff) : Prop :=
  Summable fun l => weight ρ L l * ‖kappa L l‖ * ‖z l‖

/-- Second weighted moment. -/
noncomputable def Q (ρ : ℝ) (L : Lengths) (z : Coeff) : ℝ :=
  ∑' l, weight ρ L l * ‖kappa L l‖ ^ 2 * ‖z l‖

/-- Finite second weighted moment. -/
def InQ (ρ : ℝ) (L : Lengths) (z : Coeff) : Prop :=
  Summable fun l => weight ρ L l * ‖kappa L l‖ ^ 2 * ‖z l‖

theorem term_nonneg (ρ : ℝ) (L : Lengths) (z : Coeff) (l : Mode) :
    0 ≤ weight ρ L l * ‖z l‖ :=
  mul_nonneg (weight_pos ρ L l).le (norm_nonneg _)

theorem normRho_nonneg (ρ : ℝ) (L : Lengths) (z : Coeff) : 0 ≤ normRho ρ L z :=
  tsum_nonneg (term_nonneg ρ L z)

theorem normRho_eq_zero_iff {ρ : ℝ} {L : Lengths} {z : Coeff} (finite : InX ρ L z) :
    normRho ρ L z = 0 ↔ z = 0 := by
  rw [normRho, ← finite.hasSum_iff, hasSum_zero_iff_of_nonneg (term_nonneg ρ L z)]
  constructor
  · intro vanishing
    funext l
    have := congrFun vanishing l
    rw [Pi.zero_apply, mul_eq_zero] at this
    rcases this with zero | zero
    · exact absurd zero (weight_pos ρ L l).ne'
    · exact norm_eq_zero.mp zero
  · rintro rfl
    funext l
    simp

theorem term_add_le (ρ : ℝ) (L : Lengths) (z w : Coeff) (l : Mode) :
    weight ρ L l * ‖(z + w) l‖ ≤ weight ρ L l * ‖z l‖ + weight ρ L l * ‖w l‖ := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos ρ L l).le

theorem InX.add {ρ : ℝ} {L : Lengths} {z w : Coeff} (hz : InX ρ L z) (hw : InX ρ L w) :
    InX ρ L (z + w) :=
  (Summable.add hz hw).of_nonneg_of_le (term_nonneg ρ L _) (term_add_le ρ L z w)

theorem normRho_add_le {ρ : ℝ} {L : Lengths} {z w : Coeff} (hz : InX ρ L z)
    (hw : InX ρ L w) : normRho ρ L (z + w) ≤ normRho ρ L z + normRho ρ L w := by
  rw [normRho, normRho, normRho, ← Summable.tsum_add hz hw]
  exact Summable.tsum_le_tsum (term_add_le ρ L z w) (hz.add hw) (Summable.add hz hw)

theorem norm_le_normRho {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ) (finite : InX ρ L z)
    (l : Mode) : ‖z l‖ ≤ normRho ρ L z :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight radius L l)).trans
    (finite.le_tsum l fun m _ => term_nonneg ρ L z m)

/-- The ambient Banach space `ℓ¹(Mode; ℂ³)`. -/
noncomputable abbrev Seq := lp (fun _ : Mode => EuclideanSpace ℂ (Fin 3)) 1

/-- Scaling by the analytic weight. -/
noncomputable def scale (ρ : ℝ) (L : Lengths) (z : Coeff) : Coeff :=
  fun l => ((weight ρ L l : ℝ) : ℂ) • z l

theorem norm_scale (ρ : ℝ) (L : Lengths) (z : Coeff) (l : Mode) :
    ‖scale ρ L z l‖ = weight ρ L l * ‖z l‖ := by
  rw [scale, norm_smul, Complex.norm_real, Real.norm_of_nonneg (weight_pos ρ L l).le]

theorem memℓp_scale_iff {ρ : ℝ} {L : Lengths} {z : Coeff} :
    Memℓp (scale ρ L z) 1 ↔ InX ρ L z := by
  rw [memℓp_gen_iff (by simp)]
  simp [norm_scale, InX]

/-- The scaled coefficient field as an element of `ℓ¹`. -/
noncomputable def toSeq (ρ : ℝ) (L : Lengths) (z : Coeff) (finite : InX ρ L z) : Seq :=
  ⟨scale ρ L z, memℓp_scale_iff.mpr finite⟩

/-- Norm identity: the `ℓ¹` norm of the scaled field is the weighted norm. -/
theorem norm_toSeq {ρ : ℝ} {L : Lengths} {z : Coeff} (finite : InX ρ L z) :
    ‖toSeq ρ L z finite‖ = normRho ρ L z := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp [toSeq, norm_scale, normRho]

/-- Recovery of coefficients from a scaled sequence. -/
noncomputable def ofSeq (ρ : ℝ) (L : Lengths) (y : Seq) : Coeff :=
  fun l => ((weight ρ L l)⁻¹ : ℂ) • y l

theorem scale_ofSeq (ρ : ℝ) (L : Lengths) (y : Seq) : scale ρ L (ofSeq ρ L y) = ⇑y := by
  funext l
  have nonzero : ((weight ρ L l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos ρ L l).ne'
  simp [scale, ofSeq, smul_smul, mul_inv_cancel₀ nonzero]

theorem ofSeq_scale (ρ : ℝ) (L : Lengths) (z : Coeff) (finite : InX ρ L z) :
    ofSeq ρ L (toSeq ρ L z finite) = z := by
  funext l
  have nonzero : ((weight ρ L l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos ρ L l).ne'
  change ((weight ρ L l : ℂ))⁻¹ • (((weight ρ L l : ℝ) : ℂ) • z l) = z l
  rw [smul_smul, inv_mul_cancel₀ nonzero, one_smul]

theorem InX.sub {ρ : ℝ} {L : Lengths} {z w : Coeff} (hz : InX ρ L z) (hw : InX ρ L w) :
    InX ρ L (z - w) :=
  (Summable.add hz hw).of_nonneg_of_le (term_nonneg ρ L _) fun l => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos ρ L l).le

/-- `toSeq` is a metric embedding for the weighted norm. -/
theorem dist_toSeq {ρ : ℝ} {L : Lengths} {z w : Coeff} (hz : InX ρ L z) (hw : InX ρ L w) :
    dist (toSeq ρ L z hz) (toSeq ρ L w hw) = normRho ρ L (z - w) := by
  have difference : toSeq ρ L z hz - toSeq ρ L w hw = toSeq ρ L (z - w) (hz.sub hw) := by
    refine lp.ext (funext fun l => ?_)
    simp [toSeq, scale, smul_sub]
  rw [dist_eq_norm, difference, norm_toSeq]

theorem inX_ofSeq (ρ : ℝ) (L : Lengths) (y : Seq) : InX ρ L (ofSeq ρ L y) := by
  rw [← memℓp_scale_iff, scale_ofSeq]
  exact y.2

theorem isReal_scale_iff (ρ : ℝ) (L : Lengths) (z : Coeff) :
    IsReal (scale ρ L z) ↔ IsReal z := by
  have nonzero : ∀ l, ((weight ρ L l : ℝ) : ℂ) ≠ 0 := fun l =>
    Complex.ofReal_ne_zero.mpr (weight_pos ρ L l).ne'
  simp only [IsReal, scale, PiLp.smul_apply, smul_eq_mul, weight_neg, map_mul,
    Complex.conj_ofReal]
  exact forall_congr' fun l => forall_congr' fun i => mul_right_inj' (nonzero l)

theorem meanZero_scale_iff (ρ : ℝ) (L : Lengths) (z : Coeff) :
    MeanZero (scale ρ L z) ↔ MeanZero z := by
  simp [MeanZero, scale, (weight_pos ρ L 0).ne']

theorem solenoidal_scale_iff (ρ : ℝ) (L : Lengths) (z : Coeff) :
    Solenoidal L (scale ρ L z) ↔ Solenoidal L z := by
  have nonzero : ∀ l, ((weight ρ L l : ℝ) : ℂ) ≠ 0 := fun l =>
    Complex.ofReal_ne_zero.mpr (weight_pos ρ L l).ne'
  have factor : ∀ l, ∑ i, ((kappa L l i : ℝ) : ℂ) * scale ρ L z l i =
      ((weight ρ L l : ℝ) : ℂ) * ∑ i, ((kappa L l i : ℝ) : ℂ) * z l i := fun l => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [scale, PiLp.smul_apply, smul_eq_mul]
    ring
  simp only [Solenoidal, factor, mul_eq_zero, nonzero, false_or]

/-- The class on the scaled side: real, mean-zero, solenoidal elements of `ℓ¹`. -/
def classSet (L : Lengths) : Set Seq := {y | IsReal ⇑y ∧ MeanZero ⇑y ∧ Solenoidal L ⇑y}

theorem continuous_coordinate (l : Mode) (i : Fin 3) : Continuous fun y : Seq => y l i :=
  (PiLp.continuous_apply 2 _ i).comp
    (lp.evalCLM ℂ (fun _ : Mode => EuclideanSpace ℂ (Fin 3)) 1 l).continuous

theorem isClosed_classSet (L : Lengths) : IsClosed (classSet L) := by
  have real : IsClosed {y : Seq | IsReal ⇑y} := by
    simp only [IsReal, Set.setOf_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun i =>
      isClosed_eq (continuous_coordinate (-l) i)
        (Complex.continuous_conj.comp (continuous_coordinate l i))
  have mean : IsClosed {y : Seq | MeanZero ⇑y} := by
    have : {y : Seq | MeanZero ⇑y} = ⋂ i, {y : Seq | y 0 i = 0} := by
      ext y
      simp only [MeanZero, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro zero i
        rw [zero]
        rfl
      · intro zero
        ext i
        exact zero i
    rw [this]
    exact isClosed_iInter fun i => isClosed_eq (continuous_coordinate 0 i) continuous_const
  have solenoidal : IsClosed {y : Seq | Solenoidal L ⇑y} := by
    simp only [Solenoidal, Set.setOf_forall]
    exact isClosed_iInter fun l => isClosed_eq
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_coordinate l i))
      continuous_const
  exact real.inter (mean.inter solenoidal)

/-- The analytic class `X_ρ` in its `ρ`-scaled representation: real, mean-zero, solenoidal
elements of `ℓ¹`. The radius enters only through `toSeq` and `ofSeq`. The subtype carries only
`MetricSpace` and `CompleteSpace`; an additive or submodule structure is a non-goal of this
slice. -/
def Xrho (_ρ : ℝ) (L : Lengths) : Type := classSet L

noncomputable instance (ρ : ℝ) (L : Lengths) : MetricSpace (Xrho ρ L) :=
  inferInstanceAs (MetricSpace (classSet L))

/-- Completeness of the analytic class. -/
instance completeSpace_Xrho (ρ : ℝ) (L : Lengths) : CompleteSpace (Xrho ρ L) := by
  haveI : IsClosed (classSet L) := isClosed_classSet L
  exact inferInstanceAs (CompleteSpace (classSet L))

/-- A summable class member as an element of `X_ρ`. -/
noncomputable def toXrho {ρ : ℝ} {L : Lengths} (z : Coeff) (finite : InX ρ L z)
    (real : IsReal z) (mean : MeanZero z) (solenoidal : Solenoidal L z) : Xrho ρ L :=
  ⟨toSeq ρ L z finite, (isReal_scale_iff ρ L z).mpr real,
    (meanZero_scale_iff ρ L z).mpr mean, (solenoidal_scale_iff ρ L z).mpr solenoidal⟩

end Navier.Stokes3Analytic

/-- info: 'Navier.Stokes3Analytic.normRho_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.normRho_eq_zero_iff

/-- info: 'Navier.Stokes3Analytic.normRho_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.normRho_add_le

/-- info: 'Navier.Stokes3Analytic.norm_toSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.norm_toSeq

/-- info: 'Navier.Stokes3Analytic.dist_toSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.dist_toSeq

/-- info: 'Navier.Stokes3Analytic.completeSpace_Xrho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.completeSpace_Xrho
