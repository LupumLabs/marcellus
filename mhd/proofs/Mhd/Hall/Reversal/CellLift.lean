import Mhd.Hall.Reversal.Companion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Periodic cell inverse and signed Hall lift

The first-order equation is integrated after multiplication by the positive
Bloch phase. The identity holds across every subinterval of the cell, including
those that cross jumps. Periodicity is imposed on the ordinary field and on
a continuous representative of the total flux.
-/

namespace Mhd.HallReversal.CellLift

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

variable {θ ε ν : ℝ} {f h : ℝ → ℂ} {K : ℝ → ℝ}

/-- The gauge for the covariant derivative ∂ + iθ. -/
def gauge (θ s : ℝ) := Complex.exp ((↑(θ * s) : ℂ) * Complex.I)

@[simp] theorem gauge_zero (θ : ℝ) : gauge θ 0 = 1 := by simp [gauge]

@[simp] theorem gauge_norm (θ s : ℝ) : ‖gauge θ s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem gauge_ne_zero (θ s : ℝ) : gauge θ s ≠ 0 := Complex.exp_ne_zero _

theorem gauge_neg (θ s : ℝ) : gauge (-θ) s = (gauge θ s)⁻¹ := by
  simp only [gauge, neg_mul, Complex.ofReal_neg, Complex.exp_neg]

theorem gauge_deriv (θ s : ℝ) :
    HasDerivAt (gauge θ) (gauge θ s * (θ * Complex.I)) s := by
  simpa only [mul_one] using! (((hasDerivAt_id' s).const_mul θ).ofReal_comp.mul_const Complex.I).cexp

theorem gauge_continuous (θ : ℝ) : Continuous (gauge θ) :=
  continuous_iff_continuousAt.mpr fun s ↦ (gauge_deriv θ s).continuousAt

theorem gauge_im_pos (hθ : θ ∈ Ioo 0 Real.pi) : 0 < (gauge θ 1).im := by
  simpa [gauge, Complex.exp_ofReal_mul_I_im] using Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

theorem phase_ne_one (hθ : θ ∈ Ioo 0 Real.pi) : gauge θ 1 ≠ 1 := by
  intro he
  have := gauge_im_pos hθ
  simp [he] at this

/-- The phase-weighted load integrated from the cut to s. -/
def moment (θ : ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..s, gauge θ y * f y

/-- Ordinary periodic solution, with the positive phase in the denominator. -/
def primitive (θ : ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  gauge (-θ) s * (moment θ f s + moment θ f 1 / (gauge θ 1 - 1))

/-- Integrated first-order equation. Both directions of traversal are allowed. -/
structure Solves (θ : ℝ) (h f : ℝ → ℂ) : Prop where
  integrable : IntervalIntegrable f volume 0 1
  seam : h 1 = h 0
  increment : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
    gauge θ b * h b - gauge θ a * h a = ∫ y in a..b, gauge θ y * f y

private theorem subinterval {a b : ℝ} (hf : IntervalIntegrable f volume 0 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume a b := by
  apply hf.mono_set
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc ha hb

private theorem weighted (θ : ℝ) (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun y ↦ gauge θ y * f y) volume 0 1 :=
  hf.continuousOn_mul (gauge_continuous θ).continuousOn

theorem gauge_primitive (θ : ℝ) (f : ℝ → ℂ) (s : ℝ) :
    gauge θ s * primitive θ f s = moment θ f s + moment θ f 1 / (gauge θ 1 - 1) := by
  rw [primitive, gauge_neg, ← mul_assoc, mul_inv_cancel₀ (gauge_ne_zero _ _), one_mul]

theorem primitive_seam (hθ : θ ∈ Ioo 0 Real.pi) (f : ℝ → ℂ) :
    primitive θ f 1 = primitive θ f 0 := by
  have h₁ := sub_ne_zero.mpr (phase_ne_one hθ)
  apply mul_left_cancel₀ (gauge_ne_zero θ 1)
  rw [gauge_primitive, primitive, gauge_zero, one_mul, show moment θ f 0 = 0 by simp [moment]]
  field_simp
  ring

theorem primitive_solves (hθ : θ ∈ Ioo 0 Real.pi) (hf : IntervalIntegrable f volume 0 1) :
    Solves θ (primitive θ f) f := by
  refine ⟨hf, primitive_seam hθ f, fun a ha b hb ↦ ?_⟩
  rw [gauge_primitive, gauge_primitive, add_sub_add_right_eq_sub, sub_eq_iff_eq_add',
    moment, moment]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (subinterval (weighted θ hf) (left_mem_Icc.mpr zero_le_one) ha)
    (subinterval (weighted θ hf) ha hb)).symm

theorem primitive_unique (hθ : θ ∈ Ioo 0 Real.pi) (hh : Solves θ h f) :
    EqOn h (primitive θ f) (Icc 0 1) := by
  have inc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : gauge θ s * h s - h 0 = moment θ f s := by
    simpa only [gauge_zero, one_mul, moment] using hh.increment 0 (left_mem_Icc.mpr zero_le_one) s hs
  have h₀ : h 0 = moment θ f 1 / (gauge θ 1 - 1) := by
    apply (eq_div_iff (sub_ne_zero.mpr (phase_ne_one hθ))).mpr
    rw [← inc 1 (right_mem_Icc.mpr zero_le_one), hh.seam]
    ring
  intro s hs
  apply mul_left_cancel₀ (gauge_ne_zero θ s)
  rw [gauge_primitive, ← h₀]
  exact sub_eq_iff_eq_add.mp (inc s hs)

theorem Solves.scale (hh : Solves θ h f) (a : ℂ) :
    Solves θ (fun s ↦ a * h s) (fun s ↦ a * f s) := by
  refine ⟨hh.integrable.const_mul a, by rw [hh.seam], fun x hx y hy ↦ ?_⟩
  simp_rw [mul_left_comm (gauge θ _) a]
  rw [← mul_sub, hh.increment x hx y hy, intervalIntegral.integral_const_mul]

private theorem gauge_ac (θ : ℝ) : AbsolutelyContinuousOnInterval (gauge θ) 0 1 := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  change ContDiffOn ℝ 1 (fun s ↦ Complex.exp (Complex.ofRealCLM (θ * s) * Complex.I)) _
  fun_prop

/-- Absolute continuity follows from the increments by comparison with the
real indefinite integral of the norm. -/
theorem Solves.ac (hh : Solves θ h f) : AbsolutelyContinuousOnInterval h 0 1 := by
  let u := fun s ↦ gauge θ s * h s
  have hu : AbsolutelyContinuousOnInterval u 0 1 := by
    have hn := hh.integrable.norm.absolutelyContinuousOnInterval_intervalIntegral
      (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rw [absolutelyContinuousOnInterval_iff] at hn ⊢
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hn ε hε
    refine ⟨δ, hδ, fun E hE hlen ↦ lt_of_le_of_lt (Finset.sum_le_sum ?_) (hbound E hE hlen)⟩
    intro i hi
    obtain ⟨hx, hy⟩ := hE.1 i hi
    rw [uIcc_of_le zero_le_one] at hx hy
    rw [dist_eq_norm, Real.dist_eq, sub_eq_iff_eq_add'.mpr
      (intervalIntegral.integral_add_adjacent_intervals
        (hh.integrable.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc (hE.1 i hi).2))
        (hh.integrable.norm.mono_set (uIcc_subset_uIcc (hE.1 i hi).2 (hE.1 i hi).1))).symm]
    dsimp only [u]
    rw [hh.increment _ hy _ hx]
    simpa only [norm_mul, gauge_norm, one_mul] using
      (intervalIntegral.norm_integral_le_abs_integral_norm
        (f := fun y ↦ gauge θ y * f y) (a := (E.2 i).2) (b := (E.2 i).1) (μ := volume))
  have he : gauge (-θ) • u = h := by
    funext s
    change gauge (-θ) s * (gauge θ s * h s) = h s
    rw [gauge_neg, inv_mul_cancel_left₀ (gauge_ne_zero _ _)]
  rw [← he]
  exact (gauge_ac (-θ)).smul hu

/-- Measure on the closed unit cell. Endpoints have measure zero. -/
abbrev cell := (volume : Measure ℝ).restrict (Icc 0 1)

private theorem ae_deriv_integral (hf : IntervalIntegrable f volume 0 1) :
    ∀ᵐ s ∂cell, HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, f t) (f s) s := by
  have hr : IntervalIntegrable (fun x ↦ (f x).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩
  have hi : IntervalIntegrable (fun x ↦ (f x).im) volume 0 1 :=
    ⟨Complex.imCLM.integrable_comp hf.1, Complex.imCLM.integrable_comp hf.2⟩
  rw [cell, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hr.ae_hasDerivAt_integral, hi.ae_hasDerivAt_integral,
    show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff],
    show ∀ᵐ x : ℝ, x ≠ 1 by simp [ae_iff]] with s hs ht h₀ h₁
  intro hs'
  have hmem : s ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have hd := (hs hmem 0 left_mem_uIcc).ofReal_comp.add
    ((ht hmem 0 left_mem_uIcc).ofReal_comp.mul_const Complex.I)
  rw [Complex.re_add_im] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hs'.1 (Ne.symm h₀)) (lt_of_le_of_ne hs'.2 h₁)]
    with x hx
  have hint := subinterval hf (left_mem_Icc.mpr zero_le_one) hx
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  have him := Complex.imCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  simp only [Pi.add_apply, hre, him, Complex.re_add_im]

theorem Solves.ae_deriv (hh : Solves θ h f) :
    ∀ᵐ s ∂cell, HasDerivAt h (f s - θ * Complex.I * h s) s := by
  have hd := ae_deriv_integral (weighted θ hh.integrable)
  rw [cell, ae_restrict_iff' measurableSet_Icc] at hd ⊢
  filter_upwards [hd, show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff],
    show ∀ᵐ x : ℝ, x ≠ 1 by simp [ae_iff]] with s hs h₀ h₁
  intro hmem
  have he (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      moment θ f x + gauge θ 0 * h 0 = gauge θ x * h x :=
    (sub_eq_iff_eq_add.mp (hh.increment 0 (left_mem_Icc.mpr zero_le_one) x hx)).symm
  have hm : HasDerivAt (moment θ f) (gauge θ s * f s) s := hs hmem
  refine (((gauge_deriv (-θ) s).mul (hm.add_const (gauge θ 0 * h 0))).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · rw [he s hmem, Complex.ofReal_neg, gauge_neg]
    have := gauge_ne_zero θ s
    field_simp
    ring
  · filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hmem.1 (Ne.symm h₀)) (lt_of_le_of_ne hmem.2 h₁)]
      with x hx
    rw [Pi.mul_apply, he x hx, gauge_neg, inv_mul_cancel_left₀ (gauge_ne_zero _ _)]

/-- The one-dimensional periodic Sobolev condition on a representative. -/
structure PeriodicH1 (u : ℝ → ℂ) : Prop where
  ac : AbsolutelyContinuousOnInterval u 0 1
  seam : u 1 = u 0
  square : MemLp u 2 cell
  deriv_square : MemLp (deriv u) 2 cell

private theorem square_of_continuous (hh : ContinuousOn h (Icc 0 1)) : MemLp h 2 cell := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  exact MemLp.of_bound (hh.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono hC)

private theorem integrable_of_square (hf : MemLp f 2 cell) : IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (hf.integrable (by norm_num))

theorem Solves.periodicH1 (hh : Solves θ h f) (hf : MemLp f 2 cell) : PeriodicH1 h := by
  have hc := hh.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at hc
  have h₂ := square_of_continuous hc
  refine ⟨hh.ac, hh.seam, h₂, (hf.sub (h₂.const_mul (θ * Complex.I))).ae_eq ?_⟩
  filter_upwards [hh.ae_deriv] with s hs using hs.deriv.symm

def covariant (θ : ℝ) (u : ℝ → ℂ) (x : ℝ) := deriv u x + θ * Complex.I * u x

theorem Solves.covariant_eq (hh : Solves θ h f) : covariant θ h =ᵐ[cell] f := by
  filter_upwards [hh.ae_deriv] with s hs
  rw [covariant, hs.deriv, sub_add_cancel]

/-- A graph certificate for A = (i/ε)(-Dθ c Dθ), including a periodic
representative p of the total flux. -/
structure HasGenerator (θ ε : ℝ) (c u p g : ℝ → ℂ) : Prop where
  field : PeriodicH1 u
  flux : PeriodicH1 p
  constitutive : (fun s ↦ c s * covariant θ u s) =ᵐ[cell] p
  action : (fun s ↦ Complex.I / ε * (-covariant θ p s)) =ᵐ[cell] g

def material (ν : ℝ) (K : ℝ → ℝ) (s : ℝ) : ℂ := K s + ν * Complex.I

def reciprocal (ν : ℝ) (K : ℝ → ℝ) (s : ℝ) : ℂ := (material ν K s)⁻¹

theorem material_norm (ν : ℝ) (K : ℝ → ℝ) (s : ℝ) : ν ≤ ‖material ν K s‖ := by
  simpa [material] using Complex.im_le_norm (material ν K s)

theorem material_reciprocal (hν : 0 < ν) (K : ℝ → ℝ) (s : ℝ) :
    material ν K s * reciprocal ν K s = 1 :=
  mul_inv_cancel₀ (norm_pos_iff.mp (hν.trans_le (material_norm ν K s)))

theorem reciprocal_bound (hν : 0 < ν) (K : ℝ → ℝ) (s : ℝ) :
    ‖reciprocal ν K s‖ ≤ ν⁻¹ := by
  rw [reciprocal, norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hν (material_norm ν K s)

private theorem reciprocal_square (hν : 0 < ν) (hK : Measurable K)
    (hh : ContinuousOn h (Icc 0 1)) :
    MemLp (fun s ↦ reciprocal ν K s * h s) 2 cell := by
  have hm : Measurable (reciprocal ν K) := by
    unfold reciprocal material
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine MemLp.of_bound (hm.aestronglyMeasurable.mul
    (hh.aestronglyMeasurable measurableSet_Icc)) (ν⁻¹ * C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul (reciprocal_bound hν K s) (hC s hs) (norm_nonneg _) (by positivity)

/-- The two solves use the same positive phase. -/
def lift (θ ε : ℝ) (ρ f : ℝ → ℂ) (s : ℝ) :=
  -(ε : ℂ) * primitive θ (fun x ↦ ρ x * primitive θ f x) s

def signedFlux (θ ε : ℝ) (f : ℝ → ℂ) (s : ℝ) := -(ε : ℂ) * primitive θ f s

/-- The integrated lift equations apply to arbitrary integrable reciprocals.
In particular, a discontinuous reciprocal does not impose derivative matching. -/
theorem lift_solves {ρ : ℝ → ℂ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hρ : IntervalIntegrable ρ volume 0 1) (hf : IntervalIntegrable f volume 0 1) (ε : ℝ) :
    Solves θ (lift θ ε ρ f) (fun x ↦ -(ε : ℂ) * (ρ x * primitive θ f x)) ∧
    Solves θ (signedFlux θ ε f) (fun x ↦ -(ε : ℂ) * f x) :=
  ⟨(primitive_solves hθ
    (hρ.mul_continuousOn (primitive_solves hθ hf).ac.continuousOn)).scale _,
    (primitive_solves hθ hf).scale _⟩

/-- For all square-integrable loads and any measurable real profile at
positive resistivity, the two primitives give a domain field with A j = i f. -/
theorem lift_generator (hθ : θ ∈ Ioo 0 Real.pi) (hε : ε ≠ 0)
    (hν : 0 < ν) (hK : Measurable K) (hf : MemLp f 2 cell) :
    HasGenerator θ ε (material ν K) (lift θ ε (reciprocal ν K) f)
      (signedFlux θ ε f) (fun s ↦ Complex.I * f s) := by
  have hq := primitive_solves hθ (integrable_of_square hf)
  have hc := hq.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at hc
  have h₂ := reciprocal_square hν hK hc
  have hj := (primitive_solves hθ (integrable_of_square h₂)).scale (-(ε : ℂ))
  have hp := hq.scale (-(ε : ℂ))
  refine ⟨hj.periodicH1 (h₂.const_mul _), hp.periodicH1 (hf.const_mul _), ?_, ?_⟩
  · filter_upwards [hj.covariant_eq] with s hs
    change covariant θ (lift θ ε (reciprocal ν K) f) s = _ at hs
    rw [hs, mul_left_comm, ← mul_assoc (material ν K s), material_reciprocal hν, one_mul]
    rfl
  · filter_upwards [hp.covariant_eq] with s hs
    change covariant θ (signedFlux θ ε f) s = _ at hs
    rw [hs]
    have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    field_simp

/-- Two-coordinate reconstruction, allowing any square-integrable shape. -/
def embed (φ : ℝ → ℂ) (z : PairState) (s : ℝ) := z 0 + φ s * z 1

/-- The input to the first solve is E B z, with B = -i H. -/
def load (φ : ℝ → ℂ) (ω d : ℝ) (z : PairState) (s : ℝ) :=
  -Complex.I * embed φ (companionGenerator ω d 0 z) s

theorem companion_generator {φ : ℝ → ℂ} (hθ : θ ∈ Ioo 0 Real.pi) (hε : ε ≠ 0)
    (hν : 0 < ν) (hK : Measurable K) (hφ : MemLp φ 2 cell) (ω d : ℝ) (z : PairState) :
    HasGenerator θ ε (material ν K) (lift θ ε (reciprocal ν K) (load φ ω d z))
      (signedFlux θ ε (load φ ω d z)) (embed φ (companionGenerator ω d 0 z)) := by
  have hint (w : PairState) : MemLp (embed φ w) 2 cell :=
    (memLp_const (w 0)).add (hφ.mul_const (w 1))
  have hf : MemLp (load φ ω d z) 2 cell := (hint _).const_mul _
  have he : (fun s ↦ Complex.I * load φ ω d z s) = embed φ (companionGenerator ω d 0 z) := by
    funext s
    rw [load, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [← he]
  exact lift_generator hθ hε hν hK hf

/-- A constant load gives an exact nonzero control for either sign test. -/
theorem primitive_one (hθ : θ ∈ Ioo 0 Real.pi) :
    EqOn (primitive θ (fun _ ↦ 1)) (fun _ ↦ (θ * Complex.I)⁻¹) (Icc 0 1) := by
  symm
  apply primitive_unique hθ
  refine ⟨continuous_const.intervalIntegrable _ _, rfl, fun a _ b _ ↦ ?_⟩
  apply Eq.symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ gauge θ s * (θ * Complex.I)⁻¹) (fun s _ ↦ ?_)
    (((gauge_continuous θ).mul continuous_const).intervalIntegrable _ _)
  apply ((gauge_deriv θ s).mul_const _).congr_deriv
  have hn : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.1.ne'
  rw [mul_assoc, mul_inv_cancel₀ (mul_ne_zero hn Complex.I_ne_zero)]

/-- The incorrect denominator keeps the positive phase inside the moment. -/
def wrongPhase (θ : ℝ) (f : ℝ → ℂ) (s : ℝ) :=
  gauge (-θ) s * (moment θ f s + moment θ f 1 / (gauge (-θ) 1 - 1))

theorem wrong_phase_residual (hθ : θ ∈ Ioo 0 Real.pi) (f : ℝ → ℂ) :
    wrongPhase θ f 1 - wrongPhase θ f 0 = (1 + gauge (-θ) 1) * moment θ f 1 := by
  have hn : gauge (-θ) 1 - 1 ≠ 0 := by
    rw [gauge_neg, sub_ne_zero, inv_ne_one]
    exact phase_ne_one hθ
  rw [wrongPhase, wrongPhase, gauge_zero, show moment θ f 0 = 0 by simp [moment]]
  field_simp
  ring

theorem wrong_phase_rejected (hθ : θ ∈ Ioo 0 Real.pi) :
    wrongPhase θ (fun _ ↦ 1) 1 ≠ wrongPhase θ (fun _ ↦ 1) 0 := by
  rw [← sub_ne_zero, wrong_phase_residual hθ]
  apply mul_ne_zero
  · intro he
    have hm := congrArg Complex.im he
    simp only [Complex.add_im, Complex.one_im, zero_add, gauge, mul_one,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.zero_im, neg_eq_zero] at hm
    exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' hm
  · intro he
    have hp := primitive_one hθ (left_mem_Icc.mpr zero_le_one)
    have hn : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.1.ne'
    simp [primitive, he, show moment θ (fun _ ↦ 1) 0 = 0 by simp [moment], hn] at hp

theorem PeriodicH1.continuous (hh : PeriodicH1 h) : ContinuousOn h (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using hh.ac.continuousOn

theorem PeriodicH1.neg (hh : PeriodicH1 h) : PeriodicH1 (-h) := by
  refine ⟨hh.ac.neg, congrArg Neg.neg hh.seam, hh.square.neg, ?_⟩
  rw [deriv.neg']
  exact hh.deriv_square.neg

private theorem covariant_neg (θ : ℝ) (h : ℝ → ℂ) (s : ℝ) :
    covariant θ (-h) s = -covariant θ h s := by
  simp only [covariant, deriv.neg, Pi.neg_apply, mul_neg, neg_add]

/-- A sign error preserves the field and flux regularity while reversing
the action of the generator. -/
theorem HasGenerator.neg {c u p g : ℝ → ℂ} (hg : HasGenerator θ ε c u p g) :
    HasGenerator θ ε c (-u) (-p) (-g) := by
  refine ⟨hg.field.neg, hg.flux.neg, ?_, ?_⟩
  · filter_upwards [hg.constitutive] with s hs
    rw [covariant_neg, mul_neg, hs, Pi.neg_apply]
  · filter_upwards [hg.action] with s hs
    rw [covariant_neg, mul_neg, hs, Pi.neg_apply]

/-- Changing the continuous representative of the flux cannot change the
generator value even when the coefficient is discontinuous. -/
theorem HasGenerator.unique {c u p q g k : ℝ → ℂ}
    (hg : HasGenerator θ ε c u p g) (hk : HasGenerator θ ε c u q k) :
    EqOn p q (Icc 0 1) ∧ g =ᵐ[cell] k := by
  have he := Measure.eqOn_Icc_of_ae_eq volume (zero_ne_one : (0 : ℝ) ≠ 1)
    (hg.constitutive.symm.trans hk.constitutive) hg.flux.continuous hk.flux.continuous
  refine ⟨he, hg.action.symm.trans (EventuallyEq.trans ?_ hk.action)⟩
  rw [cell, EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff],
    show ∀ᵐ x : ℝ, x ≠ 1 by simp [ae_iff]] with s h₀ h₁
  intro hs
  have hloc : p =ᶠ[𝓝 s] q := by
    filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hs.1 (Ne.symm h₀)) (lt_of_le_of_ne hs.2 h₁)]
      with x hx using he hx
  rw [covariant, covariant, hloc.deriv_eq, he hs]

/-- For any nonzero load, no choice of flux can repair the wrong lift sign. -/
theorem wrong_sign_rejected (hθ : θ ∈ Ioo 0 Real.pi) (hε : ε ≠ 0)
    (hν : 0 < ν) (hK : Measurable K) (hf : MemLp f 2 cell)
    (hn : ¬ f =ᵐ[cell] 0) (p : ℝ → ℂ) :
    ¬ HasGenerator θ ε (material ν K) (-lift θ ε (reciprocal ν K) f)
      p (fun s ↦ Complex.I * f s) := by
  intro hw
  have hbad := ((lift_generator hθ hε hν hK hf).neg.unique hw).2
  apply hn
  filter_upwards [hbad] with s hs
  change -(Complex.I * f s) = Complex.I * f s at hs
  have he : Complex.I * f s = 0 := by
    apply (mul_eq_zero.mp (show (2 : ℂ) * (Complex.I * f s) = 0 by
      rw [two_mul, ← neg_eq_iff_add_eq_zero]
      exact hs)).resolve_left (by norm_num)
  exact (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero

/-- A concrete wrong-sign test. Both the field and flux close periodically
for this load, but even an alternative flux cannot produce the target i. -/
theorem wrong_sign_unit (hθ : θ ∈ Ioo 0 Real.pi) (hε : ε ≠ 0)
    (hν : 0 < ν) (hK : Measurable K) (p : ℝ → ℂ) :
    ¬ HasGenerator θ ε (material ν K) (-lift θ ε (reciprocal ν K) (fun _ ↦ 1))
      p (fun _ ↦ Complex.I) := by
  have hn : ¬ (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[cell] 0 := by
    intro he
    have heq := Measure.eqOn_Icc_of_ae_eq volume (zero_ne_one : (0 : ℝ) ≠ 1)
      he continuousOn_const continuousOn_const
    exact one_ne_zero (heq (left_mem_Icc.mpr zero_le_one))
  simpa only [mul_one] using wrong_sign_rejected hθ hε hν hK (memLp_const 1) hn p

/-- Exact size of the small denominator. -/
theorem phase_distance (hθ : θ ∈ Ioo 0 Real.pi) :
    ‖gauge θ 1 - 1‖ = 2 * Real.sin (θ / 2) := by
  let z := gauge (θ / 2) 1
  have hz : z * z = gauge θ 1 := by
    simp only [z, gauge, ← Complex.exp_add, mul_one, ← add_mul, ← Complex.ofReal_add,
      add_halves]
  have hs : (↑(Real.sin (θ / 2)) : ℂ) = (z⁻¹ - z) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    simp only [z, gauge, mul_one, neg_mul, Complex.exp_neg]
  have hpos := Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1)
    ((half_lt_self hθ.1).trans hθ.2)
  have hn := congrArg norm hs
  have hzn : ‖z‖ = 1 := gauge_norm _ _
  rw [Complex.norm_real, Real.norm_of_nonneg hpos.le, norm_div, norm_mul, Complex.norm_I,
    mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
  calc
    _ = ‖z * (z⁻¹ - z)‖ := by
      rw [mul_sub, mul_inv_cancel₀ (gauge_ne_zero _ _), hz, norm_sub_rev]
    _ = _ := by
      rw [norm_mul, hzn, one_mul, hn]
      ring

/-- Splitting at s keeps the same coefficient on both pieces of the kernel. -/
theorem primitive_bound (hθ : θ ∈ Ioo 0 Real.pi) (hf : IntervalIntegrable f volume 0 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖primitive θ f s‖ ≤ (∫ y in (0 : ℝ)..1, ‖f y‖) / (2 * Real.sin (θ / 2)) := by
  let tail := ∫ y in s..(1 : ℝ), gauge θ y * f y
  have split : moment θ f s + tail = moment θ f 1 :=
    intervalIntegral.integral_add_adjacent_intervals
      (subinterval (weighted θ hf) (left_mem_Icc.mpr zero_le_one) hs)
      (subinterval (weighted θ hf) hs (right_mem_Icc.mpr zero_le_one))
  have alg : moment θ f s + moment θ f 1 / (gauge θ 1 - 1) =
      (gauge θ 1 * moment θ f s + tail) / (gauge θ 1 - 1) := by
    have := sub_ne_zero.mpr (phase_ne_one hθ)
    rw [← split]
    field_simp
    ring
  rw [primitive, alg, norm_mul, gauge_norm, one_mul, norm_div, ← phase_distance hθ]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, gauge_norm, one_mul, ← intervalIntegral.integral_add_adjacent_intervals
    (subinterval hf (left_mem_Icc.mpr zero_le_one) hs).norm
    (subinterval hf hs (right_mem_Icc.mpr zero_le_one)).norm]
  apply add_le_add
  · simpa only [norm_mul, gauge_norm, one_mul, moment] using
      (intervalIntegral.norm_integral_le_integral_norm
        (f := fun y ↦ gauge θ y * f y) (μ := volume) hs.1)
  · simpa only [norm_mul, gauge_norm, one_mul, tail] using
      (intervalIntegral.norm_integral_le_integral_norm
        (f := fun y ↦ gauge θ y * f y) (μ := volume) hs.2)

/-- Linearity on the physical cell requires no hypotheses on the chosen
extensions beyond the cut. -/
theorem primitive_combination {g : ℝ → ℂ} (θ : ℝ) (a b : ℂ)
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (he : EqOn h (fun x ↦ a * f x + b * g x) (Icc 0 1)) :
    EqOn (primitive θ h) (fun x ↦ a * primitive θ f x + b * primitive θ g x) (Icc 0 1) := by
  have hm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      moment θ h s = a * moment θ f s + b * moment θ g s := by
    have h₀ := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
    rw [moment, moment, moment, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((subinterval (weighted θ hf) h₀ hs).const_mul a)
        ((subinterval (weighted θ hg) h₀ hs).const_mul b)]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [he (uIcc_subset_Icc h₀ hs hx)]
    ring
  intro s hs
  simp only [primitive, hm s hs, hm 1 (right_mem_Icc.mpr zero_le_one)]
  ring

/-- The two actual columns need only the inner primitive of the shape and
two outer primitives. The formula reconstructs their action on every input. -/
theorem companion_columns {φ ρ : ℝ → ℂ} {ω σ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) (hω : ω ≠ 0) (hσ : σ ≠ 0) (hs : ε * ω = θ / σ)
    (hφ : IntervalIntegrable φ volume 0 1) (hρ : IntervalIntegrable ρ volume 0 1)
    (d : ℝ) (z : PairState) :
    let j₁ := fun s ↦ -Complex.I * θ / σ * primitive θ (fun x ↦ ρ x * primitive θ φ x) s
    let j₂ := fun s ↦ (d : ℂ) / ω * j₁ s + primitive θ ρ s / σ
    EqOn (lift θ ε ρ (load φ ω d z)) (fun s ↦ j₁ s * z 0 + j₂ s * z 1) (Icc 0 1) := by
  let a := Complex.I * (ω * z 0 + d * z 1)
  let b := -Complex.I * ω * z 1
  have hi := primitive_combination (h := load φ ω d z) θ a b hφ
    (show IntervalIntegrable (fun _ ↦ (1 : ℂ)) volume 0 1 from
      continuous_const.intervalIntegrable _ _) (by
        intro x _
        simp [load, embed, a, b]
        ring)
  have ho := primitive_combination (h := fun x ↦ ρ x * primitive θ (load φ ω d z) x)
    θ a (b * (θ * Complex.I)⁻¹)
    (hρ.mul_continuousOn (primitive_solves hθ hφ).ac.continuousOn) hρ (by
      intro x hx
      simp only [hi hx, primitive_one hθ hx]
      ring)
  intro j₁ j₂ s hmem
  rw [lift, ho hmem]
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  have hθ' : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.1.ne'
  have hε : (ε : ℂ) = θ / σ / ω := by
    apply (eq_div_iff hω').mpr
    exact_mod_cast hs
  dsimp only [j₁, j₂, a, b]
  rw [hε]
  field_simp
  ring

/-- Uniqueness also holds in the differential formulation, without assuming
the gauged integral identity for the competing solution. -/
theorem primitive_unique_of_ae_deriv (hθ : θ ∈ Ioo 0 Real.pi)
    (hf : IntervalIntegrable f volume 0 1) (hac : AbsolutelyContinuousOnInterval h 0 1)
    (hseam : h 1 = h 0) (hd : ∀ᵐ s ∂cell, HasDerivAt h (f s - θ * Complex.I * h s) s) :
    EqOn h (primitive θ f) (Icc 0 1) := by
  have hp := primitive_solves hθ hf
  have hac' := (gauge_ac θ).smul (hac.sub hp.ac)
  have hd' : ∀ᵐ s ∂cell, HasDerivAt (gauge θ • (h - primitive θ f)) 0 s := by
    filter_upwards [hd, hp.ae_deriv] with s hs ht
    apply ((gauge_deriv θ s).mul (hs.sub ht)).congr_deriv
    simp only [Pi.sub_apply]
    ring
  rw [cell, ae_restrict_iff' measurableSet_Icc, ← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hd'
  obtain ⟨C, hC⟩ := hac'.const_of_ae_hasDerivAt_zero hd'
  simp only [Pi.mul_apply, Pi.sub_apply, smul_eq_mul, uIcc_of_le zero_le_one] at hC
  have he := hC 1 (right_mem_Icc.mpr zero_le_one)
  rw [hseam, hp.seam] at he
  have hz := hC 0 (left_mem_Icc.mpr zero_le_one)
  rw [gauge_zero, one_mul] at hz
  rw [hz] at he
  have hzero := (mul_eq_zero.mp (show (gauge θ 1 - 1) * C = 0 by
    rw [sub_mul, he, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr (phase_ne_one hθ))
  intro s hs
  rw [hzero] at hC
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hC s hs)).resolve_left (gauge_ne_zero _ _))

/-- The inverse on square-integrable loads, including uniqueness among
absolutely continuous periodic solutions of the differential equation. -/
theorem primitive_periodicH1 (hθ : θ ∈ Ioo 0 Real.pi) (hf : MemLp f 2 cell) :
    PeriodicH1 (primitive θ f) ∧ covariant θ (primitive θ f) =ᵐ[cell] f ∧
      ∀ h : ℝ → ℂ, PeriodicH1 h → covariant θ h =ᵐ[cell] f →
        EqOn h (primitive θ f) (Icc 0 1) := by
  have hp := primitive_solves hθ (integrable_of_square hf)
  refine ⟨hp.periodicH1 hf, hp.covariant_eq, fun h hh hd ↦
    primitive_unique_of_ae_deriv hθ hp.integrable hh.ac hh.seam ?_⟩
  have hdiff : ∀ᵐ s ∂cell, DifferentiableAt ℝ h s := by
    rw [cell, ae_restrict_iff' measurableSet_Icc, ← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hh.ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [hdiff, hd] with s hs he
  exact hs.hasDerivAt.congr_deriv (eq_sub_iff_add_eq.mpr he)

end

end Mhd.HallReversal.CellLift
