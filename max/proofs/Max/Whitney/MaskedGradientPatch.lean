import Max.Frontiers.MaskedPairing
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact half-mask counterexample on shrinking affine cubes. The zero-extended
current and field live on one Cartesian ambient space. Their distributional
identities are stated against smooth scalar tests. Application to discrete
meshes requires admission of the patch fields and mask in the respective spaces. -/

namespace Max.MaskedGradientPatch

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false

/-- Physical Cartesian coordinates with product Lebesgue measure. -/
abbrev Point := ℝ × ℝ × ℝ

abbrev Vector3 := EuclideanSpace ℝ (Fin 3)

noncomputable def bubble (t : ℝ) : ℝ := (1 - t ^ 2) ^ 2

noncomputable def bubblePrime (t : ℝ) : ℝ := 4 * t ^ 3 - 4 * t

noncomputable def bubbleSecond (t : ℝ) : ℝ := 12 * t ^ 2 - 4

private theorem hasDerivAt_bubble (t : ℝ) : HasDerivAt bubble (bubblePrime t) t := by
  refine ((((hasDerivAt_id t).pow 2).const_sub 1).pow 2).congr_deriv ?_
  norm_num [bubblePrime]
  ring

private theorem hasDerivAt_bubblePrime (t : ℝ) :
    HasDerivAt bubblePrime (bubbleSecond t) t := by
  have h := (((hasDerivAt_id t).pow 3).const_mul 4).sub ((hasDerivAt_id t).const_mul 4)
  refine h.congr_deriv ?_
  norm_num [bubbleSecond]
  ring

private theorem continuous_bubble : Continuous bubble := by unfold bubble; fun_prop

private theorem continuous_bubblePrime : Continuous bubblePrime := by unfold bubblePrime; fun_prop

private theorem continuous_bubbleSecond : Continuous bubbleSecond := by unfold bubbleSecond; fun_prop

/-- The physical bubble at half-width `s`. -/
noncomputable def profile (s t : ℝ) : ℝ := bubble (t / s)

noncomputable def profileDerivative (s t : ℝ) : ℝ := bubblePrime (t / s) / s

noncomputable def profileSecond (s t : ℝ) : ℝ := bubbleSecond (t / s) / s ^ 2

private theorem hasDerivAt_profile (s t : ℝ) :
    HasDerivAt (profile s) (profileDerivative s t) t := by
  change HasDerivAt (fun x => bubble (x / s)) (bubblePrime (t / s) / s) t
  simpa [Function.comp_def, div_eq_mul_inv] using
    (hasDerivAt_bubble (t / s)).comp t ((hasDerivAt_id t).div_const s)

private theorem hasDerivAt_profileDerivative (s t : ℝ) :
    HasDerivAt (profileDerivative s) (profileSecond s t) t := by
  have h := ((hasDerivAt_bubblePrime (t / s)).comp t ((hasDerivAt_id t).div_const s)).div_const s
  refine h.congr_deriv ?_
  simp [profileSecond, div_eq_mul_inv, pow_two, mul_assoc]

private noncomputable def tensor (f g h : ℝ → ℝ) (p : Point) : ℝ :=
  f p.1 * (g p.2.1 * h p.2.2)

noncomputable def partialX (f : Point → ℝ) (p : Point) : ℝ :=
  deriv (fun t => f (t, p.2.1, p.2.2)) p.1

noncomputable def partialY (f : Point → ℝ) (p : Point) : ℝ :=
  deriv (fun t => f (p.1, t, p.2.2)) p.2.1

noncomputable def partialZ (f : Point → ℝ) (p : Point) : ℝ :=
  deriv (fun t => f (p.1, p.2.1, t)) p.2.2

noncomputable def gradient (f : Point → ℝ) (p : Point) : Vector3 :=
  !₂[partialX f p, partialY f p, partialZ f p]

noncomputable def divergence (f : Point → Vector3) (p : Point) : ℝ :=
  partialX (fun q => f q 0) p + partialY (fun q => f q 1) p + partialZ (fun q => f q 2) p

noncomputable def curl (f : Point → Vector3) (p : Point) : Vector3 :=
  !₂[partialY (fun q => f q 2) p - partialZ (fun q => f q 1) p,
     partialZ (fun q => f q 0) p - partialX (fun q => f q 2) p,
     partialX (fun q => f q 1) p - partialY (fun q => f q 0) p]

private theorem partialX_tensor {f f' g h : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (p : Point) :
    partialX (tensor f g h) p = tensor f' g h p :=
  ((hf p.1).mul_const (g p.2.1 * h p.2.2)).deriv

private theorem partialY_tensor {f g g' h : ℝ → ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (p : Point) :
    partialY (tensor f g h) p = tensor f g' h p :=
  (((hg p.2.1).mul_const (h p.2.2)).const_mul (f p.1)).deriv

private theorem partialZ_tensor {f g h h' : ℝ → ℝ}
    (hh : ∀ z, HasDerivAt h (h' z) z) (p : Point) :
    partialZ (tensor f g h) p = tensor f g h' p :=
  (((hh p.2.2).const_mul (g p.2.1)).const_mul (f p.1)).deriv

noncomputable def stream (s : ℝ) : Point → ℝ :=
  tensor (profile s) (profile s) (profile s)

/-- The polynomial current `(∂y stream, -∂x stream, 0)` before restriction to the patch. -/
noncomputable def current (s : ℝ) (p : Point) : Vector3 :=
  !₂[tensor (profile s) (profileDerivative s) (profile s) p,
     tensor (fun t => -profileDerivative s t) (profile s) (profile s) p, 0]

/-- The scalar potential is the first component of the current. -/
noncomputable def potential (s : ℝ) : Point → ℝ :=
  tensor (profile s) (profileDerivative s) (profile s)

noncomputable def field (s : ℝ) (p : Point) : Vector3 :=
  !₂[tensor (profileDerivative s) (profileDerivative s) (profile s) p,
     tensor (profile s) (profileSecond s) (profile s) p,
     tensor (profile s) (profileDerivative s) (profileDerivative s) p]

theorem current_eq_stream_partials (s : ℝ) (p : Point) :
    current s p = !₂[partialY (stream s) p, -partialX (stream s) p, 0] := by
  rw [stream, partialY_tensor (hasDerivAt_profile s), partialX_tensor (hasDerivAt_profile s)]
  simp only [current, tensor, neg_mul]

theorem field_eq_gradient (s : ℝ) (p : Point) : field s p = gradient (potential s) p := by
  simp only [gradient, potential, field, partialX_tensor (hasDerivAt_profile s),
    partialY_tensor (hasDerivAt_profileDerivative s), partialZ_tensor (hasDerivAt_profile s)]

theorem divergence_current (s : ℝ) (p : Point) : divergence (current s) p = 0 := by
  change partialX (tensor (profile s) (profileDerivative s) (profile s)) p +
    partialY (tensor (fun t => -profileDerivative s t) (profile s) (profile s)) p +
    deriv (fun _ : ℝ => (0 : ℝ)) p.2.2 = 0
  rw [partialX_tensor (hasDerivAt_profile s), partialY_tensor (hasDerivAt_profile s)]
  simp [tensor]

theorem curl_field (s : ℝ) (p : Point) : curl (field s) p = 0 := by
  change !₂[
    partialY (tensor (profile s) (profileDerivative s) (profileDerivative s)) p -
      partialZ (tensor (profile s) (profileSecond s) (profile s)) p,
    partialZ (tensor (profileDerivative s) (profileDerivative s) (profile s)) p -
      partialX (tensor (profile s) (profileDerivative s) (profileDerivative s)) p,
    partialX (tensor (profile s) (profileSecond s) (profile s)) p -
      partialY (tensor (profileDerivative s) (profileDerivative s) (profile s)) p] = 0
  simp only [partialX_tensor (hasDerivAt_profile s), partialZ_tensor (hasDerivAt_profile s),
    partialY_tensor (hasDerivAt_profileDerivative s), sub_self]
  ext i
  fin_cases i <;> rfl

private theorem profile_zero_at_face {s t : ℝ} (hs : 0 < s) (ht : |t| = s) :
    profile s t = 0 ∧ profileDerivative s t = 0 := by
  rcases (abs_eq hs.le).mp ht with rfl | rfl <;>
    norm_num [profile, profileDerivative, bubble, bubblePrime, hs.ne']

/-- Both the polynomial current and its first component vanish on every patch face. -/
theorem current_potential_zero_on_faces {s : ℝ} (hs : 0 < s) (p : Point)
    (hp : |p.1| = s ∨ |p.2.1| = s ∨ |p.2.2| = s) :
    current s p = 0 ∧ potential s p = 0 := by
  rcases hp with hx | hy | hz
  · obtain ⟨h, h'⟩ := profile_zero_at_face hs hx
    constructor
    · ext i
      fin_cases i <;> simp [current, tensor, h, h']
    · simp [potential, tensor, h]
  · obtain ⟨h, h'⟩ := profile_zero_at_face hs hy
    constructor
    · ext i
      fin_cases i <;> simp [current, tensor, h, h']
    · simp [potential, tensor, h']
  · obtain ⟨h, _⟩ := profile_zero_at_face hs hz
    constructor
    · ext i
      fin_cases i <;> simp [current, tensor, h]
    · simp [potential, tensor, h]

/-! Exact one-dimensional moments, evaluated by the fundamental theorem of calculus. -/

private theorem integral_eq_primitive_sub {f F : ℝ → ℝ} (hf : Continuous f)
    (hF : ∀ t, HasDerivAt F (f t) t) (a b : ℝ) :
    (∫ t in a..b, f t) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hf.intervalIntegrable a b)

theorem integral_bubble_sq : (∫ t in (-1 : ℝ)..1, bubble t ^ 2) = 256 / 315 := by
  let primitive (t : ℝ) := t - (4 / 3) * t ^ 3 + (6 / 5) * t ^ 5 -
    (4 / 7) * t ^ 7 + (1 / 9) * t ^ 9
  have hd (t : ℝ) : HasDerivAt primitive (bubble t ^ 2) t := by
    have x := hasDerivAt_id t
    have h := (((x.sub ((x.pow 3).const_mul (4 / 3))).add ((x.pow 5).const_mul (6 / 5))).sub
      ((x.pow 7).const_mul (4 / 7))).add ((x.pow 9).const_mul (1 / 9))
    refine h.congr_deriv ?_
    norm_num [bubble]
    ring
  rw [integral_eq_primitive_sub (continuous_bubble.pow 2) hd]
  norm_num [primitive]

theorem integral_bubblePrime_sq : (∫ t in (-1 : ℝ)..1, bubblePrime t ^ 2) = 256 / 105 := by
  let primitive (t : ℝ) := (16 / 7) * t ^ 7 - (32 / 5) * t ^ 5 + (16 / 3) * t ^ 3
  have hd (t : ℝ) : HasDerivAt primitive (bubblePrime t ^ 2) t := by
    have x := hasDerivAt_id t
    have h := (((x.pow 7).const_mul (16 / 7)).sub ((x.pow 5).const_mul (32 / 5))).add
      ((x.pow 3).const_mul (16 / 3))
    refine h.congr_deriv ?_
    norm_num [bubblePrime]
    ring
  rw [integral_eq_primitive_sub (continuous_bubblePrime.pow 2) hd]
  norm_num [primitive]

theorem integral_bubbleSecond_sq : (∫ t in (-1 : ℝ)..1, bubbleSecond t ^ 2) = 128 / 5 := by
  let primitive (t : ℝ) := (144 / 5) * t ^ 5 - 32 * t ^ 3 + 16 * t
  have hd (t : ℝ) : HasDerivAt primitive (bubbleSecond t ^ 2) t := by
    have x := hasDerivAt_id t
    have h := (((x.pow 5).const_mul (144 / 5)).sub ((x.pow 3).const_mul 32)).add (x.const_mul 16)
    refine h.congr_deriv ?_
    norm_num [bubbleSecond]
    ring
  rw [integral_eq_primitive_sub (continuous_bubbleSecond.pow 2) hd]
  norm_num [primitive]

private theorem integral_bubble_mul_prime (a b : ℝ) :
    (∫ t in a..b, bubble t * bubblePrime t) = (bubble b ^ 2 - bubble a ^ 2) / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun x => bubble x ^ 2 / 2) (bubble t * bubblePrime t) t := by
    refine (((hasDerivAt_bubble t).pow 2).div_const 2).congr_deriv ?_
    norm_num
    ring
  calc
    _ = bubble b ^ 2 / 2 - bubble a ^ 2 / 2 :=
      integral_eq_primitive_sub (continuous_bubble.mul continuous_bubblePrime) hd a b
    _ = _ := by ring

private theorem integral_bubble_mul_second :
    (∫ t in (-1 : ℝ)..1, bubble t * bubbleSecond t) = -(256 / 105) := by
  have hd (t : ℝ) : HasDerivAt (fun x => bubble x * bubblePrime x)
      (bubblePrime t ^ 2 + bubble t * bubbleSecond t) t := by
    refine ((hasDerivAt_bubble t).mul (hasDerivAt_bubblePrime t)).congr_deriv ?_
    ring
  have h := integral_eq_primitive_sub
    ((continuous_bubblePrime.pow 2).add (continuous_bubble.mul continuous_bubbleSecond)) hd (-1) 1
  change (∫ t in (-1 : ℝ)..1, bubblePrime t ^ 2 + bubble t * bubbleSecond t) =
    bubble 1 * bubblePrime 1 - bubble (-1) * bubblePrime (-1) at h
  rw [intervalIntegral.integral_add ((continuous_bubblePrime.pow 2).intervalIntegrable _ _)
    (show IntervalIntegrable (fun t => bubble t * bubbleSecond t) volume (-1) 1 from
      (continuous_bubble.mul continuous_bubbleSecond).intervalIntegrable _ _),
    integral_bubblePrime_sq] at h
  have endpoints : bubble 1 * bubblePrime 1 - bubble (-1) * bubblePrime (-1) = 0 := by
    norm_num [bubble]
  rw [endpoints] at h
  linarith

private theorem integral_dilate (f : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    (∫ t in a * s..b * s, f (t / s)) = s * (∫ t in a..b, f t) := by
  rw [intervalIntegral.integral_comp_div f hs]
  simp [hs]

private theorem integral_dilate_div (f : ℝ → ℝ) (d : ℝ) {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    (∫ t in a * s..b * s, f (t / s) / d) = (s * (∫ t in a..b, f t)) / d := by
  calc
    _ = (∫ t in a * s..b * s, f (t / s) * d⁻¹) := by simp only [div_eq_mul_inv]
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_dilate _ hs, div_eq_mul_inv]

private theorem continuous_profile (s : ℝ) : Continuous (profile s) :=
  continuous_bubble.comp (continuous_id.div_const s)

private theorem continuous_profileDerivative (s : ℝ) : Continuous (profileDerivative s) :=
  (continuous_bubblePrime.comp (continuous_id.div_const s)).div_const s

private theorem continuous_profileSecond (s : ℝ) : Continuous (profileSecond s) :=
  (continuous_bubbleSecond.comp (continuous_id.div_const s)).div_const (s ^ 2)

private theorem integral_profile_sq {s : ℝ} (hs : s ≠ 0) :
    (∫ t in -s..s, profile s t ^ 2) = s * (256 / 315) := by
  have h := integral_dilate (fun t => bubble t ^ 2) hs (-1) 1
  simp only [neg_one_mul, one_mul] at h
  rw [integral_bubble_sq] at h
  exact h

private theorem integral_profileDerivative_sq {s : ℝ} (hs : s ≠ 0) :
    (∫ t in -s..s, profileDerivative s t ^ 2) = (256 / 105) / s := by
  have h := integral_dilate_div (fun t => bubblePrime t ^ 2) (s ^ 2) hs (-1) 1
  simp only [neg_one_mul, one_mul] at h
  rw [integral_bubblePrime_sq] at h
  simp only [profileDerivative, div_pow]
  rw [h]
  field_simp

private theorem integral_profileSecond_sq {s : ℝ} (hs : s ≠ 0) :
    (∫ t in -s..s, profileSecond s t ^ 2) = (128 / 5) / s ^ 3 := by
  have h := integral_dilate_div (fun t => bubbleSecond t ^ 2) ((s ^ 2) ^ 2) hs (-1) 1
  simp only [neg_one_mul, one_mul] at h
  rw [integral_bubbleSecond_sq] at h
  simp only [profileSecond, div_pow]
  rw [h]
  field_simp

private theorem integral_profile_mul_derivative {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    (∫ t in a * s..b * s, profile s t * profileDerivative s t) =
      (bubble b ^ 2 - bubble a ^ 2) / 2 := by
  have h := integral_dilate_div (fun t => bubble t * bubblePrime t) s hs a b
  rw [integral_bubble_mul_prime] at h
  rw [mul_div_cancel_left₀ _ hs] at h
  simpa only [profile, profileDerivative, mul_div_assoc] using h

private theorem integral_profile_mul_second {s : ℝ} (hs : s ≠ 0) :
    (∫ t in -s..s, profile s t * profileSecond s t) = -(256 / 105) / s := by
  have h := integral_dilate_div (fun t => bubble t * bubbleSecond t) (s ^ 2) hs (-1) 1
  simp only [neg_one_mul, one_mul] at h
  rw [integral_bubble_mul_second] at h
  simp only [profile, profileSecond, ← mul_div_assoc]
  rw [h]
  field_simp

private theorem integral_pairing_second_factor {s : ℝ} (hs : s ≠ 0) :
    (∫ t in -s..s, profileDerivative s t ^ 2 - profile s t * profileSecond s t) =
      2 * (256 / 105) / s := by
  have h₁ : IntervalIntegrable (fun t => profileDerivative s t ^ 2) volume (-s) s :=
    ((continuous_profileDerivative s).pow 2).intervalIntegrable (-s) s
  have h₂ : IntervalIntegrable (fun t => profile s t * profileSecond s t) volume (-s) s :=
    ((continuous_profile s).mul (continuous_profileSecond s)).intervalIntegrable (-s) s
  rw [intervalIntegral.integral_sub h₁ h₂, integral_profileDerivative_sq hs,
    integral_profile_mul_second hs]
  ring

/-- The physical cube is `box (-s) s` and the positive half-mask is `box 0 s`. -/
def box (a s : ℝ) : Set Point := Ioc a s ×ˢ (Ioc (-s) s ×ˢ Ioc (-s) s)

theorem box_volume {a s : ℝ} (hs : 0 ≤ s) (ha : a ≤ s) :
    (volume : Measure Point).real (box a s) = (s - a) * (2 * s) ^ 2 := by
  rw [box, Measure.volume_eq_prod, measureReal_prod_prod, Measure.volume_eq_prod,
    measureReal_prod_prod]
  have hside : 0 ≤ s - -s := by linarith
  simp only [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ha),
    ENNReal.toReal_ofReal hside]
  ring

private theorem integral_tensor {a s : ℝ} (ha : a ≤ s) (hs : 0 ≤ s) (f g h : ℝ → ℝ) :
    (∫ p in box a s, tensor f g h p) =
      (∫ t in a..s, f t) * ((∫ t in -s..s, g t) * (∫ t in -s..s, h t)) := by
  have hs' : -s ≤ s := by linarith
  change (∫ p in Ioc a s ×ˢ (Ioc (-s) s ×ˢ Ioc (-s) s),
    f p.1 * (g p.2.1 * h p.2.2) ∂(volume.prod volume)) = _
  rw [setIntegral_prod_mul f (fun p : ℝ × ℝ => g p.1 * h p.2),
    Measure.volume_eq_prod, setIntegral_prod_mul g h]
  simp only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hs']

private theorem continuous_tensor {f g h : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous (tensor f g h) :=
  (hf.comp continuous_fst).mul ((hg.comp continuous_snd.fst).mul (hh.comp continuous_snd.snd))

private theorem integrableOn_box {f : Point → ℝ} (hf : Continuous f) (a s : ℝ) :
    IntegrableOn f (box a s) := by
  apply (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc))).mono_set
  exact Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem integral_box_add {a s : ℝ} {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ p in box a s, f p + g p) = (∫ p in box a s, f p) + (∫ p in box a s, g p) :=
  integral_add (integrableOn_box hf a s) (integrableOn_box hg a s)

private theorem norm_sq_vector (x y z : ℝ) : ‖!₂[x, y, z]‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

private theorem inner_vector (x y z u v w : ℝ) :
    ⟪!₂[x, y, z], !₂[u, v, w]⟫_ℝ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]
  rfl

private theorem current_norm_sq (s : ℝ) (p : Point) :
    ‖current s p‖ ^ 2 =
      tensor (fun t => profile s t ^ 2) (fun t => profileDerivative s t ^ 2)
        (fun t => profile s t ^ 2) p +
      tensor (fun t => profileDerivative s t ^ 2) (fun t => profile s t ^ 2)
        (fun t => profile s t ^ 2) p := by
  simp only [current, norm_sq_vector, tensor]
  ring

private theorem field_norm_sq (s : ℝ) (p : Point) :
    ‖field s p‖ ^ 2 =
      tensor (fun t => profileDerivative s t ^ 2) (fun t => profileDerivative s t ^ 2)
        (fun t => profile s t ^ 2) p +
      tensor (fun t => profile s t ^ 2) (fun t => profileSecond s t ^ 2)
        (fun t => profile s t ^ 2) p +
      tensor (fun t => profile s t ^ 2) (fun t => profileDerivative s t ^ 2)
        (fun t => profileDerivative s t ^ 2) p := by
  simp only [field, norm_sq_vector, tensor]
  ring

private theorem current_field_inner (s : ℝ) (p : Point) :
    ⟪current s p, field s p⟫_ℝ =
      tensor (fun t => profile s t * profileDerivative s t)
        (fun t => profileDerivative s t ^ 2 - profile s t * profileSecond s t)
        (fun t => profile s t ^ 2) p := by
  simp only [current, field, inner_vector, tensor]
  ring

noncomputable def currentEnergy (s : ℝ) : ℝ :=
  MaskedPairing.volumeEnergy (volume.restrict (box (-s) s)) (current s)

noncomputable def fieldEnergy (s : ℝ) : ℝ :=
  MaskedPairing.volumeEnergy (volume.restrict (box (-s) s)) (field s)

noncomputable def fieldGraphEnergy (ℓ s : ℝ) : ℝ :=
  MaskedPairing.graphEnergy (volume.restrict (box (-s) s)) ℓ (field s) (curl (field s))

theorem current_energy_eq {s : ℝ} (hs : 0 < s) :
    currentEnergy s = 2 * (256 / 315) ^ 2 * (256 / 105) * s := by
  have hb := (continuous_profile s).pow 2
  have hd := (continuous_profileDerivative s).pow 2
  have hside : -s ≤ s := by linarith
  unfold currentEnergy MaskedPairing.volumeEnergy
  simp_rw [current_norm_sq]
  rw [integral_box_add (continuous_tensor hb hd hb) (continuous_tensor hd hb hb),
    integral_tensor hside hs.le, integral_tensor hside hs.le, integral_profile_sq hs.ne',
    integral_profileDerivative_sq hs.ne']
  field_simp
  ring

theorem field_energy_eq {s : ℝ} (hs : 0 < s) :
    fieldEnergy s =
      (2 * (256 / 315) * (256 / 105) ^ 2 + (256 / 315) ^ 2 * (128 / 5)) / s := by
  have hb := (continuous_profile s).pow 2
  have hd := (continuous_profileDerivative s).pow 2
  have hdd := (continuous_profileSecond s).pow 2
  have hside : -s ≤ s := by linarith
  have h₁ := continuous_tensor hd hd hb
  have h₂ := continuous_tensor hb hdd hb
  have h₃ := continuous_tensor hb hd hd
  have h₁₂ := integral_box_add (a := -s) (s := s) (h₁.add h₂) h₃
  simp only [Pi.add_apply] at h₁₂
  unfold fieldEnergy MaskedPairing.volumeEnergy
  simp_rw [field_norm_sq]
  rw [h₁₂, integral_box_add h₁ h₂,
    integral_tensor hside hs.le, integral_tensor hside hs.le, integral_tensor hside hs.le,
    integral_profile_sq hs.ne', integral_profileDerivative_sq hs.ne', integral_profileSecond_sq hs.ne']
  field_simp
  ring

theorem field_graph_energy_eq (ℓ s : ℝ) : fieldGraphEnergy ℓ s = fieldEnergy s := by
  have hcurl : curl (field s) = (fun _ => 0) := funext (curl_field s)
  simp [fieldGraphEnergy, MaskedPairing.graphEnergy, hcurl, fieldEnergy, MaskedPairing.volumeEnergy]

private theorem pairing_eq_first_factor {a s : ℝ} (ha : a ≤ s) (hs : 0 < s) :
    (∫ p in box a s, ⟪current s p, field s p⟫_ℝ) =
      (∫ t in a..s, profile s t * profileDerivative s t) * (2 * (256 / 315) * (256 / 105)) := by
  simp_rw [current_field_inner]
  rw [integral_tensor ha hs.le, integral_pairing_second_factor hs.ne', integral_profile_sq hs.ne']
  field_simp

/-- The unmasked current–gradient pairing on the full physical cube. -/
theorem full_pairing {s : ℝ} (hs : 0 < s) :
    (∫ p in box (-s) s, ⟪current s p, field s p⟫_ℝ) = 0 := by
  have hside : -s ≤ s := by linarith
  have h := integral_profile_mul_derivative hs.ne' (-1) 1
  simp only [neg_one_mul, one_mul] at h
  rw [pairing_eq_first_factor hside hs, h]
  norm_num [bubble]

/-- The unweighted pairing on the positive half of the cube. -/
theorem half_pairing {s : ℝ} (hs : 0 < s) :
    (∫ p in box 0 s, ⟪current s p, field s p⟫_ℝ) = -(256 / 315) * (256 / 105) := by
  have h := integral_profile_mul_derivative hs.ne' 0 1
  simp only [zero_mul, one_mul] at h
  rw [pairing_eq_first_factor hs.le hs, h]
  norm_num [bubble]

/-- An omission has signed multiplicity `-1` on the positive half. -/
noncomputable def halfOmission (s : ℝ) : ℝ :=
  MaskedPairing.masked volume (box 0 s) (fun _ => -1) (current s) (field s)

theorem half_omission_eq {s : ℝ} (hs : 0 < s) : halfOmission s = (256 / 315) * (256 / 105) := by
  unfold halfOmission MaskedPairing.masked
  rw [integral_const_mul, half_pairing hs]
  ring

theorem normalized_half_omission_sq {s : ℝ} (hs : 0 < s) :
    halfOmission s ^ 2 / (currentEnergy s * fieldEnergy s) = 33075 / 720896 := by
  rw [half_omission_eq hs, current_energy_eq hs, field_energy_eq hs]
  field_simp
  ring

theorem graph_normalized_half_omission_sq (ℓ : ℝ) {s : ℝ} (hs : 0 < s) :
    halfOmission s ^ 2 / (currentEnergy s * fieldGraphEnergy ℓ s) = 33075 / 720896 := by
  rw [field_graph_energy_eq, normalized_half_omission_sq hs]

theorem half_mask_volume {s : ℝ} (hs : 0 ≤ s) :
    (volume : Measure Point).real (box 0 s) = 4 * s ^ 3 := by
  rw [box_volume hs hs]
  ring

/-- Arbitrarily small physical masks have the same positive squared graph-normalized action. -/
theorem half_mask_obstruction (ℓ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, (volume : Measure Point).real (box 0 s) < ε ∧
      0 < currentEnergy s ∧ 0 < fieldGraphEnergy ℓ s ∧
      halfOmission s ^ 2 / (currentEnergy s * fieldGraphEnergy ℓ s) = 33075 / 720896 := by
  let s := min 1 (ε / 8)
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs₁ : s ≤ 1 := min_le_left _ _
  have hsε : s ≤ ε / 8 := min_le_right _ _
  refine ⟨s, hs, ?_, ?_, ?_, graph_normalized_half_omission_sq ℓ hs⟩
  · rw [half_mask_volume hs.le]
    have hpow : s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hs.le hs₁ 2
    have hcube := mul_le_mul_of_nonneg_left hpow hs.le
    nlinarith
  · rw [current_energy_eq hs]
    positivity
  · rw [field_graph_energy_eq, field_energy_eq hs]
    positivity

/-! Zero extension on the fixed Cartesian ambient space. -/

theorem measurableSet_box (a s : ℝ) : MeasurableSet (box a s) :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)

theorem half_box_subset {s : ℝ} (hs : 0 ≤ s) : box 0 s ⊆ box (-s) s :=
  Set.prod_mono (Ioc_subset_Ioc_left (neg_nonpos.mpr hs)) (Subset.rfl)

noncomputable def zeroExtendedCurrent (s : ℝ) : Point → Vector3 :=
  (box (-s) s).indicator (current s)

noncomputable def zeroExtendedField (s : ℝ) : Point → Vector3 :=
  (box (-s) s).indicator (field s)

noncomputable def zeroExtendedPotential (s : ℝ) : Point → ℝ :=
  (box (-s) s).indicator (potential s)

/-- Signed multiplicity for omission, supported on the positive half-mask. -/
noncomputable def omission (s : ℝ) : Point → ℝ :=
  (box 0 s).indicator (fun _ => -1)

theorem omission_eq_zero {s : ℝ} {p : Point} (hp : p ∉ box 0 s) : omission s p = 0 :=
  indicator_of_notMem hp _

private theorem continuous_vector {f g h : Point → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous (fun p => !₂[f p, g p, h p]) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

private theorem continuous_current (s : ℝ) : Continuous (current s) :=
  continuous_vector
    (continuous_tensor (continuous_profile s) (continuous_profileDerivative s) (continuous_profile s))
    (continuous_tensor (continuous_profileDerivative s).neg (continuous_profile s) (continuous_profile s))
    continuous_const

private theorem continuous_field (s : ℝ) : Continuous (field s) :=
  continuous_vector
    (continuous_tensor (continuous_profileDerivative s) (continuous_profileDerivative s)
      (continuous_profile s))
    (continuous_tensor (continuous_profile s) (continuous_profileSecond s) (continuous_profile s))
    (continuous_tensor (continuous_profile s) (continuous_profileDerivative s)
      (continuous_profileDerivative s))

private theorem norm_sq_indicator (S : Set Point) (f : Point → Vector3) :
    (fun p => ‖S.indicator f p‖ ^ 2) = S.indicator (fun p => ‖f p‖ ^ 2) := by
  funext p
  by_cases hp : p ∈ S <;> simp [hp]

private theorem memLp_indicator_box {f : Point → Vector3} (hf : Continuous f) (a s : ℝ) :
    MemLp ((box a s).indicator f) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable.indicator (measurableSet_box a s))).mpr
  rw [norm_sq_indicator]
  exact (integrableOn_box (hf.norm.pow 2) a s).integrable_indicator (measurableSet_box a s)

theorem zeroExtendedCurrent_memLp (s : ℝ) : MemLp (zeroExtendedCurrent s) 2 volume :=
  memLp_indicator_box (continuous_current s) (-s) s

theorem zeroExtendedField_memLp (s : ℝ) : MemLp (zeroExtendedField s) 2 volume :=
  memLp_indicator_box (continuous_field s) (-s) s

private theorem volumeEnergy_indicator_box (f : Point → Vector3) (a s : ℝ) :
    MaskedPairing.volumeEnergy volume ((box a s).indicator f) =
      MaskedPairing.volumeEnergy (volume.restrict (box a s)) f := by
  unfold MaskedPairing.volumeEnergy
  rw [norm_sq_indicator, integral_indicator (measurableSet_box a s)]

theorem ambient_current_energy (s : ℝ) :
    MaskedPairing.volumeEnergy volume (zeroExtendedCurrent s) = currentEnergy s :=
  volumeEnergy_indicator_box (current s) (-s) s

private theorem integral_half_of_even {f : ℝ → ℝ} (hf : Continuous f) (heven : Function.Even f)
    (s : ℝ) : (∫ x in 0..s, f x) = (∫ x in -s..s, f x) / 2 := by
  have even (x : ℝ) : f (-x) = f x := heven x
  have reflected : (∫ x in -s..0, f x) = ∫ x in 0..s, f x := by
    simpa only [neg_zero, even] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := s) (f := f)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-s) 0)
    (hf.intervalIntegrable 0 s), reflected]
  ring

/-- Reflection in the first coordinate divides the current energy equally. -/
theorem half_current_energy {s : ℝ} (hs : 0 < s) :
    MaskedPairing.volumeEnergy (volume.restrict (box 0 s)) (zeroExtendedCurrent s) =
      currentEnergy s / 2 := by
  have hb := (continuous_profile s).pow 2
  have hd := (continuous_profileDerivative s).pow 2
  have half_bubble := integral_half_of_even hb (fun x => by
    simp only [profile, bubble, neg_div, neg_sq]) s
  have half_derivative := integral_half_of_even hd (fun x => by
    simp only [profileDerivative, bubblePrime, neg_div]
    ring) s
  have restricted : (∫ p in box 0 s, ‖zeroExtendedCurrent s p‖ ^ 2) =
      ∫ p in box 0 s, ‖current s p‖ ^ 2 := by
    apply setIntegral_congr_fun (measurableSet_box 0 s)
    intro p hp
    simp only [zeroExtendedCurrent, indicator_of_mem (half_box_subset hs.le hp)]
  have hside : -s ≤ s := by linarith
  rw [MaskedPairing.volumeEnergy, restricted, currentEnergy, MaskedPairing.volumeEnergy]
  simp_rw [current_norm_sq]
  rw [integral_box_add (continuous_tensor hb hd hb) (continuous_tensor hd hb hb),
    integral_box_add (continuous_tensor hb hd hb) (continuous_tensor hd hb hb),
    integral_tensor hs.le hs.le, integral_tensor hs.le hs.le,
    integral_tensor hside hs.le, integral_tensor hside hs.le, half_bubble, half_derivative]
  ring

theorem ambient_field_energy (s : ℝ) :
    MaskedPairing.volumeEnergy volume (zeroExtendedField s) = fieldEnergy s :=
  volumeEnergy_indicator_box (field s) (-s) s

theorem ambient_full_pairing {s : ℝ} (hs : 0 < s) :
    (∫ p, ⟪zeroExtendedCurrent s p, zeroExtendedField s p⟫_ℝ) = 0 := by
  have pairing :
      (fun p => ⟪zeroExtendedCurrent s p, zeroExtendedField s p⟫_ℝ) =
        (box (-s) s).indicator (fun p => ⟪current s p, field s p⟫_ℝ) := by
    funext p
    by_cases hp : p ∈ box (-s) s <;> simp [zeroExtendedCurrent, zeroExtendedField, hp]
  rw [pairing, integral_indicator (measurableSet_box (-s) s), full_pairing hs]

theorem ambient_half_omission {s : ℝ} (hs : 0 < s) :
    (∫ p, omission s p * ⟪zeroExtendedCurrent s p, zeroExtendedField s p⟫_ℝ) = halfOmission s := by
  have pairing :
      (fun p => omission s p * ⟪zeroExtendedCurrent s p, zeroExtendedField s p⟫_ℝ) =
        (box 0 s).indicator (fun p => (-1) * ⟪current s p, field s p⟫_ℝ) := by
    funext p
    by_cases hp : p ∈ box 0 s
    · have hfull := half_box_subset hs.le hp
      simp [omission, zeroExtendedCurrent, zeroExtendedField, hp, hfull]
    · simp [omission, hp]
  rw [pairing, integral_indicator (measurableSet_box 0 s)]
  rfl

/-- The volume obstruction for two (L^2) fields on one fixed ambient space. -/
theorem ambient_half_mask_obstruction {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, (volume : Measure Point).real (box 0 s) < ε ∧
      MemLp (zeroExtendedCurrent s) 2 volume ∧ MemLp (zeroExtendedField s) 2 volume ∧
      (∫ p, omission s p * ⟪zeroExtendedCurrent s p, zeroExtendedField s p⟫_ℝ) ^ 2 /
        (MaskedPairing.volumeEnergy volume (zeroExtendedCurrent s) *
          MaskedPairing.volumeEnergy volume (zeroExtendedField s)) = 33075 / 720896 := by
  obtain ⟨s, hs, hvolume, _, _, _⟩ := half_mask_obstruction 0 hε
  refine ⟨s, hs, hvolume, zeroExtendedCurrent_memLp s, zeroExtendedField_memLp s, ?_⟩
  rw [ambient_half_omission hs, ambient_current_energy, ambient_field_energy,
    normalized_half_omission_sq hs]

private theorem integral_box_zero_of_x_slices {s : ℝ} (hs : 0 ≤ s) {f : Point → ℝ}
    (hf : Continuous f) (h : ∀ q : ℝ × ℝ, (∫ x in -s..s, f (x, q)) = 0) :
    (∫ p in box (-s) s, f p) = 0 := by
  have hi := integrableOn_box hf (-s) s
  have hside : -s ≤ s := by linarith
  change Integrable f ((volume.prod volume).restrict
    (Ioc (-s) s ×ˢ (Ioc (-s) s ×ˢ Ioc (-s) s))) at hi
  change (∫ p in Ioc (-s) s ×ˢ (Ioc (-s) s ×ˢ Ioc (-s) s), f p ∂(volume.prod volume)) = 0
  rw [← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm _ hi]
  simp_rw [← intervalIntegral.integral_of_le hside, h, integral_zero]

private theorem integral_box_zero_of_yz_slices (s : ℝ) {f : Point → ℝ} (hf : Continuous f)
    (h : ∀ x : ℝ, (∫ q in Ioc (-s) s ×ˢ Ioc (-s) s, f (x, q)) = 0) :
    (∫ p in box (-s) s, f p) = 0 := by
  have hi := integrableOn_box hf (-s) s
  change IntegrableOn f (Ioc (-s) s ×ˢ (Ioc (-s) s ×ˢ Ioc (-s) s)) (volume.prod volume) at hi
  change (∫ p in Ioc (-s) s ×ˢ (Ioc (-s) s ×ˢ Ioc (-s) s), f p ∂(volume.prod volume)) = 0
  rw [setIntegral_prod _ hi]
  simp_rw [h, integral_zero]

private theorem integrableOn_box_yz_slice {f : Point → ℝ} (hf : Continuous f) (s x : ℝ) :
    IntegrableOn (fun q : ℝ × ℝ => f (x, q)) (Ioc (-s) s ×ˢ Ioc (-s) s) := by
  have hcont : Continuous (fun q : ℝ × ℝ => f (x, q)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem integral_box_zero_of_y_slices {s : ℝ} (hs : 0 ≤ s) {f : Point → ℝ}
    (hf : Continuous f) (h : ∀ x z : ℝ, (∫ y in -s..s, f (x, y, z)) = 0) :
    (∫ p in box (-s) s, f p) = 0 := by
  apply integral_box_zero_of_yz_slices s hf
  intro x
  have hi := integrableOn_box_yz_slice hf s x
  have hside : -s ≤ s := by linarith
  change Integrable (fun q : ℝ × ℝ => f (x, q))
    (((volume : Measure ℝ).prod volume).restrict (Ioc (-s) s ×ˢ Ioc (-s) s)) at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ (by
    rwa [Measure.prod_restrict])]
  simp_rw [← intervalIntegral.integral_of_le hside, h, intervalIntegral.integral_zero]

private theorem integral_box_zero_of_z_slices {s : ℝ} (hs : 0 ≤ s) {f : Point → ℝ}
    (hf : Continuous f) (h : ∀ x y : ℝ, (∫ z in -s..s, f (x, y, z)) = 0) :
    (∫ p in box (-s) s, f p) = 0 := by
  apply integral_box_zero_of_yz_slices s hf
  intro x
  have hi := integrableOn_box_yz_slice hf s x
  have hside : -s ≤ s := by linarith
  change IntegrableOn (fun q : ℝ × ℝ => f (x, q))
    (Ioc (-s) s ×ˢ Ioc (-s) s) ((volume : Measure ℝ).prod volume) at hi
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi]
  simp_rw [← intervalIntegral.integral_of_le hside, h, intervalIntegral.integral_zero]

private theorem hasDerivAt_slice_x {f : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun x => f (x, p.2)) (fderiv ℝ f p (1, 0, 0)) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private theorem hasDerivAt_slice_y {f : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun y => f (p.1, y, p.2.2)) (fderiv ℝ f p (0, 1, 0)) p.2.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.2.1 ((hasDerivAt_const p.2.1 p.1).prodMk
    ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))

private theorem hasDerivAt_slice_z {f : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun z => f (p.1, p.2.1, z)) (fderiv ℝ f p (0, 0, 1)) p.2.2 :=
  hf.hasFDerivAt.comp_hasDerivAt p.2.2 ((hasDerivAt_const p.2.2 p.1).prodMk
    ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2)))

private theorem partialX_eq_fderiv {f : Point → ℝ} (hf : Differentiable ℝ f) :
    partialX f = fun p => fderiv ℝ f p (1, 0, 0) :=
  funext fun p => (hasDerivAt_slice_x (hf p)).deriv

private theorem partialY_eq_fderiv {f : Point → ℝ} (hf : Differentiable ℝ f) :
    partialY f = fun p => fderiv ℝ f p (0, 1, 0) :=
  funext fun p => (hasDerivAt_slice_y (hf p)).deriv

private theorem partialZ_eq_fderiv {f : Point → ℝ} (hf : Differentiable ℝ f) :
    partialZ f = fun p => fderiv ℝ f p (0, 0, 1) :=
  funext fun p => (hasDerivAt_slice_z (hf p)).deriv

private theorem continuous_partials {f : Point → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialX f) ∧ Continuous (partialY f) ∧ Continuous (partialZ f) := by
  have hf' := hf.continuous_fderiv one_ne_zero
  have hd := hf.differentiable one_ne_zero
  rw [partialX_eq_fderiv hd, partialY_eq_fderiv hd, partialZ_eq_fderiv hd]
  exact ⟨hf'.clm_apply continuous_const, hf'.clm_apply continuous_const,
    hf'.clm_apply continuous_const⟩

private theorem integral_slice_product_derivative_eq_zero {s : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hv : ∀ t, HasDerivAt v (v' t) t)
    (hu' : Continuous u') (hv' : Continuous v') (hleft : u (-s) = 0) (hright : u s = 0) :
    (∫ t in -s..s, u' t * v t + u t * v' t) = 0 := by
  have hcu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hcv : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hint := integral_eq_primitive_sub ((hu'.mul hcv).add (hcu.mul hv'))
    (fun t => (hu t).mul (hv t)) (-s) s
  simpa [hleft, hright] using hint

private theorem integration_by_parts_of_zero_box_integral {s : ℝ} {u u' v v' : Point → ℝ}
    (hu'v : Continuous (fun p => u' p * v p)) (huv' : Continuous (fun p => u p * v' p))
    (h : (∫ p in box (-s) s, u' p * v p + u p * v' p) = 0) :
    (∫ p, (box (-s) s).indicator u' p * v p) = -(∫ p, (box (-s) s).indicator u p * v' p) := by
  rw [integral_box_add hu'v huv'] at h
  simp_rw [← Set.indicator_mul_left, integral_indicator (measurableSet_box (-s) s)]
  linarith

private theorem ambient_gradient_by_parts {s : ℝ} (hs : 0 < s) {u φ : Point → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ)
    (hboundary : ∀ p : Point, (|p.1| = s ∨ |p.2.1| = s ∨ |p.2.2| = s) → u p = 0) :
    ((∫ p, (box (-s) s).indicator (partialX u) p * φ p) =
      -(∫ p, (box (-s) s).indicator u p * partialX φ p)) ∧
    ((∫ p, (box (-s) s).indicator (partialY u) p * φ p) =
      -(∫ p, (box (-s) s).indicator u p * partialY φ p)) ∧
    ((∫ p, (box (-s) s).indicator (partialZ u) p * φ p) =
      -(∫ p, (box (-s) s).indicator u p * partialZ φ p)) := by
  obtain ⟨hux, huy, huz⟩ := continuous_partials hu
  obtain ⟨hφx, hφy, hφz⟩ := continuous_partials hφ
  have hdu := hu.differentiable one_ne_zero
  have hdφ := hφ.differentiable one_ne_zero
  have hneg : |-s| = s := by rw [abs_neg, abs_of_pos hs]
  have hpos : |s| = s := abs_of_pos hs
  refine ⟨?_, ?_, ?_⟩
  · apply integration_by_parts_of_zero_box_integral (hux.mul hφ.continuous) (hu.continuous.mul hφx)
    apply integral_box_zero_of_x_slices hs.le ((hux.mul hφ.continuous).add (hu.continuous.mul hφx))
    intro q
    apply integral_slice_product_derivative_eq_zero
      (u := fun x => u (x, q)) (v := fun x => φ (x, q))
    · intro x
      have hd := hasDerivAt_slice_x (hdu (x, q))
      exact hd.congr_deriv hd.deriv.symm
    · intro x
      have hd := hasDerivAt_slice_x (hdφ (x, q))
      exact hd.congr_deriv hd.deriv.symm
    · exact hux.comp (continuous_id.prodMk continuous_const)
    · exact hφx.comp (continuous_id.prodMk continuous_const)
    · exact hboundary (-s, q) (Or.inl hneg)
    · exact hboundary (s, q) (Or.inl hpos)
  · apply integration_by_parts_of_zero_box_integral (huy.mul hφ.continuous) (hu.continuous.mul hφy)
    apply integral_box_zero_of_y_slices hs.le ((huy.mul hφ.continuous).add (hu.continuous.mul hφy))
    intro x z
    apply integral_slice_product_derivative_eq_zero
      (u := fun y => u (x, y, z)) (v := fun y => φ (x, y, z))
    · intro y
      have hd := hasDerivAt_slice_y (hdu (x, y, z))
      exact hd.congr_deriv hd.deriv.symm
    · intro y
      have hd := hasDerivAt_slice_y (hdφ (x, y, z))
      exact hd.congr_deriv hd.deriv.symm
    · exact huy.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    · exact hφy.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    · exact hboundary (x, -s, z) (Or.inr (Or.inl hneg))
    · exact hboundary (x, s, z) (Or.inr (Or.inl hpos))
  · apply integration_by_parts_of_zero_box_integral (huz.mul hφ.continuous) (hu.continuous.mul hφz)
    apply integral_box_zero_of_z_slices hs.le ((huz.mul hφ.continuous).add (hu.continuous.mul hφz))
    intro x y
    apply integral_slice_product_derivative_eq_zero
      (u := fun z => u (x, y, z)) (v := fun z => φ (x, y, z))
    · intro z
      have hd := hasDerivAt_slice_z (hdu (x, y, z))
      exact hd.congr_deriv hd.deriv.symm
    · intro z
      have hd := hasDerivAt_slice_z (hdφ (x, y, z))
      exact hd.congr_deriv hd.deriv.symm
    · exact huz.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    · exact hφz.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    · exact hboundary (x, y, -s) (Or.inr (Or.inr hneg))
    · exact hboundary (x, y, s) (Or.inr (Or.inr hpos))

private theorem zeroExtendedField_component (s : ℝ) (i : Fin 3) (p : Point) :
    zeroExtendedField s p i = (box (-s) s).indicator (fun q => field s q i) p := by
  by_cases hp : p ∈ box (-s) s <;> simp [zeroExtendedField, hp]

private theorem contDiff_potential (s : ℝ) : ContDiff ℝ 1 (potential s) := by
  unfold potential tensor profile profileDerivative bubble bubblePrime
  fun_prop

/-- The three distributional partial derivatives of the zero-extended scalar potential. -/
theorem zeroExtendedField_weakGradient {s : ℝ} (hs : 0 < s) {φ : Point → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ((∫ p, zeroExtendedField s p 0 * φ p) = -(∫ p, zeroExtendedPotential s p * partialX φ p)) ∧
    ((∫ p, zeroExtendedField s p 1 * φ p) = -(∫ p, zeroExtendedPotential s p * partialY φ p)) ∧
    ((∫ p, zeroExtendedField s p 2 * φ p) = -(∫ p, zeroExtendedPotential s p * partialZ φ p)) := by
  have hx : (fun p => field s p 0) = partialX (potential s) := by
    funext p
    rw [field_eq_gradient]
    rfl
  have hy : (fun p => field s p 1) = partialY (potential s) := by
    funext p
    rw [field_eq_gradient]
    rfl
  have hz : (fun p => field s p 2) = partialZ (potential s) := by
    funext p
    rw [field_eq_gradient]
    rfl
  simpa only [zeroExtendedField_component, zeroExtendedPotential, hx, hy, hz] using
    ambient_gradient_by_parts hs (contDiff_potential s) hφ
      (fun p hp => (current_potential_zero_on_faces hs p hp).2)

private theorem fderiv_eval {f : Point → ℝ} {p : Point} (v w : Point)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) p) :
    fderiv ℝ (fun q => fderiv ℝ f q v) p w = fderiv ℝ (fderiv ℝ f) p w v :=
  congrArg (fun L : Point →L[ℝ] ℝ => L w)
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hf.hasFDerivAt).fderiv

private theorem smooth_test_partials {φ : Point → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (partialX φ) ∧ ContDiff ℝ 1 (partialY φ) ∧ ContDiff ℝ 1 (partialZ φ) ∧
    partialY (partialX φ) = partialX (partialY φ) ∧
    partialZ (partialY φ) = partialY (partialZ φ) ∧
    partialX (partialZ φ) = partialZ (partialX φ) := by
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ' : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hd := hφ₁.differentiable one_ne_zero
  have hd' := hφ'.differentiable one_ne_zero
  have hx := partialX_eq_fderiv hd
  have hy := partialY_eq_fderiv hd
  have hz := partialZ_eq_fderiv hd
  have hcx : ContDiff ℝ 1 (partialX φ) := hx ▸ hφ'.clm_apply contDiff_const
  have hcy : ContDiff ℝ 1 (partialY φ) := hy ▸ hφ'.clm_apply contDiff_const
  have hcz : ContDiff ℝ 1 (partialZ φ) := hz ▸ hφ'.clm_apply contDiff_const
  have hsymm (p : Point) : IsSymmSndFDerivAt ℝ φ p :=
    hφ.contDiffAt.isSymmSndFDerivAt (by simp)
  refine ⟨hcx, hcy, hcz, ?_, ?_, ?_⟩
  · rw [partialY_eq_fderiv (hcx.differentiable one_ne_zero),
      partialX_eq_fderiv (hcy.differentiable one_ne_zero), hx, hy]
    funext p
    rw [fderiv_eval _ _ (hd' p), fderiv_eval _ _ (hd' p)]
    exact (hsymm p).eq _ _
  · rw [partialZ_eq_fderiv (hcy.differentiable one_ne_zero),
      partialY_eq_fderiv (hcz.differentiable one_ne_zero), hy, hz]
    funext p
    rw [fderiv_eval _ _ (hd' p), fderiv_eval _ _ (hd' p)]
    exact (hsymm p).eq _ _
  · rw [partialX_eq_fderiv (hcz.differentiable one_ne_zero),
      partialZ_eq_fderiv (hcx.differentiable one_ne_zero), hz, hx]
    funext p
    rw [fderiv_eval _ _ (hd' p), fderiv_eval _ _ (hd' p)]
    exact (hsymm p).eq _ _

/-- All three distributional curl components vanish on the fixed ambient space. -/
theorem zeroExtendedField_weakCurl {s : ℝ} (hs : 0 < s) {φ : Point → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ((∫ p, zeroExtendedField s p 2 * partialY φ p) = (∫ p, zeroExtendedField s p 1 * partialZ φ p)) ∧
    ((∫ p, zeroExtendedField s p 0 * partialZ φ p) = (∫ p, zeroExtendedField s p 2 * partialX φ p)) ∧
    ((∫ p, zeroExtendedField s p 1 * partialX φ p) = (∫ p, zeroExtendedField s p 0 * partialY φ p)) := by
  obtain ⟨hx, hy, hz, hxy, hyz, hzx⟩ := smooth_test_partials hφ
  have gx := zeroExtendedField_weakGradient hs hx
  have gy := zeroExtendedField_weakGradient hs hy
  have gz := zeroExtendedField_weakGradient hs hz
  refine ⟨?_, ?_, ?_⟩
  · rw [gy.2.2, gz.2.1, hyz]
  · rw [gz.1, gx.2.2, hzx]
  · rw [gx.2.1, gy.1, hxy]

/-- Zero extension of the current preserves distributional divergence zero. -/
theorem zeroExtendedCurrent_weakDivergence {s : ℝ} (hs : 0 < s) {φ : Point → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ p, ⟪zeroExtendedCurrent s p, gradient φ p⟫_ℝ) = 0 := by
  let qx (p : Point) := current s p 0
  let qy (p : Point) := current s p 1
  have hx : ContDiff ℝ 1 qx := contDiff_potential s
  have hy : ContDiff ℝ 1 qy := by
    change ContDiff ℝ 1 (tensor (fun t => -profileDerivative s t) (profile s) (profile s))
    unfold tensor profile profileDerivative bubble bubblePrime
    fun_prop
  have htrace (p : Point) (hp : |p.1| = s ∨ |p.2.1| = s ∨ |p.2.2| = s) :
      current s p = 0 := (current_potential_zero_on_faces hs p hp).1
  have hX := (ambient_gradient_by_parts hs hx hφ (fun p hp => by simp [qx, htrace p hp])).1
  have hY := (ambient_gradient_by_parts hs hy hφ (fun p hp => by simp [qy, htrace p hp])).2.1
  simp_rw [← Set.indicator_mul_left, integral_indicator (measurableSet_box (-s) s)] at hX hY
  have hX' : (∫ p in box (-s) s, qx p * partialX φ p) =
      -(∫ p in box (-s) s, partialX qx p * φ p) := by linarith only [hX]
  have hY' : (∫ p in box (-s) s, qy p * partialY φ p) =
      -(∫ p in box (-s) s, partialY qy p * φ p) := by linarith only [hY]
  have hpair :
      (fun p => ⟪zeroExtendedCurrent s p, gradient φ p⟫_ℝ) =
        (box (-s) s).indicator (fun p => qx p * partialX φ p + qy p * partialY φ p) := by
    funext p
    by_cases hp : p ∈ box (-s) s
    · simp [zeroExtendedCurrent, hp, qx, qy, gradient, current, inner_vector]
    · simp [zeroExtendedCurrent, hp]
  have hcancel : (fun p => partialX qx p * φ p + partialY qy p * φ p) = fun _ => 0 := by
    funext p
    rw [← add_mul]
    have hdiv := divergence_current s p
    change partialX qx p + partialY qy p + deriv (fun _ : ℝ => (0 : ℝ)) p.2.2 = 0 at hdiv
    simp only [deriv_const, add_zero] at hdiv
    simp [hdiv]
  obtain ⟨hφx, hφy, _⟩ := continuous_partials hφ
  have hsum := integral_box_add (a := -s) (s := s) (hx.continuous.mul hφx) (hy.continuous.mul hφy)
  have hdsum := integral_box_add (a := -s) (s := s)
    ((continuous_partials hx).1.mul hφ.continuous) ((continuous_partials hy).2.1.mul hφ.continuous)
  simp only [Pi.mul_apply] at hsum hdsum
  rw [hpair, integral_indicator (measurableSet_box (-s) s),
    hsum, hX', hY', ← neg_add, ← hdsum, hcancel, integral_zero, neg_zero]

/-- The ambient graph normalization uses the zero distributional curl. -/
theorem ambient_graph_normalized_half_omission_sq (ℓ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ p, omission s p * ⟪zeroExtendedCurrent s p, zeroExtendedField s p⟫_ℝ) ^ 2 /
      (MaskedPairing.volumeEnergy volume (zeroExtendedCurrent s) *
        MaskedPairing.graphEnergy volume ℓ (zeroExtendedField s) (fun _ => 0)) = 33075 / 720896 := by
  have hzero : MaskedPairing.volumeEnergy (volume : Measure Point) (fun _ => (0 : Vector3)) = 0 := by
    simp [MaskedPairing.volumeEnergy]
  rw [ambient_half_omission hs, ambient_current_energy, MaskedPairing.graphEnergy,
    hzero, mul_zero, add_zero, ambient_field_energy, normalized_half_omission_sq hs]

/-- The same graph-normalized defect occurs on masks of arbitrarily small physical volume.
For each scale here, `zeroExtendedCurrent_weakDivergence` proves conservation and
`zeroExtendedField_weakCurl` identifies the field curl supplied to the graph energy as zero. -/
theorem ambient_graph_half_mask_obstruction (ℓ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, (volume : Measure Point).real (box 0 s) < ε ∧
      MemLp (zeroExtendedCurrent s) 2 volume ∧ MemLp (zeroExtendedField s) 2 volume ∧
      (∫ p, omission s p * ⟪zeroExtendedCurrent s p, zeroExtendedField s p⟫_ℝ) ^ 2 /
        (MaskedPairing.volumeEnergy volume (zeroExtendedCurrent s) *
          MaskedPairing.graphEnergy volume ℓ (zeroExtendedField s) (fun _ => 0)) = 33075 / 720896 := by
  obtain ⟨s, hs, hvolume, hj, hE, _⟩ := ambient_half_mask_obstruction hε
  exact ⟨s, hs, hvolume, hj, hE, ambient_graph_normalized_half_omission_sq ℓ hs⟩

end Max.MaskedGradientPatch

/-- info: 'Max.MaskedGradientPatch.ambient_half_mask_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MaskedGradientPatch.ambient_half_mask_obstruction

/-- info: 'Max.MaskedGradientPatch.zeroExtendedField_weakCurl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MaskedGradientPatch.zeroExtendedField_weakCurl

/-- info: 'Max.MaskedGradientPatch.ambient_graph_half_mask_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MaskedGradientPatch.ambient_graph_half_mask_obstruction
