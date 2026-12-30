import Max.Hypotheses.PolyMax.Balance.Lattice.Normal

/-! # Tangential regularity and the full spatial derivative

Along a line in the bisector killed by the field derivative, the total
weight and the axial moment are stationary. So are both amplitudes.
The selected regular value then rules out a nonzero direction.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {s : ℝ} {z u : ℝ × ℝ}

private theorem stationary {f g : ℝ → ℝ} (d : HasDerivAt f 0 0) (e : f 0 = 0)
    (h : DifferentiableAt ℝ g 0) : HasDerivAt (fun t => g t * f t) 0 0 := by
  simpa only [e,mul_zero,zero_add] using h.hasDerivAt.fun_mul d

private theorem total_deriv (hs : 0 < s) (hz : z.2 ≠ 0) (hit : target m s z = u)
    {γ : ℝ → ℝ × ℝ} (base : γ 0 = z) (diff : DifferentiableAt ℝ γ 0)
    (k : ∀ j, HasDerivAt (fun t => force m s u (γ t) j) 0 0) :
    HasDerivAt (fun t => total m s u (γ t)) 0 0 ∧ HasDerivAt (fun t => axial m s u (γ t)) 0 0 := by
  have zero : total m s u (γ 0) = 0 := by rw [base]; exact (totals_zero hit).1
  have ne : s * (γ 0).2 ≠ 0 := by rw [base]; exact mul_ne_zero hs.ne' hz
  have d : DifferentiableAt ℝ (fun t => s * (γ t).2) 0 := by fun_prop
  have h : HasDerivAt (fun t => total m s u (γ t)) 0 0 := by
    have eq : force m s u (γ 0) 2 = 0 := by
      rw [(components m hs u _).2.2,zero,zero_mul]
    have h := (k 2).fun_div d.hasDerivAt ne
    simp only [eq,zero_mul,sub_zero,zero_div] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [d.continuousAt.eventually_ne ne] with t ht
    rw [(components m hs u _).2.2,mul_div_cancel_right₀ _ ht]
  have f := (stationary h zero (g := fun t => s * (γ t).1) (by fun_prop)).sub (k 1)
  rw [sub_zero] at f
  refine ⟨h,f.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)⟩
  simp only [Pi.sub_apply,(components m hs u _).2.1]
  ring

private theorem amplitude_deriv (hs : 0 < s) (hz : z.2 ≠ 0) (hit : target m s z = u)
    {γ : ℝ → ℝ × ℝ} (base : γ 0 = z) (diff : DifferentiableAt ℝ γ 0)
    (k : ∀ j, HasDerivAt (fun t => force m s u (γ t) j) 0 0) :
    HasDerivAt (fun t => first m s (γ t)) 0 0 ∧ HasDerivAt (fun t => second m s (γ t)) 0 0 := by
  obtain ⟨h,g⟩ := total_deriv hs hz hit base diff k
  have p := totals_zero hit
  constructor
  · have d : DifferentiableAt ℝ (fun t => near s (γ t) ^ 3) 0 := by
      unfold near
      fun_prop (disch := positivity)
    have d0 := h.add (g.div_const 2)
    rw [zero_div,add_zero] at d0
    have e := (stationary d0 (by simp [base,p.1,p.2]) d).const_add u.1
    exact e.congr_of_eventuallyEq (Eventually.of_forall fun t => first_error m s u (γ t))
  · have d : DifferentiableAt ℝ (fun t => far s (γ t) ^ 3) 0 := by
      unfold far
      fun_prop (disch := positivity)
    have d0 := h.add g
    rw [add_zero] at d0
    have e := (stationary d0 (by simp [base,p.1,p.2]) d).const_add (amplitude s u)
    exact e.congr_of_eventuallyEq (Eventually.of_forall fun t => second_error m s u (γ t))

private theorem target_deriv (hs : 0 < s) (hz : z.2 ≠ 0) (hit : target m s z = u)
    {γ : ℝ → ℝ × ℝ} (base : γ 0 = z) {v : ℝ × ℝ} (diff : HasDerivAt γ v 0)
    (k : ∀ j, HasDerivAt (fun t => force m s u (γ t) j) 0 0) :
    fderiv ℝ (target m s) z v = 0 := by
  obtain ⟨a,b⟩ := amplitude_deriv hs hz hit base diff.differentiableAt k
  have c := (diff_target m s hz).hasFDerivAt
  rw [← base] at c
  have d := c.comp_hasDerivAt 0 diff
  rw [base] at d
  have df := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 d
  have dg := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 d
  have p : (fderiv ℝ (target m s) z v).1 = 0 := df.unique a
  have e := (df.sub ((dg.const_mul s).div_const 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (amplitude_target m s (γ t)).symm)
  have r : (fderiv ℝ (target m s) z v).1 - s*(fderiv ℝ (target m s) z v).2/2 = 0 := e.unique b
  exact Prod.ext p ((mul_eq_zero.mp (show s*(fderiv ℝ (target m s) z v).2 = 0 by
    linarith)).resolve_left hs.ne')

private theorem tangent_kernel (hs : 0 < s) (hz : z.2 ≠ 0) (hit : target m s z = u)
    (reg : Function.Injective (fderiv ℝ (target m s) z)) (v : ℝ × ℝ)
    (ker : fderiv ℝ (field (sites m s) (charges m s u)) (point s z) (point s v) = 0) :
    v = 0 := by
  let γ (t : ℝ) := z + t • v
  have base : γ 0 = z := by simp [γ]
  have diff : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  apply reg
  rw [map_zero]
  apply target_deriv hs hz hit base diff
  have path : HasDerivAt (fun t => point s (γ t)) (point s v) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const (point s v)).const_add (point s z)
    rw [one_smul] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    ext i
    fin_cases i <;> simp [point,γ,Matrix.cons_val_two] <;> ring
  have f := (hasStrictFDerivAt_field (q := charges m s u) (away m hs hz)).hasFDerivAt
  rw [fderiv_field (away m hs hz)] at ker
  rw [← base] at f ker
  have d := f.comp_hasDerivAt 0 path
  rw [ker] at d
  intro j
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 d

theorem regular (hs : 0 < s) (hz : z.2 ≠ 0) (hit : target m s z = u)
    (pos : 0 < slope s u z) (reg : Function.Injective (fderiv ℝ (target m s) z)) :
    Nondegenerate (sites m s) (charges m s u) (point s z) := by
  have inj : Function.Injective (fderiv ℝ (field (sites m s) (charges m s u)) (point s z)) := by
    rw [injective_iff_map_eq_zero]
    intro w ker
    have n := normal hs hz hit w
    rw [ker,PiLp.zero_apply] at n
    have eq := (mul_eq_zero.mp n.symm).resolve_left pos.ne'
    let v : ℝ × ℝ := (w 1/s,w 2/s)
    have h : point s v = w := by
      ext j
      fin_cases j <;> simp [point,v,Matrix.cons_val_two,eq,mul_div_cancel₀ _ hs.ne']
    rw [← h] at ker ⊢
    rw [tangent_kernel hs hz hit reg v ker]
    ext j
    fin_cases j <;> simp [point,Matrix.cons_val_two]
  exact ⟨equilibrium hs hz hit,inj,LinearMap.injective_iff_surjective.mp inj⟩

end
end Max.Hypotheses.PolyMax.Balance.Lattice
