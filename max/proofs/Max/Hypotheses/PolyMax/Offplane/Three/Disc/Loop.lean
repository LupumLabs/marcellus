import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Lobe
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Smooth

/-! # The map of a triangle to the disc: the frontier of the lobe as a loop

Three sites p of the complex plane and Ξ = `Disc.map p`. Write K for the set of parameters of
the far region (`Disc.far`) with ‖Ξ‖ ≤ 1/3. The loop `Disc.loop p ψ` is `Function.invFunOn` of
Ξ on K at e^{iψ}/3, a parameter of K that Ξ takes to e^{iψ}/3 when there is one; it has period
2π in ψ (`Disc.loop_periodic`). "Cⁿ" below means n times continuously differentiable, for every
order n.

From now on the sites are not on one line (`area p ≠ 0`) and the lobe (`Disc.lobe`) is not
empty. Then Ξ maps K onto the closed disc of radius 1/3 (`Disc.image_far`), so the loop lies
in the far region with ‖Ξ‖ = 1/3 and Ξ = e^{iψ}/3 on it (`Disc.loop_mem`, `Disc.map_loop`).

* The loop is Cⁿ (`Disc.loop_contDiff`). At ψ let x be the loop and w = e^{iψ}/3. Since
  `linear p x` is injective (`Disc.linear_injective_far`), the inverse function theorem gives
  an open partial homeomorphism φ equal to Ξ, with x in its source, whose inverse is Cⁿ at w.
  For ψ′ near ψ the point φ⁻¹ (e^{iψ′}/3) lies in the far region, which is open
  (`Disc.far_open`), and Ξ takes it to e^{iψ′}/3; so it lies in K and is the loop at ψ′, as Ξ
  is injective on K (`Disc.injOn_far`).
* The loop has a derivative at each ψ (`Disc.loop_hasDerivAt`), which `linear p` takes to
  i e^{iψ}/3 (`Disc.loop_deriv`); so it is not zero (`Disc.loop_deriv_ne`).
* The range of the loop is the frontier of the lobe (`Disc.loop_range`), which is the set of
  parameters of the far region with ‖Ξ‖ = 1/3 (`Disc.lobe_frontier`): such a parameter is the
  loop at the argument of its image. The loop is injective on [0, 2π) (`Disc.loop_injOn`),
  since ψ ↦ e^{iψ} is.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open Set Metric Function Topology
open scoped Real

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → ℂ} {n : WithTop ℕ∞}

/-- The loop: at ψ, the parameter of the far region with ‖Ξ‖ ≤ 1/3 that the map takes to
e^{iψ}/3, chosen by `Function.invFunOn`. -/
def loop (p : Fin 3 → ℂ) (ψ : ℝ) : ℝ × ℝ :=
  invFunOn (map p) {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3}
    ((1 / 3 : ℂ) * Complex.exp (ψ * Complex.I))

/-- The point e^{iψ}/3 has norm 1/3. -/
private theorem norm_third (ψ : ℝ) : ‖(1 / 3 : ℂ) * Complex.exp (ψ * Complex.I)‖ = 1 / 3 := by
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  norm_num

/-- For sites not on one line and a nonempty lobe, e^{iψ}/3 is the image under the map of a
parameter of the far region at which the map has norm at most 1/3. -/
private theorem third_mem (line : area p ≠ 0) (ne : (lobe p).Nonempty) (ψ : ℝ) :
    (1 / 3 : ℂ) * Complex.exp (ψ * Complex.I) ∈
      map p '' {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3} := by
  rw [image_far line ne,mem_closedBall_zero_iff,norm_third]

/-- For sites not on one line and a nonempty lobe, the map takes the loop at ψ to e^{iψ}/3. -/
theorem map_loop (line : area p ≠ 0) (ne : (lobe p).Nonempty) (ψ : ℝ) :
    map p (loop p ψ) = (1 / 3 : ℂ) * Complex.exp (ψ * Complex.I) :=
  invFunOn_eq (third_mem line ne ψ)

/-- For sites not on one line and a nonempty lobe, the loop at ψ lies in the far region and the
map has norm 1/3 there. -/
theorem loop_mem (line : area p ≠ 0) (ne : (lobe p).Nonempty) (ψ : ℝ) :
    loop p ψ ∈ far p ∧ ‖map p (loop p ψ)‖ = 1 / 3 :=
  ⟨(invFunOn_mem (third_mem line ne ψ)).1,by rw [map_loop line ne,norm_third]⟩

/-- The loop has period 2π. -/
theorem loop_periodic (ψ : ℝ) : loop p (ψ + 2 * π) = loop p ψ := by
  have e : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  simp only [loop,Complex.ofReal_add,add_mul,Complex.exp_add,e,mul_one]

/-- For sites not on one line, the point of a parameter of the far region is no site. -/
private theorem off_far (line : area p ≠ 0) {x : ℝ × ℝ} (hx : x ∈ far p) :
    ∀ i, point p x ≠ p i :=
  off_of_ne line fun i => by
    fin_cases i
    exacts [hx.1.ne',hx.2.1.ne',hx.2.2.1.ne]

/-- For sites not on one line and a nonempty lobe, the loop is n times continuously
differentiable, for every order n. -/
theorem loop_contDiff (line : area p ≠ 0) (ne : (lobe p).Nonempty) : ContDiff ℝ n (loop p) := by
  set γ : ℝ → ℂ := fun ψ => (1 / 3 : ℂ) * Complex.exp (ψ * Complex.I) with hγ
  have c : ContDiff ℝ n γ :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  refine contDiff_iff_contDiffAt.mpr fun ψ => ?_
  obtain ⟨hx,hm⟩ := loop_mem line ne ψ
  have off := off_far line hx
  have inj := linear_injective_far line hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hm.le
  have surj : Surjective (linear p (loop p ψ)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (linear p (loop p ψ) : ℝ × ℝ →ₗ[ℝ] ℂ)) (by simp [Complex.finrank_real_complex])).mp
        inj
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (linear p (loop p ψ) : ℝ × ℝ →ₗ[ℝ] ℂ)
      ⟨inj,surj⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt (map p) (e : ℝ × ℝ →L[ℝ] ℂ) (loop p ψ) :=
    (Disc.deriv off).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  set φ := d.toOpenPartialHomeomorph (map p)
  have hφ : (φ : ℝ × ℝ → ℂ) = map p := d.toOpenPartialHomeomorph_coe
  have src : loop p ψ ∈ φ.source := d.mem_toOpenPartialHomeomorph_source
  have tgt : γ ψ ∈ φ.target := by
    have := d.image_mem_toOpenPartialHomeomorph_target
    rwa [map_loop line ne] at this
  have sw : φ.symm (γ ψ) = loop p ψ := by
    have := φ.left_inv src
    rwa [hφ,map_loop line ne] at this
  have sc : ContDiffAt ℝ n φ.symm (γ ψ) := by
    refine φ.contDiffAt_symm (f₀' := e) tgt ?_ ?_
    · rw [sw,hφ]
      exact d.hasFDerivAt
    · rw [sw,hφ]
      exact contDiffAt off
  have ev : loop p =ᶠ[𝓝 ψ] φ.symm ∘ γ := by
    have ct : ContinuousAt (φ.symm ∘ γ) ψ :=
      (φ.continuousAt_symm tgt).comp c.continuous.continuousAt
    have t : ∀ᶠ ψ' in 𝓝 ψ, γ ψ' ∈ φ.target :=
      c.continuous.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds tgt)
    have f : ∀ᶠ ψ' in 𝓝 ψ, (φ.symm ∘ γ) ψ' ∈ far p :=
      ct.preimage_mem_nhds ((far_open p).mem_nhds (by rw [comp_apply,sw]; exact hx))
    filter_upwards [t,f] with ψ' t' f'
    have m : map p ((φ.symm ∘ γ) ψ') = γ ψ' := by
      rw [comp_apply,← hφ]
      exact φ.right_inv t'
    refine injOn_far line ⟨(loop_mem line ne ψ').1,(loop_mem line ne ψ').2.le⟩
      ⟨f',by rw [m,hγ,norm_third]⟩ ?_
    rw [m,map_loop line ne]
  exact (sc.comp ψ c.contDiffAt).congr_of_eventuallyEq ev

/-- For sites not on one line and a nonempty lobe, the loop has a derivative at each ψ. -/
theorem loop_hasDerivAt (line : area p ≠ 0) (ne : (lobe p).Nonempty) (ψ : ℝ) :
    HasDerivAt (loop p) (_root_.deriv (loop p) ψ) ψ :=
  ((loop_contDiff (n := 1) line ne).differentiable one_ne_zero ψ).hasDerivAt

/-- For sites not on one line and a nonempty lobe, `linear p` at the loop takes the velocity of
the loop at ψ to i e^{iψ}/3. -/
theorem loop_deriv (line : area p ≠ 0) (ne : (lobe p).Nonempty) (ψ : ℝ) :
    linear p (loop p ψ) (_root_.deriv (loop p) ψ) =
      Complex.I * ((1 / 3 : ℂ) * Complex.exp (ψ * Complex.I)) := by
  have a := (Disc.deriv (off_far line (loop_mem line ne ψ).1)).hasFDerivAt.comp_hasDerivAt ψ
    (loop_hasDerivAt line ne ψ)
  have e : map p ∘ loop p = fun ψ : ℝ => (1 / 3 : ℂ) * Complex.exp (ψ * Complex.I) :=
    funext (map_loop line ne)
  have b : HasDerivAt (fun ψ : ℝ => (1 / 3 : ℂ) * Complex.exp (ψ * Complex.I))
      ((1 / 3 : ℂ) * (Complex.exp (ψ * Complex.I) * (((1 : ℝ) : ℂ) * Complex.I))) ψ :=
    (((hasDerivAt_id ψ).ofReal_comp.mul_const Complex.I).cexp).const_mul (1 / 3 : ℂ)
  rw [e] at a
  rw [a.unique b]
  push_cast
  ring

/-- For sites not on one line and a nonempty lobe, the velocity of the loop is not zero. -/
theorem loop_deriv_ne (line : area p ≠ 0) (ne : (lobe p).Nonempty) (ψ : ℝ) :
    _root_.deriv (loop p) ψ ≠ 0 := by
  intro z
  have k := loop_deriv line ne ψ
  rw [z,map_zero] at k
  exact mul_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) k.symm

/-- For sites not on one line and a nonempty lobe, the range of the loop is the frontier of the
lobe. -/
theorem loop_range (line : area p ≠ 0) (ne : (lobe p).Nonempty) :
    range (loop p) = frontier (lobe p) := by
  rw [lobe_frontier line]
  ext x
  constructor
  · rintro ⟨ψ,rfl⟩
    exact loop_mem line ne ψ
  · rintro ⟨hx,e⟩
    refine ⟨Complex.arg (map p x),?_⟩
    have k : (1 / 3 : ℂ) * Complex.exp (Complex.arg (map p x) * Complex.I) = map p x := by
      have := Complex.norm_mul_exp_arg_mul_I (map p x)
      rw [e] at this
      push_cast at this
      exact this
    rw [loop,k]
    exact (injOn_far line).leftInvOn_invFunOn ⟨hx,e.le⟩

/-- For sites not on one line and a nonempty lobe, the loop is injective on [0, 2π). -/
theorem loop_injOn (line : area p ≠ 0) (ne : (lobe p).Nonempty) :
    InjOn (loop p) (Ico 0 (2 * π)) := by
  intro a ha b hb e
  have k := congrArg (map p) e
  rw [map_loop line ne,map_loop line ne] at k
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ (by norm_num) k)
  have hi : a = b + m * (2 * π) := by simpa using congrArg Complex.im hm
  have p2 : 0 < 2 * π := by positivity
  have m1 : (m : ℝ) < 1 :=
    lt_of_mul_lt_mul_right (a := 2 * π) (by linarith [ha.2,hb.1]) p2.le
  have m2 : (-1 : ℝ) < m :=
    lt_of_mul_lt_mul_right (a := 2 * π) (by linarith [ha.1,hb.2]) p2.le
  have z : m = 0 := by
    have : m < 1 := by exact_mod_cast m1
    have : -1 < m := by exact_mod_cast m2
    omega
  rw [hi,z,Int.cast_zero,zero_mul,add_zero]

end

end Max.Hypotheses.PolyMax.Offplane.Disc
