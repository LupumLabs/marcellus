import Max.Hypotheses.PolyMax.Scratch.Diagonal.SignedKernel

/-! # A guard against equal radii in the signed witness

The two observations are at t and 2t on a coordinate ray out of a
single pivot site. For any other site the difference of squared radii
is a nonzero linear or quadratic polynomial in t. Thus denominators
may tend to zero but do not vanish on a sufficiently short punctured
interval. The factor t^3 suppresses each inverse, even for the
quadratic case where the projection onto the ray is zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Collision

open Finset Signs Filter Topology
set_option autoImplicit false
noncomputable section

abbrev approach := 𝓝[>] (0 : ℝ)

theorem pos : ∀ᶠ t in approach, 0 < t := self_mem_nhdsWithin

theorem tends : Tendsto (fun t => t) approach (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

/-- Both orders of vanishing of the difference of squared distances
are allowed. The factor D can be either the sum or the difference of
the two signed radii. -/
theorem divide {D T : ℝ → ℝ} {b a : ℝ} (h : Tendsto T approach (𝓝 b))
    (eq : ∀ t, D t * T t = -t * (2*a+3*t)) :
    (∀ᶠ t in approach, D t ≠ 0) ∧ Tendsto (fun t => t^3/D t) approach (𝓝 0) := by
  have aux : ∀ᶠ t in approach, 2*a+3*t ≠ 0 := by
    by_cases zero : a = 0
    · filter_upwards [pos] with t ht
      subst a
      positivity
    exact (tendsto_const_nhds.add (tends.const_mul 3)).eventually_ne
      (by simpa using zero)
  have live : ∀ᶠ t in approach, D t ≠ 0 := by
    filter_upwards [pos,aux] with t ht ne
    exact left_ne_zero_of_mul (show D t * T t ≠ 0 by
      rw [eq]; exact mul_ne_zero (neg_ne_zero.mpr ht.ne') ne)
  refine ⟨live,?_⟩
  by_cases zero : a = 0
  · subst a
    have f : Tendsto (fun t => -t*T t/3) approach (𝓝 0) := by
      simpa using (tends.neg.mul h).div_const 3
    refine f.congr' ?_
    filter_upwards [live] with t ht
    rw [eq_div_iff ht]
    linear_combination (-t/3) * eq t
  have f : Tendsto (fun t => -(t^2)*T t / (2*a+3*t)) approach (𝓝 0) := by
    simpa using! ((tends.pow 2).neg.mul h).div
      ((tendsto_const_nhds (x := 2*a)).add (tends.const_mul 3)) (by simpa using zero)
  refine f.congr' ?_
  filter_upwards [live,aux] with t ht ne
  rw [div_eq_div_iff ne ht]
  linear_combination -(t^2) * eq t

def axis : Space := EuclideanSpace.single 0 1

theorem unit : ‖axis‖ = 1 := by simp [axis]

def ray (o : Space) (t : ℝ) := o + t • axis

variable {I : Type*} [DecidableEq I] {p : I → Space} {i j : I}

def atRay (p : I → Space) (j : I) (s : Finset I) (t : ℝ) : Point I :=
  ⟨s,ray (p j) t⟩

omit [DecidableEq I] in
theorem place (p : I → Space) (j : I) (s : Finset I) (c : ℝ) :
    Tendsto (fun t => (atRay p j s (c*t)).site) approach (𝓝 (p j)) := by
  simpa [atRay,ray] using
    (tendsto_const_nhds (x := p j)).add ((tends.const_mul c).smul_const axis)

def side (p : I → Space) (j i : I) (s : Finset I) := sign s i * ‖p j-p i‖

theorem side_limit (p : I → Space) (j i : I) (s : Finset I) (c : ℝ) :
    Tendsto (fun t => radius p i (atRay p j s (c*t))) approach (𝓝 (side p j i s)) :=
  ((place p j s c).sub_const (p i)).norm.const_mul (sign s i)

theorem origin (p : I → Space) (j : I) (s : Finset I) {t : ℝ} (ht : 0 < t) :
    radius p j (atRay p j s t) = sign s j * t := by
  simp [radius,atRay,ray,norm_smul,unit,abs_of_pos ht]

theorem side_live (inj : Function.Injective p) (ne : i ≠ j) (s : Finset I) :
    side p j i s ≠ 0 := by
  unfold side sign
  split <;> exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (inj.ne ne.symm)))

theorem square (p : I → Space) (j i : I) (s : Finset I) (t : ℝ) :
    radius p i (atRay p j s t)^2 = ‖p j-p i‖^2 + 2*t*(p j-p i) 0 + t^2 := by
  have sq : sign s i ^ 2 = 1 := by unfold sign; split <;> norm_num
  rw [radius,mul_pow]
  change sign s i ^ 2 * ‖p j + t • axis - p i‖^2 = _
  rw [sq,one_mul,add_sub_right_comm,norm_add_sq_real,real_inner_smul_right,norm_smul,unit]
  simp only [axis,EuclideanSpace.inner_single_right,one_mul,conj_trivial,
    mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem radial (p : I → Space) (j i : I) (s u : Finset I) :
    (∀ᶠ t in approach, radius p i (atRay p j s t) + radius p i (atRay p j u (2*t)) ≠ 0) ∧
    Tendsto (fun t => t^3 /
      (radius p i (atRay p j s t) + radius p i (atRay p j u (2*t)))) approach (𝓝 0) := by
  have h := (side_limit p j i s 1).sub (side_limit p j i u 2)
  simp only [one_mul] at h
  apply divide (a := (p j-p i) 0) h
  intro t
  rw [← sq_sub_sq,square,square]
  ring

theorem active (inj : Function.Injective p) (j i : I) (s : Finset I) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t in approach, radius p i (atRay p j s (c*t)) ≠ 0 := by
  by_cases ne : i = j
  · subst i
    filter_upwards [pos] with t ht
    rw [origin p j s (mul_pos hc ht)]
    unfold sign
    split <;> exact mul_ne_zero (by norm_num) (mul_pos hc ht).ne'
  exact (side_limit p j i s c).eventually_ne (side_live inj ne s)

theorem safe [Fintype I] (inj : Function.Injective p) (j : I) (s u : Finset I) :
    ∀ᶠ t in approach, SignedKernel.regular p (atRay p j s t) (atRay p j u (2*t)) := by
  apply eventually_all.mpr
  intro i
  have a := active inj j i s (by norm_num : (0:ℝ) < 1)
  simp only [one_mul] at a
  exact a.and ((active inj j i u (by norm_num : (0:ℝ) < 2)).and (radial p j i s u).1)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Collision
