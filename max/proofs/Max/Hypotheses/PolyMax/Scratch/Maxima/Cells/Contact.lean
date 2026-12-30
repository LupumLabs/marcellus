import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Plane

/-! # Second-order contact with a continued section

For centre x and planar source P deform the squared distance by subtracting
λ |z−x|². The first derivative at x is unchanged. The Hessian acquires the
isotropic increment λ/|x−P|³. At λ = P₂/x₂ this gives exactly the osculating
continuation. At a critical point of the original planar potential the total
increment is its planar Laplacian times the identity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Contact

open Chart Plane Filter Topology Challenge

set_option autoImplicit false
noncomputable section

/-- Euclidean squared length in the coordinate plane. -/
def normSq (z : Param) : ℝ := z.1 ^ 2 + z.2 ^ 2

def dot (z w : Param) : ℝ := z.1 * w.1 + z.2 * w.2

def rad (P x : Param) (d : ℝ) (z : Param) : ℝ := normSq (z - P) - d * normSq (z - x)

def atom (P x : Param) (d : ℝ) (z : Param) : ℝ := (Real.sqrt (rad P x d z))⁻¹

def trend (P x : Param) (d : ℝ) (z v : Param) : ℝ := dot (z - P) v - d * dot (z - x) v

def speed (P x : Param) (d : ℝ) (z v : Param) : ℝ := -trend P x d z v * atom P x d z ^ 3

/-- Curvature of one deformed inverse distance along a straight line. -/
def bend (P x : Param) (d : ℝ) (z v : Param) : ℝ :=
  3 * trend P x d z v ^ 2 * atom P x d z ^ 5 -
  (1 - d) * normSq v * atom P x d z ^ 3

variable {P x z v : Param} {d t : ℝ} {g : ℝ → Param}

theorem normSq_pos (hv : v ≠ 0) : 0 < normSq v := by
  unfold normSq
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun e => hv (Prod.ext h e)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem rad_base (P x : Param) (d : ℝ) : rad P x d x = normSq (x - P) := by
  simp [rad, normSq]

theorem atom_base (P x : Param) (d : ℝ) : atom P x d x = (Real.sqrt (normSq (x - P)))⁻¹ := by
  rw [atom, rad_base]

theorem trend_base (P x v : Param) (d : ℝ) : trend P x d x v = dot (x - P) v := by
  simp [trend, dot]

theorem rad_smooth (P x : Param) (d : ℝ) (z : Param) : ContDiffAt ℝ 2 (rad P x d) z := by
  unfold rad normSq
  fun_prop

theorem atom_smooth (hr : 0 < rad P x d z) : ContDiffAt ℝ 2 (atom P x d) z :=
  ((rad_smooth P x d z).sqrt hr.ne').inv (Real.sqrt_pos.mpr hr).ne'

private theorem d1 (h : HasDerivAt g v t) :
    HasDerivAt (fun s => (g s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private theorem d2 (h : HasDerivAt g v t) :
    HasDerivAt (fun s => (g s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem distance_deriv (h : HasDerivAt g v t) (P : Param) :
    HasDerivAt (fun s => normSq (g s - P)) (2 * dot (g t - P) v) t := by
  have D := (((d1 h).sub_const P.1).fun_pow 2).add (((d2 h).sub_const P.2).fun_pow 2)
  refine D.congr_deriv ?_
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem atom_deriv (h : HasDerivAt g v t) (hr : 0 < rad P x d (g t)) :
    HasDerivAt (atom P x d ∘ g) (speed P x d (g t) v) t := by
  have dr := (distance_deriv h P).sub ((distance_deriv h x).const_mul d)
  have D := (dr.sqrt hr.ne').inv (Real.sqrt_pos.mpr hr).ne'
  refine D.congr_deriv ?_
  simp only [speed, trend, atom, rad, Pi.sub_apply, div_eq_mul_inv, inv_pow]
  ring

theorem trend_deriv (h : HasDerivAt g v t) (P x : Param) (d : ℝ) :
    HasDerivAt (fun s => trend P x d (g s) v) ((1 - d) * normSq v) t := by
  have D (Q : Param) : HasDerivAt (fun s => dot (g s - Q) v) (normSq v) t := by
    have H := (((d1 h).sub_const Q.1).mul_const v.1).add (((d2 h).sub_const Q.2).mul_const v.2)
    exact H.congr_deriv (by unfold normSq; ring)
  exact ((D P).sub ((D x).const_mul d)).congr_deriv (by ring)

theorem speed_deriv (h : HasDerivAt g v t) (hr : 0 < rad P x d (g t)) :
    HasDerivAt (fun s => speed P x d (g s) v) (bend P x d (g t) v) t := by
  have D := (trend_deriv h P x d).neg.mul ((atom_deriv h hr).fun_pow 3)
  refine D.congr_deriv ?_
  simp only [bend, speed, Pi.neg_apply, Function.comp_apply]
  ring

variable {n : ℕ} {p : Fin n → Space} {q δ : Fin n → ℝ}

/-- The sum with a separate deformation coefficient for each source. -/
def model (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) (δ : Fin n → ℝ) (z : Param) : ℝ :=
  ∑ i, q i * atom (flat (p i)) x (δ i) z

def regular (p : Fin n → Space) (x : Param) (δ : Fin n → ℝ) (z : Param) : Prop :=
  ∀ i, 0 < rad (flat (p i)) x (δ i) z

def slope (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) (δ : Fin n → ℝ)
    (z v : Param) : ℝ :=
  ∑ i, q i * speed (flat (p i)) x (δ i) z v

theorem smooth (q : Fin n → ℝ) (hr : regular p x δ z) :
    ContDiffAt ℝ 2 (model p q x δ) z :=
  ContDiffAt.sum fun i _ => contDiffAt_const.mul (atom_smooth (hr i))

theorem near (hr : regular p x δ z) : ∀ᶠ w in 𝓝 z, regular p x δ w :=
  eventually_all.mpr fun i =>
    (rad_smooth _ _ _ _).continuousAt.eventually (lt_mem_nhds (hr i))

theorem model_deriv (q : Fin n → ℝ) (h : HasDerivAt g v t) (hr : regular p x δ (g t)) :
    HasDerivAt (model p q x δ ∘ g) (slope p q x δ (g t) v) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (atom_deriv h (hr i)).const_mul (q i)

theorem slope_deriv (q : Fin n → ℝ) (h : HasDerivAt g v t) (hr : regular p x δ (g t)) :
    HasDerivAt (fun s => slope p q x δ (g s) v)
      (∑ i, q i * bend (flat (p i)) x (δ i) (g t) v) t :=
  HasDerivAt.fun_sum fun i _ => (speed_deriv h (hr i)).const_mul (q i)

theorem fderiv_model (q : Fin n → ℝ) (hr : regular p x δ z) (v : Param) :
    fderiv ℝ (model p q x δ) z v = slope p q x δ z v := by
  have h0 : regular p x δ (z + (0 : ℝ) • v) := by simpa
  have d := ((smooth q h0).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => z + t • v) 0 (Local.along z v 0)
  simpa using d.unique (model_deriv q (Local.along z v 0) h0)

theorem hess_model (q : Fin n → ℝ) (hr : regular p x δ z) (v : Param) :
    Local.hess (model p q x δ) z v v = ∑ i, q i * bend (flat (p i)) x (δ i) z v := by
  have h0 : regular p x δ (z + (0 : ℝ) • v) := by simpa
  have D := Local.slope_deriv (x := z) (v := v) (t := 0) (smooth q h0) v
  have ne : ∀ᶠ t in 𝓝 (0 : ℝ), regular p x δ (z + t • v) :=
    (Local.along z v 0).continuousAt.eventually (near h0)
  have eq : (fun t : ℝ => fderiv ℝ (model p q x δ) (z + t • v) v) =ᶠ[𝓝 0]
      fun t => slope p q x δ (z + t • v) v := by
    filter_upwards [ne] with t ht using fderiv_model q ht v
  have h := eq.deriv_eq
  rw [D.deriv, (slope_deriv q (Local.along z v 0) h0).deriv] at h
  simpa using h

/-- The actual potential restricted to the site plane. -/
def physical (p : Fin n → Space) (q : Fin n → ℝ) : Param → ℝ := potential q p ∘ snap

/-- The deformation coefficient η/y₀ of the osculating section. -/
def change (p : Fin n → Space) (x : Param) (i : Fin n) : ℝ := p i 1 / x.2

/-- The osculating continuation, now as a function on the site plane. -/
def osc (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) : Param → ℝ :=
  model p q x (change p x)

/-- Inverse distance from the point to site i in the plane. -/
def invDist (p : Fin n → Space) (x : Param) (i : Fin n) : ℝ :=
  (Real.sqrt (normSq (x - flat (p i))))⁻¹

/-- Vertical first moment of the inverse-cube weights. -/
def moment (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) : ℝ :=
  ∑ i, q i * p i 1 * invDist p x i ^ 3

/-- The trace in orthonormal Euclidean coordinates on the plane. -/
def lap (f : Param → ℝ) (x : Param) : ℝ :=
  Local.hess f x (1, 0) (1, 0) + Local.hess f x (0, 1) (0, 1)

theorem regular_at (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (δ : Fin n → ℝ) :
    regular p x δ x := by
  intro i
  rw [rad_base]
  apply normSq_pos
  intro h
  have e := sub_eq_zero.mp h
  apply hx
  refine ⟨i, ?_⟩
  rw [e]
  ext j
  fin_cases j
  · rfl
  · rfl
  · exact hp i

theorem physical_eq (hp : ∀ i, p i 2 = 0) (q : Fin n → ℝ) (x : Param) :
    physical p q = model p q x 0 := by
  ext z
  simp only [physical, Function.comp_apply, potential, Electrostatics.Kelvin.potential,
    model, atom, rad, Pi.zero_apply, zero_mul, sub_zero, div_eq_mul_inv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Section.planar_dist (snap z) _ (hp i)]
  simp [normSq, flat, snap]

theorem physical_smooth (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p)
    (q : Fin n → ℝ) : ContDiffAt ℝ 2 (physical p q) x := by
  rw [physical_eq hp q x]
  exact smooth q (regular_at hp hx 0)

theorem osc_smooth (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (q : Fin n → ℝ) :
    ContDiffAt ℝ 2 (osc p q x) x :=
  smooth q (regular_at hp hx _)

/-- All deformations have the same value and covector at the centre. -/
theorem contact (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (q δ : Fin n → ℝ) :
    model p q x δ x = physical p q x ∧
    fderiv ℝ (model p q x δ) x = fderiv ℝ (physical p q) x := by
  rw [physical_eq hp q x]
  constructor
  · simp only [model, atom_base]
  apply ContinuousLinearMap.ext
  intro v
  rw [fderiv_model q (regular_at hp hx δ), fderiv_model q (regular_at hp hx 0)]
  simp only [slope, speed, atom_base, trend_base]

theorem osc_hess (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (q : Fin n → ℝ)
    (v : Param) : Local.hess (osc p q x) x v v =
      Local.hess (physical p q) x v v + moment p q x / x.2 * normSq v := by
  rw [osc, physical_eq hp q x, hess_model q (regular_at hp hx _),
    hess_model q (regular_at hp hx 0)]
  simp only [moment, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bend, atom_base, trend_base, invDist, change, Pi.zero_apply]
  ring

private theorem trace_atom (P x : Param) (hr : 0 < normSq (x - P)) :
    bend P x 0 x (1, 0) + bend P x 0 x (0, 1) = (Real.sqrt (normSq (x - P)))⁻¹ ^ 3 := by
  have e : (Real.sqrt (normSq (x - P)))⁻¹ ^ 2 * normSq (x - P) = 1 := by
    rw [inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']
  simp only [bend, atom_base, trend_base, dot, normSq] at *
  linear_combination 3 * (Real.sqrt ((x - P).1 ^ 2 + (x - P).2 ^ 2))⁻¹ ^ 3 * e

/-- The planar trace is the sum of the signed inverse-cube weights. -/
theorem lap_eq (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (q : Fin n → ℝ) :
    lap (physical p q) x = ∑ i, q i * invDist p x i ^ 3 := by
  rw [physical_eq hp q x, lap, hess_model q (regular_at hp hx 0),
    hess_model q (regular_at hp hx 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := regular_at hp hx 0 i
  rw [rad_base] at h
  rw [← mul_add, Pi.zero_apply, trace_atom _ _ h]
  rfl

theorem vertical (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (q : Fin n → ℝ) :
    fderiv ℝ (physical p q) x (0, 1) = moment p q x - x.2 * lap (physical p q) x := by
  rw [lap_eq hp hx, physical_eq hp q x, fderiv_model q (regular_at hp hx 0)]
  simp only [slope, moment, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [speed, atom_base, trend_base, dot, invDist, Prod.snd_sub, flat]
  ring

/-- At any critical point the osculating and physical Hessians differ by the
physical Laplacian times the Euclidean identity matrix. -/
theorem critical_hess (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (hy : 0 < x.2)
    (crit : fderiv ℝ (physical p q) x = 0) (v : Param) :
    Local.hess (osc p q x) x v v =
      Local.hess (physical p q) x v v + lap (physical p q) x * normSq v := by
  have h := vertical hp hx q
  rw [crit, zero_apply] at h
  rw [osc_hess hp hx, sub_eq_zero.mp h.symm, mul_div_cancel_left₀ _ hy.ne']

/-- Exact directional criterion, also applicable to stationary points of saddle type. -/
theorem osc_iff (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (hy : 0 < x.2) :
    Local.NondegenerateLocalMax (osc p q x) x ↔
      fderiv ℝ (physical p q) x = 0 ∧
        ∀ v ≠ 0, Local.hess (physical p q) x v v + lap (physical p q) x * normSq v < 0 := by
  rw [Local.nondegenerate_iff (osc_smooth hp hx q), osc, (contact hp hx q _).2]
  exact and_congr_right fun h => by
    change (∀ v ≠ 0, Local.hess (osc p q x) x v v < 0) ↔ _
    simp only [critical_hess hp hx hy h]

/-- A physical nondegenerate maximum of the planar potential is also a
nondegenerate local maximum of its osculating continuation. -/
theorem osculating_maximum (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (physical p q) x) :
    Local.NondegenerateLocalMax (osc p q x) x := by
  have neg := Local.hess_neg (physical_smooth hp hx q) mx
  have hl : lap (physical p q) x < 0 :=
    add_neg (neg (1, 0) (by simp)) (neg (0, 1) (by simp))
  exact (osc_iff hp hx hy).mpr ⟨mx.1.fderiv_eq_zero, fun v hv =>
    add_neg (neg v hv) (mul_neg_of_neg_of_pos hl (normSq_pos hv))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Contact
