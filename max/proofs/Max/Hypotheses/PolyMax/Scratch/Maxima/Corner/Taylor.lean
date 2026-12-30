import Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Ellipse
import Max.Hypotheses.Electrostatics.Kelvin

/-! # The first three derivatives of the physical potential

We compare derivatives of orders one through three, as functions of every
ordered tuple of directions. The value at the center is free. On the diagonal,
the Taylor polynomial uses these three entries with factors 1, 1/2 and 1/6.
The full potential is the library Kelvin potential in the Euclidean plane.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Taylor

open Cubic Local Filter Topology Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- A linear, bilinear and trilinear slot, evaluated on ordered directions. -/
abbrev Jet := (Plane → ℝ) × (Plane → Plane → ℝ) × (Plane → Plane → Plane → ℝ)

/-- Actual derivatives at the origin. The constant term is deliberately omitted. -/
def jet (f : Plane → ℝ) : Jet :=
  (fun u => iteratedFDeriv ℝ 1 f 0 ![u],
   fun u v => iteratedFDeriv ℝ 2 f 0 ![u, v],
   fun u v w => iteratedFDeriv ℝ 3 f 0 ![u, v, w])

/-- The cubic tensor of the collinear model at coefficient one. -/
def tensor (u v w : Plane) : ℝ :=
  6 * u 0 * v 0 * w 0 -
    3 * (u 0 * v 1 * w 1 + u 1 * v 0 * w 1 + u 1 * v 1 * w 0)

/-- The six corner coefficients expressed as a jet. -/
def target (c a b d l m : ℝ) : Jet :=
  (fun u => l * u 0 + m * u 1, form a b d, fun u v w => c * tensor u v w)

/-- Addition of the six coefficients adds the corresponding jets. -/
theorem target_add (c a b d l m c' a' b' d' l' m' : ℝ) :
    target c a b d l m + target c' a' b' d' l' m' =
      target (c + c') (a + a') (b + b') (d + d') (l + l') (m + m') := by
  ext <;> simp [target, form] <;> ring

private theorem third_line {f : Plane → ℝ} {z : Plane}
    (sm : ContDiffAt ℝ 3 f z) (u v w : Plane) :
    HasDerivAt (fun t : ℝ => hess f (z + t • u) v w)
      (iteratedFDeriv ℝ 3 f z ![u, v, w]) 0 := by
  have near : ContDiffAt ℝ 3 f (z + (0 : ℝ) • u) := by simpa
  have d := ((near.fderiv_right (m := 2) (by decide)).fderiv_right
    (m := 1) (by decide)).differentiableAt (by decide)
  let g (t : ℝ) := z + t • u
  have h := d.hasFDerivAt.comp_hasDerivAt (f := g) 0 (along z u 0)
  have hh := (h.clm_apply (hasDerivAt_const 0 v)).clm_apply (hasDerivAt_const 0 w)
  simp only [Function.comp_apply, g, map_zero, add_zero, zero_smul] at hh
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  exact hh

private theorem poly_third (p : Data) (u v w : Plane) :
    iteratedFDeriv ℝ 3 (poly p) 0 ![u, v, w] = p.c * tensor u v w := by
  have smooth : ContDiffAt ℝ 3 (poly p) 0 := by
    have h (i : Fin 2) : ContDiffAt ℝ 3 (fun z : Plane => z i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    have x := h 0
    have y := h 1
    unfold poly
    fun_prop
  apply (third_line smooth u v w).unique
  have line := ((hasDerivAt_id' (0 : ℝ)).mul_const (p.c * tensor u v w)).add_const
    (form p.a p.b p.d v w)
  rw [one_mul] at line
  convert! line using 1
  ext t
  rw [poly_hess]
  simp [form, tensor]
  ring

/-- Derivatives of the actual cubic, in every slot. -/
theorem jet_poly (p : Data) : jet (poly p) = target p.c p.a p.b p.d p.l p.m := by
  refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun u => funext fun v => ?_)
    (funext fun u => funext fun v => funext fun w => poly_third p u v w))
  · simp [jet, target, poly_deriv, dx, dy]
  · change iteratedFDeriv ℝ 2 (poly p) 0 ![u, v] = form _ _ _ u v
    rw [iteratedFDeriv_two_apply]
    change hess (poly p) 0 u v = _
    simp [poly_hess]

/-- Taylor normalization, including the factorial on the third derivative. -/
theorem recover (p : Data) (z : Plane) :
    (jet (poly p)).1 z + (jet (poly p)).2.1 z z / 2 +
      (jet (poly p)).2.2 z z z / 6 = poly p z := by
  rw [jet_poly]
  simp only [target, tensor, form, poly]
  ring

/-- The weight, displacement and two scalar products in the cubic term. -/
def third (z u v w : Plane) : ℝ :=
  15 * ⟪z, u⟫ * ⟪z, v⟫ * ⟪z, w⟫ / ‖z‖ ^ 4 -
    3 * (⟪z, u⟫ * ⟪v, w⟫ + ⟪z, v⟫ * ⟪u, w⟫ + ⟪z, w⟫ * ⟪u, v⟫) / ‖z‖ ^ 2

/-- Single-site contributions, parametrized by weight q/‖z‖³ at the center. -/
def atom (z : Plane) (a : ℝ) : Jet :=
  (fun u => a * ⟪z, u⟫,
   fun u v => a * (3 * ⟪z, u⟫ * ⟪z, v⟫ / ‖z‖ ^ 2 - ⟪u, v⟫),
   fun u v w => a * third z u v w)

private def zeroData : Data := ⟨0, 0, 0, 0, 0, 0⟩

private theorem pit_smooth {z : Plane} (hz : z ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (model zeroData) z := by
  rw [show model zeroData = fun z => -(1 / ‖z‖) by ext; simp [model, zeroData, poly]]
  exact (contDiffAt_const.div (contDiffAt_id.norm ℝ hz) (norm_ne_zero_iff.mpr hz)).neg

private theorem pit_hess {z : Plane} (hz : z ≠ 0) (v w : Plane) :
    hess (model zeroData) z v w =
      ⟪v, w⟫ / ‖z‖ ^ 3 - 3 * ⟪z, v⟫ * ⟪z, w⟫ / ‖z‖ ^ 5 := by
  rw [model_hess _ hz, poly_hess]
  simp [zeroData, form]

private theorem norm_line {z : Plane} (hz : z ≠ 0) (u : Plane) :
    HasDerivAt (fun t : ℝ => ‖z + t • u‖) (⟪z, u⟫ / ‖z‖) 0 := by
  have h := (along z u 0).norm_sq.sqrt (by simp [hz])
  simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at h
  convert! h using 1
  have nz := norm_ne_zero_iff.mpr hz
  field_simp

private theorem pit_third {z : Plane} (hz : z ≠ 0) (u v w : Plane) :
    iteratedFDeriv ℝ 3 (model zeroData) z ![u, v, w] = third z u v w / ‖z‖ ^ 3 := by
  apply (third_line (pit_smooth hz 3) u v w).unique
  have h := norm_line hz u
  have d₁ := (hasDerivAt_const (0 : ℝ) ⟪v, w⟫).fun_div (h.fun_pow 3) (by simp [hz])
  have dv := (along z u 0).inner ℝ (hasDerivAt_const 0 v)
  have dw := (along z u 0).inner ℝ (hasDerivAt_const 0 w)
  have d₂ := ((dv.const_mul 3).fun_mul dw).fun_div (h.fun_pow 5) (by simp [hz])
  have near : ∀ᶠ t : ℝ in 𝓝 0, z + t • u ≠ 0 :=
    (along z u 0).continuousAt.eventually (eventually_ne_nhds (by simpa))
  have eq := (d₁.sub d₂).congr_of_eventuallyEq
    (show (fun t : ℝ => hess (model zeroData) (z + t • u) v w) =ᶠ[𝓝 0] _ from
      near.mono fun _ hne => pit_hess hne v w)
  convert! eq using 1
  have nz := norm_ne_zero_iff.mpr hz
  simp only [third, zero_smul, add_zero, inner_zero_right, zero_add]
  norm_num
  field_simp
  ring

private theorem shift {x : Plane} (hx : x ≠ 0) (q : ℝ) {n : ℕ} (v : Fin n → Plane) :
    iteratedFDeriv ℝ n (fun z => q / dist z x) 0 v =
      -q * iteratedFDeriv ℝ n (model zeroData) (-x) v := by
  have eq : (fun z => q / dist z x) = fun z => -q • model zeroData (z - x) := by
    ext z
    simp [model, zeroData, poly, dist_eq_norm, div_eq_mul_inv]
  have h : ContDiffAt ℝ n (fun z => model zeroData (z - x)) 0 :=
    (pit_smooth (by simpa using hx : (0 : Plane) - x ≠ 0) n).comp (f := fun z => z - x) 0
      (contDiffAt_id.sub contDiffAt_const)
  rw [eq, iteratedFDeriv_const_smul_apply' h, iteratedFDeriv_comp_sub, zero_sub]
  rfl

/-- Jet of a single physical charge at an arbitrary nonzero position. -/
theorem jet_atom {x : Plane} (hx : x ≠ 0) (q : ℝ) :
    jet (fun z => q / dist z x) = atom x (q / ‖x‖ ^ 3) := by
  have hn := neg_ne_zero.mpr hx
  refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun u => funext fun v => ?_)
    (funext fun u => funext fun v => funext fun w => ?_))
  · change iteratedFDeriv ℝ 1 _ 0 ![u] = _
    rw [shift hx, iteratedFDeriv_one_apply, model_deriv _ hn, poly_deriv]
    simp [atom, dx, dy, zeroData]
    ring
  · change iteratedFDeriv ℝ 2 _ 0 ![u, v] = _
    rw [shift hx, iteratedFDeriv_two_apply]
    change -q * hess (model zeroData) (-x) u v = _
    rw [pit_hess hn]
    simp [atom]
    have nz := norm_ne_zero_iff.mpr hx
    field_simp
    ring
  · change iteratedFDeriv ℝ 3 _ 0 ![u, v, w] = _
    rw [shift hx, pit_third hn]
    simp [third, atom]
    ring

variable {ι : Type*} [Fintype ι] {x : ι → Plane}

/-- Superposition for the actual library potential at a nonsingular origin. -/
theorem jet_potential (hx : ∀ i, x i ≠ 0) (q : ι → ℝ) :
    jet (Kelvin.potential x q) = ∑ i, atom (x i) (q i / ‖x i‖ ^ 3) := by
  let f (i : ι) (z : Plane) := q i / dist z (x i)
  have sm (n : ℕ) (i : ι) (_ : i ∈ Finset.univ) : ContDiffAt ℝ n (f i) 0 := by
    have ne : (0 : Plane) - x i ≠ 0 := by simpa using hx i
    simp only [f, dist_eq_norm]
    exact contDiffAt_const.div ((contDiffAt_id.sub contDiffAt_const).norm ℝ ne)
      (norm_ne_zero_iff.mpr ne)
  have eq : jet (Kelvin.potential x q) = ∑ i, jet (f i) := by
    change jet (fun z => ∑ i, f i z) = _
    ext <;> simp only [jet, iteratedFDeriv_fun_sum_apply (sm _),
      ContinuousMultilinearMap.sum_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  exact eq.trans (Finset.sum_congr rfl fun i _ => jet_atom (hx i) _)

/-- Charges corresponding to assigned weights at the origin. -/
def charges (x : ι → Plane) (a : ι → ℝ) (i : ι) : ℝ := a i * ‖x i‖ ^ 3

/-- A source with prescribed weight has precisely that weight in the jet. -/
theorem jet_weights (hx : ∀ i, x i ≠ 0) (a : ι → ℝ) :
    jet (Kelvin.potential x (charges x a)) = ∑ i, atom (x i) (a i) := by
  rw [jet_potential hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [charges, mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (hx i)))]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Taylor
