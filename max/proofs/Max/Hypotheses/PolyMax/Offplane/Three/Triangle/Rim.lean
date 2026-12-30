import Max.Hypotheses.PolyMax.Offplane.Three.Rim
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Kernel
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Smooth

/-!
# The triangle of three like charges: the normalised charges fold along the frontier

Three sites s of space, not on one line. Write Ξ for the map to the disc of the copy of the
sites (`Disc.map`, `Disc.copy`). The region is the set of parameters of the open triangle with
|Ξ| < 1/3, and its frontier is the curve x ψ = Ξ⁻¹(e^{iψ}/3) (`Disc.curve`).

`Triangle.margin s` is 1/9 − |Ξ|², positive exactly on the region near the frontier.
`Triangle.kernel s ψ` is the vector of parameters with displacement i e^{iψ/2}; the
derivative of the normalised charges at x ψ kills it (`Triangle.kernel_ker`).

`Triangle.rim`: the region, the normalised charges, the margin, the frontier curve and the
kernel satisfy `Rim`.

`Triangle.sheet_of_rim`: the region is one sheet if the three hypotheses of `Rim.injOn`
hold for them. They are: for each vector n ≠ 0 at most one parameter of a period at which
the derivative of the normalised charges has image across n; at most three cusps in a
period, a cusp being a parameter at which the derivative of the margin kills the kernel;
and at a cusp a negative second derivative along the kernel of the combination of the
margin and of the product of n with the normalised charges that has derivative zero there.
None of the three is proved here.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Set Filter Topology ComplexConjugate
open scoped Real

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space}

/-- 1/9 minus the squared norm of the map to the disc of the copy of the sites. -/
def margin (s : Fin 3 → Space) (z : ℝ × ℝ) : ℝ :=
  1 / 9 - ‖Disc.map (Disc.copy s) z‖ ^ 2

/-- The vector of parameters with displacement i e^{iψ/2}. -/
def kernel (s : Fin 3 → Space) (ψ : ℝ) : ℝ × ℝ :=
  lift s (Complex.I * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I))

/-- For sites not on one line the frontier curve has positive weights. -/
theorem curve_inside (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    Disc.curve (Disc.copy s) (1 / 3) ψ ∈ Disc.inside :=
  Disc.curve_mem (Disc.area_copy line) (by norm_num) (by norm_num) ψ

/-- For sites not on one line the map to the disc is e^{iψ}/3 on the frontier curve. -/
theorem map_curve (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    Disc.map (Disc.copy s) (Disc.curve (Disc.copy s) (1 / 3) ψ) =
      ((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I) :=
  Disc.map_curve (Disc.area_copy line) (by norm_num) (by norm_num) ψ

/-- For sites not on one line the frontier curve lies on the frontier of the region. -/
theorem curve_frontier (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    Disc.curve (Disc.copy s) (1 / 3) ψ ∈ frontier (region s) := by
  rw [Disc.region_frontier_curve line]
  exact mem_range_self ψ

/-- For sites not on one line the displacement of the kernel is i e^{iψ/2}. -/
theorem shift_kernel (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    shift s (kernel s ψ) = Complex.I * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) :=
  shift_lift line _

/-- For sites not on one line the kernel is not zero. -/
theorem kernel_ne (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) : kernel s ψ ≠ 0 := by
  intro h
  have e := shift_kernel line ψ
  rw [h] at e
  have z : shift s 0 = 0 := by
    simp [shift,Disc.rate,Fin.sum_univ_three]
  rw [z] at e
  exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _) e.symm

/-- For sites not on one line the derivative of the normalised charges on the frontier
curve kills the kernel. -/
theorem kernel_ker (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    fderiv ℝ (normal s) (Disc.curve (Disc.copy s) (1 / 3) ψ) (kernel s ψ) = 0 := by
  rw [kernel_eq line (curve_inside line ψ),shift_kernel line,map_curve line]
  have c : conj (Complex.I * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I)) =
      -Complex.I * Complex.exp (-(((ψ / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [map_mul,Complex.conj_I,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring_nf
  have e : Complex.exp (ψ * Complex.I) = Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have one : Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((ψ / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  rw [c,e]
  generalize Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) = E at one ⊢
  generalize Complex.exp (-(((ψ / 2 : ℝ) : ℂ) * Complex.I)) = E' at one ⊢
  push_cast
  linear_combination (-Complex.I * E) * one

/-- For sites not on one line the margin is twice continuously differentiable at each
parameter with positive weights. -/
theorem margin_contDiffAt (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ}
    (hx : x ∈ Disc.inside) : ContDiffAt ℝ 2 (margin s) x :=
  (contDiffAt_const (c := (1 / 9 : ℝ))).sub (Disc.normSq_contDiffAt (Disc.area_copy line) hx)

/-- For sites not on one line and positive weights the derivative of the margin along h is
−2 Re(conj Ξ dΞ(h)). -/
theorem margin_fderiv (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ} (hx : x ∈ Disc.inside)
    (h : ℝ × ℝ) : fderiv ℝ (margin s) x h =
      -(2 * (conj (Disc.map (Disc.copy s) x) * Disc.linear (Disc.copy s) x h).re) := by
  have d := (Disc.normSq_hasStrictFDerivAt (Disc.area_copy line) hx).hasFDerivAt
  have e : fderiv ℝ (margin s) x = -Disc.normSqLinear (Disc.copy s) x := by
    rw [← d.fderiv]
    exact fderiv_const_sub (1 / 9 : ℝ)
  rw [e,neg_apply,Disc.normSqLinear_apply]

/-- For sites not on one line the region, the normalised charges, the margin, the frontier
curve and the kernel satisfy `Rim`. -/
theorem rim (line : ¬Collinear ℝ (Set.range s)) :
    Rim (region s) (normal s) (margin s) (Disc.curve (Disc.copy s) (1 / 3)) (kernel s) where
  opn := by
    rw [Disc.region_eq line]
    exact Disc.sublevel_open (Disc.area_copy line) (1 / 3)
  compact := by
    rw [Disc.region_closure line]
    exact Disc.compact (Disc.area_copy line) (by norm_num)
  cont := normal_continuousOn line
  loc := fun z hz => by
    obtain ⟨φ,zφ,eq⟩ := normal_local line hz
    exact ⟨φ,zφ,fun w _ => congrFun eq w⟩
  rim := Disc.region_frontier_curve line
  period := Disc.curve_periodic
  smooth := Disc.curve_hasDerivAt (Disc.area_copy line) (by norm_num) (by norm_num)
  speed := Disc.curve_deriv_ne (Disc.area_copy line) (by norm_num) (by norm_num)
  side := fun ψ => by
    filter_upwards [Disc.inside_open.mem_nhds (curve_inside line ψ)] with z hz
    constructor
    · intro zc
      rw [Disc.region_closure line] at zc
      have n0 := norm_nonneg (Disc.map (Disc.copy s) z)
      have le := zc.2
      unfold margin
      nlinarith
    · intro pos
      rw [Disc.region_eq line]
      refine ⟨hz,?_⟩
      have n0 := norm_nonneg (Disc.map (Disc.copy s) z)
      unfold margin at pos
      nlinarith
  μ2 := fun ψ => margin_contDiffAt line (curve_inside line ψ)
  F2 := fun ψ => normal_contDiffAt line (curve_inside line ψ)
  zero := fun ψ => by
    rw [margin,map_curve line,norm_mul,Complex.norm_real,Complex.norm_exp_ofReal_mul_I]
    norm_num
  dμ := fun ψ => by
    have ne : Disc.map (Disc.copy s) (Disc.curve (Disc.copy s) (1 / 3) ψ) ≠ 0 := by
      rw [map_curve line]
      exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    have e : fderiv ℝ (margin s) (Disc.curve (Disc.copy s) (1 / 3) ψ) =
        -fderiv ℝ (fun y => ‖Disc.map (Disc.copy s) y‖ ^ 2)
          (Disc.curve (Disc.copy s) (1 / 3) ψ) :=
      fderiv_const_sub (1 / 9 : ℝ)
    rw [e]
    exact neg_ne_zero.mpr
      (Disc.normSq_fderiv_ne (Disc.area_copy line) (curve_inside line ψ) ne)
  κ0 := kernel_ne line
  ker := kernel_ker line

/-- For sites not on one line the region is one sheet under three hypotheses on the
frontier curve x and the kernel κ. For each vector n ≠ 0 at most one parameter of a period
has the image of the derivative of the normalised charges across n. A period holds at most
three cusps, the parameters at which the derivative of the margin kills the kernel. At
each cusp, for each n to which that image is not orthogonal and each combination of the
margin and of the product of n with the normalised charges whose derivative vanishes at the
cusp, the second derivative of the combination along the kernel is negative. -/
theorem sheet_of_rim (line : ¬Collinear ℝ (Set.range s))
    (turns : ∀ n : ℝ × ℝ, n ≠ 0 → {ψ | ψ ∈ Ico 0 (2 * π) ∧ ∀ v, Line.dot n
      (fderiv ℝ (normal s) (Disc.curve (Disc.copy s) (1 / 3) ψ) v) = 0}.Subsingleton)
    (cusps : {ψ | ψ ∈ Ico 0 (2 * π) ∧ fderiv ℝ (margin s)
      (Disc.curve (Disc.copy s) (1 / 3) ψ) (kernel s ψ) = 0}.encard ≤ 3)
    (sharp : ∀ ψ, fderiv ℝ (margin s) (Disc.curve (Disc.copy s) (1 / 3) ψ) (kernel s ψ) = 0 →
      ∀ (n : ℝ × ℝ) (b c : ℝ),
      (∃ v, Line.dot n (fderiv ℝ (normal s) (Disc.curve (Disc.copy s) (1 / 3) ψ) v) ≠ 0) →
      (∀ v, fderiv ℝ (margin s) (Disc.curve (Disc.copy s) (1 / 3) ψ) v =
        c * Line.dot n (fderiv ℝ (normal s) (Disc.curve (Disc.copy s) (1 / 3) ψ) v)) →
      iteratedDeriv 2 (fun t : ℝ =>
        margin s (Disc.curve (Disc.copy s) (1 / 3) ψ + t • kernel s ψ) -
          c * (Line.dot n (normal s (Disc.curve (Disc.copy s) (1 / 3) ψ + t • kernel s ψ)) -
            b)) 0 < 0) :
    Sheet s :=
  (sheet_iff line).mpr ((rim line).injOn turns cusps sharp)

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
