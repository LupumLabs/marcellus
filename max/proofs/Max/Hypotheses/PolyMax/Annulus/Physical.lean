import Max.Hypotheses.Electrostatics.CoulombDerivative
import Max.Hypotheses.PolyMax.Annulus.Lift
import Max.Hypotheses.PolyMax.ComplexRoots.Basic

/-! # Real equilibria on the positive inverse-distance graph

The real graph derivative and its imaginary multiple account for the
spatial coordinates of every complex tangent. The auxiliary rows have
invertible derivative on the remaining vertical space. -/

namespace Max.Hypotheses.PolyMax.Annulus.Lift

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- The lift with real spatial coordinates and positive inverse distances,
away from the sites. -/
def physical (p : Fin n → Space) (x : Space) : Point n :=
  Sum.elim (fun j => (x j : ℂ)) (fun i => (‖x - p i‖ : ℂ)⁻¹)

@[simp] theorem physical_left (p : Fin n → Space) (x : Space) (j : Fin 3) :
    physical p x (.inl j) = (x j : ℂ) := rfl

@[simp] theorem physical_right (p : Fin n → Space) (x : Space) (i : Fin n) :
    physical p x (.inr i) = (‖x - p i‖ : ℂ)⁻¹ := rfl

theorem physical_injective (p : Fin n → Space) : Function.Injective (physical p) := by
  intro x y h
  ext j
  exact Complex.ofReal_injective (congrFun h (.inl j))

theorem radii_physical (_hx : Equilibrium p q x) :
    radii (physical p x) = fun i => (‖x - p i‖ : ℂ) := by
  funext i
  simp [radii]

theorem quad_physical (p : Fin n → Space) (x : Space) (i : Fin n) :
    quad (physical p x ∘ Sum.inl) (p i) = (‖x - p i‖ : ℂ)^2 := by
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
  simp [quad, Real.norm_eq_abs, sq_abs]

private def embed (n : ℕ) : Space →L[ℝ] Point n :=
  ContinuousLinearMap.pi (Sum.elim
    (fun j => Complex.ofRealCLM.comp (EuclideanSpace.proj j)) (fun _ => 0))

private theorem system_graph (away : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    system p (fun i => (q i : ℂ)) (physical p x) = embed n (field p q x) := by
  ext u : 1
  cases u with
  | inl j =>
    change (∑ i, (q i : ℂ) * physical p x (.inr i)^3 *
      (physical p x (.inl j) - (p i j : ℂ))) = ((field p q x) j : ℂ)
    have sum : field p q x j = ∑ i, weight p q x i * (x j - p i j) := by
      change (EuclideanSpace.proj j) (field p q x) = _
      simp [field, map_sum, EuclideanSpace.proj]
    simp [sum, weight, dist_eq_norm, div_eq_mul_inv, inv_pow]
  | inr i =>
    change physical p x (.inr i)^2 * quad (physical p x ∘ Sum.inl) (p i) - 1 = 0
    have h : (‖x - p i‖ : ℂ) ≠ 0 := by simp [sub_ne_zero.mpr (away i)]
    rw [physical_right, quad_physical, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h), sub_self]

theorem system_physical (hx : Equilibrium p q x) :
    system p (fun i => (q i : ℂ)) (physical p x) = 0 := by
  rw [system_graph hx.1, hx.2, map_zero]

private theorem graph_diff (away : ∀ i, x ≠ p i) : DifferentiableAt ℝ (physical p) x := by
  apply differentiableAt_pi.mpr
  rintro (j | i)
  · exact (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).differentiableAt
  have h := ((differentiableAt_id (𝕜 := ℝ) (x := x)).sub_const (p i)).norm ℝ
    (show x - p i ≠ 0 from sub_ne_zero.mpr (away i))
  have e : (‖x - p i‖ : ℂ) ≠ 0 := by simp [sub_ne_zero.mpr (away i)]
  exact (Complex.ofRealCLM.differentiableAt.comp x h).inv e

private theorem graph_left (away : ∀ i, x ≠ p i) (u : Space) (j : Fin 3) :
    fderiv ℝ (physical p) x u (.inl j) = (u j : ℂ) := by
  have e := (hasFDerivAt_apply (𝕜 := ℝ) (.inl j) _).comp x (graph_diff away).hasFDerivAt
  exact DFunLike.congr_fun (e.unique
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasFDerivAt) u

private theorem graph_derivative (away : ∀ i, x ≠ p i) (q : Fin n → ℝ) (u : Space) :
    fderiv ℂ (system p (fun i => (q i : ℂ))) (physical p x) (fderiv ℝ (physical p) x u) =
      embed n (fderiv ℝ (field p q) x u) := by
  have e := ((analytic_system p (fun i => (q i : ℂ)) (physical p x)).differentiableAt.hasFDerivAt
    |>.restrictScalars ℝ).comp x (graph_diff away).hasFDerivAt
  have d := (embed n).hasFDerivAt.comp x
    ((hasStrictFDerivAt_field (q := q) away).differentiableAt.hasFDerivAt)
  have near : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i := eventually_all.mpr fun i =>
    eventually_ne_nhds (away i)
  exact DFunLike.congr_fun (e.unique (d.congr_of_eventuallyEq
    (near.mono fun _ h => system_graph h q))) u

variable {w : Point n}

private theorem vertical_row (a : Fin n → ℂ) (p : Fin n → Space) (z w : Point n)
    (zero : ∀ j, w (.inl j) = 0) (i : Fin n) :
    fderiv ℂ (system p a) z w (.inr i) =
      2 * z (.inr i) * w (.inr i) * quad (z ∘ Sum.inl) (p i) := by
  have line : HasDerivAt (fun t : ℂ => z + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const w).const_add z
  have d := (analytic_system p a (z + (0 : ℂ) • w)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    0 line
  have e := (hasFDerivAt_apply (𝕜 := ℂ) (.inr i) _).comp_hasDerivAt 0 d
  have h : HasDerivAt (fun t : ℂ =>
      (z (.inr i) + t * w (.inr i))^2 * quad (z ∘ Sum.inl) (p i) - 1)
      (fderiv ℂ (system p a) z w (.inr i)) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def, ContinuousLinearMap.proj_apply,
      system, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero, mul_zero] using! e
  apply h.unique
  have scalar := ((hasDerivAt_id' (0 : ℂ)).mul_const (w (.inr i))).const_add (z (.inr i))
  simpa using (((scalar.pow 2).mul_const (quad (z ∘ Sum.inl) (p i))).sub_const 1)

private theorem vertical (away : ∀ i, x ≠ p i) (a : Fin n → ℂ)
    (zero : ∀ j, w (.inl j) = 0)
    (last : ∀ i, fderiv ℂ (system p a) (physical p x) w (.inr i) = 0) : w = 0 := by
  ext u : 1
  cases u with
  | inl j => exact zero j
  | inr i =>
    have e := last i
    rw [vertical_row a p _ w zero, physical_right, quad_physical] at e
    have h : (‖x - p i‖ : ℂ) ≠ 0 := by simp [sub_ne_zero.mpr (away i)]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (pow_ne_zero 2 h))).resolve_left
      (mul_ne_zero two_ne_zero (inv_ne_zero h))

private theorem injective (hx : Equilibrium p q x)
    (reg : Function.Injective (fderiv ℝ (field p q) x)) :
    Function.Injective (fderiv ℂ (system p (fun i => (q i : ℂ))) (physical p x)) := by
  let J := fderiv ℂ (system p (fun i => (q i : ℂ))) (physical p x)
  let L := fderiv ℝ (physical p) x
  let A := fderiv ℝ (field p q) x
  suffices ker : ∀ w, J w = 0 → w = 0 by
    intro y z e
    apply sub_eq_zero.mp
    exact ker (y - z) ((map_sub J y z).trans (sub_eq_zero.mpr e))
  intro w hw
  let y : Space := WithLp.toLp 2 fun j => (w (.inl j)).re
  let z : Space := WithLp.toLp 2 fun j => (w (.inl j)).im
  let v := w - (L y + Complex.I • L z)
  have left (j : Fin 3) : v (.inl j) = 0 := by
    simp only [v, L, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, graph_left hx.1]
    rw [mul_comm, sub_eq_zero]
    exact (Complex.re_add_im _).symm
  have eq : J v = -(embed n (A y) + Complex.I • embed n (A z)) := by
    unfold v
    rw [map_sub, hw, zero_sub, map_add, map_smul,
      show J (L y) = _ from graph_derivative hx.1 q y,
      show J (L z) = _ from graph_derivative hx.1 q z]
  have e : v = 0 := vertical hx.1 (fun i => (q i : ℂ)) left fun i => by
    change J v (.inr i) = 0
    rw [eq]
    simp [embed]
  have pair (j : Fin 3) : ((A y j : ℂ) + Complex.I * (A z j : ℂ)) = 0 := by
    rw [e, map_zero, eq_comm, neg_eq_zero] at eq
    exact congrFun eq (.inl j)
  have yy : y = 0 := by
    apply reg
    rw [map_zero]
    ext j
    simpa [A] using congrArg Complex.re (pair j)
  have zz : z = 0 := by
    apply reg
    rw [map_zero]
    ext j
    simpa [A] using congrArg Complex.im (pair j)
  simpa [v, yy, zz] using e

/-- A nondegenerate equilibrium lifts to a simple complex solution on
the sheet with all inverse distances positive. -/
theorem simple (hx : Equilibrium p q x)
    (reg : Function.Injective (fderiv ℝ (field p q) x)) :
    ComplexRoots.Simple (system p (fun i => (q i : ℂ))) (physical p x) :=
  ⟨system_physical hx, injective hx reg⟩

/-- Simplicity on the positive graph is exactly nondegeneracy of the
real equilibrium. A root of the lifted system cannot lie at a site. -/
theorem simple_iff :
    ComplexRoots.Simple (system p (fun i => (q i : ℂ))) (physical p x) ↔
      Nondegenerate p q x := by
  refine ⟨fun h => ?_,fun h => simple h.1 h.2.1⟩
  have away (i) : x ≠ p i := by
    intro e
    have r := congrFun h.root (.inr i)
    change physical p x (.inr i)^2 * quad (physical p x ∘ Sum.inl) (p i) - 1 = 0 at r
    simp [e] at r
  have zero : field p q x = 0 := by
    have hz := (system_graph away q).symm.trans h.root
    ext j
    exact Complex.ofReal_injective (show ((field p q x j : ℝ) : ℂ) = ((0 : Space) j : ℂ) from
      congrFun hz (.inl j))
  have inj : Function.Injective (fderiv ℝ (field p q) x) := by
    intro u v he
    have eq := h.regular (show _ = _ from
      (graph_derivative away q u).trans ((congrArg (embed n) he).trans
        (graph_derivative away q v).symm))
    ext j
    exact Complex.ofReal_injective ((graph_left away u j).symm.trans
      ((congrFun eq _).trans (graph_left away v j)))
  exact ⟨⟨away,zero⟩,inj,LinearMap.injective_iff_surjective.mp
    (show Function.Injective (fderiv ℝ (field p q) x).toLinearMap from inj)⟩

end
end Max.Hypotheses.PolyMax.Annulus.Lift
