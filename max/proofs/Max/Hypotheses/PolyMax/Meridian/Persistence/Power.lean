import Max.Hypotheses.PolyMax.Meridian.Basic
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Max.Hypotheses.PolyMax.Splitting.Singular

/-! # Off-axis principal fields in a meridian

The angular component of a collinear field vanishes identically. At
an off-axis zero this forces the principal field to take values in a
fixed plane. Its symmetry and zero trace give a conjugate complex power.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

namespace Persistence

variable {n : ℕ} {a q : Fin n → ℝ} {x : ℝ × ℝ}

theorem away (off : x.2 ≠ 0) (i : Fin n) : plane x ≠ (axis ∘ a) i :=
  fun e => off (congrArg (fun y : Space => y 1) e)

theorem horizontal (a q : Fin n → ℝ) (x : ℝ × ℝ) :
    field (axis ∘ a) q (plane x) 2 = 0 := by
  simp [field, plane, axis]

theorem equilibrium (off : x.2 ≠ 0) (zero : force a q x = 0) :
    Equilibrium (axis ∘ a) q (plane x) := by
  refine ⟨away off, ?_⟩
  ext i
  fin_cases i
  · exact congrArg Prod.fst zero
  · exact congrArg Prod.snd zero
  · exact horizontal a q x

private theorem angular (a q : Fin n → ℝ) (y : Space) :
    y 1 * field (axis ∘ a) q y 2 = y 2 * field (axis ∘ a) q y 1 := by
  simp only [field, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [axis]
  ring

variable {H : Space → Space} {k : ℕ}

theorem horizontal_leading (off : x.2 ≠ 0)
    (h : Principal (field (axis ∘ a) q) (plane x) H k) (y : Space) :
    H y 2 = 0 := by
  have base : Tendsto (fun t : ℝ => plane x + t • y) (𝓝[>] 0) (𝓝 (plane x)) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => plane x + t • y)).continuousAt.tendsto
        (x := 0) |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have lim := h.rescale y
  have coord (j : Fin 3) := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j)
  have eq : plane x 1 * H y 2 = plane x 2 * H y 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (((coord 1).continuousAt.tendsto.comp base).mul ((coord 2).continuousAt.tendsto.comp lim))
      (((coord 2).continuousAt.tendsto.comp base).mul ((coord 1).continuousAt.tendsto.comp lim))
    filter_upwards with t
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul]
    rw [mul_left_comm, angular, mul_left_comm]
  change x.2 * H y 2 = 0 * H y 1 at eq
  rw [zero_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left off

variable {f : Space → Space} {o v : Space}

private theorem horizontal_deriv (h : Principal f o H k) (flat : ∀ u, ⟪H u,v⟫ = 0)
    (x y : Space) : ⟪fderiv ℝ H x y,v⟫ = 0 := by
  have hd := (innerSL ℝ v).hasFDerivAt.comp x (h.analytic x).differentiableAt.hasFDerivAt
  have eq : (innerSL ℝ v) ∘ H = fun _ => (0 : ℝ) := by
    funext u
    rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm, flat]
  rw [eq] at hd
  have d := hd.unique (hasFDerivAt_const (𝕜 := ℝ) 0 x)
  rw [real_inner_comm]
  exact DFunLike.congr_fun d y

private theorem axis_add (h : Principal f o H k) (flat : ∀ u, ⟪H u,v⟫ = 0)
    (t : ℝ) (x : Space) : H (t • v + x) = H x := by
  have axis (y : Space) : fderiv ℝ H y v = 0 := by
    apply ext_inner_left ℝ
    intro u
    rw [← h.symm, horizontal_deriv h flat, inner_zero_right]
  have der (r : ℝ) : HasDerivAt (fun s : ℝ => H (s • v + x)) 0 r := by
    have d := (h.analytic _).differentiableAt.hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_id' r).smul_const v).add_const x)
    simpa only [one_smul, axis] using! d
  simpa using is_const_of_deriv_eq_zero (fun r => (der r).differentiableAt)
    (fun r => (der r).deriv) t 0

/-- In orthonormal coordinates on the meridian, the leading
field is a conjugate power times a constant. -/
theorem projected (h : Principal f o H k) (flat : ∀ u, ⟪H u,v⟫ = 0)
    {E : ℂ →ₗᵢ[ℝ] Space} {P : Space →L[ℝ] ℂ}
    (left : ∀ y, ⟪y,v⟫ = 0 → E (P y) = y) (z : ℂ) :
    conj (P (H (E z))) = conj (P (H (E 1))) * z ^ k := by
  let W (u : ℂ) := P (H (E u))
  let T (u : ℂ) := (P.comp (fderiv ℝ H (E u))).comp E.toContinuousLinearMap
  have der (u) : HasFDerivAt W (T u) u :=
    P.hasFDerivAt.comp u ((h.analytic _).differentiableAt.hasFDerivAt.comp u
      E.toContinuousLinearMap.hasFDerivAt)
  have id (u y) : E (P (fderiv ℝ H (E u) y)) = fderiv ℝ H (E u) y :=
    left _ (horizontal_deriv h flat _ _)
  have symm (u s t) : ⟪T u s,t⟫ = ⟪s,T u t⟫ := by
    rw [← E.inner_map_map, ← E.inner_map_map s]
    change ⟪E (P (fderiv ℝ H (E u) (E s))),E t⟫ =
      ⟪E s,E (P (fderiv ℝ H (E u) (E t)))⟫
    rw [id,id,h.symm]
  have tr (u) : LinearMap.trace ℝ ℂ (T u).toLinearMap = 0 := by
    let F := (P.comp (fderiv ℝ H (E u))).toLinearMap
    have eq : E.toLinearMap.comp F = (fderiv ℝ H (E u)).toLinearMap := LinearMap.ext (id u)
    change LinearMap.trace ℝ ℂ (F.comp E.toLinearMap) = 0
    rw [LinearMap.trace_comp_comm',eq,h.trace]
  have euler (u) : T u u = (k : ℝ) • W u := by
    change P (fderiv ℝ H (E u) (E u)) = _
    rw [h.euler,map_smul]
  exact Singular.power h.pos der symm tr euler z

theorem projected_ne (h : Principal f o H k) (flat : ∀ u, ⟪H u,v⟫ = 0) (ne : v ≠ 0)
    {E : ℂ →ₗᵢ[ℝ] Space} {P : Space →L[ℝ] ℂ} (orth : ∀ z, ⟪E z,v⟫ = 0)
    (left : ∀ y, ⟪y,v⟫ = 0 → E (P y) = y) : conj (P (H (E 1))) ≠ 0 := by
  obtain ⟨C,eq⟩ := Singular.chart orth (inner_self_ne_zero.mpr ne)
  intro hc
  obtain ⟨y,hy⟩ := h.nontrivial
  obtain ⟨⟨t,z⟩,rfl⟩ := C.surjective y
  rw [eq, axis_add h flat] at hy
  have e := projected h flat left z
  rw [hc, zero_mul] at e
  have he : P (H (E z)) = 0 := by simpa using e
  exact hy ((left _ (flat _)).symm.trans (by rw [he,map_zero]))

theorem coordinates (h : Principal f o H k) (hz : ∀ u, H u 2 = 0) :
    ∃ (E : ℂ →ₗᵢ[ℝ] Space) (Q : Space →L[ℝ] ℂ),
      (∀ z, E z 2 = 0) ∧ (∀ y, y 2 = 0 → Q y = 0 → y = 0) ∧
      ∀ z, Q (H (E z)) = z ^ k := by
  let v : Space := EuclideanSpace.single 2 1
  have ne : v ≠ 0 := by simp [v]
  have dot (u : Space) : ⟪u,v⟫ = u 2 := by simp [v, EuclideanSpace.inner_single_right]
  have flat (u) : ⟪H u,v⟫ = 0 := (dot _).trans (hz u)
  obtain ⟨E,orth⟩ := Singular.plane ne
  obtain ⟨P,_,left⟩ := Singular.projection orth (inner_self_ne_zero.mpr ne)
  let c := conj (P (H (E 1)))
  have pos : c ≠ 0 := projected_ne h flat ne orth left
  let Q : Space →L[ℝ] ℂ := c⁻¹ • (Complex.conjCLE.toContinuousLinearMap.comp P)
  have val (y) : Q y = c⁻¹ * conj (P y) := rfl
  refine ⟨E,Q,fun z => (dot _).symm.trans (orth z),fun y hy he => ?_,fun z => ?_⟩
  · have py : P y = 0 := by simpa [val,pos] using he
    exact (left y ((dot y).trans hy)).symm.trans (by rw [py,map_zero])
  · rw [val, projected h flat left]
    exact inv_mul_cancel_left₀ pos _

end Persistence
end
end Max.Hypotheses.PolyMax.Meridian
