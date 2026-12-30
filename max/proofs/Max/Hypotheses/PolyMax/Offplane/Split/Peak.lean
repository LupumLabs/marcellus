import Max.Hypotheses.PolyMax.Offplane.Hessian
import Max.Hypotheses.PolyMax.Offplane.Twin.Form
import Max.Hypotheses.PolyMax.Lone.Minimum

/-! # Strict planar maxima that are regular equilibria in space

A strictly negative planar Hessian at an equilibrium gives strict local
maximality on the plane. The descent radius is uniform in the tangent
direction. When the sites lie in the plane, the normal curvature is
strictly positive, so the full Hessian is nondegenerate as well.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Split.Peak

open Electrostatics Challenge Filter Topology NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ}

def Down (p : Fin n → Space) (q : Fin n → ℝ) (v x : Space) : Prop :=
  ∀ u : Space, ⟪v,u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u,u] < 0

/-- All the conclusions at a single peak, including both the restricted
second derivative test and full ambient nondegeneracy. -/
structure Maximum (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (b : ℝ) (x : Space) : Prop where
  crit : x ∈ equilibria q p
  plane : ⟪v,x⟫ = b
  down : Down p q v x
  strict : ∀ᶠ y in 𝓝 x, ⟪v,y⟫ = b → y ≠ x → potential q p y < potential q p x
  regular : HasNondegenerateHessianAt (potential q p) x

theorem Maximum.localMax (h : Maximum p q v b x) :
    IsLocalMaxOn (potential q p) {y | ⟪v,y⟫ = b} x := by
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [h.strict] with y hy mem
  rcases eq_or_ne y x with rfl | ne
  · exact le_rfl
  exact (hy mem ne).le

/-- The restricted Hessian has trivial kernel on the tangent plane. -/
theorem Maximum.tangent (h : Maximum p q v b x) {u : Space} (hu : ⟪v,u⟫ = 0) (ne : u ≠ 0) :
    ∃ w : Space, ⟪v,w⟫ = 0 ∧ iteratedFDeriv ℝ 2 (potential q p) x ![u,w] ≠ 0 :=
  ⟨u,hu,(h.down u hu ne).ne⟩

theorem strict (hx : x ∈ equilibria q p) (mem : ⟪v,x⟫ = b) (neg : Down p q v x) :
    ∀ᶠ y in 𝓝 x, ⟪v,y⟫ = b → y ≠ x → potential q p y < potential q p x := by
  obtain ⟨away,zero⟩ := mem_iff.mp hx
  have crit : fderiv ℝ (potential q p) x = 0 := by
    rw [fderiv_kelvin_potential away,zero,map_zero,neg_zero]
  let K := Metric.sphere (0 : Space) 1 ∩ {u | ⟪v,u⟫ = 0}
  have compact : IsCompact K :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have up (u) (hu : u ∈ K) : 0 < Mountain.Local.curvature (-potential q p) x u := by
    have norm : ‖u‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hu.1
    have ne : u ≠ 0 := by rintro rfl; simp at norm
    have h := iteratedFDeriv_two_apply (𝕜 := ℝ) (-potential q p) x ![u,u]
    rw [iteratedFDeriv_neg,Pi.neg_apply,ContinuousMultilinearMap.neg_apply] at h
    exact (neg_pos.mpr (neg u hu.2 ne)).trans_eq h
  obtain ⟨r,hr,rays⟩ := Mountain.Local.rays Filter.univ_mem
    (Lone.smooth (q := q) away).neg compact (Or.inr up)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy onPlane ne
  have diff := sub_ne_zero.mpr ne
  have direction : normalize (y - x) ∈ K := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_normalize diff]
    · change ⟪v,normalize (y-x)⟫ = 0
      rw [NormedSpace.normalize,real_inner_smul_right,inner_sub_right,onPlane,mem,sub_self,mul_zero]
  have slope : 0 ≤ fderiv ℝ (-potential q p) x (normalize (y-x)) := by
    rw [fderiv_neg,crit,neg_zero]
    exact le_rfl
  have step : ‖y-x‖ ∈ Set.Ioc (0 : ℝ) r :=
    ⟨norm_pos_iff.mpr diff,(dist_eq_norm y x).symm.le.trans (Metric.mem_ball.mp hy).le⟩
  have h := (rays.self_of_nhds _ direction).2 slope _ step
  rw [norm_smul_normalize,add_sub_cancel] at h
  exact neg_lt_neg_iff.mp h

theorem maximum (hv : ‖v‖ = 1) (level : ∀ i, ⟪v,p i⟫ = b) (mem : ⟪v,x⟫ = b)
    (hx : x ∈ equilibria q p) (neg : Down p q v x) : Maximum p q v b x := by
  have away := (mem_iff.mp hx).1
  have mass := ((crest_iff hv level mem away).mp neg).1
  have flat (i : Fin n) : ⟪x - p i,v⟫ = 0 := by
    rw [real_inner_comm,inner_sub_right,mem,level,sub_self]
  have pos : 0 < iteratedFDeriv ℝ 2 (potential q p) x ![v,v] := by
    rw [hessian_self away]
    simpa [flat,hv] using mass
  exact ⟨hx,mem,neg,strict hx mem neg,Twin.regular away (fun u ne hu => neg u hu ne) pos⟩

end
end Max.Hypotheses.PolyMax.Offplane.Split.Peak
