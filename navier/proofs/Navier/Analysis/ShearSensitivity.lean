import Navier.Analysis.ShearSelectedValue
import Navier.Analysis.ShearDilation
import Navier.Analysis.ShearImplicit

/-!
# Uniform parameter stability on the full validated rectangle

Only the reference adjoint needs to be close to the center. The second
adjoint is pulled back from its own slab and retains its trace floor.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem bilinear_change {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b ε η M : ℝ} (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (hb : 0 ≤ b)
    (h : ∀ x y, ‖B x y‖ ≤ b * ‖x‖ * ‖y‖) (he : |ε| ≤ 0.00000129)
    {x u y v : X} (hx : ‖x‖ ≤ 250) (hu : ‖u‖ ≤ 250) (hy : ‖y‖ ≤ M) :
    ‖η • B x y - ε • B u v‖ ≤
      |η-ε| * (b * 250 * M) + 0.00000129 * (b * 250 * ‖y-v‖ + b * ‖x-u‖ * M) := by
  have hm := (norm_nonneg _).trans hy
  have eq : η • B x y - ε • B u v =
      (η-ε) • B x y + ε • (B u (y-v) + B (x-u) y) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, add_comm (B u y - _), sub_add_sub_cancel,
      sub_smul, smul_sub, sub_add_sub_cancel]
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left ((h _ _).trans (by gcongr)) (abs_nonneg _))
    (mul_le_mul he ((norm_add_le _ _).trans
      (add_le_add ((h _ _).trans (by gcongr)) ((h _ _).trans (by gcongr))))
      (norm_nonneg _) (by norm_num))

variable {T S ε δ : ℝ} {hT : T ∈ Icc (0.598 : ℝ) 0.7}
  {hS : S ∈ Icc (0.598 : ℝ) 0.7} {z : Trajectory T × Trajectory T}
  {w : Trajectory S × Trajectory S}

theorem Realizes.free_bound (hz : Realizes hT ε z) : ‖(seed hT).free z.2‖ ≤ 200 := by
  let P := seed hT
  have h := P.free_le (z.2 - P.p)
  rw [map_sub] at h
  have dist : ‖z.2 - P.p‖ ≤ 0.4 := hz.mem.2
  linarith only [P.seed, dist, h, (abs_le.mp (abs_norm_sub_norm_le (P.free z.2) (P.free P.p))).2]

def pullPair (hT : T ∈ Icc (0.598 : ℝ) 0.7) (hS : S ∈ Icc (0.598 : ℝ) 0.7)
    (w : Trajectory S × Trajectory S) := (dilate hT hS w.1, dilate hT hS w.2)

private theorem combine {a b r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (fw : r ≤ 225*s + a*(36*250) + (b*(18*250*250) +
      0.00000129*(18*250*r + 18*r*250)))
    (bw : s ≤ a*(36*12.4) + (b*(36*250*12.4) +
      0.00000129*(36*250*s + 36*r*12.4))) :
    max r s ≤ 150000*a + 35000000*b := by
  apply max_le <;> linarith only [fw, bw, ha, hb]

theorem sensitivity (hz : Realizes hT ε z) (hw : Realizes hS δ w)
    (he : |ε| ≤ 0.00000129) (hd : |δ| ≤ 0.00000129) :
    ‖pullPair hT hS w - z‖ ≤ 310000 * |S - T| + 35000000 * |δ - ε| := by
  let x := dilate hT hS w.1
  let y := dilate hT hS w.2
  obtain ⟨hu,_⟩ := (system hT).norm_le_real (bounds hT) hz.mem
  obtain ⟨hu',hv'⟩ := (system hS).norm_le_real (bounds hS) hw.mem
  have hx : ‖x‖ ≤ 250 := (dilate_le hT hS _).trans hu'
  have hy : ‖y‖ ≤ 12.4 := (dilate_le hT hS _).trans hv'
  have floor : 1 ≤ ‖(seed hT).trace y‖ := by
    change 1 ≤ ‖observe _ (dilate hT hS w.2)‖
    rw [observe_dilate]
    exact (seed hS).floor hw.mem.2
  have lip := (seed hT).launch_change ((seed hT).floor hz.mem.2) hz.free_bound
    ((show (0.99:ℝ) ≤ 1 by norm_num).trans floor)
  obtain ⟨fx,fy⟩ := dilate_solves hT hS hw.solves
  have ⟨fu,fv⟩ := hz.solves
  simp only [system] at fu fv
  have c (b : Bool) (v : Trajectory T) (m : ℝ) (h : ‖v‖ ≤ m) :
      ‖(S/T-1) • clock hT b v‖ ≤ |S/T-1| * (36*m) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((clock_apply_le _ _ _).trans (by gcongr)) (abs_nonneg _)
  change max ‖x-z.1‖ ‖y-z.2‖ ≤ _
  refine (combine (abs_nonneg (S/T-1)) (abs_nonneg (S/T*δ-ε)) ?_ ?_).trans ?_
  · have d : x-z.1 = ((seed hT).launch y - (seed hT).launch z.2 +
        (S/T-1) • clock hT false x) +
        ((S/T*δ) • interaction hT false x x - ε • interaction hT false z.1 z.1) := by
      exact (congrArg₂ (· - ·) fx fu).trans (by dsimp only [x,y]; abel)
    nth_rw 1 [d]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add lip (c _ _ _ hx)))
      (bilinear_change _ (by norm_num) (forward_le hT) he hx hu hx))
  · have d : y-z.2 = (S/T-1) • clock hT true y +
        ((S/T*δ) • interaction hT true x y - ε • interaction hT true z.1 z.2) := by
      exact (congrArg₂ (· - ·) fy fv).trans (by dsimp only [x,y]; abel)
    nth_rw 1 [d]
    exact (norm_add_le _ _).trans (add_le_add (c _ _ _ hy)
      (bilinear_change _ (by norm_num) (backward_le hT) he hx hu hy))
  · have ht : 0 < T := by linarith [hT.1]
    have a : |S/T-1| ≤ 2 * |S-T| := by
      rw [div_sub_one ht.ne', abs_div, abs_of_pos ht, div_le_iff₀ ht]
      linarith only [mul_le_mul_of_nonneg_left hT.1 (abs_nonneg (S-T)), abs_nonneg (S-T)]
    have b : |S/T*δ-ε| ≤ |S/T-1| * 0.00000129 + |δ-ε| := by
      rw [show S/T*δ-ε = (S/T-1)*δ + (δ-ε) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      gcongr
    linarith only [a,b,abs_nonneg (S-T)]

end
end Navier.Shear.Nonlinear.Fourier


/-- info: 'Navier.Shear.Nonlinear.Fourier.sensitivity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.sensitivity
