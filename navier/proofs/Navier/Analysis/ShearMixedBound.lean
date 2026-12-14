import Navier.Analysis.ShearValueJet
import Navier.Analysis.ShearLaunchBound
import Navier.Analysis.ShearForcingBound

/-!
# Bounds through total order six

Separate the two highest derivatives before taking the norm of each
product. This leaves a two-by-two inequality with the same coefficients
at every order. A time derivative costs 10⁶ and an amplitude derivative
costs 10¹⁰ in this conservative estimate.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

open Jet
open scoped ContDiff

variable {T ε : ℝ} {hT : T ∈ Icc (0.598 : ℝ) 0.7}

private theorem solve_rows {x y d : ℝ} (hd : 0 ≤ d)
    (fw : x ≤ 218*y + 0.16*d + (0.00000129*18*(250*x + 250*x) +
      (0.000002*36*(250+64*1) + 0.00000129*64*18*1 +
        0.00000000011*18*(250*250 + 64*(250+250*1+64*1)))*d))
    (bw : y ≤ 0.00000129*36*(12.4*x + 250*y) +
      (0.000002*36*(12.4+64*0.002) + 0.00000129*64*36*0.002 +
        0.00000000011*36*(250*12.4 + 64*(12.4+250*0.002+64*0.002)))*d) :
    x ≤ 1*d ∧ y ≤ 0.002*d := by
  constructor <;> linarith only [fw,bw,hd]

private theorem smooth_force (b : Bool) {x y : ℝ × ℝ → Trajectory T}
    (sx : ContDiffAt ℝ ∞ x (T,ε)) (sy : ContDiffAt ℝ ∞ y (T,ε)) :
    ContDiffAt ℝ ∞ (fun q => (q.1/T-1) • clock hT b (y q) +
      (q.1/T*q.2) • interaction hT b (x q) (y q)) (T,ε) := by
  have bound (u v : Trajectory T) : ‖interaction hT b u v‖ ≤ 36 * ‖u‖ * ‖v‖ := by
    cases b
    · exact (forward_le hT u v).trans (by gcongr; norm_num)
    · exact backward_le hT u v
  let B := (interaction hT b).mkContinuous₂ 36 bound
  change ContDiffAt ℝ ∞ (fun q => (q.1/T-1) • clock hT b (y q) +
    (q.1/T*q.2) • B (x q) (y q)) (T,ε)
  fun_prop

set_option maxHeartbeats 600000 in
theorem mixed_pair {f : ℝ × ℝ → Trajectory T × Trajectory T}
    (hz : Realizes hT ε (f (T,ε))) (he : |ε| ≤ 0.00000129)
    (hf : ContDiffAt ℝ ∞ f (T,ε))
    (sol : ∀ᶠ p in 𝓝 (T,ε), rescaled hT (p.1/T,p.2) (f p) = f p)
    (w : List Bool) (hw : 0 < w.length) (h6 : w.length ≤ 6) :
    ‖D w (fun p => (f p).1) (T,ε)‖ ≤ 1 * W w ∧
      ‖D w (fun p => (f p).2) (T,ε)‖ ≤ 0.002 * W w := by
  let x := fun p => (f p).1
  let y := fun p => (f p).2
  let P := seed hT
  have sx : ContDiffAt ℝ ∞ x (T,ε) := hf.fst
  have sy : ContDiffAt ℝ ∞ y (T,ε) := hf.snd
  obtain ⟨hx,hy⟩ := (system hT).norm_le_real (bounds hT) hz.mem
  have floor : 1 ≤ ‖P.trace (y (T,ε))‖ := P.floor hz.mem.2
  have launch : ContDiffAt ℝ ∞ (fun p => P.launch (y p)) (T,ε) := by
    let tr := P.trace.mkContinuous 1 (by simpa using P.trace_le)
    let fr := P.free.mkContinuous 18 P.free_le
    have hn : ‖tr (y (T,ε))‖ ≠ 0 := by change ‖P.trace _‖ ≠ 0; linarith only [floor]
    have nz := norm_ne_zero_iff.mp hn
    change ContDiffAt ℝ ∞ (fun p => ‖tr (y p)‖⁻¹ • fr (y p)) (T,ε)
    have sn : ContDiffAt ℝ ∞ (fun p => ‖tr (y p)‖) (T,ε) :=
      (tr.contDiff.contDiffAt.comp _ sy).norm ℝ nz
    exact (sn.inv hn).smul (fr.contDiff.contDiffAt.comp _ sy)
  induction w using WellFounded.induction (measure (List.length (α := Bool))).wf with
  | h w ih =>
    have dx (u : List Bool) (hu : 0 < u.length) (lt : u.length < w.length) :
        ‖D u x (T,ε)‖ ≤ 1 * W u := (ih u lt hu (by omega)).1
    have dy (u : List Bool) (hu : 0 < u.length) (lt : u.length < w.length) :
        ‖D u y (T,ε)‖ ≤ 0.002 * W u := (ih u lt hu (by omega)).2
    have fw : x =ᶠ[𝓝 (T,ε)] fun q => P.launch (y q) +
        ((q.1/T-1) • clock hT false (x q) + (q.1/T*q.2) • interaction hT false (x q) (x q)) := by
      filter_upwards [sol] with q hq
      rw [← add_assoc]
      exact congrArg Prod.fst hq.symm
    have bw : y =ᶠ[𝓝 (T,ε)] fun q => P.p +
        ((q.1/T-1) • clock hT true (y q) + (q.1/T*q.2) • interaction hT true (x q) (y q)) := by
      filter_upwards [sol] with q hq
      rw [← add_assoc]
      exact congrArg Prod.snd hq.symm
    apply solve_rows (W_pos w).le
    · change ‖D w x (T,ε)‖ ≤ _
      refine (congrArg norm (D_congr w fw)).le.trans ?_
      rw [D_add w launch (smooth_force (hT := hT) false sx sx)]
      exact (norm_add_le _ _).trans (add_le_add
        (launch_bound P sy floor hz.free_bound w hw h6 dy)
        (forcing_bound hT he (by norm_num) (by norm_num) (clock_le hT false)
          (forward_le hT) sx sx hx hx hw h6 dx dx))
    · change ‖D w y (T,ε)‖ ≤ _
      refine (congrArg norm (D_congr w bw)).le.trans ?_
      rw [D_add w contDiffAt_const (smooth_force (hT := hT) true sx sy),
        D_const (by rintro rfl; simp at hw), zero_add]
      exact forcing_bound hT he (by norm_num) (by norm_num) (clock_le hT true)
        (backward_le hT) sx sy hx hy hw h6 dx dy

theorem detector_bound (x : Trajectory T) : ‖detectorCLM hT x‖ ≤ ‖x‖ := by
  rw [detectorCLM_apply, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((PiLp.norm_apply_le _ _).trans
    (((coeff (1,1) x.val).norm_coe_le_norm _).trans ((coeff_le _ _).trans
      (lp.norm_apply_le_norm (by norm_num) _ _))))

theorem mixed_value (checks : ValidMargins) (ht : T ∈ Ioo (0.598 : ℝ) 0.7)
    (he : |ε| < 0.00000129) (w : List Bool) (hw : 0 < w.length) (h6 : w.length ≤ 6) :
    ‖D w normalized (T,ε)‖ ≤ 564 * W w := by
  let hT := Ioo_subset_Icc_self ht
  obtain ⟨f,hz,hf,sol,eq,_⟩ := selected_chart checks ht he
  let x := fun p => (f p).1
  let a := fun p => detectorCLM hT (x p)
  have sx : ContDiffAt ℝ ∞ x (T,ε) := hf.fst
  have sa : ContDiffAt ℝ ∞ a (T,ε) := (detectorCLM hT).contDiff.contDiffAt.comp _ sx
  have a0 : ‖a (T,ε)‖ ≤ 250 := (detector_bound _).trans
    ((system hT).norm_le_real (bounds hT) hz.mem).1
  have da (u : List Bool) (hu : 0 < u.length) (h : u.length ≤ 6) :
      ‖D u a (T,ε)‖ ≤ 1 * W u := by
    unfold a
    rw [D_clm u (detectorCLM hT) sx]
    exact (detector_bound _).trans (mixed_pair hz he.le hf sol u hu h).1
  have shorter (u : List Bool) (hu : 0 < u.length) (lt : u.length < w.length) :=
    da u hu (by omega)
  have b := D_bilinear (ContinuousLinearMap.mul ℝ ℝ) (by norm_num) (by norm_num)
    (show (0:ℝ) ≤ 1 by norm_num) (fun u v => by simp [norm_mul]) sa sa hw h6 shorter shorter
  have sqeq : normalized =ᶠ[𝓝 (T,ε)] fun p => a p * a p := eq.mono fun _ h => h.trans (sq _)
  rw [D_congr w sqeq]
  simp only [ContinuousLinearMap.mul_apply'] at b
  have prod := mul_le_mul (da w hw h6) a0 (norm_nonneg _) (by have := W_pos w; positivity)
  have h := norm_le_norm_sub_add (D w (fun p => a p * a p) (T,ε))
    (D w a (T,ε) * a (T,ε) + a (T,ε) * D w a (T,ε))
  have h' := norm_add_le (D w a (T,ε) * a (T,ε)) (a (T,ε) * D w a (T,ε))
  rw [norm_mul, norm_mul, mul_comm ‖a (T,ε)‖] at h'
  linarith only [b,h,h',prod]

end
end Navier.Shear.Nonlinear.Fourier


/-- info: 'Navier.Shear.Nonlinear.Fourier.mixed_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.mixed_pair

/-- info: 'Navier.Shear.Nonlinear.Fourier.mixed_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.mixed_value
