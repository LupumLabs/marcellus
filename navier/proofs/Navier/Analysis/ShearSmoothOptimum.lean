import Navier.Analysis.ShearSensitivity
import Navier.Analysis.ShearTangentSystem
import Navier.Analysis.ShearUniform

/-!
# Joint smoothness of the selected weak optimum

Local uniqueness from the implicit function theorem only compares nearby
solutions. The global two-parameter estimate puts every rescaled maximizer
in that neighborhood. No differentiation of weak competitors is needed.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

open scoped ContDiff

abbrev ValidMargins := ∀ {ε : ℝ}, ε ∈ Icc (0:ℝ) 0.00000129 → MildSystem.RealChecks ε

def window : Set (ℝ × ℝ) := Ioo 0.598 0.7 ×ˢ Ioo (-0.00000129) 0.00000129

theorem open_window : IsOpen window := isOpen_Ioo.prod isOpen_Ioo

variable {T ε : ℝ}

def rescaled (hT : T ∈ Icc (0.598 : ℝ) 0.7) :=
  clockStep (seed hT) (interaction hT false) (interaction hT true)
    (clock hT false) (clock hT true)

private theorem fixed {hT : T ∈ Icc (0.598 : ℝ) 0.7} {z}
    (hz : Realizes hT ε z) : rescaled hT (1,ε) z = z := by
  have eq := hz.solves
  rw [(system hT).solves_iff] at eq
  simpa only [rescaled, clockStep, sub_self, zero_smul, add_zero, one_mul,
    system, MildSystem.update] using eq

private theorem transported {hT : T ∈ Icc (0.598 : ℝ) 0.7} {S δ : ℝ}
    {hS : S ∈ Icc (0.598 : ℝ) 0.7} {w} (hw : Realizes hS δ w) :
    rescaled hT (S/T,δ) (pullPair hT hS w) = pullPair hT hS w := by
  have ⟨x,y⟩ := dilate_solves hT hS hw.solves
  exact Prod.ext x.symm y.symm

theorem selected_chart (checks : ValidMargins) (ht : T ∈ Ioo (0.598 : ℝ) 0.7)
    (he : |ε| < 0.00000129) :
    let hT := Ioo_subset_Icc_self ht
    ∃ f : ℝ × ℝ → Trajectory T × Trajectory T,
      Realizes hT ε (f (T,ε)) ∧ ContDiffAt ℝ ∞ f (T,ε) ∧
      (∀ᶠ p in 𝓝 (T,ε), rescaled hT (p.1/T,p.2) (f p) = f p) ∧
      (∀ᶠ p in 𝓝 (T,ε), normalized p = (detectorCLM hT (f p).1)^2) ∧
      ∀ᶠ p in 𝓝 (T,ε), ‖f p - f (T,ε)‖ ≤
        310000 * |p.1-T| + 35000000 * |p.2-ε| := by
  intro hT
  have pos : 0 < T := by linarith [ht.1]
  obtain ⟨z,hz⟩ := realizes hT (checks ⟨abs_nonneg _,he.le⟩)
  obtain ⟨hw,hp⟩ := (system hT).norm_le_real (bounds hT) hz.mem
  obtain ⟨g,hg,sm,sol,unique⟩ := clockBranch (seed hT) _ _ (clock hT false) (clock hT true)
    (forward_le hT) (backward_le hT) he.le (fixed hz) hw hp
    ((seed hT).floor hz.mem.2) hz.free_bound
  let q (p : ℝ × ℝ) := (p.1/T,p.2)
  have base : q (T,ε) = (1,ε) := Prod.ext (div_self pos.ne') rfl
  have ct : ContDiffAt ℝ ∞ q (T,ε) := by unfold q; fun_prop
  have lim : Tendsto q (𝓝 (T,ε)) (𝓝 (1,ε)) := base ▸ ct.continuousAt
  rw [← base] at sm hg
  refine ⟨g ∘ q, by simpa only [Function.comp_apply,hg] using hz, sm.comp _ ct,
    lim.eventually sol, ?_⟩
  obtain ⟨r,hr,ur⟩ := Metric.eventually_nhds_iff.mp unique
  have win : (T,ε) ∈ window := ⟨ht, abs_lt.mp he⟩
  have smallChange : ∀ᶠ p in 𝓝 (T,ε), 310000 * |p.1-T| + 35000000 * |p.2-ε| < r := by
    have h : Continuous fun p : ℝ × ℝ => 310000 * |p.1-T| + 35000000 * |p.2-ε| := by fun_prop
    exact h.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  rw [← eventually_and]
  filter_upwards [open_window.eventually_mem win, smallChange,
    lim.eventually (Metric.ball_mem_nhds _ hr)] with p hwin small close
  have hs := Ioo_subset_Icc_self hwin.1
  have hd := (abs_lt.mpr hwin.2).le
  obtain ⟨w,hw⟩ := realizes hs (checks ⟨abs_nonneg _,hd⟩)
  have est := sensitivity hz hw he.le hd
  have near : dist (q p,pullPair hT hs w) ((1,ε),z) < r := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨close, by rw [dist_eq_norm]; exact est.trans_lt small⟩
  have matchPair : pullPair hT hs w = g (q p) := ur near (transported hw)
  simp only [Function.comp_apply, hg, ← matchPair]
  refine ⟨hw.value.trans ?_, est⟩
  rw [detectorCLM_apply, detectorCLM_apply, pullPair, coeff_dilate, dilateTime_start]

theorem smooth_optimum (checks : ValidMargins) : ContDiffOn ℝ ∞ normalized window := by
  rintro ⟨T,ε⟩ hp
  obtain ⟨f,_,hf,_,eq,_⟩ := selected_chart checks hp.1 (abs_lt.mpr hp.2)
  exact (((detectorCLM (Ioo_subset_Icc_self hp.1)).contDiff.contDiffAt.comp _
    hf.fst).pow 2).congr_of_eventuallyEq eq |>.contDiffWithinAt

/-- The slope comes from one linear tangent solve, including variation of the
normalized initial condition. The derivative bound uses the trajectory norm. -/
theorem time_tangent (checks : ValidMargins) (ht : T ∈ Ioo (0.598 : ℝ) 0.7)
    (he : |ε| < 0.00000129) :
    let hT := Ioo_subset_Icc_self ht
    ∃ z v, Realizes hT ε z ∧
      ClockTangent (seed hT) (interaction hT false) (interaction hT true)
        (clock hT false) (clock hT true) T ε z v ∧ ‖v‖ ≤ 310000 ∧
      HasDerivAt (fun t => normalized (t,ε))
        (2 * detectorCLM hT z.1 * detectorCLM hT v.1) T := by
  intro hT
  obtain ⟨f,hz,hf,sol,eq,est⟩ := selected_chart checks ht he
  let y := fun t => f (t,ε)
  have ct : ContDiffAt ℝ ∞ (fun t => (t,ε)) T := by fun_prop
  have hd : HasDerivAt y (deriv y T) T := ((hf.comp T ct).differentiableAt (by simp)).hasDerivAt
  have near := ct.continuousAt.tendsto
  refine ⟨y T,deriv y T,hz,clockTangent _ _ _ _ _ (forward_le hT) (backward_le hT)
    (by linarith [ht.1]) hd ((seed hT).floor hz.mem.2) (near.eventually sol), ?_,
    (observable_sq_deriv _ hd).congr_of_eventuallyEq (near.eventually eq)⟩
  apply hd.le_of_lip' (by norm_num)
  filter_upwards [near.eventually est] with t h
  simpa only [y, sub_self, abs_zero, mul_zero, add_zero, Real.norm_eq_abs] using h

end
end Navier.Shear.Nonlinear.Fourier


/-- info: 'Navier.Shear.Nonlinear.Fourier.selected_chart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.selected_chart

/-- info: 'Navier.Shear.Nonlinear.Fourier.smooth_optimum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.smooth_optimum

/-- info: 'Navier.Shear.Nonlinear.Fourier.time_tangent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.time_tangent
