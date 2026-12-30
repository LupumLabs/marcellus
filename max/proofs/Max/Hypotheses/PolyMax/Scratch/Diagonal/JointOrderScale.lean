import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceLift
import Max.Hypotheses.PolyMax.Conditioned.Network

/-! # Time columns at the original array

For the unrestricted line through the initial strengths, charge the
time column against its *own* unsigned slope. Rescaling the transfer
thus has no effect on visibility. A signed time including negative
values is allowed in the local sections.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderScale

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set Filter Topology
open JointWeakDeleteSpine JointMixedSliceMap JointMixedSliceSpeed JointMixedSliceGain
open JointMixedSliceBarrier JointMixedRegularTest

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x u : Space} {k : Axis}

def scaleTime (p : Fin n → Space) (q b : Fin n → ℝ) (x : Space) :=
  slope p q x / max (gap p x * slope p b x) ‖field p b x‖

def base (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) : View :=
  ((0,x),scaleTime p q (Q-q) x)

def minor (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (x : Space) :=
  (sectionAt p q (Q-q) x k (scaleTime p q (Q-q) x)).det

def Visible (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (m : ℕ) (x : Space) :=
  tol m * slope p q x ^ 3 ≤ |minor p q Q k x|

def zone (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (m : ℕ) :=
  {x | x ∈ smallField p q (tol (precision (m+1))) ∧
    tol (m+1) / 1024 * slope p q x ^ 3 < |minor p q Q k x|}

theorem safety (off : ∀ i, x ≠ p i) (live : ∃ i, q i ≠ 0) {b : Fin n → ℝ} (act : ∃ i, b i ≠ 0) :
    Safe p q b x (slope p q x / slope p b x) (scaleTime p q b x) := by
  have gp := gap_pos off
  have sp := slope_pos live off
  have bp := slope_pos act off
  have hi : 0 < max (gap p x * slope p b x) ‖field p b x‖ :=
    (mul_pos gp bp).trans_le (le_max_left ..)
  refine ⟨off,live,div_pos sp hi,?_,?_,(div_mul_cancel₀ _ bp.ne').le⟩
  · rw [le_div_iff₀ bp,mul_assoc,scaleTime,div_mul_eq_mul_div,div_le_iff₀ hi]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) sp.le
  rw [scaleTime,div_mul_eq_mul_div,div_le_iff₀ hi]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) sp.le

omit [NeZero n] in
theorem slope_cont (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) : ContinuousAt (slope p q) x := by
  unfold Conditioned.slope
  fun_prop (disch := exact pow_ne_zero _ (dist_ne_zero.mpr (off _)))

theorem cont (off : ∀ i, x ≠ p i) {b : Fin n → ℝ} (act : ∃ i, b i ≠ 0) (q : Fin n → ℝ) :
    ContinuousAt (scaleTime p q b) x := by
  exact (slope_cont off q).div
    (((RayLayers.gap_cont p).continuousAt.mul (slope_cont off b)).max
      (analyticAt_field off b).continuousAt.norm)
    ((mul_pos (gap_pos off) (slope_pos act off)).trans_le (le_max_left ..)).ne'

theorem opened (act : ∃ i, (Q-q) i ≠ 0) (p : Fin n → Space) (k : Axis) (m : ℕ) :
    IsOpen (zone p q Q k m) := by
  have op : IsOpen (smallField p q (tol (precision (m+1)))) :=
    (isOpen_smallField n _).preimage ((continuous_const (y := (p,q))).prodMk continuous_id)
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have off := hx.1.1
  have col := (cont off act q).smul (analyticAt_field off (Q-q)).continuousAt
  have cs : ContinuousAt (fun y => sectionAt p q (Q-q) y k (scaleTime p q (Q-q) y)) x :=
    ((analyticAt_field off q).fderiv.continuousAt.clm_comp (continuousAt_const (y := plane k))).add
      (((ContinuousLinearMap.smulRightL ℝ Space Space) (coord k)).continuous.continuousAt.comp col)
  have cd : ContinuousAt (minor p q Q k) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp cs
  exact inter_mem (op.mem_nhds hx.1)
    ((continuousAt_const.mul ((slope_cont off q).pow 3)).eventually_lt cd.abs hx.2)

theorem inside (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (h : Visible p q Q k m x) :
    x ∈ zone p q Q k m := by
  refine ⟨Resolution.Barrier.root_mem live root (pos _),lt_of_lt_of_le ?_ h⟩
  apply mul_lt_mul_of_pos_right _ (pow_pos (slope_pos live root.1) _)
  have : tol (m+1) ≤ tol m := inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith [pos m]

theorem control (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (h : x ∈ zone p q Q k m) (short : ‖u‖ ≤ limit p x (m+1)) :
    let v := base p q Q x
    (∀ i, (atPoint k v u).2 ≠ p i) ∧
      Function.Bijective (fderiv ℝ (model p q Q k v) u) := by
  let v := base p q Q x
  let s := scaleTime p q (Q-q) x
  let σ := slope p q x
  have good := safety h.1.1 live act
  have sp : 0 < σ := slope_pos live good.off
  have close : 2*‖u‖ ≤ (2*fraction (m+1)) * gap p x := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left short (by norm_num)
  have st := JointMixedSliceStep.step good (mul_nonneg (by norm_num) (frac_pos _).le)
    (JointMixedSliceGain.half _) close k
  have off : ∀ i, (atPoint k v u).2 ≠ p i := st.clear
  refine ⟨off,?_⟩
  rw [(derivative k off q Q).fderiv]
  apply (det_ne_iff_bijective _).mp
  intro zero
  have eq : load q Q (atPoint k v u).1 = q + (s*u k) • (Q-q) := by
    simp only [v,base,atPoint,zero_add,load,s]
  rw [eq] at zero
  have err := JointMixedSliceStep.change good st k
  change |(sectionAt p (q+(s*u k) • (Q-q)) (Q-q) (atPoint k v u).2 k v.2).det -
    (sectionAt p q (Q-q) x k s).det| ≤ 2^35 * σ^3 * (2*fraction (m+1)) at err
  rw [zero,zero_sub,abs_neg] at err
  have low : tol (m+1) / 1024 * σ^3 < |(sectionAt p q (Q-q) x k s).det| := h.2
  linarith only [low,err,mul_lt_mul_of_pos_right (det_margin (m+1)) (pow_pos sp 3)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderScale
