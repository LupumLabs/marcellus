import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSingle
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsClear
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSteep

/-! # An open set of inputs with exactly one equilibrium at the collision scale

A normal shift of a single site by a large enough fixed multiple
of 2t^m h^(2m+1) leaves exactly one equilibrium in the full fixed
ball. Its distance from the origin lies between two fixed multiples
of h. The lower multiple may be prescribed in advance.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDrop

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsChart BranchPairsFirst
open BranchPairsScale BranchPairsSingle BranchCircleInverse BranchCirclePath BranchCircleCone
open BranchPairsKick BranchPairsShift Filter Metric Topology Set

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)
  {a : Data (N m)} {R K t h A Y δ : ℝ}

def One (a : Data (N m)) (R h W H : ℝ) : Prop :=
  ∃ x, roots a 0 R = {x} ∧ W*h < dist 0 x ∧ dist 0 x < H*h

theorem rescue (box : First D R K) (ha : a ∈ ball (base u) R)
    (err : ∀ z ∈ Icc (-R) R, Comparison D a t h z δ)
    (ap : 0 < A) (yp : 0 < Y) (hp : 0 < h) (dp : 0 < δ) (low : δ < h)
    (left : A*h < R) (right : (Y+1)*h < R) (large : δ < axial m t h (h*Y))
    (away : ∀ z, |z| ≤ A*h → response D (a,z) ≠ 0)
    (rise : ∀ z, A*h ≤ |z| → |z| ≤ R → δ < deriv (axial m t h) z) :
    One a R h A (Y+1) := by
  have lt : h*Y+δ < (Y+1)*h := by linarith
  obtain ⟨x,hx,near⟩ := crossing D box ha err (mul_pos hp yp) dp (lt.trans right) large
  have sub := sole D box ha err (mul_pos ap hp).le left.le away rise
  refine ⟨x,Set.ext fun y => ⟨fun hy => sub hy hx,fun eq => (mem_singleton_iff.mp eq).symm ▸ hx⟩,
    ?_,near.trans lt⟩
  have zero := ((transfer D box.src ha).1 hx).2
  exact lt_of_not_ge fun small => away _
    ((BranchChart.norm_height 0 x C.axis.1).trans small) zero

theorem slack (mp : 0 < m) (M : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      M*size m w.1 w.2 < w.2 ∧ M*size m w.1 w.2 < (w.1*w.2^2)^m := by
  have c : Continuous (fun w : ℝ × ℝ => 2*M*(w.1*w.2^2)^m) := by fun_prop
  have d : Continuous (fun w : ℝ × ℝ => 2*M*w.2) := by fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds (show 2*M*((0:ℝ × ℝ).1*0^2)^m < 1 by
    simp [zero_pow mp.ne'])),d.continuousAt.eventually (gt_mem_nhds
      (show 2*M*(0:ℝ × ℝ).2 < 1 by simp))] with w lo hi tp hp
  unfold size
  constructor
  · linarith only [mul_lt_mul_of_pos_right lo hp]
  linarith only [mul_lt_mul_of_pos_right hi (by positivity : 0 < (w.1*w.2^2)^m)]

theorem precision (mp : 0 < m) (good : Good u) {s : ℝ} (sp : 0 < s) (W : ℝ) :
    ∃ R > 0, R ≤ s ∧ ∃ B > 0, ∃ r > 0, ∃ H > 0,
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
        ∀ b ∈ ball (displaced u B w) (r*(B*size m w.1 w.2)), One b R w.2 W H := by
  obtain ⟨J,jp,d,dp,rise⟩ := BranchPairsSteep.outside m
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  obtain ⟨D⟩ := BranchCircleInverse.exists_chart C
  obtain ⟨R,rp,le,K,kp,box⟩ := BranchPairsFirst.common D good (lt_min sp dp)
  let A := max J W
  have ap : 0 < A := (zero_lt_one.trans jp).trans_le (le_max_left ..)
  obtain ⟨B,bp,r,pp,away⟩ := shifted D mp good A
  let F := (r+‖kick m‖)*B
  have fp : 0 < F := by unfold F; positivity
  let M := K*F
  obtain ⟨Y,yp,test⟩ := BranchPairsFlanks.tests m M
  have small (Q : ℝ) : ∀ᶠ w : ℝ × ℝ in 𝓝 0, Q*w.2 < R :=
    (continuousAt_const.mul continuousAt_snd).eventually
      (gt_mem_nhds (show Q*(0:ℝ × ℝ).2 < R by simpa using rp))
  refine ⟨R,rp,(le_min_iff.mp le).1,B,bp,r,pp,Y+1,by positivity,?_⟩
  filter_upwards [away,test,slack mp M,small A,small (Y+1),
    BranchPairsRobust.nested u rp F,continuousAt_fst.eventually (gt_mem_nhds dp)]
    with w off large tiny sh fit sub st tp hp b hb
  have pos := BranchPairsMargin.positive m tp hp
  have near : b ∈ ball (data u w) (F*size m w.1 w.2) :=
    BranchPairsClear.within u w (mul_pos bp pos) hb
  have old := sub (mem_ball_self (mul_pos fp pos))
  have close : K*dist b (data u w) < M*size m w.1 w.2 := by
    rw [show M = K*F from rfl,mul_assoc]
    exact mul_lt_mul_of_pos_left (mem_ball.mp near) kp
  have err z hz := box.compare _ (sub near) w.1 w.2 tp old z hz _ close
  have steep z (zl : A*w.2 ≤ |z|) (zh : |z| ≤ R) :
      M*size m w.1 w.2 < deriv (axial m w.1 w.2) z :=
    (tiny tp hp).2.trans (rise _ _ _ tp st hp
      ((mul_le_mul_of_nonneg_right (le_max_left ..) hp.le).trans zl)
      (zh.trans (le_min_iff.mp le).2))
  obtain ⟨x,eq,lo,hi⟩ := rescue D box (sub near) err ap yp hp
    (mul_pos (mul_pos kp fp) pos) (tiny tp hp).1 sh fit (large tp hp) (off tp hp _ hb) steep
  exact ⟨x,eq,(mul_le_mul_of_nonneg_right (le_max_right ..) hp.le).trans_lt lo,hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDrop
