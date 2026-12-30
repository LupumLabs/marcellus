import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceBarrier

/-! # Open time and nonsingularity throughout each comparison ball -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceChannel

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointWeakDeleteSpine JointMixedSliceMap JointMixedSliceSpeed JointMixedSliceGain
open JointMixedForm JointMixedTube JointMixedSliceBarrier JointMixedRegularTest

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {w z : Point} {u : Space} {k : Axis}

def view (p : Fin n → Space) (q Q : Fin n → ℝ) (w : Point) : View :=
  (w,rate p q Q w)

def minor (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (w : Point) :=
  (sectionAt p (load q Q w.1) (Q-q) w.2 k (rate p q Q w)).det

def hits (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (m : ℕ) :=
  {w : Point | w.1 ∈ Ioo (0:ℝ) 1 ∧ Equilibrium p (load q Q w.1) w.2 ∧
    tol m * slope p (load q Q w.1) w.2 ^ 3 ≤ |minor p q Q k w|}

def sectionTube (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (m : ℕ) :=
  {w : Point | w.1 ∈ Ioo (0:ℝ) 1 ∧ w.2 ∈ smallField p (load q Q w.1) (tol (precision m)) ∧
    Strong p (load q Q w.1) (Q-q) w.2 k (rate p q Q w) m}

theorem subset (live : ActiveLine q Q) : hits p q Q k m ⊆ sectionTube p q Q k m := by
  rintro w ⟨ht,root,h⟩
  have sp := slope_pos (live _ ht) root.1
  refine ⟨ht,Resolution.Barrier.root_mem (live _ ht) root (pos _),le_trans ?_ h⟩
  exact mul_le_mul_of_nonneg_right (by linarith [pos m]) (by positivity)

theorem local_control (sign : Aligned q Q) (live : ActiveLine q Q) (h : w ∈ sectionTube p q Q k m)
    (short : ‖u‖ ≤ limit p w.2 m) :
    let v := view p q Q w
    (atPoint k v u).1 ∈ Ioo (0:ℝ) 1 ∧ (∀ i, (atPoint k v u).2 ≠ p i) ∧
      Function.Bijective (fderiv ℝ (model p q Q k v) u) := by
  let v := view p q Q w
  let a := load q Q w.1
  let b := Q-q
  let s := rate p q Q w
  let σ := slope p a w.2
  have safe := usable sign live h.1 h.2.1.1
  have gp := gap_pos safe.off
  have sp : 0 < σ := slope_pos safe.live safe.off
  have close : 2*‖u‖ ≤ (2*fraction m) * gap p w.2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left short (by norm_num)
  have st := JointMixedSliceStep.step safe (mul_nonneg (by norm_num) (frac_pos m).le)
    (JointMixedSliceGain.half m) close k
  have small : 2*‖u‖ ≤ gap p w.2 := close.trans (mul_le_of_le_one_left gp.le
    ((JointMixedSliceGain.half m).trans (by norm_num)))
  have off : ∀ i, (atPoint k v u).2 ≠ p i := st.clear
  refine ⟨JointMixedSliceStep.time safe h.1 small k,off,?_⟩
  rw [(derivative k off q Q).fderiv]
  apply (det_ne_iff_bijective _).mp
  intro zero
  have eq : load q Q (atPoint k v u).1 = a + (s*u k) • b := advance q Q w.1 s k w.2 u
  rw [eq] at zero
  have err := JointMixedSliceStep.change safe st k
  change |(sectionAt p (a+(s*u k) • b) b (atPoint k v u).2 k v.2).det -
    (sectionAt p a b w.2 k s).det| ≤ 2^35 * σ^3 * (2*fraction m) at err
  rw [zero,zero_sub,abs_neg] at err
  have low : tol m / 1024 * σ^3 ≤ |(sectionAt p a b w.2 k s).det| := h.2.2
  linarith only [low,err,mul_lt_mul_of_pos_right (det_margin m) (pow_pos sp 3)]

theorem center (k : Axis) (w : Point) (s : ℝ) : atPoint k (w,s) 0 = w := by
  simp [atPoint]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceChannel
