import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalMinority
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStationary
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularTest

/-! # Passing the determinant test on an entire smaller component

If two different roots belong to one sufficiently fine small-field
component, every point of that component passes both inner tests.
A visible determinant even away from the zeros would give a ball
on which the two roots must coincide.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalNested

open Electrostatics JointGlobalPartition JointMixedStationary JointMixedRegularTest
  JointMixedTolerance Resolution Resolution.SplitScale Set
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {S : Finset Space}

def finer (L : ℕ) := depth (L+2)

theorem threshold (L : ℕ) :
    tol (finer L) ≤ tol L / 1024 ∧ tol (L+2) / 256 = tol L / 1024 := by
  have eq : tol (L+10) = tol L / 1024 := by
    unfold tol
    rw [pow_add,mul_inv]
    norm_num
    ring
  refine ⟨?_ ,?_⟩
  · rw [← eq]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
      (by unfold finer depth scaleBits; omega))
  unfold tol
  rw [pow_add,mul_inv]
  norm_num
  ring

theorem thin (active : ∃ i, q i ≠ 0) (a : Equilibrium p q x) (b : Equilibrium p q y)
    (ne : x ≠ y) (hit : y ∈ connectedComponentIn (smallField p q (tol (finer L))) x) :
    connectedComponentIn (smallField p q (tol (finer L))) x ⊆ small p q L := by
  intro z hz
  have low := connectedComponentIn_subset _ _ hz
  have sp := Component.scale_positive active low.1
  refine ⟨⟨low.1,low.2.trans_le (mul_le_mul_of_nonneg_right (threshold L).1 sp.le)⟩,?_⟩
  by_contra! large
  have gain := JointMixedRegularTest.gain (m := L+2) low.1 active
    (by rw [(threshold L).2]; exact large)
  have hold {w} (hw : w ∈ connectedComponentIn (smallField p q (tol (finer L))) x) :
      dist z w ≤ reach p z (scaleBits (L+2)) :=
    (SplitTrap.trapped active gain low le_rfl (connectedComponentIn_eq hz ▸ hw)).le
  have dx := hold (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨z,hz⟩))
  have dy := hold hit
  have err := SplitGain.relative active low.1 gain dx dy
  rw [a.2,b.2,sub_zero,zero_sub,norm_neg] at err
  have g := SplitGain.nearby active low.1 gain dx (y-x)
  have nz := mul_pos (Conditioned.slope_pos active low.1)
    (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm))
  have pos := pos_of_mul_pos_right (nz.trans_le g) (by positivity)
  linarith only [pos,err]

theorem enlarge (active : ∃ i, q i ≠ 0) (L : ℕ) :
    small p q L ⊆ near p q (tol L) := by
  intro z hz
  have pos := JointMixedRegularTest.pos L
  have sc := Component.scale_positive active hz.1.1
  have sp := Conditioned.slope_pos active hz.1.1
  have le : tol L / 1024 ≤ tol L := by linarith
  exact ⟨⟨hz.1.1,hz.1.2.trans_le (mul_le_mul_of_nonneg_right le sc.le)⟩,
    hz.2.trans_le (mul_le_mul_of_nonneg_right le (by positivity))⟩

def label (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (x : Space) :=
  if x ∈ small p q L then cell p q L x else {x}

theorem own (active : ∃ i, q i ≠ 0) (L : ℕ) (x : Space) : x ∈ label p q L x := by
  unfold label
  split
  · exact mem_connectedComponentIn (enlarge active L ‹_›)
  exact mem_singleton _

theorem same (h : Inventory p q S) (L : ℕ) :
    Constant p q S (finer L) (label p q L) := by
  intro x hx y hy hit
  by_cases e : x = y
  · rw [e]
  have all := thin h.live ((h.zeros _).mp hx) ((h.zeros _).mp hy) e hit
  have sx := all (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y,hit⟩))
  rw [label,label,if_pos sx,if_pos (all hit)]
  exact connectedComponentIn_eq
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y,hit⟩))
      (all.trans (enlarge h.live L)) hit)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalNested
