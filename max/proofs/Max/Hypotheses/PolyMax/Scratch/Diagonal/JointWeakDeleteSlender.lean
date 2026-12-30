import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDual

/-! # Necessary projection bounds for all local certificates

Even a separate preconditioner and radius for each donor must keep
the inverse image of the central increment shorter than the original
gap. The short-solution certificate gives a second factor from the
same low gain. Bounds here concern certification by these tests,
without asserting that uncertified paths must stop.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSlender

open Electrostatics Conditioned Resolution.SplitScale JointWeakDeleteCertificate
open JointWeakDeleteDirect JointWeakDeleteProjected JointWeakDeleteDual
open JointWeakDeleteMerge JointWeakDeleteStrip RayPruneProjectionAtom

set_option autoImplicit false
noncomputable section

variable {n K L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e u : Space} {i j : Fin n}

theorem radius {R : ℝ} {A : JointWeakDeleteMatrix.Map} (test : MatrixTest p q i j x R A)
    (eq : fderiv ℝ (field p q) x u = shift p q x j i) : ‖u‖ < gap p x := by
  have openBall : R < gap p x :=
    (Finset.lt_inf'_iff _).mpr fun k _ => lt_of_not_ge fun le => test.1.clear (p k) le k rfl
  have err := test.1.close x (by rw [dist_self]; exact test.1.pos.le) u
  rw [eq,shift,value] at err
  have tri := norm_add_le (u - A (RaySignedPair.change (q i) x (p j) (p i)))
    (A (RaySignedPair.change (q i) x (p j) (p i)))
  rw [sub_add_cancel] at tri
  linarith only [openBall,err,test.2.1,tri]

theorem small (root : Nondegenerate p q x) (ok : Checked p q i j x) :
    ∃ u, fderiv ℝ (field p q) x u = shift p q x j i ∧ ‖u‖ < gap p x := by
  rcases ok with ⟨L,_,⟨w,hw,short⟩,_⟩|⟨R,A,test⟩
  · exact ⟨w,hw,by linarith only [short,tight root.1.1 L,gap_pos root.1.1]⟩
  obtain ⟨w,eq⟩ := root.2.2 (shift p q x j i)
  exact ⟨w,eq,radius test eq⟩

theorem measured (root : Nondegenerate p q x) (detect : Detects p q x K e)
    (ok : Checked p q i j x) :
    2^K * |delta p q x e j i| ≤ gap p x * slope p q x := by
  obtain ⟨w,eq,le⟩ := small root ok
  have h := detect w
  rw [eq,shift,change] at h
  rw [mul_comm (gap p x)]
  have sn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  exact h.trans (mul_le_mul_of_nonneg_left le.le sn)

theorem projected (low : ¬ Gain p q x K) (detect : Detects p q x K e)
    (gain : Gain p q x L) (short : Short p q (merge q i j) x L) :
    2^(2*K+20) * |delta p q x e j i| ≤ gap p x * slope p q x := by
  obtain ⟨w,eq,le⟩ := short
  have kl : K < L := by
    by_contra! bad
    exact low fun u => (gain u).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) bad) (norm_nonneg _))
  have h := detect w
  rw [eq,change] at h
  rw [reach,le_div_iff₀ (by positivity)] at le
  have sn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  have ll := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) kl) (norm_nonneg w)
  rw [show 2*K+20 = K+(K+20) by omega,pow_add, mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [pow_succ] at ll
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_right le sn,mul_le_mul_of_nonneg_right ll sn]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSlender
