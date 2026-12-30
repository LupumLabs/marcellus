import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftVerify

/-! # A shifted rational approximation on every nearest-site cone

Fix the finite model menu before any observations. At nonzero
field every cone and every shift has a positive pivot equal to
the maximum over the three rational anchors and the first 2n
paired positive moments. The error and all directional derivatives
of the normalized remainder pay precision 2^(-d).

When some location has nonzero net charge, one shift in each cone
also works at zero field. That choice simultaneously gives the
pairwise separation product for each site and signed cluster.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShift

open Electrostatics RayRationalFrame RayShiftPivot RayShiftModel RayShiftRecords
open RayShiftChoice JointProbe Resolution.SplitScale Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {a : Key n} {x : Space}

theorem menu (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) :
    ∃ M : Key n → JointApprox.Model (Slot n),
      (∀ a, JointApprox.Low (M a) (degree n d)) ∧
      ∀ a x, Ready p q a x →
        ∃ E, JointApprox.Fits (M a) (1/2^d) p q x E ∧ ratio (M a).G x = pivot p q a x := by
  choose M ok using build p q d
  exact ⟨M,fun a => (ok a).low,fun a y h =>
    ⟨_,RayShiftVerify.fits h (ok a),((ok a).scale y h.cone.pos).2⟩⟩

theorem actual (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) :
    ∃ M : Key n → JointApprox.Model (Slot n),
      (∀ a, JointApprox.Low (M a) (2^20*n^2*(n+d+1))) ∧
      ∀ x f, Fits p f x → field p q x ≠ 0 → ∀ j : Fin (RayShiftGrid.width n),
        ∃ a E, Ready p q a x ∧ a.1 = f ∧ a.2.1 = j ∧
          JointApprox.Fits (M a) (1/2^d) p q x E ∧ ratio (M a).G x = pivot p q a x := by
  obtain ⟨M,low,ok⟩ := menu p q d
  refine ⟨M,low,?_⟩
  intro y f h nz j
  obtain ⟨a,ready,eq,tag⟩ := RayShiftPivot.choose h j (Or.inl nz)
  obtain ⟨E,fit,piv⟩ := ok a y ready
  exact ⟨a,E,ready,eq,tag,fit,piv⟩

theorem separated (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (live : Live p q) :
    ∃ M : Key n → JointApprox.Model (Slot n),
      (∀ a, JointApprox.Low (M a) (degree n d)) ∧
      ∀ x f, Fits p f x → ∃ a E, Ready p q a x ∧ a.1 = f ∧ Chosen p f x (shift a) ∧
        JointApprox.Fits (M a) (1/2^d) p q x E ∧ ratio (M a).G x = pivot p q a x := by
  obtain ⟨M,low,ok⟩ := menu p q d
  refine ⟨M,low,?_⟩
  intro y f h
  obtain ⟨a,ready,eq,choice⟩ := RayShiftPivot.select h live
  obtain ⟨E,fit,piv⟩ := ok a y ready
  exact ⟨a,E,ready,eq,choice,fit,piv⟩

theorem cluster (h : Ready p q a x) (choice : Chosen p a.1 x (shift a))
    {i : Fin n} {S : Finset (Fin n)} (hit : i ∈ S) :
    gap p x * |∑ j ∈ S, q j| / (1280000 * dist x (p i)^3) *
      RayShiftMask.guard p x i (univ \ S) ≤
      pivot p q a x + 907875 * gap p x * RayShiftCluster.toll p q x i S :=
  RayShiftCluster.cluster h.cone choice (ceiling h) hit

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShift
