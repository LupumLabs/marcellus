import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreePopulation

/-! # Insert a zero-charge test site without changing the physical jets

The extra site only enters the local three-source comparison.
The original field is identical everywhere. The original gap
at x is unchanged whenever the extra site is sufficiently far.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoAppend

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open JointThreeProjection JointThreeError JointThreeGap
open JointMixedRegularTest (tol)
open JointThreeExclude BranchCuspPopulation
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 2 ↪ Fin n} {a : Space} {u : ℝ} {m : ℕ}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

def append {α : Type} (a : α) (f : Fin n → α) : Fin (n+1) → α := Fin.cons a f

omit [NeZero n] in
theorem zero (p : Fin n → Space) (q : Fin n → ℝ) (a x : Space) (u : ℝ) :
    field (append a p) (append u q) x =
      (u/dist x a^3) • (x-a) + field p q x := by
  rw [field,Fin.sum_univ_succ]
  simp only [weight,append,Fin.cons_zero,Fin.cons_succ]
  rfl

omit [NeZero n] in
theorem same (p : Fin n → Space) (q : Fin n → ℝ) (a : Space) :
    field (append a p) (append 0 q) = field p q := by
  funext x
  rw [zero,zero_div,zero_smul,zero_add]

omit [NeZero n] in
theorem size (p : Fin n → Space) (q : Fin n → ℝ) (a x : Space) (u : ℝ) :
    slope (append a p) (append u q) x = |u|/dist x a^3+slope p q x := by
  rw [Conditioned.slope,Fin.sum_univ_succ]
  simp only [append,Fin.cons_zero,Fin.cons_succ]
  rfl

omit [NeZero n] in
theorem unchanged (p : Fin n → Space) (q : Fin n → ℝ) (a x : Space) :
    slope (append a p) (append 0 q) x = slope p q x := by
  rw [size,abs_zero,zero_div,zero_add]

theorem distance (far : gap p x ≤ dist x a) : gap (append a p) x = gap p x := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ (fun i _ => by simpa [append] using nearest (append a p) x i.succ)
  apply Finset.le_inf'
  intro i _
  cases i using Fin.cases with
  | zero => exact far
  | succ i => simpa [append] using nearest p x i

theorem root (r : Equilibrium p q x) (far : gap p x ≤ dist x a) :
    Equilibrium (append a p) (append 0 q) x := by
  refine ⟨?_,by rw [same,r.2]⟩
  intro i
  exact dist_pos.mp ((gap_pos r.1).trans_le
    ((distance far).symm.le.trans (nearest _ _ i)))

omit [NeZero n] in
theorem inverse (inv : BranchChartPlane.Inverse (append a p) (append 0 q) x e L B) :
    BranchChartPlane.Inverse p q x e L B := by
  obtain ⟨he,ze,ort,left,right,b⟩ := inv
  rw [same] at left right
  rw [unchanged] at b
  exact ⟨he,ze,ort,left,right,b⟩

theorem lifts (far : gap p x ≤ dist x a) (ex : Exceptional p q x L W) :
    Exceptional (append a p) (append 0 q) x L W := by
  rcases ex with flat|⟨e,ax,weak,tr,m3,m4⟩
  · left
    rwa [BranchSpectrum.Flat,same,unchanged]
  right
  refine ⟨e,?_,?_,?_,?_,fun B h => ?_⟩
  · rwa [BranchEigen.Axis,same]
  · rwa [BranchCone.Weak,same,unchanged]
  · rwa [BranchCone.Transverse,same,unchanged]
  · rw [distance far,unchanged,moment,Fin.sum_univ_succ]
    simpa only [moment,append,Fin.cons_zero,Fin.cons_succ,zero_div,zero_mul,zero_add] using m3
  rw [unchanged,distance far,effective,T,H,J,same]
  exact m4 B (inverse h)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoAppend
