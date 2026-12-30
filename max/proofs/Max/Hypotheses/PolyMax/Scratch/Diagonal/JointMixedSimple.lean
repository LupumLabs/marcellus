import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedKernel
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedResolved

/-! # Simple physical folds pass the gain test at some finite precision

The signed transfer parameter is t qᵢ. Lift the four equations to the
seven equations used by Ready along a moving normalized Cramer vector.
The derivative in the two extra kernel directions cannot hide a kernel
of the four original rows. This gives no bound on the precision.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSimple

open Electrostatics Challenge Folds SignSpread Filter Topology
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteDirection
open JointMixedRows JointMixedComponent JointMixedDifferential JointMixedKernel JointMixedRegions

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {w : Input} {b : Space}

def lift (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (b : Space) (z : Input) : State :=
  (z.1*q i,z.2,axis p q (merge q i j) b z)

def factor (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (b : Space) (z : Input) :=
  ‖vector p q (merge q i j) b z‖⁻¹ • b

theorem identity (off : ∀ k, w.2 ≠ p k) (ne : vector p q (merge q i j) b w ≠ 0) :
    (system (path p q i j) ∘ lift p q i j b) w =
      (0,(equations p q (merge q i j) w).1,
        (equations p q (merge q i j) w).2 • factor p q i j b w) := by
  have unit : ‖axis p q (merge q i j) b w‖ = 1 := norm_smul_inv_norm ne
  simp only [Function.comp_apply,system,lift,Folds.test,JointWeakDeleteDirection.segment,unit,
    one_pow,sub_self,solves off]
  rfl

theorem diff (off : ∀ k, w.2 ≠ p k) (ne : vector p q (merge q i j) b w ≠ 0) :
    DifferentiableAt ℝ (lift p q i j b) w ∧ DifferentiableAt ℝ (factor p q i j b) w := by
  have c := smooth_vector off q (merge q i j) b
  have a := (c.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)
  exact ⟨(differentiableAt_fst.mul_const (q i)).prodMk (differentiableAt_snd.prodMk
    (a.smul c)),a.smul (differentiableAt_const _)⟩

variable [NeZero n]

theorem injective (r : Ready p q) (d : Directed q i j) (s : w ∈ singular p q (merge q i j)) :
    Function.Injective (derivative p q (merge q i j) w) := by
  obtain ⟨b,ne⟩ := nonzero r d s
  let Q := merge q i j
  let L := lift p q i j b
  let T := system (path p q i j)
  let D := derivative p q Q w
  have off : ∀ k, w.2 ≠ p k := s.2.1.1
  have sm : ContDiff ℝ 1 (path p q i j) := contDiff_const.add (smooth i j)
  have away : ∀ k, (L w).2.1 ≠ (path p q i j (L w).1).1 k := by
    simp only [L,lift,JointWeakDeleteDirection.segment]
    exact off
  have zero : equations p q Q w = 0 := JointMixedDifferential.zero s
  have crit : Critical (path p q i j (L w).1) (L w).2.1 (L w).2.2 := by
    apply critical_of_zero away
    change (T ∘ L) w = 0
    rw [identity off ne,zero]
    simp
  have fold : Function.Injective (fderiv ℝ T (L w)) :=
    ((r.smooth i j d w.1 ⟨s.1.1.le,s.1.2⟩).fold _ _ crit).1
  obtain ⟨dl,df⟩ := diff off ne
  have hl : HasFDerivAt L (fderiv ℝ L w) w := dl.hasFDerivAt
  have ht : HasFDerivAt T (fderiv ℝ T (L w)) (L w) :=
    ((smooth_system sm away).differentiableAt one_ne_zero).hasFDerivAt
  have eq : (T ∘ L) =ᶠ[𝓝 w] fun z => ((0:ℝ),(equations p q Q z).1,
      (equations p q Q z).2 • factor p q i j b z) := by
    have around : ∀ᶠ z : Input in 𝓝 w, ∀ k, z.2 ≠ p k :=
      eventually_all.mpr fun k => continuousAt_snd.eventually_ne (off k)
    filter_upwards [around,(smooth_vector off q Q b).continuousAt.eventually_ne ne] with z h hz
    exact identity h hz
  have a := actual s (active (r.prepared.active i) d.ne)
  have e := (ht.comp w hl).unique (((hasFDerivAt_const (0:ℝ) w).prodMk
    (a.fst.prodMk (a.snd.fun_smul df.hasFDerivAt))).congr_of_eventuallyEq eq)
  have ker (h : Input) (bad : D h = 0) : h = 0 := by
    have kh : fderiv ℝ L w h = 0 := by
      apply fold
      rw [map_zero]
      change (fderiv ℝ T (L w) ∘L fderiv ℝ L w) h = 0
      rw [e]
      change ((0:ℝ),(D h).1,(equations p q Q w).2 • fderiv ℝ (factor p q i j b) w h +
        (D h).2 • factor p q i j b w) = 0
      rw [zero,bad]
      simp
    have first : (fderiv ℝ L w h).1 = q i * h.1 :=
      DFunLike.congr_fun (hl.fst.unique ((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).mul_const (q i))) h
    have second : (fderiv ℝ L w h).2.1 = h.2 :=
      DFunLike.congr_fun (hl.snd.fst.unique hasFDerivAt_snd) h
    rw [kh] at first second
    exact Prod.ext ((mul_eq_zero.mp first.symm).resolve_left (r.prepared.active i)) second.symm
  exact fun x y h => sub_eq_zero.mp (ker (x-y) (by rw [map_sub,sub_eq_zero]; exact h))

theorem finite (r : Ready p q) (d : Directed q i j) (s : w ∈ singular p q (merge q i j)) :
    ∃ m, JointMixedIsolation.Controlled p q (merge q i j) w m :=
  JointMixedRows.finite _ _ _ _ s.2.1.1 (active (r.prepared.active i) d.ne _ s.1) (injective r d s)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSimple
