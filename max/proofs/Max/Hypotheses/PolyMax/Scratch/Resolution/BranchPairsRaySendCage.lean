import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendChoose
import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendRows

/-! # A compact cylinder for every single-label transfer

The entire original knot of inner starts lies inside the cylinder
of each sender and receiver in different radial pairs. The field
varies at every point there. This guard applies to singular and
regular solutions alike and leaves no equilibrium on the lateral
or final boundary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendCage

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsGeneric
open BranchPairsRaySendShift BranchPairsRaySendRows BranchPairsRaySendCommon
open BranchPairsRaySendPath BranchPairsRaySendGuard BranchPairsRaySendLoss
open Diagonal Conditioned.WeakSite Metric Set

set_option autoImplicit false
noncomputable section


variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {i j : Fin n} {a : Data (N m)} {R η h : ℝ}

theorem change (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :
    field p (merge q i j) x - field p q x =
      source (q i) (x-p j) - source (q i) (x-p i) := by
  let v (k : Fin n) := (dist x (p k)^3)⁻¹ • (x-p k)
  have eq (r : Fin n → ℝ) : field p r x = ∑ k, r k • v k := by
    simp [field,weight,v,smul_smul,div_eq_mul_inv]
  rw [eq,eq,merge,RaySignedPlan.linear,Fin.sum_univ_one]
  simp [edge,v,dist_eq_norm,smul_sub,smul_smul,source,div_eq_mul_inv]

theorem moving (hp : Function.Injective p) (ne : i ≠ j) (hi : q i ≠ 0)
    (off : ∀ i, x ≠ p i) : field p (merge q i j) x ≠ field p q x := by
  rw [← sub_ne_zero,change,sub_ne_zero]
  intro eq
  have inv := congrArg (inverse (q i)) eq
  rw [inverse_source hi (sub_ne_zero.mpr (off j)),inverse_source hi
    (sub_ne_zero.mpr (off i))] at inv
  exact hp.ne ne.symm (sub_right_injective inv)

structure Cage (a : Data (N m)) (i j : Fin (N m)) (R h η b : ℝ) (K : Set Space) : Prop where
  compact : IsCompact K
  positive : 0 < b
  early : b < η
  short : b < 1
  guard : clear a i j b K
  moving : ∀ x ∈ K, field a.1 (merge a.2 i j) x ≠ field a.1 a.2 x
  inside : K ⊆ closedBall 0 R
  covers : ∀ x, Inner m h x → x ∈ K
  regular : ∀ x ∈ K, Equilibrium a.1 a.2 x → Nondegenerate a.1 a.2 x

theorem cage (all : Enclosed a h η R) (reg : Generic a) {i j : Fin (N m)}
    (diff : i ∈ donors j) : ∃ K b, Cage a i j R h η b K := by
  have neq := (Finset.mem_filter.mp diff).2
  obtain ⟨K,b,ck,bp,be,bs,safe,sub,all⟩ := all i j neq
  refine ⟨K,b,ck,bp,be,bs,safe,?_,sub,all,fun x _ => reg.1.initial x⟩
  intro y hy
  exact moving reg.1.inj (fun e => neq (congrArg slot e)) (reg.1.active i)
    (safe 0 ⟨le_rfl,bp.le⟩ y hy).1

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendCage
