import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTangent

/-! # The physical mate fixes the sign of a visible time column

The endpoint is an original root. The sign test uses the normalized
minor at that root, with no factor t(1-t). It applies even if the
whole physical pair stays arbitrarily close to time zero.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSign

open Electrostatics Conditioned SignSpread EventModel Set Filter Topology
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeletePairs
open JointMixedSliceMap JointMixedRegularTest JointOrderScale JointOrderCoord
open JointMixedMate JointMixedContinuum JointMixedLocus JointOrderPhysical
open scoped Matrix

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {x y v : Space} {k : Axis}

theorem direction {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} {a b : X} {f : X → ℝ}
    (min : MinimalJoin a b C) (ct : Continuous f) (inj : InjOn f C)
    {z : X} (hz : z ∈ C) : 0 ≤ (f b - f a) * (f z - f a) := by
  rcases le_total (f a) (f b) with le|le
  · have keep : C ⊆ f ⁻¹' Ici (f a) := min.keep (isClosed_Iic.preimage ct)
      (isClosed_Ici.preimage ct) (fun u _ => le_total (f u) (f a))
      (fun _ h _ g => inj h.1 g.1 ((le_antisymm h.2.1 h.2.2).trans
        (le_antisymm g.2.2 g.2.1))) (le_refl (f a)) le
    exact mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (keep hz))
  have keep : C ⊆ f ⁻¹' Iic (f a) := min.keep (isClosed_Ici.preimage ct)
    (isClosed_Iic.preimage ct) (fun u _ => le_total (f a) (f u))
    (fun _ h _ g => inj h.1 g.1 ((le_antisymm h.2.2 h.2.1).trans
      (le_antisymm g.2.1 g.2.2))) (le_refl (f a)) le
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le) (sub_nonpos.mpr (keep hz))

theorem towards (r : Ready p q) (d : Directed q i j) (pair : Paired p q i j x y)
    (inj : InjOn (height k) (component p q i j x)) :
    ∃ v, fderiv ℝ (field p q) x v + field p (merge q i j-q) x = 0 ∧
      0 ≤ (y k-x k) * v k := by
  have min := minimal r d pair
  obtain ⟨g,e,dg,eq,follow⟩ := JointOrderTangent.germ (r.prepared.initial _ (ends r d pair).1) i j
  have path := ((coord k).hasFDerivAt.comp_hasDerivAt 0 dg).const_mul (y k - x k)
  refine ⟨_,eq,ge_of_tendsto (path.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)) ?_⟩
  filter_upwards [follow,self_mem_nhdsWithin] with t ht tp
  have step : 0 ≤ (y k-x k) * (g t k - x k) := direction min (JointOrderCoord.continuous k) inj ht
  simp only [zero_add,Function.comp_apply,e,apply_coord,smul_eq_mul,← mul_sub]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt tp)) step

theorem column (off : ∀ l, x ≠ p l) (q : Fin n → ℝ) (k : Axis) (v : Space) :
    (replace k (JointMixedLinear.J p q x) (fderiv ℝ (field p q) x v)).det = v k * jac p q x := by
  let A := EventPhysical.coeff p q x
  have eq : JointMixedLinear.J p q x = A := by
    ext a b
    exact (EventPhysical.entries off _ a b).symm
  have acts : (fun i => fderiv ℝ (field p q) x v i) =
      (fun i => ∑ j, v j • A i j) := by
    change FoldCramer.coord _ = _
    rw [← FoldCramer.entry]
    funext i
    simp [Matrix.mulVec,dotProduct,FoldCramer.coord,A,mul_comm]
  rw [eq,replace,acts,Matrix.det_updateCol_sum,smul_eq_mul]
  change v k * (LinearMap.toMatrix _ _ _).det = _
  rw [LinearMap.det_toMatrix]
  rfl

variable [NeZero n]

theorem formula (off : ∀ l, x ≠ p l)
    (eq : fderiv ℝ (field p q) x v + field p (Q-q) x = 0) (k : Axis) :
    minor p q Q k x = scaleTime p q (Q-q) x * (-1) * (v k * jac p q x) := by
  have neg : field p (Q-q) x = (-1:ℝ) • fderiv ℝ (field p q) x v := by
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_right eq
  rw [minor,physical off,neg,smul_smul,scaled,column off]

def Aligned (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : Axis) (x y : Space) :=
  0 < ((x k - y k) * jac p q x) * minor p q (merge q i j) k x

theorem aligned (r : Ready p q) (d : Directed q i j) (pair : Paired p q i j x y)
    (vis : Visible p q (merge q i j) k m x) (inj : InjOn (height k) (component p q i j x)) :
    Aligned p q i j k x y := by
  have rx := (ends r d pair).1
  have reg := r.prepared.initial x rx
  have nz : jac p q x ≠ 0 := (det_ne_iff_bijective _).mpr reg.2
  have live' : ∃ l, q l ≠ 0 := ⟨i,r.prepared.active i⟩
  have sp := (safety rx.1 live' (live r d)).pos
  have mn : minor p q (merge q i j) k x ≠ 0 := abs_pos.mp
    ((mul_pos (pos _) (pow_pos (slope_pos live' rx.1) _)).trans_le vis)
  have ne : x k ≠ y k := fun e =>
    other pair (congrArg Prod.snd (inj (seated rx i j) (ends r d pair).2 e))
  obtain ⟨v,eq,le⟩ := towards r d pair inj
  have orient : 0 ≤ ((x k - y k) * jac p q x) * minor p q (merge q i j) k x := by
    rw [formula rx.1 eq k]
    exact (mul_nonneg (mul_nonneg sp.le (sq_nonneg (jac p q x))) le).trans_eq (by ring)
  exact orient.lt_of_ne (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ne) nz) mn).symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSign
