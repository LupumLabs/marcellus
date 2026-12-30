import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentLocate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentChord

/-! # The two derivative tests with a grouped signed slope

The physical Jacobian and cubic are evaluated after applying the
plan. The grouped slope S is computed on the retained charges and
transfers. Both comparisons are homogeneous in overall strength.
The older unsigned test is needed at some unspecified level only,
to reuse the geometry of its central cubic.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSignal

open Electrostatics Resolution Resolution.SplitScale Resolution.BranchCuspImplicit
open RayFoldSignal RayNormal RayMomentActual RayMomentBase RaySignedPlan RaySplit
open Filter
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n l L b : ℕ} [NeZero n] {p : Fin n → Space} {x c e : Space}
  {q : Fin n → ℝ} {a : Plan n l} {C S : ℝ} {s : Finset (Fin n)}

structure Detect (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (S : ℝ) (L : ℕ) :
    Prop where
  axis : Axis p q x e
  live : 0 < cubic p q x e
  width : 8*‖H p q x‖ * S ≤ 2^L * (cubic p q x e * ‖J p q x‖)
  rise : S ≤ 2^L * (gap p x * cubic p q x e)

def eligible (p : Fin n → Space) (q : Fin n → ℝ) (a : Plan n l) (L : ℕ) (x : Space) :=
  ∃ (i j : Fin n) (e : Space), Layout p x (p i) (RayLengths.group p i j) ∧
    gap p x = dist x (p i) ∧
    Detect p (add q a) x e (RayMomentBase.gauge p q a x (p i) (RayLengths.group p i j)) L

theorem critical (h : eligible p q a L x) : Discriminant.critical p (add q a) x := by
  obtain ⟨_,_,e,t,_,z⟩ := h
  refine ⟨fun i => dist_pos.mp (t.pos.trans_le (t.least i)),?_⟩
  by_contra live
  have eq := ((det_ne_iff_bijective _).mp live).1
    (show fderiv ℝ (field p (add q a)) x e = fderiv ℝ (field p (add q a)) x 0 by
      rw [z.axis.2,map_zero])
  have k := z.axis.1
  rw [eq,norm_zero] at k
  norm_num at k

theorem positive (b : Constants C) (h : Layout p x c s)
    (v : Detect p (add q a) x e (RayMomentBase.gauge p q a x c s) L) :
    0 < RayMomentBase.gauge p q a x c s := by
  have z := RayMomentModes.eval v.axis.1 (H p (add q a) x)
  have rp := h.pos
  have up := hess b h (by rw [dist_self]; positivity : dist x x ≤ dist x c/2) q a
  exact pos_of_mul_pos_right ((mul_pos rp (v.live.trans_le z)).trans_le up)
    (mul_nonneg (by norm_num) (zero_le_one.trans b.first.one))

theorem width (z : Detect p q x e S L) : S ≤ 2^L * (angle p q x e * ‖J p q x‖) := by
  have pos := z.live.trans_le (RayMomentModes.eval z.axis.1 (H p q x))
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 8) pos)
  apply z.width.trans_eq
  unfold angle
  field_simp

theorem old (off : ∀ i, x ≠ p i) (z : Detect p q x e S L) (sp : 0 < S) :
    ∃ k, Signal p q x k 1 e := by
  have pos := z.live.trans_le (RayMomentModes.eval z.axis.1 (H p q x))
  have jp : 0 < ‖J p q x‖ := pos_of_mul_pos_right
    (pos_of_mul_pos_right ((mul_pos (mul_pos (by norm_num) pos) sp).trans_le z.width)
      (by positivity : (0:ℝ) ≤ 2^L)) z.live.le
  have div := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have u := div.atTop_mul_const (mul_pos z.live jp)
  have v := div.atTop_mul_const (mul_pos (gap_pos off) z.live)
  exact ((u.eventually (eventually_ge_atTop (8*‖H p q x‖ * Conditioned.slope p q x))).and
    (v.eventually (eventually_ge_atTop (8*1*Conditioned.slope p q x)))).exists.imp
      fun _ h => ⟨z.axis,z.live,h.1,h.2⟩

theorem slots (bnd : Constants C) (level : 4096*C^2 ≤ 2^b) (h : eligible p q a L x) :
    ∃ (i : Fin n) (u : RayLengths.Index n), gap p x = dist x (p i) ∧
      1 ≤ 2^(L+b) * RayCrossover.tail (gap p x) (RayMomentLocate.slots p q a i u) := by
  obtain ⟨i,j,e,t,hx,v⟩ := h
  obtain ⟨u,hit⟩ := RayMomentLocate.locate (L := L) bnd level t v.axis v.live (hx ▸ v.rise)
  exact ⟨i,u,hx,by rwa [hx]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSignal
