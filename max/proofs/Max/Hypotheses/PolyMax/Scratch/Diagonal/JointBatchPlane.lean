import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchOpposed

/-! # A fixed three-site determinant and the signed pair restriction

Keep this as a normalized scalar triple product. Converting it
to relative distance from the plane costs the inverse sine of
the angle at the receiver.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchPlane

open Electrostatics Conditioned Resolution.SplitScale SignSpread.EventModel
open JointBatchOpposed JointBatchAxis JointBatchRadial JointMixedSliceMap
open JointMixedLinear JointMixedStar JointBatchMerge JointBatchScale
open JointOrderScale JointMixedRegularTest JointDosePower Finset
open JointWeakDeleteMerge (merge)
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {i j u : Fin n} {k : Axis} {x e : Space} {V : Finset ↥(senders j)} {a b : ↥(senders j)}

def bracket (e u v : Space) : ℝ :=
  e 0 * u 1 * v 2 + e 1 * u 2 * v 0 + e 2 * u 0 * v 1 -
  e 2 * u 1 * v 0 - e 1 * u 0 * v 2 - e 0 * u 2 * v 1

theorem bound (e u v : Space) : |bracket e u v| ≤ 6*‖e‖*‖u‖*‖v‖ := by
  let A : Mat := Matrix.of fun i j => ![e i,u i,v i] j
  have eq : bracket e u v = A.det := by
    simp [A,bracket,Matrix.det_fin_three]
    ring
  rw [eq]
  apply JointOrderPivot.columns ![‖e‖,‖u‖,‖v‖]
  intro i j
  fin_cases j
  · exact coord_le i e
  · exact coord_le i u
  exact coord_le i v

theorem replace (e U V : Space) (s t : ℝ) :
    bracket e ((-s) • transverse e U) ((-s) • transverse e U + (-t) • transverse e V) =
      s*t*bracket e U V := by
  have eq (w) : transverse e w = w - ⟪e,w⟫ • e := rfl
  simp [bracket,eq]
  ring

theorem scaled (r : ℝ) (e U V : Space) :
    bracket (r • e) U V = r*bracket e U V := by
  simp [bracket]
  ring

theorem near {U V : Space} {s t δ : ℝ} (he : ‖e‖ = 1) (ns : s ≠ 0) (nt : t ≠ 0)
    (small : ‖(-s) • transverse e U + (-t) • transverse e V‖ <
      δ * min ‖(-s) • transverse e U‖ ‖(-t) • transverse e V‖) :
    |bracket e U V| ≤ 6*δ*‖transverse e U‖*‖transverse e V‖ := by
  have dp := pos_of_mul_pos_left ((norm_nonneg _).trans_lt small)
    (le_min (norm_nonneg _) (norm_nonneg _))
  let u := (-s) • transverse e U
  let v := (-t) • transverse e V
  have hit : |s*t*bracket e U V| ≤ 6*‖u‖*(δ*‖v‖) := by
    rw [← replace]
    apply (bound ..).trans
    rw [he,mul_one]
    exact mul_le_mul_of_nonneg_left (small.le.trans
      (mul_le_mul_of_nonneg_left (min_le_right ..) dp.le)) (by positivity)
  dsimp only [u,v] at hit
  rw [abs_mul,abs_mul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_neg,abs_neg] at hit
  exact le_of_mul_le_mul_left (hit.trans_eq (by ring))
    (mul_pos (abs_pos.mpr ns) (abs_pos.mpr nt))

theorem side_eq (zero : transverse e (x-p j) = 0) (q : Fin n → ℝ) (i : Fin n) :
    side p q x e i = (-weight p q x i) • transverse e (p i-p j) := by
  rw [side,map_smul,show x-p i = x-p j-(p i-p j) by abel,map_sub,zero,zero_sub,
    smul_neg,neg_smul]

def Slab (p : Fin n → Space) (j i u : Fin n) (s : ℕ) (x : Space) :=
  |bracket (x-p j) (p i-p j) (p u-p j)| ≤
    24*tol s*dist x (p j)*dist (p i) (p j)*dist (p u) (p j)

theorem slab {s : ℕ} (off : ∀ l, x ≠ p l) (live : ∀ l, q l ≠ 0) (he : ‖e‖ = 1)
    (zero : transverse e (x-p j) = 0)
    (close : ‖side p q x e i + side p q x e u‖ <
      tol s * min ‖side p q x e i‖ ‖side p q x e u‖) : Slab p j i u s x := by
  have nz (l) : weight p q x l ≠ 0 := div_ne_zero (live l)
    (pow_ne_zero _ (dist_pos.mpr (off l)).ne')
  rw [side_eq zero,side_eq zero] at close
  have hi := near he (nz i) (nz u) close
  have side : x-p j = ⟪e,x-p j⟫ • e := sub_eq_zero.mp zero
  have le := abs_real_inner_le_norm e (x-p j)
  rw [he,one_mul] at le
  unfold Slab
  rw [side,scaled,abs_mul,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  have hp := pos s
  calc
    _ ≤ ‖x-p j‖*(6*tol s*‖transverse e (p i-p j)‖*‖transverse e (p u-p j)‖) := by
      gcongr
    _ ≤ ‖x-p j‖*(6*tol s*(2*‖p i-p j‖)*(2*‖p u-p j‖)) := by gcongr <;> apply projection he
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchPlane
