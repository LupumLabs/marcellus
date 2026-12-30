import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSecant

/-! # Uniform variation of the actual projected transfer field

The three transverse Jacobian rows and the dipole may be sampled
at four different points of the same ball. Compare with the original
normalized column at the centre. No target charge lower bound enters.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseTube

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointWeakDeleteSpine JointWeakDeleteMerge JointMixedLinear JointMixedSliceMap
open JointMixedSliceGain JointOrderScale JointOrderSpread
open JointMixedSliceSpeed JointMixedRegularTest JointDoseSecant
open scoped Matrix
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q R b : Fin n → ℝ}
  {x y z : Space} {A : Mat} {k : Axis} {t u : ℝ}

def disk (p : Fin n → Space) (x : Space) (m : ℕ) :=
  Metric.closedBall x (2*limit p x (m+1))

theorem step (off : ∀ i, x ≠ p i) (hy : y ∈ disk p x m) (q b : Fin n → ℝ) :
    Step p q b x y (gap p x) (2*fraction (m+1)) 0 := by
  have nonneg := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (frac_pos (m+1)).le
  refine ⟨gap_pos off,nearest p x,nonneg,JointMixedSliceGain.half _,?_,?_⟩
  · rw [dist_comm,mul_assoc]
    exact Metric.mem_closedBall.mp hy
  rw [abs_zero,zero_mul]
  exact mul_nonneg nonneg (slope_nonneg ..)

theorem rows (x : Space) (q : Fin n → ℝ) (hy : y ∈ disk p x m) :
    Rows p q (disk p x m) (J p q y) := fun _ => ⟨_,hy,fun _ => rfl⟩

theorem in_disk {v : Space} (h : ‖v‖ ≤ limit p x (m+1)) (k : Axis) :
    x+plane k v ∈ disk p x m := by
  rw [disk,Metric.mem_closedBall,dist_comm,dist_self_add_right]
  exact (plane_le k v).trans (mul_le_mul_of_nonneg_left h (by norm_num))

private theorem fine (m : ℕ) :
    16384 * (2 * fraction m) ≤ 1 ∧
    1048576 * (2^23 * (2 * fraction m)) ≤ tol m / 1024 := by
  rw [fraction,tol,pow_add,mul_inv,tol]
  have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)
  constructor <;> field_simp <;> linarith

theorem estimate {h s : ℝ} (safe : Safe p q b x h s) (row : Rows p q (disk p x m) A)
    (hy : y ∈ disk p x m) :
    |s * column p b A k y - s * column p b (J p q x) k x| ≤
      2^23 * (2*fraction (m+1)) * slope p q x ^ 3 := by
  let σ := slope p q x
  let ρ := 2*fraction (m+1)
  let U := replace k A (s • field p b y)
  let V := replace k (J p q x) (s • field p b x)
  have sp : 0 < σ := slope_pos safe.live safe.off
  have nn : 0 ≤ ρ := (step safe.off hy q b).nonneg
  have high (i j) : |V i j| ≤ 4*σ := by
    by_cases eq : j = k
    · subst j
      rw [show V i k = (s • field p b x) i from Matrix.updateCol_self ..]
      apply (coord_le ..).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos safe.pos]
      exact safe.size.trans (by change σ ≤ _; linarith)
    rw [show V i j = J p q x i j from Matrix.updateCol_ne eq ..]
    exact size safe.off _ _ _
  have err (i j) : |U i j - V i j| ≤ 16384*σ*ρ := by
    by_cases eq : j = k
    · subst j
      simp only [U,V,replace,Matrix.updateCol_self]
      have drift := JointMixedSliceStep.impulse safe (step safe.off hy q b)
      exact (coord_le i (s • field p b y - s • field p b x)).trans
        (drift.trans (by change 260 * σ * ρ ≤ _; gcongr; norm_num))
    obtain ⟨w,hw,e⟩ := row i
    simp only [U,V,replace,Matrix.updateCol_ne eq,e]
    simpa only [zero_smul,add_zero] using (step safe.off hw q b).change i j
  have top (i j) : |U i j| ≤ 5*σ := by
    have lo : 16384*σ*ρ ≤ σ := by
      rw [mul_right_comm]
      exact mul_le_of_le_one_left sp.le (fine _).1
    linarith only [high i j,(abs_sub_abs_le_abs_sub _ _).trans (err i j),lo]
  rw [column,column,read_eq,read_eq,← scaled,← scaled]
  apply (EventDet.lipschitz U V top (fun i j => (high i j).trans (by linarith)) err).trans
  change 18 * (16384 * σ * ρ) * (5*σ)^2 ≤ 2^23 * ρ * σ^3
  linarith only [mul_nonneg nn (pow_pos sp 3).le]

theorem relative (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (hx : x ∈ zone p q Q k m) (row : Rows p q (disk p x m) A) (hy : y ∈ disk p x m) :
    1048576 * |column p (Q-q) A k y - column p (Q-q) (J p q x) k x| <
      |column p (Q-q) (J p q x) k x| := by
  have safe := safety hx.1.1 live act
  have e := estimate (k := k) safe row hy
  have lo := hx.2
  rw [minor,physical hx.1.1,scaled,← read_eq,abs_mul,abs_of_pos safe.pos] at lo
  apply lt_of_mul_lt_mul_left _ safe.pos.le
  rw [mul_left_comm,← abs_of_pos safe.pos,← abs_mul,mul_sub,abs_of_pos safe.pos]
  apply lt_of_le_of_lt _ lo
  refine le_trans (mul_le_mul_of_nonneg_left e (by norm_num)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fine _).2 (pow_pos (slope_pos live hx.1.1) 3).le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseTube
