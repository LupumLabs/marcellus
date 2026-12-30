import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBox

/-! # Three legal readings on a whole ball

At displacement u from the centre with ‖u‖ ≤ R, read all three
coordinates divided by 2R + u₀. The differential of these readings
has a left inverse with columns of norm at most 5R, uniformly
including the boundary. Denominators use no moving origins.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayZoom

open RayRatio RayAdjugate
set_option autoImplicit false
noncomputable section

variable {c x : Space} {R : ℝ}

def denom (c : Space) (R : ℝ) (x : Space) := 2*R + (x-c) 0

def scaleAt (c : Space) (R : ℝ) (i : Fin 3) : Frac :=
  ⟨EuclideanSpace.proj i,EuclideanSpace.proj 0,c,c-(2*R) • basis 0⟩

theorem den_eq (c x : Space) (R : ℝ) (i : Fin 3) :
    den (scaleAt c R i) x = denom c R x := by
  change (x - (c-(2*R) • basis 0)) 0 = _
  simp [basis,denom]
  ring

theorem component (h : ‖x-c‖ ≤ R) (i : Fin 3) : |(x-c) i| ≤ R := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans h

theorem bounds (h : ‖x-c‖ ≤ R) : R ≤ denom c R x ∧ denom c R x ≤ 3*R := by
  rw [denom]
  obtain ⟨a,b⟩ := abs_le.mp (component h 0)
  constructor <;> linarith

theorem legal (pos : 0 < R) (h : ‖x-c‖ ≤ R) (i : Fin 3) :
    Valid (scaleAt c R i) x := by
  have live := pos.trans_le (bounds h).1
  rw [Valid,RayRatio.read,den_eq,abs_div,abs_of_pos live]
  exact ⟨live.ne',(div_le_one live).mpr ((component h i).trans (bounds h).1)⟩

def column (c : Space) (R : ℝ) (x : Space) (i : Fin 3) :=
  denom c R x • basis i + if i = 0 then (denom c R x/(2*R)) • (x-c) else 0

theorem short (pos : 0 < R) (h : ‖x-c‖ ≤ R) (i : Fin 3) :
    ‖column c R x i‖ ≤ 5*R := by
  have live := pos.trans_le (bounds h).1
  rw [column]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos live,basis,OrthonormalBasis.norm_eq_one,mul_one]
  have upper := (bounds h).2
  split
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have a : denom c R x/(2*R) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith only [upper,mul_le_mul a h (norm_nonneg _) (by norm_num)]
  rw [norm_zero]
  linarith

theorem inverse (pos : 0 < R) (h : ‖x-c‖ ≤ R) (v : Space) :
    v = ∑ i, fderiv ℝ (read (scaleAt c R i)) x v • column c R x i := by
  let d (i) := fderiv ℝ (read (scaleAt c R i)) x v
  have live := pos.trans_le (bounds h).1
  have eq (i : Fin 3) : d i * denom c R x = v i - (x-c) i / denom c R x * v 0 := by
    have a := differential (legal pos h i).1 v
    rw [RayRatio.read,den_eq,mul_comm (denom c R x)] at a
    exact a
  have along : d 0 * (denom c R x/(2*R)) = v 0 / denom c R x := by
    rw [← mul_div_assoc,eq]
    field_simp
    unfold denom
    ring
  change v = ∑ i, d i • _
  simp only [column,smul_add,smul_ite,smul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,smul_smul,along,eq]
  ext i
  simp [basis,Pi.single_apply]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayZoom
