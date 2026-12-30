import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocus

/-! # Strict nearest label after breaking one radial tie

The last pair has the smallest radius. At every fixed positive
splitting t the whole observation ball has strict clearance from
the other pairs for small h. Inside that ball a single linear
half-space decides the remaining antipodal comparison.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusGap

open Electrostatics BranchArcSystem BranchCircleInverse BranchPairsMoments
open BranchPairsData BranchPairsDirections BranchPairsRayFocus BranchPairsRayBasin
open Metric Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {a : Data n} {i : Fin n} {t h r : ℝ} {v y : Space}
  {u : Idx m → Space}

def Closest (a : Data n) (i : Fin n) (y : Space) :=
  ∀ j, j ≠ i → dist y (a.1 i) < dist y (a.1 j)

def tip (u : Idx m → Space) (k : Fin 2) := if k = 0 then u (Fin.last m) else -u (Fin.last m)

def mark (m : ℕ) (k : Fin 2) := label (Fin.last m) k

def Room (m : ℕ) (t h : ℝ) :=
  ∀ i : Idx m, i ≠ Fin.last m →
    radius t (Fin.last m) + 2*((2*(m:ℝ)+2)*h) < radius t i

theorem room (m : ℕ) (tp : 0 < t) : ∀ᶠ h in 𝓝 (0:ℝ), Room m t h := by
  refine eventually_all.mpr fun i => ?_
  by_cases eq : i = Fin.last m
  · exact Eventually.of_forall fun _ ne => (ne eq).elim
  have small : i.val < m := lt_of_le_of_ne (by omega) fun e => eq (Fin.ext e)
  have low : node i < node (Fin.last m) := by
    unfold node
    exact_mod_cast small
  have less : radius t (Fin.last m) < radius t i := by
    unfold radius
    have np : 0 ≤ node i := Nat.cast_nonneg _
    simpa only [one_div] using one_div_lt_one_div_of_lt (by positivity)
      (Real.sqrt_lt_sqrt (by positivity)
      (add_lt_add_right (mul_lt_mul_of_pos_right low tp) 1))
  have ct : Continuous (fun h : ℝ => radius t (Fin.last m) + 2*((2*(m:ℝ)+2)*h)) := by fun_prop
  exact (ct.continuousAt.eventually
    (gt_mem_nhds (by simpa using less :
      radius t (Fin.last m) + 2*((2*(m:ℝ)+2)*0) < radius t i))).mono fun _ h _ => h

theorem width (m : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), 1/2 < radius t (Fin.last m) := by
  have ct : ContinuousAt (fun t => radius t (Fin.last m)) 0 := by
    unfold radius
    fun_prop (disch := simp)
  exact ct.eventually (lt_mem_nhds (by norm_num [initial]))

theorem unit (good : Good u) (k : Fin 2) : ‖tip u k‖ = 1 := by
  unfold tip
  split <;> simp [good.unit]

theorem plane (good : Good u) (k : Fin 2) : ⟪Z,tip u k⟫ = 0 := by
  unfold tip
  split <;> simp [good.plane]

theorem at_mark (u : Idx m → Space) (t : ℝ) (k : Fin 2) :
    p u t (mark m k) = radius t (Fin.last m) • tip u k := by
  fin_cases k <;> simp [mark,fst,snd,tip]

theorem nearer {R : ℝ} (wide : 1/2 < R) (rp : 0 < r) (hr : r < 1) (norm : ‖v‖ = 1)
    (toward : -r/8 ≤ ⟪v,y⟫) :
    dist y ((1-r) • R • v) < dist y (-(R • v)) := by
  have pos : 0 < (2-r)*R*(r*R+2*⟪v,y⟫) := by
    have : 0 < r*R+2*⟪v,y⟫ := by nlinarith
    exact mul_pos (mul_pos (by linarith) (by linarith)) this
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,inner_neg_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm v y,
    norm_neg,norm_smul,norm_smul,norm,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,
    mul_pow,sq_abs,sq_abs]
  linarith only [pos]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusGap
