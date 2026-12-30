import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcSystem

/-! # A distance-ratio chart for the balanced arc

The first distance ratio is forced by the other two. Thus any
null vector of the three-by-three chart map scales every distance
at the same rate. The physical field chart forces that vector to
lie along the tangent, and its prescribed height excludes it.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcRatios

open Electrostatics BranchArcSystem BranchCircleBalanced BranchCircleRatios BranchCircleSolve
open BranchCircleInverse BranchChart
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {L M : ℕ} {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x e : Space}

def level (x e : Space) (a : Params) (z : Space) :=
  diff a z 2 • X + diff a z 3 • Y + height x e z • Z

theorem start (p : Fin 4 → Space) (x e : Space) : level x e (p,x) x = 0 := by
  simp [level,diff,height,mul_comm]

theorem smooth (p : Fin 4 → Space) (x e : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (level x e)) ((p,x),x) := by
  have coef (i) : ContDiffAt ℝ 1 (fun w : Params × Space => diff w.1 w.2 i) ((p,x),x) := by
    have src (i) : ContDiffAt ℝ 1 (fun w : Params × Space => w.1.1 i) ((p,x),x) :=
      (contDiff_apply ℝ Space i).contDiffAt.comp _ contDiffAt_fst.fst
    have f (i) := (contDiffAt_snd.sub (src i)).norm_sq ℝ
    have g (i) := (contDiffAt_fst.snd.sub (src i)).norm_sq ℝ
    exact ((f i).mul (g 1)).sub ((f 1).mul (g i))
  exact (((coef 2).smul contDiffAt_const).add ((coef 3).smul contDiffAt_const)).add
    ((contDiffAt_const.inner ℝ (contDiffAt_snd.sub contDiffAt_const)).smul contDiffAt_const)

def delta (p : Fin 4 → Space) (x z : Space) (i : Fin 4) :=
  2*⟪x-p i,z⟫ * dist x (p 1)^2 - 2*⟪x-p 1,z⟫ * dist x (p i)^2

theorem derivative (p : Fin 4 → Space) (x z : Space) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => diff (p,x) (x+t • z) i) (delta p x z i) 0 := by
  have step (j) : HasDerivAt (fun t : ℝ => ‖(x+t • z)-p j‖^2) (2*⟪x-p j,z⟫) 0 := by
    simpa only [zero_smul,one_smul,add_zero] using!
      ((((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x).sub_const (p j)).norm_sq
  simpa only [diff,← dist_eq_norm,delta] using!
    ((step i).mul_const (dist x (p 1)^2)).fun_sub ((step 1).mul_const (dist x (p i)^2))

theorem complete (h : Balanced (p,q) x) (z : Space) (d₂ : delta p x z 2 = 0)
    (d₃ : delta p x z 3 = 0) (i : Fin 4) : delta p x z i = 0 := by
  have d₁ : delta p x z 1 = 0 := sub_self _
  have der : HasDerivAt (fun t : ℝ => ∑ j, weight p q x j * diff (p,x) (x+t • z) j)
      (∑ j, weight p q x j * delta p x z j) 0 :=
    HasDerivAt.fun_sum fun j _ => (derivative p x z j).const_mul _
  have eq := der.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => missing h _))
  rw [Fin.sum_univ_four,d₁,d₂,d₃,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero] at eq
  have live : weight p q x 0 ≠ 0 :=
    div_ne_zero h.active (pow_ne_zero _ (dist_ne_zero.mpr (h.root.1 _)))
  have d₀ := (mul_eq_zero.mp eq).resolve_left live
  fin_cases i
  · exact d₀
  · exact d₁
  · exact d₂
  · exact d₃

theorem kernel (C : BranchChartLine.Param p q x e L M) (h : Balanced (p,q) x) :
    Trivial (level x e) (p,x) x := by
  intro z zero
  have d : HasDerivAt (fun t : ℝ => height x e (x+t • z)) ⟪e,z⟫ 0 := by
    simpa [height] using!
      (hasDerivAt_const (0:ℝ) e).inner ℝ ((hasDerivAt_id' 0).smul_const z)
  have g := (((derivative p x z 2).smul_const X).fun_add
    ((derivative p x z 3).smul_const Y)).fun_add (d.smul_const Z)
  obtain ⟨i,j,eq⟩ := coords _ _ _ (g.unique zero)
  have same (k) : BranchArcKernel.rate p x z k = BranchArcKernel.rate p x z 1 := by
    have ok := complete h z i j k
    rw [delta] at ok
    have dk := dist_pos.mpr (C.root.1 k)
    have d₁ := dist_pos.mpr (C.root.1 1)
    rw [BranchArcKernel.rate,BranchArcKernel.rate,real_inner_comm (x-p k) z,
      real_inner_comm (x-p 1) z,
      div_eq_div_iff (by positivity) (by positivity)]
    linarith only [ok]
  have ax := BranchArcChart.axis C (BranchArcKernel.kernel C.root h.sum same)
  rwa [eq,zero_smul] at ax

theorem point {a : Data 4} {y z : Space} {t : ℝ}
    (h : Balanced a y) (off : z ≠ a.1 1) (hit : level x e (a.1,y) z = t • Z) :
    Equilibrium a.1 a.2 z ∧ height x e z = t := by
  have eq := sub_eq_zero.mpr hit
  rw [level,add_sub_assoc,← sub_smul] at eq
  obtain ⟨i,j,k⟩ := coords _ _ _ eq
  have old : ratios (a.1,y) z = ⟪Z,z⟫ • Z := by
    rw [ratios,i,j,zero_smul,zero_smul,zero_add,zero_add]
  exact ⟨(BranchCircleBalanced.point h off old).1,sub_eq_zero.mp k⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcRatios
