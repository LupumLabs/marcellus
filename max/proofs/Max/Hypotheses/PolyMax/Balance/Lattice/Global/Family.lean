import Max.Hypotheses.PolyMax.Balance.Lattice.Factor
import Max.Hypotheses.PolyMax.Parametric

/-! # Two adjustable row strengths on a fixed support

The axial force and either normal coefficient depend affinely on the
two parameters. Their linear part is invertible at every nonsite since
the two chosen row abscissae differ.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

structure Family (m : ℕ) where
  s : ℝ
  u : ℝ × ℝ
  i : Fin m
  j : Fin m
  pos : 0 < s
  distinct : i ≠ j

namespace Family

variable {m : ℕ} (D : Family m)

def row (t : ℝ × ℝ) (k : Fin m) : ℝ :=
  (2/31)*D.s^3 + (if k = D.i then t.1 else 0) + (if k = D.j then t.2 else 0)

abbrev p := sites m D.s

def q (t : ℝ × ℝ) := array D.s D.u (D.row t)

@[simp] theorem q_zero : D.q 0 = charges m D.s D.u := by
  have h : D.row 0 = fun _ => (2/31)*D.s^3 := by funext k; simp [row]
  rw [q,h,uniform]

def Away (x : Space) : Prop := ∀ k, x ≠ D.p k

def Y (t : ℝ × ℝ) (x : Space) := field D.p (D.q t) x 1

/-- The coefficient of the x component for `true`, the z component for `false`. -/
def N (b : Bool) (t : ℝ × ℝ) (x : Space) :=
  gross D.s D.u (D.row t) x + if b then correction D.s D.u x else 0

def equations (b : Bool) (t : ℝ × ℝ) (x : Space) : ℝ × ℝ := (D.Y t x,D.N b t x)

theorem factors (t : ℝ × ℝ) {x : Space} (h : D.Away x) :
    field D.p (D.q t) x 0 = x 0 * D.N true t x ∧
    field D.p (D.q t) x 2 = x 2 * D.N false t x := by
  simpa only [N,if_true,Bool.false_eq_true,if_false,add_zero,q] using
    factor D.u (D.row t) h

theorem continuous_q : Continuous D.q := by
  apply continuous_pi
  rintro (i|i)
  · exact continuous_const
  · change Continuous (fun t => D.row t i)
    unfold row
    split_ifs <;> fun_prop

theorem smooth {x : Space} (h : D.Away x) (b : Bool) (t : ℝ × ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (D.equations b)) (t,x) := by
  have w (k : Fin 4 ⊕ Fin m) :
      ContDiffAt ℝ 1 (fun y : (ℝ × ℝ) × Space => weight D.p (D.q y.1) y.2 k) (t,x) := by
    have c : ContDiffAt ℝ 1 (fun y : (ℝ × ℝ) × Space => D.q y.1 k) (t,x) := by
      rcases k with k|k
      · exact contDiffAt_const
      · change ContDiffAt ℝ 1 (fun y : (ℝ × ℝ) × Space => D.row y.1 k) (t,x)
        unfold row
        split_ifs <;> fun_prop
    have d : ContDiffAt ℝ 1 (fun y : (ℝ × ℝ) × Space => dist y.2 (D.p k)) (t,x) :=
      contDiffAt_id.snd.dist ℝ contDiffAt_const (h k)
    exact c.div (d.pow 3)
      (pow_ne_zero _ (dist_ne_zero.mpr (h k)))
  have f : ContDiffAt ℝ 1
      (fun y : (ℝ × ℝ) × Space => field D.p (D.q y.1) y.2) (t,x) :=
    ContDiffAt.sum fun i _ => (w i).smul (contDiffAt_id.snd.sub contDiffAt_const)
  have g : ContDiffAt ℝ 1
      (fun y : (ℝ × ℝ) × Space => gross D.s D.u (D.row y.1) y.2) (t,x) :=
    ContDiffAt.sum fun i _ => w i
  have a : ContDiffAt ℝ 1 (fun y : (ℝ × ℝ) × Space =>
      if b then correction D.s D.u y.2 else (0:ℝ)) (t,x) := by
    cases b
    · exact contDiffAt_const
    · exact (smooth_correction D.s D.u (x := x) (fun i => h (.inl i))).comp (t,x)
        (f := fun y : (ℝ × ℝ) × Space => ((D.s,D.u),y.2)) (by fun_prop)
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 3)).contDiff.contDiffAt).comp (t,x) f).prodMk
    (g.add a)

private theorem sum_eq (x : Space) (t : ℝ × ℝ) (f : Fin 4 ⊕ Fin m → ℝ) :
    ∑ k, weight D.p (D.q t) x k * f k =
      (∑ k, weight D.p (D.q 0) x k * f k) +
      t.1 / dist x (D.p (.inr D.i)) ^ 3 * f (.inr D.i) +
      t.2 / dist x (D.p (.inr D.j)) ^ 3 * f (.inr D.j) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [weight,p,q,array,Sum.elim_inl,Sum.elim_inr,row,Prod.fst_zero,Prod.snd_zero,
    ite_self,add_zero,add_div,add_mul,Finset.sum_add_distrib,ite_div,zero_div,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem parameter (x : Space) (b : Bool) (t : ℝ × ℝ) :
    let A := t.1 / dist x (D.p (.inr D.i)) ^ 3
    let B := t.2 / dist x (D.p (.inr D.j)) ^ 3
    D.equations b t x = D.equations b 0 x +
      (A * (x 1 - D.s * D.i) + B * (x 1 - D.s * D.j),A+B) := by
  have a := D.sum_eq x t (fun k => x 1 - D.p k 1)
  have c := D.sum_eq x t (fun _ => 1)
  simp only [mul_one] at c
  refine Prod.ext ?_ ?_
  · simp only [equations,Y,field,sum_coord,PiLp.smul_apply,PiLp.sub_apply,
      smul_eq_mul,Prod.fst_add]
    rw [a,add_assoc]
    rfl
  · change (∑ k, weight D.p (D.q t) x k) + _ =
      ((∑ k, weight D.p (D.q 0) x k) + _) + _
    rw [c]
    ring

end Family
end
end Max.Hypotheses.PolyMax.Balance.Lattice
