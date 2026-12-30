import Max.Hypotheses.PolyMax.Scratch.Diagonal.Collision
import Mathlib.Topology.Instances.Matrix

/-! # The contribution of the pivot site

After multiplying the signed matrix by t^3, the pivot summand is
constant and all other summands converge to zero. The two possible
determinants times the pivot's normalized clearing factor are
−729/1024 for equal signs and 245/1024 for opposite signs.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Principal

open Finset Signs Collision SignedKernel Coordinates Filter Topology
set_option autoImplicit false
noncomputable section

def base (a b : ℝ) : Mat :=
  Matrix.of fun j k => (if j = k then 1 else 0) * Secant.mean a (2*b) -
    Secant.slope a (2*b) * (3*axis j * (3*axis k))

theorem constant {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (a + 2*b) * (base a b).det =
      if a = b then -729/1024 else 245/1024 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    norm_num [base,Matrix.det_fin_three,axis,Secant.mean,Secant.slope,
      PiLp.single_apply,show (0:Index) ≠ 1 by decide,show (0:Index) ≠ 2 by decide,
      show (1:Index) ≠ 2 by decide,show (1:Index) ≠ 0 by decide,
      show (2:Index) ≠ 0 by decide,show (2:Index) ≠ 1 by decide]

variable {I : Type*} [DecidableEq I] {p : I → Space} {j i : I}

theorem values (s : Finset I) (i : I) : sign s i = 1 ∨ sign s i = -1 := by
  unfold sign
  split <;> simp

theorem homogeneous {r s t : ℝ} (ht : 0 < t) :
    Secant.mean (r*t) (s*t) = Secant.mean r s / t^3 ∧
    Secant.slope (r*t) (s*t) = Secant.slope r s / t^5 := by
  unfold Secant.mean Secant.slope
  constructor
  · simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [← add_mul]
  simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem pivot (p : I → Space) (j : I) (s u : Finset I) (k l : Index) {t : ℝ} (ht : 0 < t) :
    t^3 * summand p j (atRay p j s t) (atRay p j u (2*t)) k l =
      base (sign s j) (sign u j) k l := by
  rw [summand,origin p j s ht,origin p j u (by positivity : 0 < 2*t)]
  rw [← mul_assoc,show sign u j * 2 = 2 * sign u j by ring]
  obtain ⟨a,b⟩ := homogeneous (r := sign s j) (s := 2*sign u j) ht
  rw [a,b,base,Matrix.of_apply]
  simp only [atRay,ray,add_sub_cancel_left,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem suppress {r s : ℝ → ℝ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : Tendsto r approach (𝓝 a)) (hs : Tendsto s approach (𝓝 b))
    (delta : Tendsto (fun t => t^3/(r t+s t)) approach (𝓝 0)) :
    Tendsto (fun t => t^3 * Secant.mean (r t) (s t)) approach (𝓝 0) ∧
      Tendsto (fun t => t^3 * Secant.slope (r t) (s t)) approach (𝓝 0) := by
  have h := hr.pow 3
  have g := hs.pow 3
  have m : Tendsto (fun t => Secant.mean (r t) (s t)) approach (𝓝 (Secant.mean a b)) :=
    ((tendsto_const_nhds.div h (pow_ne_zero _ ha)).add
      (tendsto_const_nhds.div g (pow_ne_zero _ hb))).div_const 2
  constructor
  · simpa using (tends.pow 3).mul m
  have c := ((hr.pow 2).add (hr.mul hs) |>.add (hs.pow 2)).div
    ((h.const_mul 2).mul g) (by positivity)
  have z := delta.mul c
  rw [zero_mul] at z
  refine z.congr' (Eventually.of_forall fun t => ?_)
  simp only [Pi.div_apply,Secant.slope,div_eq_mul_inv,mul_inv_rev]
  ring

theorem other (inj : Function.Injective p) (ne : i ≠ j) (s u : Finset I) (k l : Index) :
    Tendsto (fun t => t^3 * summand p i (atRay p j s t) (atRay p j u (2*t)) k l)
      approach (𝓝 0) := by
  have left := side_limit p j i s 1
  simp only [one_mul] at left
  obtain ⟨a,b⟩ := suppress (side_live inj ne s) (side_live inj ne u)
    left (side_limit p j i u 2) (Collision.radial p j i s u).2
  have limits := ((place p j s 1).sub_const (p i)).add ((place p j u 2).sub_const (p i))
  simp only [one_mul] at limits
  have coord (m : Index) := (EuclideanSpace.proj m : Space →L[ℝ] ℝ).continuous.continuousAt
    |>.tendsto.comp limits
  have z := (a.const_mul (if k = l then (1:ℝ) else 0)).sub (b.mul ((coord k).mul (coord l)))
  rw [mul_zero,zero_mul,sub_zero] at z
  refine z.congr' (Eventually.of_forall fun t => ?_)
  have proj (m : Index) (x : Space) : (EuclideanSpace.proj m) x = x m := rfl
  simp only [Function.comp_apply,proj,summand]
  ring

theorem det_limit {J : Type*} [Fintype J] [DecidableEq J]
    {A : ℝ → Matrix J J ℝ} {B : Matrix J J ℝ}
    (h : ∀ i j, Tendsto (fun t => A t i j) approach (𝓝 (B i j))) :
    Tendsto (fun t => (A t).det) approach (𝓝 B.det) := by
  have lim : Tendsto A approach (𝓝 B) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  exact (continuous_id.matrix_det.continuousAt (x := B)).tendsto.comp lim

theorem limit [Fintype I] (inj : Function.Injective p) (q : I → ℝ)
    (j : I) (s u : Finset I) :
    Tendsto (fun t => (t^3 • block p q (atRay p j s t) (atRay p j u (2*t))).det)
      approach (𝓝 (q j • base (sign s j) (sign u j)).det) := by
  apply det_limit
  intro k l
  let L (i : I) := if i = j then q j * base (sign s j) (sign u j) k l else 0
  have h (i : I) : Tendsto (fun t =>
      t^3 * (q i * summand p i (atRay p j s t) (atRay p j u (2*t)) k l)) approach (𝓝 (L i)) := by
    by_cases e : i = j
    · subst i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [pos] with t ht
      rw [mul_left_comm,pivot p j s u k l ht]
      simp [L]
    have g := (other inj e s u k l).const_mul (q i)
    simpa only [L,if_neg e,mul_zero,mul_left_comm (q i)] using g
  have all := tendsto_finsetSum univ (fun i _ => h i)
  simpa only [Matrix.smul_apply,block,Matrix.of_apply,smul_eq_mul,mul_sum,
    L,sum_ite_eq',mem_univ,if_true] using all

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Principal
