import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteClock

/-! # One compact connected subset of the true moving zero set

There is no rotation of the positions or replacement of the original
strengths in this statement. All zero points solve the actual Coulomb
equations at a single interpolation time. A terminal point can instead
be a pole where the final strength vanishes.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSpine

open Electrostatics Set
open JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteHull JointWeakDeleteTrace
open JointWeakDeleteClock

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j k : Fin n} {x y : Space}

def load (q Q : Fin n → ℝ) (t : ℝ) := q + t • (Q-q)

def surface (p : Fin n → Space) (q Q : Fin n → ℝ) :=
  {w : ℝ × Space | w.1 ∈ Icc (0:ℝ) 1 ∧
    (Equilibrium p (load q Q w.1) w.2 ∨
      (w.1 = 1 ∧ ∃ k, w.2 = p k ∧ Q k = 0))}

def lift (p : Fin n → Space) (q Q : Fin n → ℝ) (y : Space) := (clock p q Q y,y)

def spine (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :=
  lift p q Q '' hull p q Q x

theorem field_load (p : Fin n → Space) (q Q : Fin n → ℝ) (t : ℝ) (y : Space) :
    field p (load q Q t) y = travel (field p q y) (field p Q y) t := by
  simp only [travel,field,load,weight,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    add_div,mul_div_assoc,sub_div,add_smul,mul_smul,sub_smul,Finset.sum_add_distrib,
    ← Finset.smul_sum,Finset.sum_sub_distrib]

theorem nonzero (active : ∀ k, q k ≠ 0) (dir : Directed q i j)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (k : Fin n) : load q (merge q i j) t k ≠ 0 := by
  simp only [load,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  by_cases ki : k = i
  · subst k
    rw [zero q dir.ne,show q i+t*(0-q i) = (1-t)*q i by ring]
    exact mul_ne_zero (sub_pos.mpr ht.2).ne' (active i)
  by_cases kj : k = j
  · subst k
    rw [at_target q dir.ne,add_sub_cancel_left]
    intro bad
    have hi : |t*q i| < |q j| := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_lt_of_lt_one_left (abs_pos.mpr (active i)) ht.2).trans_le dir.le
    rw [eq_neg_of_add_eq_zero_right bad,abs_neg] at hi
    exact hi.false
  simpa [unchanged q ki kj] using active k

theorem no_loss (q : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    ∑ k, load q (merge q i j) t k = ∑ k, q k := by
  simp only [load,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Finset.sum_add_distrib,
    ← Finset.smul_sum,Finset.sum_sub_distrib,net,sub_self,smul_zero,add_zero]

theorem subset (hp : Function.Injective p) (active : ∀ k, q k ≠ 0) (dir : Directed q i j)
    (x : Space) : spine p q (merge q i j) x ⊆ surface p q (merge q i j) := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨unit _ _ _ _,?_⟩
  by_cases off : ∀ k, z ≠ p k
  · exact Or.inl ⟨off,(field_load ..).trans (along hz off)⟩
  push Not at off
  obtain ⟨k,rfl⟩ := off
  exact Or.inr ⟨end_time ..,k,rfl,lost hp active dir hz⟩

theorem seated (old : Equilibrium p q y) (h : y ∈ hull p q Q x) :
    ((0:ℝ),y) ∈ spine p q Q x :=
  ⟨y,h,by simp [lift,start old]⟩

theorem at_start (hp : Function.Injective p) (ne : i ≠ j) (hi : q i ≠ 0)
    (old : Equilibrium p q x) : x ∈ hull p q (merge q i j) x := by
  apply JointWeakDeleteHull.mem.mpr
  intro u big
  apply subset_closure
  apply mem_connectedComponentIn
  refine ⟨old.1,sub_neg.mpr ?_⟩
  have pos := norm_pos_iff.mpr (live hp ne hi old.1)
  rw [old.2,sub_zero] at pos
  rw [old.2,norm_zero,zero_add,sub_zero]
  exact lt_mul_of_one_lt_left pos (lt_add_of_pos_right 1 big)

theorem compact (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (dir : Directed q i j) (x : Space) :
    IsCompact (spine p q (merge q i j) x) :=
  (finite_bound p mass (net q i j) x).image_of_continuousOn
    ((on_hull hp active dir x).prodMk continuousOn_id)

theorem connected (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (dir : Directed q i j) (old : Equilibrium p q x) :
    IsConnected (spine p q (merge q i j) x) :=
  ⟨⟨_,seated old (at_start hp dir.ne (active i) old)⟩,
    (JointWeakDeleteHull.connected mass (net q i j) x).image _
      ((on_hull hp active dir x).prodMk continuousOn_id)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSpine
