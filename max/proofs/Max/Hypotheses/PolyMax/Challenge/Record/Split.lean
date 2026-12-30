import Max.Hypotheses.PolyMax.Challenge.Record.Stable

/-! # Splitting one site without changing the field

At the coincident sites, add t and subtract t. After dividing the
strength vector by t, only a unit opposite pair remains in the limit.
All inequalities in the pair test are strict there.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {i j : Fin n} {δ : ℝ}

def duplicate (p : Fin n → Space) (i : Fin n) : Fin (n+1) → Space := Fin.cons (p i) p

def balanced (i : Fin n) : Fin (n+1) → ℝ := Pi.single 0 1 - Pi.single i.succ 1

def split (q : Fin n → ℝ) (i : Fin n) (t : ℝ) : Fin (n+1) → ℝ :=
  (Fin.cons 0 q : Fin (n+1) → ℝ) + t • balanced i

@[simp] theorem split_zero (q : Fin n → ℝ) (i : Fin n) (t : ℝ) : split q i t 0 = t := by
  simp [split,balanced,Ne.symm i.succ_ne_zero]

theorem duplicate_off (off : ∀ k, x ≠ p k) (i : Fin n) :
    ∀ k, x ≠ duplicate p i k :=
  Fin.cases (by simpa [duplicate] using off i) fun k => by simpa [duplicate] using off k

private theorem cancel (p : Fin n → Space) (i : Fin n) (x : Space) :
    field (duplicate p i) (balanced i) x = 0 := by
  simp only [field,weight,balanced,Pi.sub_apply,sub_div,sub_smul,
    Finset.sum_sub_distrib,Pi.single_apply,ite_div,zero_div,ite_smul,zero_smul]
  simp [duplicate]

theorem same (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    field (duplicate p i) (split q i t) = field p q := by
  funext x
  have eq : field (duplicate p i) (split q i t) x =
      field (duplicate p i) (Fin.cons 0 q) x + t • field (duplicate p i) (balanced i) x := by
    simp only [field,weight,split,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_div,
      add_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,mul_div_assoc]
  rw [eq,cancel,smul_zero,add_zero,field,Fin.sum_univ_succ]
  simp [weight,duplicate,field]

theorem regular (h : Nondegenerate p q x) (i : Fin n) (t : ℝ) :
    Nondegenerate (duplicate p i) (split q i t) x := by
  refine ⟨⟨duplicate_off h.1.1 i,?_⟩,?_⟩
  · rw [same]; exact h.1.2
  · rw [same]; exact h.2

private theorem link (off : ∀ k, x ≠ p k) (pos : 0 < δ) (eq : p i = p j)
    (mi : |q i| = 1) (mj : |q j| = 1) (other : ∀ k, k ≠ i → k ≠ j → q k = 0)
    (zero : jacobian p q x = 0) : Link δ p q x i j := by
  have nz := norm_pos_iff.mpr (sub_ne_zero.mpr (off i))
  have live : 0 < mass p q x i := by rw [mass,mi]; positivity
  have same : mass p q x j = mass p q x i := by rw [mass,mass,mj,mi,eq]
  refine ⟨?_,?_,?_,?_⟩
  · rw [same]
    exact mul_lt_of_lt_one_left live (by linarith)
  · rw [← eq,axis_self (off i),abs_of_pos nz]
    exact mul_lt_of_lt_one_left nz (by linarith)
  · intro k a b
    simpa only [mass,other k a b,abs_zero,zero_div,mul_zero] using
      (show 0 < δ * mass p q x i from mul_pos pos live)
  · rw [zero,norm_zero]; exact mul_pos pos live

theorem limit_pair (off : ∀ k, x ≠ p k) (pos : 0 < δ) (i : Fin n) :
    Pair δ (duplicate p i) (balanced i) x 0 i.succ := by
  have left : balanced i 0 = 1 := by
    simp [balanced,Ne.symm i.succ_ne_zero]
  have right : balanced i i.succ = -1 := by simp [balanced]
  have eq : duplicate p i 0 = duplicate p i i.succ := by simp [duplicate]
  have zero : jacobian (duplicate p i) (balanced i) x = 0 := by
    rw [← fderiv_field (duplicate_off off i),show field (duplicate p i) (balanced i) =
      fun _ => 0 from funext (cancel p i),fderiv_const_apply]
  have rest (k) (a : k ≠ 0) (b : k ≠ i.succ) : balanced i k = 0 := by
    simp [balanced,a,b]
  exact ⟨by rw [left,right]; norm_num,
    link (duplicate_off off i) pos eq (by simp [left]) (by simp [right]) rest zero,
    link (duplicate_off off i) pos eq.symm (by simp [right]) (by simp [left])
      (fun k a b => rest k b a) zero⟩

private theorem normalize_limit (q : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun t : ℝ => t⁻¹ • split q i t) atTop (𝓝 (balanced i)) := by
  let r : Fin (n+1) → ℝ := Fin.cons 0 q
  have h : Tendsto (fun t : ℝ => t⁻¹ • r + balanced i) atTop (𝓝 ((0 : ℝ) • r + balanced i)) :=
    (tendsto_inv_atTop_zero.smul tendsto_const_nhds).add tendsto_const_nhds
  simp only [zero_smul,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [split,smul_add,inv_smul_smul₀ ht.ne']

theorem large_pair (off : ∀ k, x ≠ p k) (pos : 0 < δ) (i : Fin n) (q : Fin n → ℝ) :
    ∀ᶠ t in atTop, Pair δ (duplicate p i) (split q i t) x 0 i.succ := by
  have h := (limit_pair off pos i).stable (duplicate_off off i)
    tendsto_const_nhds (normalize_limit q i) tendsto_const_nhds
  filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with t pair ht
  simpa only [one_smul,smul_inv_smul₀ ht.ne'] using pair.smul one_pos ht

end
end Max.Hypotheses.PolyMax.Challenge.Record
