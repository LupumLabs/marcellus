import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackRank

/-! # Expressions on a chosen physical sheet

Degree counts each spatial coordinate and each of the b positive
reference distances once. A radius may be repeated in a product.
On any finite sample the quadratic radius equations reduce to the
squarefree span. This remains true after moving the sample.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormula

open HeightApolloniusSpace HeightApolloniusCost HeightApolloniusRestriction
open Finset MvPolynomial

set_option autoImplicit false
noncomputable section

variable {b d e : ℕ}

inductive Built (r : Fin b → Space) : ℕ → (Space → ℝ) → Prop where
  | const (c : ℝ) : Built r 0 (fun _ => c)
  | coord (j : Fin 3) : Built r 1 (fun t => t j)
  | radius (i : Fin b) : Built r 1 (fun t => dist t (r i))
  | add {d : ℕ} {f g : Space → ℝ} : Built r d f → Built r d g → Built r d (fun t => f t + g t)
  | mul {d e : ℕ} {f g : Space → ℝ} : Built r d f → Built r e g → Built r (d+e) (fun t => f t * g t)
  | raise {d e : ℕ} {f : Space → ℝ} : Built r d f → d ≤ e → Built r e f

def Off (r : Fin b → Space) (x : Space) := ∀ i, x ≠ r i

variable {r : Fin b → Space} {f g : Space → ℝ}

theorem Built.cost (h : Built r d f) {J : Type*} (x : J → Space) :
    Cost r x d (fun z => f (x z)) := by
  induction h with
  | const c => exact fixed c
  | coord j => exact HeightApolloniusRadii.coordinate j
  | radius i => exact HeightApolloniusRadii.radius i
  | add _ _ hf hg => exact plus hf hg
  | mul _ _ hf hg => exact times hf hg
  | raise _ le hf => exact enlarge hf le

theorem Built.scale (h : Built r d f) (c : ℝ) : Built r d (fun t => c*f t) := by
  simpa only [Nat.zero_add] using (Built.const c).mul h

theorem Built.sub (h : Built r d f) (k : Built r d g) : Built r d (fun t => f t-g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem Built.power (h : Built r d f) (m : ℕ) : Built r (m*d) (fun t => f t ^ m) := by
  induction m with
  | zero => simpa using Built.const (r := r) 1
  | succ m ih =>
    simp only [pow_succ,Nat.succ_mul]
    exact ih.mul h

theorem fixed (c : ℝ) : Built r d (fun _ => c) := (Built.const c).raise (Nat.zero_le _)

theorem translated (a : Space) (j : Fin 3) : Built r 1 (fun t => (t-a) j) :=
  (Built.coord j).sub (fixed (a j))

theorem sum {I : Type*} (T : Finset I) {F : I → Space → ℝ}
    (h : ∀ i ∈ T, Built r d (F i)) : Built r d (fun t => ∑ i ∈ T, F i t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using fixed (r := r) (d := d) 0
  | @insert i T ne ih =>
    simp only [sum_insert ne]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {I : Type*} (T : Finset I) {F : I → Space → ℝ}
    (h : ∀ i ∈ T, Built r d (F i)) : Built r (T.card*d) (fun t => ∏ i ∈ T, F i t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Built.const (r := r) 1
  | @insert i T ne ih =>
    simp only [prod_insert ne,card_insert_of_notMem ne,Nat.succ_mul]
    rw [Nat.add_comm]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem poly {P : Pol} (small : P.totalDegree ≤ d) :
    Built r (3*d) (fun t => read t P) := by
  simp only [HeightApolloniusRestriction.read,eval_eq']
  apply sum P.support
  intro a ha
  have degree (i) : a i ≤ d :=
    (le_degreeOf_of_mem_support i ha).trans ((degreeOf_le_totalDegree P i).trans small)
  have h := prod (r := r) univ (F := fun i t => t i ^ a i) (d := d)
    (fun i _ => ((Built.coord i).power (a i)).raise (by simpa using degree i))
  rw [card_univ,Fintype.card_fin] at h
  exact h.scale _

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormula
