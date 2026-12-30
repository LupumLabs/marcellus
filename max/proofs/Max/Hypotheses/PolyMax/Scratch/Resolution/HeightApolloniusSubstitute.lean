import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRegular
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRestriction
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusJet

/-! # Substitution over a sample with only one denominator per label

After squarefree reduction each word uses any source distance at
most once. A single common product clears every denominator in all
words. Both the denominators and their products with one radius may
be expressed using a smaller set of reference distances, with no
assumption on the derivatives of those expressions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSubstitute

open HeightApolloniusSpace HeightApolloniusCost HeightApolloniusJet
open HeightApolloniusRestriction (read)
open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {I J T : Type*} {r : I → Space} {x : J → Space} {p : T → Space}
  {d e : ℕ} {C : T → J → ℝ} {f : J → ℝ}

theorem spatial (a : Fin 3 → ℕ) (h : ∀ i, a i ≤ d) :
    Cost r x d (fun z => ∏ i, x z i ^ a i) := by
  apply test
  intro m b U fit
  have cap (i) : (a+b) i + U.card ≤ d+m := by
    rw [Pi.add_apply,add_assoc]
    exact Nat.add_le_add (h i) (fit i)
  have eq : (fun z => ∏ i, x z i ^ a i) * word r x b U = word r x (a+b) U := by
    funext z
    simp only [word,Pi.mul_apply,Pi.add_apply,pow_add,prod_mul_distrib,mul_assoc]
  exact eq.symm ▸ basis r x _ _ cap

theorem polynomial {P : Poly} (low : P.totalDegree ≤ d) :
    Cost r x d (fun z => read (x z) P) := by
  simp only [HeightApolloniusRestriction.read,eval_eq']
  apply total P.support
  intro a ha
  exact HeightApolloniusCost.scale _ (spatial a fun i =>
    (le_degreeOf_of_mem_support i ha).trans ((degreeOf_le_totalDegree P i).trans low))

def Paid (p : T → Space) (r : I → Space) (x : J → Space) (C : T → J → ℝ) (e : ℕ) :=
  ∀ i, Cost r x e (C i) ∧ Cost r x e (fun z => C i z * dist (x z) (p i))

variable [Fintype T]

def clear (C : T → J → ℝ) (z : J) := ∏ i, C i z

theorem radical (paid : Paid p r x C e) (u : Finset T) :
    Cost r x (Fintype.card T * e)
      (fun z => clear C z * ∏ i ∈ u, dist (x z) (p i)) := by
  classical
  let a (i : T) (z : J) := C i z * if i ∈ u then dist (x z) (p i) else 1
  have h (i) : Cost r x e (a i) := by
    by_cases mem : i ∈ u
    · simpa only [a,if_pos mem] using (paid i).2
    simpa only [a,if_neg mem,mul_one] using (paid i).1
  have t := product (F := a) univ (fun i _ => h i)
  rw [card_univ] at t
  exact change t fun z => by
    simp only [a,clear,prod_mul_distrib,prod_ite_mem,univ_inter]

theorem substitute (paid : Paid p r x C e) (h : f ∈ stage p x d) :
    Cost r x (d + Fintype.card T * e) (fun z => clear C z * f z) := by
  induction h using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨a,U,fit,rfl⟩ := hs
    have mon := spatial (r := r) (x := x) (d := d) a
      (fun i => (Nat.le_add_right _ _).trans (fit i))
    exact change (times mon (radical paid U)) fun z => by rw [word,mul_left_comm]
  | zero => simpa using fixed (p := r) (x := x) (d := d + Fintype.card T * e) 0
  | add _ _ _ _ l t => exact change (plus l t) fun _ => by rw [Pi.add_apply,mul_add]
  | smul a _ _ ih =>
    exact change (HeightApolloniusCost.scale a ih) fun _ => by
      rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSubstitute
