import Mathlib.Algebra.Polynomial.Derivative
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Reduce

/-! # Simple roots of the specialized eliminant -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

namespace Table

open Tape Polynomial

variable {K : Type} [Field K] [CharP K 97] {z : K}

omit [CharP K 97] in
private theorem val_lift (z : K) (d : Digit) :
    Digit.val (C z) d = C (Digit.val z d) := by simp [Digit.val]

private theorem derivative_run (z : K) (l : List Digit) :
    derivative (run (C z) X l) = run (C z) X (diff l) := by
  induction l with
  | nil => simp [run,diff]
  | cons u us ih =>
    rw [run,derivative_add,val_lift,derivative_C,derivative_mul,derivative_X,ih,
      diff,eval_join,run,Digit.zero]
    ring

private theorem evaluation (hz : z^4 = 5) (t' : Digit) (l : List Digit) :
    eval (Digit.val z t') (run (C z) X l) = Digit.val z (l.foldr (fun u y => u+t' * y) 0) := by
  induction l with
  | nil => simp [run]
  | cons u us ih =>
    rw [run,eval_add,val_lift,eval_C,eval_mul,eval_X,ih,List.foldr_cons,Digit.add,Digit.mul hz]

private theorem poly (hz : z^4 = 5) :
    (eliminant (1:K[X]) 10 61 63 23 X).E = value (C z) X P :=
  forward_val (ζ := C z) (by rw [← map_pow,hz,map_ofNat]) _

theorem read (hz : z^4 = 5) {u : Sample} (hu : u ∈ samples) :
    let t := Digit.val z u.t
    let k := Digit.val z u.k
    let r := eliminant (1:K) 10 61 63 23 t
    Digit.val z u.r = t^3 ∧ k ≠ 0 ∧ r.L ≠ 0 ∧ r.L*k+r.N = 0 ∧
      eval t (derivative (eliminant (1:K[X]) 10 61 63 23 X).E) ≠ 0 := by
  have ok := List.all_eq_true.mp table u hu
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨eq,nk⟩,nl⟩,lin⟩,d⟩ := ok
  let a := eliminant (1:Digit) 10 61 63 23 u.t
  have row : a.map (Digit.val z) = eliminant (1:K) 10 61 63 23 (Digit.val z u.t) := by
    unfold a
    rw [(Digit.transport hz).eliminant,numeral z 1,numeral z 10,numeral z 61,
      numeral z 63,numeral z 23]
    push_cast
    rfl
  refine ⟨?_,Digit.ne hz nk,?_,?_,?_⟩
  · rw [eq,Digit.mul hz,Digit.mul hz]
    ring
  · rw [← row]
    exact Digit.ne hz nl
  · rw [← row]
    change Digit.val z a.L * Digit.val z u.k + Digit.val z a.N = 0
    rw [← Digit.mul hz,← Digit.add,show a.L*u.k+a.N = 0 from lin,Digit.zero]
  · rw [poly hz,value,derivative_run]
    have eq := eval_eq (show (C z)^4 = 5 by rw [← map_pow,hz,map_ofNat]) X gradient
    change run (C z) X (diff P.data) = run (C z) X delta.data at eq
    rw [eq,evaluation hz]
    exact Digit.ne hz d

end Table

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
