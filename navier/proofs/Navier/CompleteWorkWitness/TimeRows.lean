import Navier.CompleteWorkWitness.TestPolynomial
import Navier.CompleteWork.TensorLeaves

/-! Exact storage states after each of the two affine test passes. The
quadratic time row remains zero; all five depth positions remain represented. -/
namespace Navier.CompleteWorkWitness.TimeRows
open Navier.CompleteWork Navier.Semantics TestPolynomial
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

def update (p : Moments.Polynomial) (test : Test) (m : Fin 6) (i j : Fin 3) (time : Fin 3) :
    Moments.Polynomial :=
  if (i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2) then
    TensorLeaves.inserted (TensorLeaves.inserted p time 0 (polynomial test m i j time 0))
      time 2 (polynomial test m i j time 2)
  else TensorLeaves.inserted p time 1 (polynomial test m i j time 1)

def fillRow (p q : Moments.Polynomial) (time : Fin 3) : Moments.Polynomial :=
  fun t d => if t=time then q t d else p t d

theorem update_eq_fillRow (p : Moments.Polynomial) (test : Test) (m : Fin 6) (i j : Fin 3)
    (time : Fin 3) (empty : ∀ d,p time d=0) :
    update p test m i j time=fillRow p (polynomial test m i j) time := by
  fin_cases i <;> fin_cases j <;> funext t d <;> fin_cases d <;>
    by_cases same : t=time <;>
      simp [update,fillRow,TensorLeaves.inserted,polynomial,transverseFactor,poloidalFactor,same,empty]

def afterZero (test : Test) (m : Fin 6) (i j : Fin 3) : Moments.Polynomial :=
  update (fun _ _ => 0) test m i j 0

def afterOne (test : Test) (m : Fin 6) (i j : Fin 3) : Moments.Polynomial :=
  update (afterZero test m i j) test m i j 1

theorem afterZero_mask (test : Test) (m : Fin 6) (i j : Fin 3) (t : Fin 3) (d : Fin 5) :
    afterZero test m i j t d=if t=0 then polynomial test m i j t d else 0 := by
  rw [afterZero,update_eq_fillRow _ test m i j 0 (by intro; rfl)]
  rfl

theorem afterZero_one_empty (test : Test) (m : Fin 6) (i j : Fin 3) (d : Fin 5) :
    afterZero test m i j 1 d=0 := by rw [afterZero_mask]; rfl

theorem afterOne_complete (test : Test) (m : Fin 6) (i j : Fin 3) :
    afterOne test m i j=polynomial test m i j := by
  rw [afterOne,update_eq_fillRow _ test m i j 1 (afterZero_one_empty test m i j)]
  funext t d
  fin_cases t <;> simp [fillRow,afterZero_mask,high_time_zero]

end
end Navier.CompleteWorkWitness.TimeRows
