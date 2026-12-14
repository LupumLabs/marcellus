import Navier.CompleteWork.TensorCross
import Navier.CompleteWork.TensorHorizontal
import Navier.CompleteWork.TensorVertical
import Navier.CompleteWork.TensorMomentIndex

/-! Exact polynomial states after each of the three emitted time passes.
The phase selection agrees with the complete cosine/sine tensor catalog. -/
namespace Navier.CompleteWork.TensorModel

open Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 8000000

def horizontalUpdate (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (mode : Fin 6) (i j : Fin 2) (velocity : ℕ) (time : Fin 3) :
    FreeSurfaceTriadScaling.Polynomial :=
  if time=0 then TensorLeaves.inserted p 0 1 (TensorHorizontal.value affine mode i j velocity 0)
  else if time=1 then TensorLeaves.inserted p 1 1 (TensorHorizontal.value affine mode i j velocity 1)
  else p

def crossUpdate (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (component : Fin 2) (rden qden velocity : ℕ) (time : Fin 3) :
    FreeSurfaceTriadScaling.Polynomial :=
  if time=0 then TensorCross.zeroUpdate p affine rate nonlinear mode component rden qden velocity
  else if time=1 then TensorCross.oneUpdate p affine nonlinear mode component rden velocity
  else TensorCross.nonlinearUpdate p nonlinear component rden 2

def timeUpdate (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (i j : Fin 3) (rden qden : ℕ) (time : Fin 3) :
    FreeSurfaceTriadScaling.Polynomial :=
  let velocity := rden*qden*24
  if hi : i.val<2 then
    if hj : j.val<2 then horizontalUpdate p affine mode ⟨i.val,hi⟩ ⟨j.val,hj⟩ velocity time
    else crossUpdate p affine rate nonlinear mode ⟨i.val,hi⟩ rden qden velocity time
  else if hj : j.val<2 then crossUpdate p affine rate nonlinear mode ⟨j.val,hj⟩ rden qden velocity time
  else TensorVertical.update p nonlinear mode rden time

def afterZero (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (i j : Fin 3) (rden qden : ℕ) : FreeSurfaceTriadScaling.Polynomial :=
  timeUpdate (fun _ _ => 0) affine rate nonlinear mode i j rden qden 0

def afterOne (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (i j : Fin 3) (rden qden : ℕ) : FreeSurfaceTriadScaling.Polynomial :=
  timeUpdate (afterZero affine rate nonlinear mode i j rden qden) affine rate nonlinear mode i j rden qden 1

def component (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (i j : Fin 3) (rden qden : ℕ) : FreeSurfaceTriadScaling.Polynomial :=
  timeUpdate (afterOne affine rate nonlinear mode i j rden qden) affine rate nonlinear mode i j rden qden 2

def affineInput (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ) : Fin 3 → Fin 2 → ℤ :=
  fun i t => FreeSurfaceTriadScaling.affineNum a D dtNum dtDen t.castSucc i

def nonlinearInput (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (mode : Fin 6) : Fin 2 → Fin 3 → ℤ :=
  fun i t => FreeSurfaceTriadScaling.nonlinearNum a D dtNum dtDen mode i.castSucc t

theorem amplitude_zero (mode : Fin 6) (i : Fin 3) :
    FreeSurfaceTriadScaling.amplitude (0 : FreeSurfaceTriadScaling.Coeff) mode i=0 := by
  fin_cases mode <;> fin_cases i <;> rfl

theorem component_eq_tensorPolynomial (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (mode : Fin 6) (i j : Fin 3) :
    component (affineInput a D dtNum dtDen) (FreeSurfaceTriadScaling.rateNum a D)
      (nonlinearInput a D dtNum dtDen mode) mode i j
      (FreeSurfaceTriadScaling.rateDen D) (FreeSurfaceTriadScaling.affineDen D dtDen)=
      TensorMomentIndex.tensorPolynomial a D dtNum dtDen i j mode := by
  funext time depth
  fin_cases i <;> fin_cases j <;> fin_cases time <;> fin_cases depth <;>
    simp [component,afterOne,afterZero,timeUpdate,horizontalUpdate,crossUpdate,
      TensorHorizontal.value,TensorVertical.update,TensorVertical.normalValue,
      TensorCross.zeroUpdate,TensorCross.oneUpdate,TensorCross.nonlinearUpdate,
      TensorCross.velocityValue,TensorCross.rateValue,TensorCross.nonlinearValue,
      TensorLeaves.inserted,TensorMomentIndex.tensorPolynomial,
      FreeSurfaceTriadScaling.cosineNum,FreeSurfaceTriadScaling.sineNum,
      FreeSurfaceTriadScaling.horizontalWave,affineInput,nonlinearInput,
      FreeSurfaceTriadScaling.affineNum,amplitude_zero,Nat.cast_mul] <;> ring

theorem timeUpdate_other_row (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (i j : Fin 3) (rden qden : ℕ) (time other : Fin 3) (different : other≠time) :
    timeUpdate p affine rate nonlinear mode i j rden qden time other=p other := by
  funext depth
  unfold timeUpdate
  split
  · split
    · rcases (show time=0 ∨ time=1 ∨ time=2 from by omega) with rfl|rfl|rfl <;>
        simp [horizontalUpdate,TensorLeaves.inserted,different]
    · rcases (show time=0 ∨ time=1 ∨ time=2 from by omega) with rfl|rfl|rfl <;>
        simp [crossUpdate,TensorCross.zeroUpdate,TensorCross.oneUpdate,
          TensorCross.nonlinearUpdate,TensorLeaves.inserted,different]
  · split
    · rcases (show time=0 ∨ time=1 ∨ time=2 from by omega) with rfl|rfl|rfl <;>
        simp [crossUpdate,TensorCross.zeroUpdate,TensorCross.oneUpdate,
          TensorCross.nonlinearUpdate,TensorLeaves.inserted,different]
    · simp [TensorVertical.update,TensorLeaves.inserted,different]

theorem afterZero_eq_mask (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6) (i j : Fin 3) (rden qden : ℕ) (time : Fin 3) :
    afterZero affine rate nonlinear mode i j rden qden time=
      if time=0 then component affine rate nonlinear mode i j rden qden time else (fun _ => 0) := by
  by_cases first : time=0
  · subst time
    rw [if_pos rfl]
    unfold component afterOne
    rw [timeUpdate_other_row _ affine rate nonlinear mode i j rden qden 2 0 (by decide),
      timeUpdate_other_row _ affine rate nonlinear mode i j rden qden 1 0 (by decide)]
  · rw [if_neg first]
    exact timeUpdate_other_row _ affine rate nonlinear mode i j rden qden 0 time first

theorem afterOne_eq_mask (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6) (i j : Fin 3) (rden qden : ℕ) (time : Fin 3) :
    afterOne affine rate nonlinear mode i j rden qden time=
      if time=2 then (fun _ => 0) else component affine rate nonlinear mode i j rden qden time := by
  by_cases last : time=2
  · subst time
    rw [if_pos rfl]
    unfold afterOne afterZero
    rw [timeUpdate_other_row _ affine rate nonlinear mode i j rden qden 1 2 (by decide)]
    exact timeUpdate_other_row _ affine rate nonlinear mode i j rden qden 0 2 (by decide)
  · rw [if_neg last]
    unfold component
    rw [timeUpdate_other_row _ affine rate nonlinear mode i j rden qden 2 time last]

end Navier.CompleteWork.TensorModel
