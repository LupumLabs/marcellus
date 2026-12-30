import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakClasses

/-! # A common evaluation identity for two signed tests

At the grouped reference, the first positive defect power and
the rational anchor both reduce to differences of a scalar kernel.
The anchor is independent of the shift in the second menu.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakRead

open BranchPairsMoments BranchPairsData BranchCircleInverse BranchPairsRayMoment
open BranchPairsRayWeak BranchPairsRayWeakClasses
open BranchPairsSource (source)

set_option autoImplicit false
noncomputable section

variable {m : ℕ}

def read (m : ℕ) (i : Fin (N m)) (l : Fin 3) (f : ℝ → ℝ) :=
  ∑ j, q 0 0 j * (0-p (axis (m := m)) 0 j) l *
    f (dist (p (axis (m := m)) 0 i) (p axis 0 j))

def sense (k : Fin 2) : ℝ := if k = 0 then -1 else 1

theorem identity (i : Idx m) (k : Fin 2) (f : ℝ → ℝ) :
    read m (label i k) (coord i) f = sense k * (f 0 - f 2) * block i := by
  rw [read,BranchPairsData.sum,block,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases test : group j = group i
  · have rev : dist (-axis i) (axis i) = 2 := (dist_comm ..).trans (flip i)
    fin_cases k <;>
      simp [test,fst,snd,charge,initial,agree i j test,first,sense,
        BranchPairsRayWeakClasses.flip,rev] <;> ring
  simp [test,fst,snd,initial,other i j test]

theorem amount (mp : 0 < m) (i : Idx m) (k : Fin 2) {f : ℝ → ℝ}
    (h : 1/64 < f 0 - f 2) :
    BranchPairsRayWeakClasses.scale (ref m) < 2^8 * |read m (label i k) (coord i) f| := by
  have s : |sense k| = 1 := by unfold sense; split <;> norm_num
  have r : 0 < |block i| := by linarith only [block_scale mp i,active m]
  rw [identity,abs_mul,abs_mul,s,one_mul,abs_of_pos (by linarith : 0 < f 0 - f 2)]
  linarith only [mul_lt_mul_of_pos_right h r,block_scale mp i]

def kernel (A r t : ℝ) := (1 - r/(t+A)^2) / (t+A)^3

def anchor (z : Joint (N m)) (i : Fin (N m)) (H : ℝ) (l : Fin 3) :=
  ∑ j, z.1.2 j * (z.2-z.1.1 j) l / (dist (z.1.1 i) (z.1.1 j) + 5/2*H)^3

theorem plain (i : Fin (N m)) (l : Fin 3) (H : ℝ) :
    row (ref m) i H 0 l = read m i l (kernel (3*H) 1) := by
  rw [row,read]
  apply Finset.sum_congr rfl
  intro j _
  change (ref m).1.2 j * _ / _ * _ =
    (ref m).1.2 j * ((ref m).2-(ref m).1.1 j) l *
      kernel (3*H) 1 (dist ((ref m).1.1 i) ((ref m).1.1 j))
  rw [defect,lengthAt,BranchPairsRayWeakClasses.unit m j,kernel]
  ring

theorem shifted (i : Fin (N m)) (l : Fin 3) (H : ℝ) :
    anchor (ref m) i H l = read m i l (kernel (5/2*H) 0) := by
  rw [anchor,read]
  apply Finset.sum_congr rfl
  intro j _
  change (ref m).1.2 j * _ / _ =
    (ref m).1.2 j * ((ref m).2-(ref m).1.1 j) l *
      kernel (5/2*H) 0 (dist ((ref m).1.1 i) ((ref m).1.1 j))
  rw [kernel]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakRead
