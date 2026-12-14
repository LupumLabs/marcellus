import Mhd.Frontiers.HallSixLayerBridge

/-! A common sparse design has a nearest-neighbor realization on live inputs.
The extension acts on all layers without first applying the live projection. -/

namespace Mhd.HallSixLayer

open Matrix
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four val_five

def nearest (x y z w : ℝ) (q : State) : State :=
  ![(6/5 : ℝ) • q 0 + x • T (q 1) + z • q 2,
    (6/5 : ℝ) • q 1 + (-x) • T (q 0) + w • q 3,
    (6/5 : ℝ) • q 2 + y • T (q 3) + z • q 0,
    (6/5 : ℝ) • q 3 + (-y) • T (q 2) + w • q 1]

theorem nearest_range (x y z w : ℝ) (i j : Fin 6) (h : 1 < distance i j)
    (v : Vec) (m : Fin 4) :
    nearest x y z w (fun n => impulse j (v n)) m i = 0 := by
  have hh (a : ℝ) : impulse j a i = 0 ∧ T (impulse j a) i = 0 := by
    fin_cases i <;> fin_cases j <;> simp [distance, impulse, T, C] at h ⊢
  fin_cases m <;> simp [nearest, (hh _).1, (hh _).2]

def commonStencil (p : HallContrast.Design) (l : ℝ) :=
  nearest (2*p.X/(Real.sqrt 3*l)) (2*p.Y/(Real.sqrt 3*l))
    (4*p.Z/(3*l)) ((4*p.Z/3-p.L)/l)

theorem commonStencil_pullback (p : HallContrast.Design) (l : ℝ) {q : State} (hq : OnLive q) :
    commonStencil p l q = pullback (fun _ => (HallContrast.sparse p l).mulVec) q := by
  let x := 2*p.X/(Real.sqrt 3*l)
  let y := 2*p.Y/(Real.sqrt 3*l)
  let z := 4*p.Z/(3*l)
  let w := (4*p.Z/3-p.L)/l
  have hlive : OnLive (nearest x y z w q) := by
    intro i
    fin_cases i
    · exact (((hq 0).smul _).add ((live_T _).smul _)).add ((hq 2).smul _)
    · exact (((hq 1).smul _).add ((live_T _).smul _)).add ((hq 3).smul _)
    · exact (((hq 2).smul _).add ((live_T _).smul _)).add ((hq 0).smul _)
    · exact (((hq 3).smul _).add ((live_T _).smul _)).add ((hq 1).smul _)
  change nearest x y z w q = pullback (fun _ => (HallContrast.sparse p l).mulVec) q
  rw [← from_to hlive, pullback]
  apply congrArg fromModes
  funext k i
  have he : HallContrast.sparse p l =
      !![6/5,x,z,0; x,6/5,0,w; z,0,6/5,y; 0,w,y,6/5] := rfl
  rw [he]
  fin_cases i <;> simp [toModes, nearest, T_add, T_smul, T_neg, T_sq, analyze_add, analyze_smul,
    analyze_P, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

end
end Mhd.HallSixLayer
