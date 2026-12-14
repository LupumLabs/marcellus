import Navier.PoloidalCompleteWork.PolynomialUpdates

/-! Finite row identities for the actual viscous insertion schedule. No
checked-call correctness is assumed by these scalar polynomial identities. -/
namespace Navier.PoloidalCompleteWork.ViscousTable
open Aeneas Aeneas.Std NavierPoloidalCompleteWorkSource
open Meaning TensorScalars PolynomialUpdates
open Navier.Semantics
open FreeSurfacePoloidalTriadTensorPolynomial FreeSurfacePoloidalTriadTensorCoefficients
open FreeSurfacePoloidalTriadStress FreeSurfacePoloidalTriadConvection
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def row (time : Std.Usize) (value : Fin 7 → ℝ) : Polynomial :=
  fun t n => if t.val=time.val then value n else 0

def viscousPrefix (p : Polynomial) (scale : ℝ) (count : ℕ) : Polynomial :=
  fun t n => if t.val < count then scale*p t n else 0

theorem prefix_zero (p : Polynomial) (scale : ℝ) : viscousPrefix p scale 0=0 := by
  funext t n
  simp [viscousPrefix]

theorem prefix_step (p : Polynomial) (scale : ℝ) (time : Std.Usize) (within : time.val < 3) :
    viscousPrefix p scale (time.val+1)=viscousPrefix p scale time.val+
      row time (fun n => scale*p ⟨time.val,within⟩ n) := by
  funext t n
  by_cases earlier : t.val < time.val
  · have next : t.val < time.val+1 := by omega
    have not_now : ¬t.val=time.val := by omega
    simp [viscousPrefix,row,earlier,next,not_now]
  · by_cases now : t.val=time.val
    · have same : t=(⟨time.val,within⟩:Fin 3) := Fin.ext now
      subst t
      simp [viscousPrefix,row]
    · have later : ¬t.val < time.val+1 := by omega
      simp [viscousPrefix,row,earlier,now,later]

theorem viscous_time_two (U : AffineNumerators) (mode : Fin 7) (i j : Fin 3) (n : Fin 7) :
    viscousPolynomial U mode i j 2 n=0 := by
  simp only [viscousPolynomial,ite_apply,Pi.add_apply]
  split_ifs <;> simp [monomial,linear]

theorem prefix_complete (U : AffineNumerators) (mode : Fin 7) (i j : Fin 3) (scale : ℝ) :
    viscousPrefix (viscousPolynomial U mode i j) scale 2=scale • viscousPolynomial U mode i j := by
  funext t n
  by_cases within : t.val < 2
  · simp [viscousPrefix,within,Pi.smul_apply,smul_eq_mul]
  · have last : t=(2:Fin 3) := Fin.ext (by have := t.isLt; omega)
    subst t
    simp [viscousPrefix,viscous_time_two,Pi.smul_apply,smul_eq_mul]

theorem horizontal_wave (mode : Fin 7) (i : Fin 2) :
    horizontalWave mode ⟨i.val,by omega⟩=(wave mode i:ℝ) := by
  fin_cases i <;> simp [horizontalWave]

theorem horizontal_row (U : AffineNumerators) (mode : Fin 7) (i j : Fin 2)
    (time : Std.Usize) (within : time.val < 2) (scale : ℝ) :
    row time (fun n => scale*viscousPolynomial U mode ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
      ⟨time.val,by omega⟩ n)=
      coordinate time 1#usize
        (scale*((wave mode j:ℝ)*baseAmplitude U mode ⟨i.val,by omega⟩ ⟨time.val,within⟩+
          (wave mode i:ℝ)*baseAmplitude U mode ⟨j.val,by omega⟩ ⟨time.val,within⟩))+
      (if mode=0 ∧ i=0 ∧ j=0 then
        coordinate time 1#usize (scale*(4*U 3 ⟨time.val,within⟩))+
        coordinate time 2#usize (scale*(-6*U 3 ⟨time.val,within⟩)) else 0) := by
  have time_cases : time.val=0 ∨ time.val=1 := by omega
  by_cases zero_mode : mode=0
  · subst mode
    fin_cases i <;> fin_cases j <;> rcases time_cases with time_value|time_value <;>
      funext t n <;>
      norm_num [row,coordinate,viscousPolynomial,monomial,linear,horizontalWave,wave,time_value,
        Fin.ext_iff,-Fin.val_eq_zero_iff,ite_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> split_ifs <;> first | omega | ring
  · fin_cases i <;> fin_cases j <;> rcases time_cases with time_value|time_value <;>
      funext t n <;>
      norm_num [row,coordinate,viscousPolynomial,monomial,linear,horizontalWave,zero_mode,time_value,
        Fin.ext_iff,-Fin.val_eq_zero_iff,ite_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> split_ifs <;> first | omega | ring

theorem vertical_row (U : AffineNumerators) (mode : Fin 7)
    (time : Std.Usize) (within : time.val < 2) (scale : ℝ) :
    row time (fun n => scale*viscousPolynomial U mode 2 2 ⟨time.val,by omega⟩ n)=
      if mode=0 then
        coordinate time 1#usize (scale*(-4*U 3 ⟨time.val,within⟩))+
        coordinate time 2#usize (scale*(6*U 3 ⟨time.val,within⟩)) else 0 := by
  have time_cases : time.val=0 ∨ time.val=1 := by omega
  by_cases zero_mode : mode=0
  · subst mode
    rcases time_cases with time_value|time_value <;>
      funext t n <;>
      norm_num [row,coordinate,viscousPolynomial,monomial,linear,time_value,Fin.ext_iff,-Fin.val_eq_zero_iff,ite_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> split_ifs <;> first | omega | ring
  · funext t n
    simp [row,viscousPolynomial,zero_mode]

theorem mixed_row (U : AffineNumerators) (mode : Fin 7) (h : Fin 2)
    (time : Std.Usize) (within : time.val < 2) (scale : ℝ) :
    row time (fun n => scale*viscousPolynomial U mode ⟨h.val,by omega⟩ 2
      ⟨time.val,by omega⟩ n)=
      coordinate time 0#usize (scale*baseAmplitude U mode ⟨h.val,by omega⟩ ⟨time.val,within⟩)+
      (if mode=0 ∧ h=0 then
        coordinate time 0#usize (scale*(2*U 3 ⟨time.val,within⟩))+
        coordinate time 1#usize (scale*(-6*U 3 ⟨time.val,within⟩))+
        coordinate time 2#usize (scale*U 3 ⟨time.val,within⟩)+
        coordinate time 3#usize (scale*(-U 3 ⟨time.val,within⟩)) else 0) := by
  have time_cases : time.val=0 ∨ time.val=1 := by omega
  by_cases zero_mode : mode=0
  · subst mode
    fin_cases h <;> rcases time_cases with time_value|time_value <;>
      funext t n <;>
      norm_num [row,coordinate,viscousPolynomial,monomial,linear,time_value,Fin.ext_iff,-Fin.val_eq_zero_iff,ite_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> split_ifs <;> first | omega | ring
  · fin_cases h <;> rcases time_cases with time_value|time_value <;>
      funext t n <;>
      norm_num [row,coordinate,viscousPolynomial,monomial,linear,zero_mode,time_value,Fin.ext_iff,-Fin.val_eq_zero_iff,ite_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> split_ifs <;> first | omega | ring

theorem viscous_symmetric (U : AffineNumerators) (mode : Fin 7) (i j : Fin 3) :
    viscousPolynomial U mode i j=viscousPolynomial U mode j i := by
  fin_cases i <;> fin_cases j <;>
    simp [viscousPolynomial,add_comm,and_comm]

end
end Navier.PoloidalCompleteWork.ViscousTable
