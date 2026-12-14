import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage.Primitive

/-! Gluing the vertical primitive on the five intact cells using the registered normal rows. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage

open Polynomial Finset RectangularSweep RangeCertificate PhysicalRTk PhysicalRTk.Analytic
open RectangularSweep.Reflection (State square)

structure Normals {k : ℕ} (ξ : Input k) (t : ℝ) : Prop where
  west : velocity ξ 0 0 0 t=0
  lowEast : velocity ξ 2 0 1 t=0
  highEast : velocity ξ 4 0 1 t=0
  south : velocity ξ 0 1 t 0=0
  lowLeft : velocity ξ 1 1 t 0=0
  lowRight : velocity ξ 2 1 t 0=0
  north : velocity ξ 0 1 t 1=0
  highLeft : velocity ξ 3 1 t 1=0
  highRight : velocity ξ 4 1 t 1=0
  hangLow : velocity ξ 0 0 1 (t/2)=velocity ξ 1 0 0 t
  hangHigh : velocity ξ 0 0 1 ((1+t)/2)=velocity ξ 3 0 0 t
  verticalLow : velocity ξ 1 0 1 t=velocity ξ 2 0 0 t
  verticalHigh : velocity ξ 3 0 1 t=velocity ξ 4 0 0 t
  horizontalLeft : velocity ξ 1 1 t 1=velocity ξ 3 1 t 0
  horizontalRight : velocity ξ 2 1 t 1=velocity ξ 4 1 t 0

theorem native_normals {k : ℕ} {ξ : Input k} (hξ : ξ ∈ nativeKernel five k) (t : ℝ) : Normals ξ t := by
  have z (i : Fin 15) := segPoly_eq_zero_of_native k ξ hξ i t
  refine ⟨(west_face k ξ 0 (by decide) t).symm.trans (z 6),
    (east_face k ξ 3 (by decide) t).symm.trans (z 7),(east_face k ξ 4 (by decide) t).symm.trans (z 8),
    (south_face k ξ 0 (by decide) t).symm.trans (z 9),(south_face k ξ 1 (by decide) t).symm.trans (z 10),
    (south_face k ξ 3 (by decide) t).symm.trans (z 11),(north_face k ξ 0 (by decide) t).symm.trans (z 12),
    (north_face k ξ 2 (by decide) t).symm.trans (z 13),(north_face k ξ 4 (by decide) t).symm.trans (z 14),
    ?_,?_,?_,?_,?_,?_⟩
  · change fieldPoly k ξ 0 0 1 (t/2)=fieldPoly k ξ 1 0 0 t
    simpa only [Nat.cast_zero,zero_add] using
      sub_eq_zero.mp ((vface_tie k ξ 0 1 (by decide) (by decide) t).symm.trans (z 0))
  · change fieldPoly k ξ 0 0 1 ((1+t)/2)=fieldPoly k ξ 2 0 0 t
    simpa only [Nat.cast_one] using sub_eq_zero.mp ((vface_tie k ξ 1 2 (by decide) (by decide) t).symm.trans (z 1))
  · exact sub_eq_zero.mp ((vface_none k ξ 1 3 (by decide) (by decide) (by decide) t).symm.trans (z 2))
  · exact sub_eq_zero.mp ((vface_none k ξ 2 4 (by decide) (by decide) (by decide) t).symm.trans (z 3))
  · exact sub_eq_zero.mp ((hface k ξ 1 2 (by decide) (by decide) (by decide) t).symm.trans (z 4))
  · exact sub_eq_zero.mp ((hface k ξ 3 4 (by decide) (by decide) (by decide) t).symm.trans (z 5))

def base {k : ℕ} (ξ : Input k) : Fin 5 → ℝ[X] :=
  ![0,0,0,stripPrimitive ξ 1 1,stripPrimitive ξ 2 1]

def potential {k : ℕ} (ξ : Input k) (c : Fin 5) (s t : ℝ) :=
  (base ξ c).eval s+(stripPrimitive ξ c t).eval s

theorem base_caps {k : ℕ} (ξ : Input k) (c : Fin 5) : base ξ c ∈ degreeLE ℝ (k+1) := by
  fin_cases c <;> first | exact zero_mem _ | exact strip_caps ξ 1 1 | exact strip_caps ξ 2 1

theorem side_table : (side : Fin 5 → ℝ) = ![1,1/2,1/2,1/2,1/2] := by
  funext c
  fin_cases c <;> rfl

theorem potential_y {k : ℕ} {ξ : Input k} (hξ : ξ ∈ nativeKernel five k) (c : Fin 5) (s t : ℝ) :
    HasDerivAt (potential ξ c s) (side c*velocity ξ c 0 s t) t :=
  (strip_y hξ c s t).const_add ((base ξ c).eval s)

theorem potential_x {k : ℕ} {ξ : Input k} (hξ : ξ ∈ nativeKernel five k) (c : Fin 5) (s t : ℝ) :
    HasDerivAt (fun x => potential ξ c x t) (-side c*velocity ξ c 1 s t) s := by
  have norm := native_normals hξ s
  have hb : (base ξ c).derivative.eval s= -side c*velocity ξ c 1 s 0 := by
    fin_cases c
    · simp [base,norm.south]
    · simp [base,norm.lowLeft]
    · simp [base,norm.lowRight]
    · simp [base,strip_x hξ,side_table,norm.lowLeft,norm.horizontalLeft]
    · simp [base,strip_x hξ,side_table,norm.lowRight,norm.horizontalRight]
  have hd := ((base ξ c).hasDerivAt s).add ((stripPrimitive ξ c t).hasDerivAt s)
  change HasDerivAt (fun x => potential ξ c x t) _ s at hd
  rw [hb,strip_x hξ] at hd
  convert hd using 1
  ring

theorem bottom_values {k : ℕ} (ξ : Input k) (s : ℝ) :
    potential ξ 0 s 0=0 ∧ potential ξ 1 s 0=0 ∧ potential ξ 2 s 0=0 ∧
    potential ξ 1 s 1=potential ξ 3 s 0 ∧ potential ξ 2 s 1=potential ξ 4 s 0 := by
  simp [potential,base,strip_zero]

private theorem zero_line {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (h₀ : f 0=0) (t : ℝ) : f t=0 :=
  (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0).trans h₀

private theorem equal_line {f g a b : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (a t) t)
    (hg : ∀ t, HasDerivAt g (b t) t) (he : ∀ t, a t=b t) (h₀ : f 0=g 0) (t : ℝ) : f t=g t := by
  apply sub_eq_zero.mp
  apply zero_line (f := fun u => f u-g u) _ (sub_eq_zero.mpr h₀)
  intro t
  simpa only [he t,sub_self] using (hf t).fun_sub (hg t)

def localState {k : ℕ} (ξ : Input k) (c : Fin 5) : State :=
  singleTensor c (base ξ c) 1+
    ∑ b ∈ range (k+1), (side c/((b:ℝ)+1)) • singleTensor c (row ξ c 0 b) (X^(b+1))

def state {k : ℕ} (ξ : Input k) : State := ∑ c, localState ξ c

theorem view_localState {k : ℕ} (ξ : Input k) (c d : Fin 5) (s t : ℝ) :
    view (localState ξ c) d s t=if d=c then potential ξ c s t else 0 := by
  by_cases hd : d=c
  · subst d
    simp only [localState,map_add,map_sum,map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
      view_singleTensor,if_true,eval_one,mul_one,eval_pow,eval_X,smul_eq_mul,potential,stripPrimitive,
      eval_finsetSum,eval_smul]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  · simp [localState,view_singleTensor,hd]

theorem view_state {k : ℕ} (ξ : Input k) (c : Fin 5) (s t : ℝ) : view (state ξ) c s t=potential ξ c s t := by
  simp [state,view_localState]

theorem state_caps {k : ℕ} (ξ : Input k) : state ξ ∈ capped (k+1) := by
  refine Submodule.sum_mem _ fun c _ => add_mem (single_mem _ (base_caps ξ c) (mem_degreeLE.mpr (by rw [degree_one]; exact_mod_cast Nat.zero_le (k+1)))) ?_
  refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (single_mem _ (row_caps ξ c 0 b) ?_)
  apply mem_degreeLE.mpr
  rw [degree_X_pow]
  exact_mod_cast (show b+1≤k+1 by have := mem_range.mp hb; omega)

theorem state_glued {k : ℕ} {ξ : Input k} (hξ : ξ ∈ nativeKernel five k) : state ξ ∈ Reflection.Glued := by
  let P := potential ξ
  have bot := bottom_values ξ
  have yz := potential_y hξ
  have xz := potential_x hξ
  have nrm := native_normals hξ
  have west (t : ℝ) : P 0 0 t=0 := zero_line (f := P 0 0) (fun y => by simpa only [(nrm y).west,mul_zero]
    using (yz 0 0 y)) (bot 0).1 t
  have eastLow (t : ℝ) : P 2 1 t=0 := zero_line (f := P 2 1) (fun y => by simpa only [(nrm y).lowEast,mul_zero]
    using (yz 2 1 y)) (bot 1).2.2.1 t
  have eastHigh (t : ℝ) : P 4 1 t=0 := zero_line (f := P 4 1) (fun y => by simpa only [(nrm y).highEast,mul_zero]
    using (yz 4 1 y)) ((bot 1).2.2.2.2.symm.trans (eastLow 1)) t
  have top (s : ℝ) : P 0 s 1=0 := zero_line (f := fun s => P 0 s 1) (fun x => by simpa only [(nrm x).north,mul_zero]
    using (xz 0 x 1)) (west 1) s
  have low (t : ℝ) : P 1 1 t=P 2 0 t :=
    equal_line (yz 1 1) (yz 2 0) (fun y => by rw [(nrm y).verticalLow]; rfl)
      ((bot 1).2.1.trans (bot 0).2.2.1.symm) t
  have high (t : ℝ) : P 3 1 t=P 4 0 t :=
    equal_line (yz 3 1) (yz 4 0) (fun y => by rw [(nrm y).verticalHigh]; rfl)
      ((bot 1).2.2.2.1.symm.trans ((low 1).trans (bot 0).2.2.2.2)) t
  have hangLow (t : ℝ) : P 0 1 (t/2)=P 1 0 t := by
    apply equal_line (f := fun y => P 0 1 (y/2)) (g := P 1 0)
      (fun y => by
        have hy := (yz 0 1 (y/2)).comp y ((hasDerivAt_id y).div_const 2)
        exact hy) (yz 1 0)
    · intro y
      simp [(nrm y).hangLow,side_table]
      ring
    · simpa only [zero_div] using (bot 1).1.trans (bot 0).2.1.symm
  have hangHigh (t : ℝ) : P 0 1 ((1+t)/2)=P 3 0 t := by
    apply equal_line (f := fun y => P 0 1 ((1+y)/2)) (g := P 3 0)
      (fun y => by
        have hy := (yz 0 1 ((1+y)/2)).comp y (((hasDerivAt_id y).const_add 1).div_const 2)
        exact hy) (yz 3 0)
    · intro y
      simp [(nrm y).hangHigh,side_table]
      ring
    · simpa only [add_zero] using (hangLow 1).trans (bot 0).2.2.2.1
  have topLeft (s : ℝ) : P 3 s 1=0 := zero_line (f := fun s => P 3 s 1) (fun x => by simpa only [(nrm x).highLeft,mul_zero]
    using (xz 3 x 1)) ((hangHigh 1).symm.trans (by simpa using top 1)) s
  have topRight (s : ℝ) : P 4 s 1=0 := zero_line (f := fun s => P 4 s 1) (fun x => by simpa only [(nrm x).highRight,mul_zero]
    using (xz 4 x 1)) ((high 1).symm.trans (topLeft 1)) s
  apply (glued_iff _).2
  intro t _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [view_state]
  · exact west t
  · exact (bot t).1
  · exact top t
  · exact (bot t).2.1
  · exact (bot t).2.2.1
  · exact eastLow t
  · exact eastHigh t
  · exact topRight t
  · exact topLeft t
  · exact hangLow t
  · exact hangHigh t
  · exact low t
  · exact (bot t).2.2.2.2
  · exact (high t).symm
  · exact (bot t).2.2.2.1

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage
