import Navier.PoloidalCompleteWork.History

/-! Exact common tensor scales and temporal polynomial products. The decoders
use every coefficient of the actual fixed arrays. -/
namespace Navier.PoloidalCompleteWork.TensorScalars
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

abbrev Scales := free_surface.complete_work.poloidal.tensor.TensorScales
abbrev Profiles := free_surface.complete_work.poloidal.tensor.AccelerationProfiles
abbrev Tensor := free_surface.complete_work.poloidal.tensor.TensorPolynomial
abbrev ProfileArray := Array (Array Signed 5#usize) 3#usize

def affineValue (a : History.AffineArray) : Affine := fun t => (signedValue (arrayGet a t):ℝ)
def historyValue (a : History.HistoryArray) : Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients.AffineNumerators := fun i => affineValue (arrayGet a i)
def rateValue (a : Array Signed 4#usize) : Navier.Semantics.FreeSurfacePoloidalTriadAlgebra.Coeff :=
  fun i => (signedValue (arrayGet a i):ℝ)
def quadraticValue (a : Array Signed 3#usize) : Quadratic := fun t => (signedValue (arrayGet a t):ℝ)
def profileArrayValue (a : ProfileArray) : AccelerationProfile :=
  fun t n => (signedValue (arrayGet (arrayGet a t) n):ℝ)
def profilesValue (a : Profiles) (c : Fin 3) : AccelerationProfile :=
  profileArrayValue (arrayGet a.coefficients c)
def tensorValue (a : Tensor) : Polynomial :=
  fun t n => (signedValue (arrayGet (arrayGet a.coefficients t) n):ℝ)

structure ScalesMeaning (R Q : ℕ) (out : Scales) : Prop where
  denominator : natValue out.denominator=120*R*Q^2
  nonlinear : natValue out.nonlinear=R
  temporal : natValue out.temporal=Q^2
  viscous : natValue out.viscous=120*R*Q

theorem scales_spec (R Q : Natural) :
    free_surface.complete_work.poloidal.tensor.TensorScales.new R Q ⦃ reply =>
      ReplyMeaning (ScalesMeaning (natValue R) (natValue Q)) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.TensorScales.new
  refine Steps.try_spec _ _ _ _ (Kernel.product_spec _ _ .Tensor) (by intro e; rfl) ?_
  intro square hs
  refine Steps.try_spec _ _ _ _ (Kernel.product_spec _ _ .Tensor) (by intro e; rfl) ?_
  intro denominator hd
  refine Steps.try_spec _ _ _ _ (Kernel.times_spec _ _ .Tensor) (by intro e; rfl) ?_
  intro scaled hscaled
  dsimp only
  rw [Kernel.register_clone,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (Kernel.product_spec _ _ .Tensor) (by intro e; rfl) ?_
  intro viscous hv
  refine Steps.try_spec _ _ _ _ (Kernel.times_spec _ _ .Tensor) (by intro e; rfl) ?_
  intro last hl
  simp only [spec_ok,ReplyMeaning]
  constructor
  · change natValue scaled=120*natValue R*(natValue Q)^2
    rw [hscaled,hd,hs]
    norm_num
    ring
  · rfl
  · change natValue square=(natValue Q)^2
    rw [hs]
    ring
  · change natValue last=120*natValue R*natValue Q
    rw [hl,hv]
    norm_num
    ring

theorem linear_product_spec (a b : History.AffineArray) :
    free_surface.complete_work.poloidal.tensor.linear_product a b ⦃ reply =>
      ReplyMeaning (fun out => quadraticValue out=product (affineValue a) (affineValue b)) reply ⦄ := by
  have a0 := Input.array_index a 0#usize (by decide)
  have a1 := Input.array_index a 1#usize (by decide)
  have b0 := Input.array_index b 0#usize (by decide)
  have b1 := Input.array_index b 1#usize (by decide)
  unfold free_surface.complete_work.poloidal.tensor.linear_product
  simp only [a0,a1,b0,b1,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (Kernel.multiply_spec _ _ .Acceleration) (by intro e; rfl) ?_
  intro p0 hp0
  refine Steps.try_spec _ _ _ _ (Kernel.multiply_spec _ _ .Acceleration) (by intro e; rfl) ?_
  intro p01 hp01
  refine Steps.try_spec _ _ _ _ (Kernel.multiply_spec _ _ .Acceleration) (by intro e; rfl) ?_
  intro p10 hp10
  refine Steps.try_spec _ _ _ _ (Kernel.add_spec _ _ .Acceleration) (by intro e; rfl) ?_
  intro p1 hp1
  refine Steps.try_spec _ _ _ _ (Kernel.multiply_spec _ _ .Acceleration) (by intro e; rfl) ?_
  intro p2 hp2
  simp only [spec_ok,ReplyMeaning]
  funext t
  fin_cases t
  · change (signedValue p0:ℝ)=
      (signedValue (arrayGet a (0:Fin 2)):ℝ)*(signedValue (arrayGet b (0:Fin 2)):ℝ)
    have value := congrArg (fun z : ℤ => (z:ℝ)) hp0.2
    simpa [arrayGet] using value
  · change (signedValue p1:ℝ)=
      (signedValue (arrayGet a (0:Fin 2)):ℝ)*(signedValue (arrayGet b (1:Fin 2)):ℝ)+
      (signedValue (arrayGet a (1:Fin 2)):ℝ)*(signedValue (arrayGet b (0:Fin 2)):ℝ)
    rw [hp1.2,hp01.2,hp10.2]
    push_cast
    rfl
  · change (signedValue p2:ℝ)=
      (signedValue (arrayGet a (1:Fin 2)):ℝ)*(signedValue (arrayGet b (1:Fin 2)):ℝ)
    have value := congrArg (fun z : ℤ => (z:ℝ)) hp2.2
    simpa [arrayGet] using value

theorem scaled_product_spec (a b : History.AffineArray) (scales : Scales) :
    free_surface.complete_work.poloidal.tensor.scaled_product a b scales ⦃ reply =>
      ReplyMeaning (fun out => quadraticValue out=
        fun t => (natValue scales.nonlinear:ℝ)*product (affineValue a) (affineValue b) t) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.scaled_product
  refine Steps.try_spec _ _ _ _ (linear_product_spec _ _) (by intro e; rfl) ?_
  intro polynomial hp
  dsimp only
  rw [Input.array_index polynomial 0#usize (by decide),bind_tc_ok,←bind_assoc_eq]
  refine Steps.try_spec _ _ _ _ (Kernel.checked_scale_spec _ _ .Acceleration) (by intro e; rfl) ?_
  intro p0 hp0
  dsimp only
  rw [Input.array_index polynomial 1#usize (by decide),bind_tc_ok,←bind_assoc_eq]
  refine Steps.try_spec _ _ _ _ (Kernel.checked_scale_spec _ _ .Acceleration) (by intro e; rfl) ?_
  intro p1 hp1
  dsimp only
  rw [Input.array_index polynomial 2#usize (by decide),bind_tc_ok,←bind_assoc_eq]
  refine Steps.try_spec _ _ _ _ (Kernel.checked_scale_spec _ _ .Acceleration) (by intro e; rfl) ?_
  intro p2 hp2
  simp only [spec_ok,ReplyMeaning]
  funext t
  have meaning := congrFun hp t
  fin_cases t
  · change (signedValue p0:ℝ)=_
    rw [hp0.2]
    push_cast
    simpa [quadraticValue,arrayGet,mul_comm] using
      congrArg (fun x : ℝ => (natValue scales.nonlinear:ℝ)*x) meaning
  · change (signedValue p1:ℝ)=_
    rw [hp1.2]
    push_cast
    simpa [quadraticValue,arrayGet,mul_comm] using
      congrArg (fun x : ℝ => (natValue scales.nonlinear:ℝ)*x) meaning
  · change (signedValue p2:ℝ)=_
    rw [hp2.2]
    push_cast
    simpa [quadraticValue,arrayGet,mul_comm] using
      congrArg (fun x : ℝ => (natValue scales.nonlinear:ℝ)*x) meaning

end
end Navier.PoloidalCompleteWork.TensorScalars
