import Mhd.Kyp.Hall.Locality.Green

/-! Four inverse solves on the balanced fields of one cycle. -/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle

variable {m : ℕ} [NeZero (2*m)]

def channel (x : State m) (k : Fin 4) : Field m := fun i => x (k,i)

/-- Physical offset at unit gain, before division by the rate. -/
def response (Z : Field m →ₗ[ℝ] Field m) (x : State m) : State m :=
  let u := channel x
  let y (k : Fin 4) := Z (u k)
  fun (k,i) => ![
    C (y 1) i / 2 + y 2 i,
    y 3 i - u 3 i / 2 - C (y 0) i / 2,
    y 0 i - C (y 3) i / 2,
    y 1 i - u 1 i / 2 + C (y 2) i / 2] k

def energy (x : State m) (k : Fin 4) : ℝ := channel x k ⬝ᵥ channel x k

omit [NeZero (2*m)] in
theorem balanced_channel {x : State m} (hx : Live x) (k : Fin 4) : Balanced (channel x k) := by
  intro p
  have h := hx (k,p)
  rw [dotProduct,Fintype.sum_prod_type, Finset.sum_comm] at h
  simp only [mask,block,Prod.mk.injEq,ite_mul,one_mul,zero_mul] at h
  simpa [channel,ite_and,Finset.sum_ite_eq'] using h

def liveSpace (m : ℕ) : Submodule ℝ (State m) where
  carrier := {x | Live x}
  zero_mem' := by intro b; simp
  add_mem' := by
    intro x y hx hy b
    rw [dotProduct_add,hx b,hy b,add_zero]
  smul_mem' := by
    intro a x hx b
    rw [dotProduct_smul,hx b,smul_zero]

omit [NeZero (2*m)] in
theorem live_of_channels {x : State m} (h : ∀ k, Balanced (channel x k)) : Live x := by
  rintro ⟨k,p⟩
  rw [dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simpa [mask,block,ite_mul,ite_and,channel] using h k p

omit [NeZero (2*m)] in
theorem dot_channels (x y : State m) :
    x ⬝ᵥ y = channel x 0 ⬝ᵥ channel y 0 + channel x 1 ⬝ᵥ channel y 1 +
      channel x 2 ⬝ᵥ channel y 2 + channel x 3 ⬝ᵥ channel y 3 := by
  rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
  rfl

theorem response_channels (Z : Field m →ₗ[ℝ] Field m) (x : State m) :
    let u := channel x
    let y (k : Fin 4) := Z (u k)
    channel (response Z x) 0 = (1/2:ℝ) • C (y 1) + y 2 ∧
    channel (response Z x) 1 = y 3 - (1/2:ℝ) • u 3 - (1/2:ℝ) • C (y 0) ∧
    channel (response Z x) 2 = y 0 - (1/2:ℝ) • C (y 3) ∧
    channel (response Z x) 3 = y 1 - (1/2:ℝ) • u 1 + (1/2:ℝ) • C (y 2) := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> simp [channel,response,Matrix.cons_val] <;> ring

end
end Mhd.Kyp.Hall.Model.Cycle
