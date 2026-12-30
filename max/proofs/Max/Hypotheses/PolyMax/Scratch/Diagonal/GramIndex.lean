import Max.Hypotheses.PolyMax.Scratch.Diagonal.GramSign

/-! # Pulling strict sign subspaces through a common Gram factor

The matrix on the larger physical sample may be singular. Strict
definiteness after the pullback ensures injectivity on the tested
coefficient space and gives a subspace of the required dimension.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.GramIndex

open Finset InertiaIndex
set_option autoImplicit false
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
  {A : J → I → ℝ} {K : I → I → ℝ} {M : J → J → ℝ}

def combine (A : J → I → ℝ) := (Matrix.of fun a i => A i a).mulVecLin

private theorem exchange (f : J → J → I → I → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  have e : (∑ x : J × J, ∑ y : I × I, f x.1 x.2 y.1 y.2) =
      ∑ y : I × I, ∑ x : J × J, f x.1 x.2 y.1 y.2 := sum_comm
  simpa only [Fintype.sum_prod_type] using e

theorem form_eq (eq : ∀ i j, M i j = ∑ a, ∑ b, A i a * A j b * K a b)
    (v : J → ℝ) : form M v = form K (combine A v) := by
  simp only [form,eq,combine,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    Matrix.of_apply,sum_mul,mul_sum]
  rw [exchange]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem scale (M : J → J → ℝ) (s : ℝ) (v : J → ℝ) :
    form (fun i j => s * M i j) v = s * form M v := by
  simp only [form,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem lift (eq : ∀ i j, M i j = ∑ a, ∑ b, A i a * A j b * K a b)
    {s c : ℝ} (hc : 0 < c) (test : GramSign.Strong (fun i j => s * (c * M i j))) :
    AtLeast (Fintype.card J) K s := by
  have strict (v : J → ℝ) (nz : v ≠ 0) : 0 < s * form K (combine A v) := by
    have h := GramSign.strict test v nz
    rw [scale,scale,form_eq eq,mul_left_comm] at h
    exact pos_of_mul_pos_right h hc.le
  have inj : Function.Injective (combine A) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra nz
    have h := strict v nz
    rw [LinearMap.mem_ker] at hv
    simp [hv,form] at h
  refine ⟨(combine A).range,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi]
  rintro _ ⟨v,rfl⟩ nz
  exact strict v fun h => nz (by rw [h,map_zero])

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.GramIndex
