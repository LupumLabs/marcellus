import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicCubic

/-! # Stationarity and bounds at the extremal axis

The two tangent entries T₀₁₁ and T₂₁₁ vanish. Polarization at four
points of norm at most three bounds every tensor coefficient by five
times the maximum on the unit sphere.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPeak

open Electrostatics BranchBinarySlice BranchFlatDualPhysical BranchFlatDualMatrix
open BranchHarmonicCubic

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x : Space} {A : ℝ}

theorem basis_inner (v : Space) (i : Axis) : ⟪basis i,v⟫ = v i := by
  rw [basis,EuclideanSpace.inner_single_left,conj_trivial,one_mul]

theorem orthogonal {i j : Axis} (ne : i ≠ j) : ⟪basis i,basis j⟫ = 0 := by
  rw [basis_inner]
  simp [basis,ne]

theorem index (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (a k l : Axis) :
    ⟪basis a,normalized p q x (basis k) (basis l)⟫ = tensor p q x a k l := by
  rw [basis_inner,entry off]

theorem stationary (off : ∀ i, x ≠ p i) (top : Top p q x A) (w : Space) (one : ‖w‖ = 1)
    (perp : ⟪basis 1,w⟫ = 0) : ⟪w,normalized p q x (basis 1) (basis 1)⟫ = 0 := by
  let e := basis 1
  let B := ⟪w,normalized p q x e e⟫
  let D := ⟪e,normalized p q x w w⟫
  let F (t : ℝ) := A + 3*t*B + 3*t^2*D + t^3*cubic p q x w - A*(1+t^2)^2
  have mx : IsLocalMax F 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have sq : ‖e + t • w‖^2 = 1 + t^2 := by
      rw [norm_add_sq_real,real_inner_smul_right,perp,unit,norm_smul,one,mul_one,
        Real.norm_eq_abs,sq_abs]
      ring
    have large : 1 ≤ ‖e+t • w‖ := by nlinarith [norm_nonneg (e+t • w)]
    have high : cubic p q x (e+t • w) ≤ A*(1+t^2)^2 := by
      refine (le_abs_self _).trans ((top.bound _).trans ?_)
      rw [← sq,← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ large (by decide)) top.nn
    rw [line off,show cubic p q x e = A from top.value] at high
    change F t ≤ F 0
    unfold F B D
    linarith only [high]
  have d : HasDerivAt F (3*B) 0 := by
    have id := hasDerivAt_id' (0:ℝ)
    have a := ((id.const_mul 3).mul_const B).const_add A
    have b := (((id.fun_pow 2).const_mul 3).mul_const D)
    have c := (id.fun_pow 3).mul_const (cubic p q x w)
    have r := (((id.fun_pow 2).const_add 1).fun_pow 2).const_mul A
    simpa [F] using! (((a.fun_add b).fun_add c).fun_sub r)
  exact (mul_eq_zero.mp (mx.hasDerivAt_eq_zero d)).resolve_left (by norm_num)

theorem tangent (off : ∀ i, x ≠ p i) (top : Top p q x A)
    (a : Axis) (other : a ≠ 1) : tensor p q x a 1 1 = 0 := by
  rw [← index off]
  exact stationary off top _ (unit a) (orthogonal other.symm)

private theorem polar (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (u v w : Space) :
    cubic p q x (v+w+u) - cubic p q x (v+w-u) -
      (cubic p q x (v-w+u) - cubic p q x (v-w-u)) = 24 * ⟪u,normalized p q x v w⟫ := by
  have pair (y : Space) : cubic p q x (y+u) - cubic p q x (y-u) =
      6*⟪u,normalized p q x y y⟫ + 2*cubic p q x u := by
    have f := line off q y u 1
    have g := line off q y u (-1)
    rw [one_smul] at f
    rw [neg_one_smul,← sub_eq_add_neg] at g
    linarith only [f,g]
  rw [pair,pair]
  simp only [map_add,map_sub,add_apply,sub_apply,inner_add_right,inner_sub_right,
    symmetric off q v w]
  ring

theorem bound (off : ∀ i, x ≠ p i) (top : Top p q x A) (a k l : Axis) :
    |tensor p q x a k l| ≤ 5*A := by
  have high (v : Space) (small : ‖v‖ ≤ 3) : |cubic p q x v| ≤ 27 * A :=
    (top.bound v).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) small _) top.nn).trans_eq (by ring))
  have left : ‖basis k+basis l‖ ≤ 2 := (norm_add_le ..).trans_eq (by rw [unit,unit]; norm_num)
  have right : ‖basis k-basis l‖ ≤ 2 := (norm_sub_le ..).trans_eq (by rw [unit,unit]; norm_num)
  have pair (z) (lo : ‖z‖ ≤ 2) :
      |cubic p q x (z+basis a) - cubic p q x (z-basis a)| ≤ 27*A + 27*A :=
    (abs_sub _ _).trans (add_le_add
      (high _ ((norm_add_le ..).trans (by rw [unit]; linarith)))
      (high _ ((norm_sub_le ..).trans (by rw [unit]; linarith))))
  have h := (abs_sub _ _).trans (add_le_add (pair _ left) (pair _ right))
  rw [polar off,index off,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 24)] at h
  linarith [top.nn]

theorem amplitude (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (top : Top p q x A) (large : Large p q x K) : 1 ≤ 2^(K+10)*A := by
  have lo := (large_iff live off).mp large
  have high := op_bound off (q := q) (ε := 5*A) (fun a j => bound off top a 0 j)
  unfold BranchBinaryTensor.size at high
  have le : ‖normalized p q x‖ ≤ 270*A := by
    linarith only [high,bound off top 1 1 1,bound off top 1 1 2]
  have h := lo.trans (mul_le_mul_of_nonneg_left le (by positivity))
  rw [pow_succ] at h
  rw [pow_add]
  linarith only [h]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPeak
