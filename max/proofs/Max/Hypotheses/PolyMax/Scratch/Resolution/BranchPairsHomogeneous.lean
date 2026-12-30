import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSource

/-! # Homogeneous normalization of both small arguments

Factoring an arbitrary common scale is legitimate even at scale zero.
The top packet alone survives when the first normalized argument
and the unscaled second argument both vanish.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsHomogeneous

open BranchPairsMoments BranchPairsPacket BranchPairsSource
open Filter Topology Finset
open scoped ContDiff

set_option autoImplicit false
noncomputable section

theorem joint (m : ℕ) :
    ∃ G : (ℝ × ℝ) × ℝ → ℝ,
      (∀ a b, ContDiffAt ℝ ω G ((a,b),0)) ∧ (∀ b, G ((0,b),0) = b^m) ∧
      ∀ᶠ u in 𝓝 (0:ℝ), ∀ s a b : ℝ, u = s*b → value m (s*a) u = s^m * G ((a,b),u) := by
  obtain ⟨g,ok,hg⟩ := BranchPairsPacket.joint m
  let G := fun x : (ℝ × ℝ) × ℝ => ∑ j : Idx m,
    (BranchPairsTarget.target m).coeff j * x.1.1^(m-j.val) * x.1.2^j.val * g j x.2
  refine ⟨G,fun a b => ?_,fun b => ?_,?_⟩
  · apply ContDiffAt.sum
    intro j _
    exact ContDiffAt.mul (by fun_prop)
      ((ok j).1.comp (f := Prod.snd) ((a,b),0) contDiffAt_snd)
  · unfold G
    rw [sum_eq_single_of_mem (Fin.last m) (mem_univ _)]
    · simp [BranchPairsTarget.top,(ok _).2]
    intro j _ ne
    have lt : j.val < m := by
      have h := j.isLt
      have nz : j.val ≠ m := fun eq => ne (Fin.ext eq)
      omega
    simp [Nat.sub_ne_zero_of_lt lt]
  filter_upwards [hg] with u hu s a b eq
  rw [decompose]
  unfold G
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have pow : s^(m-j.val)*s^j.val = s^m := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
  rw [hu,mul_pow]
  nth_rw 1 [eq]
  rw [mul_pow]
  linear_combination (BranchPairsTarget.target m).coeff j * a^(m-j.val)*b^j.val*g j u * pow

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsHomogeneous
