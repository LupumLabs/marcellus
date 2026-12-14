import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic

/-! # Uniform separation of the complex critical equations from a zero gap

Homogenizing includes the points at infinity. A vanishing gap makes the
imaginary part lie in the kernel of a real Gram matrix. After it vanishes,
strict interiority rules out every active coordinate.
-/

namespace Max.Hypotheses.Electrostatics.ProfileCritical

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def row (b : ι → V) (v : ι → ℂ) (i : ι) : ℂ :=
  ∑ j, (inner ℝ (b i) (b j) : ℂ) * v j

def gap (b : ι → V) (s : ℝ) (v : ι → ℂ) (i : ι) : ℂ :=
  (s : ℂ) - row b v i

/-- Squaring forgets signs. Only the forward implication from criticality
is needed for a finiteness result. -/
@[mk_iff system_iff]
structure System (b : ι → V) (A : ι → ℝ) (s : ℝ) (v : ι → ℂ) : Prop where
  quad : ∑ i, v i * row b v i = (s : ℂ) ^ 2
  ratio : ∀ i j, v i ^ 2 * gap b s v i ^ 5 * (A j : ℂ) ^ 2 =
    v j ^ 2 * gap b s v j ^ 5 * (A i : ℂ) ^ 2

theorem row_real (b : ι → V) (w : ι → ℝ) (i : ι) :
    row b (fun j => (w j : ℂ)) i = ↑(inner ℝ (b i) (∑ j, w j • b j)) := by
  simp [row, inner_sum, real_inner_smul_right, mul_comm]

theorem energy (b : ι → V) (w : ι → ℝ) :
    ∑ i, w i * inner ℝ (b i) (∑ j, w j • b j) = ‖∑ j, w j • b j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [real_inner_smul_left]

variable {b : ι → V} {A : ι → ℝ} {s : ℝ} {v : ι → ℂ}

theorem no_boundary (li : LinearIndependent ℝ b) (inside : ∀ i, ‖b i‖ < 1)
    (nz : ∀ i, A i ≠ 0) (sys : System b A s v) (hs : 0 ≤ s)
    (norm : s + ‖v‖ = 1) (j : ι) : gap b s v j ≠ 0 := by
  intro zero
  have active (i : ι) : v i = 0 ∨ row b v i = s := by
    have eq := sys.ratio i j
    simpa [zero, gap, nz j, sub_eq_zero, eq_comm (a := (s : ℂ))] using
      (show v i ^ 2 * gap b s v i ^ 5 * (A j : ℂ) ^ 2 = 0 by rw [eq, zero]; ring)
  let u (i : ι) := (v i).im
  have hu : ∑ i, u i • b i = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← energy]
    apply Finset.sum_eq_zero
    intro i _
    rcases active i with hi | hi
    · simp [u, hi]
    · apply mul_eq_zero_of_right
      simpa [row, Complex.im_sum, inner_sum, real_inner_smul_right, u, mul_comm] using
        congrArg Complex.im hi
  have im := Fintype.linearIndependent_iff.mp li u hu
  let w (i : ι) := (v i).re
  have real_v : v = fun i => (w i : ℂ) := by
    funext i
    exact Complex.ext rfl (im i)
  let x := ∑ i, w i • b i
  have hx : ‖x‖ = s := by
    have h := sys.quad
    rw [real_v] at h
    simp only [row_real, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_pow, Complex.ofReal_inj, energy] at h
    exact (sq_eq_sq₀ (norm_nonneg x) hs).mp h
  have hs' : 0 < s := by
    by_contra! h
    have x0 := norm_eq_zero.mp (hx.trans (le_antisymm h hs))
    have hw := Fintype.linearIndependent_iff.mp li w x0
    have v0 : v = 0 := by simp [real_v, hw, Pi.zero_def]
    simp [v0, le_antisymm h hs] at norm
  have he : inner ℝ (b j) x = s := by
    rw [gap, real_v, row_real, sub_eq_zero, Complex.ofReal_inj] at zero
    exact zero.symm
  have le := real_inner_le_norm (b j) x
  rw [he, hx] at le
  exact (not_lt_of_ge le) (by simpa using mul_lt_mul_of_pos_right (inside j) hs')

end
end Max.Hypotheses.Electrostatics.ProfileCritical
