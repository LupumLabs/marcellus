import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryFrame

/-! # Choosing an extremal axis of a physical harmonic cubic

The cubic P(v) is the contraction of the normalized Taylor tensor
with three copies of v. Maximization uses the actual real unit sphere.
The same frame works for every displacement, and the maximum controls
all third-order contractions by polarization.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicCubic

open Electrostatics Conditioned SplitScale BranchBinarySlice NormedSpace
open HeightMomentFrame Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x : Space} {A : ℝ}

def cubic (p : Fin n → Space) (q : Fin n → ℝ) (x v : Space) :=
  ⟪v,normalized p q x v v⟫

theorem continuity (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    Continuous (cubic p q x) := by
  unfold cubic
  exact continuous_id.inner (((normalized p q x).continuous).clm_apply continuous_id)

theorem unit (i : Fin 3) : ‖basis i‖ = 1 := by simp [basis]

theorem scale (p : Fin n → Space) (q : Fin n → ℝ) (x v : Space) (t : ℝ) :
    cubic p q x (t • v) = t^3 * cubic p q x v := by
  simp only [cubic,map_smul,smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

theorem rotate (U : Frame) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v w : Space) :
    normalized (U ∘ p) q (U x) (U v) (U w) = U (normalized p q x v w) := by
  simp only [normalized,smul_apply,slope_eq,gap_eq,BranchBinaryFrame.conjugate U off,map_smul]

theorem move (U : Frame) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v : Space) :
    cubic (U ∘ p) q (U x) (U v) = cubic p q x v := by
  rw [cubic,cubic,rotate U off,U.inner_map_map]

theorem symmetric (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v w : Space) :
    normalized p q x w v = normalized p q x v w := by
  simp only [normalized,smul_apply,BranchCuspQuartic.symmetric off q v w]

theorem exchange (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v w : Space) :
    ⟪v,normalized p q x v w⟫ = ⟪w,normalized p q x v v⟫ := by
  simp only [normalized,smul_apply,real_inner_smul_right,BranchCuspQuartic.exchange off q v w]

theorem line (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v w : Space) (t : ℝ) :
    cubic p q x (v + t • w) = cubic p q x v + 3 * t * ⟪w,normalized p q x v v⟫ +
      3 * t^2 * ⟪v,normalized p q x w w⟫ + t^3 * cubic p q x w := by
  simp only [cubic,map_add,map_smul,add_apply,smul_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  have a := exchange off q v w
  have b := exchange off q w v
  rw [symmetric off q v w] at b ⊢
  rw [a,b]
  ring

/-- Maximal positive value aligned with coordinate 1. The zero case is allowed. -/
structure Top (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (A : ℝ) : Prop where
  nn : 0 ≤ A
  value : cubic p q x (basis 1) = A
  bound : ∀ z, |cubic p q x z| ≤ A * ‖z‖^3

theorem Top.transport (top : Top p q x A) (off : ∀ i, x ≠ p i)
    (U : Frame) (fix : U (basis 1) = basis 1) : Top (U ∘ p) q (U x) A := by
  refine ⟨top.nn,?_,?_⟩
  · rw [← fix,move U off,top.value]
  intro z
  obtain ⟨v,rfl⟩ := U.surjective z
  rw [move U off,U.norm_map]
  exact top.bound v

theorem maximum (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ∃ (U : Frame) (A : ℝ), Top (U ∘ p) q (U x) A := by
  have ne : (sphere (0:Space) 1).Nonempty := ⟨basis 1,by rw [mem_sphere,dist_zero_right,unit]⟩
  obtain ⟨e,mem,best⟩ := (isCompact_sphere _ _).exists_isMaxOn ne
    (continuity p q x).continuousOn
  rw [mem_sphere,dist_zero_right] at mem
  have test (v : Space) (one : ‖v‖ = 1) :
      |cubic p q x v| ≤ cubic p q x e := by
    apply abs_le.mpr
    constructor
    · have neg : cubic p q x (-v) ≤ cubic p q x e :=
        best (show -v ∈ sphere (0:Space) 1 by rw [mem_sphere,dist_zero_right,norm_neg,one])
      rw [← neg_one_smul ℝ v,scale] at neg
      linarith
    exact best (show v ∈ sphere (0:Space) 1 by rw [mem_sphere,dist_zero_right,one])
  let U := Submodule.reflection (ℝ ∙ (e-basis 1))ᗮ
  have hit : U e = basis 1 := Submodule.reflection_sub (mem.trans (unit 1).symm)
  refine ⟨U,cubic p q x e,⟨(abs_nonneg _).trans (test e mem),?_,?_⟩⟩
  · rw [← hit,move U off]
  intro z
  obtain ⟨v,rfl⟩ := U.surjective z
  rw [move U off,U.norm_map]
  by_cases zero : v = 0
  · simp [zero,cubic]
  have h := mul_le_mul_of_nonneg_right (test _ (norm_normalize zero)) (pow_nonneg (norm_nonneg v) 3)
  rwa [← abs_of_nonneg (pow_nonneg (norm_nonneg v) 3),← abs_mul,mul_comm,← scale,
    norm_smul_normalize,abs_of_nonneg (pow_nonneg (norm_nonneg v) 3)] at h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicCubic
