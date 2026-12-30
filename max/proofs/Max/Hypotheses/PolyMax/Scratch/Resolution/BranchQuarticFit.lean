import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticAmplitude
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticLeak

/-! # Transferring a large physical third derivative to nine axial tests

Select the plane before choosing any sample. The smallness of the
lower-order derivatives then controls the cubic residual, with room
for both the reciprocal peak and the omitted axial terms.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticFit

open Electrostatics SplitScale BranchSpectrum HeightMomentFrame
open BranchQuarticOrder BranchQuarticNormal BranchQuarticPlane BranchQuarticLeak
open BranchFlatMoment BranchSectionRank

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x : Space} {ι : Type} [Fintype ι] {v w : ι → Space} {r : ℝ}

theorem adapt (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (high : Large p q x K) :
    ∃ (U : Frame) (r : ℝ), |r| ≤ 2^(K+7) ∧
      Aligned (directions (U ∘ p) (U x)) (r • weights (U ∘ p) q (U x)) := by
  obtain ⟨U,r,pay,h⟩ := adapted (unit off) (BranchQuarticAmplitude.large live off high)
  exact ⟨U,r,pay,by rwa [directions_eq,weights_eq]⟩

theorem rotate (U : Frame) (off : ∀ i, x ≠ p i)
    (low : ¬ BranchBinarySlice.Large p q x K) :
    ¬ BranchBinarySlice.Large (U ∘ p) q (U x) K := by
  intro yes
  have no := BranchBinaryFrame.large (p := U ∘ p) U.symm
    (fun i => U.injective.ne (off i)) yes
  have eq : U.symm ∘ U ∘ p = p := funext fun _ => U.symm_apply_apply _
  apply low
  rwa [eq,U.symm_apply_apply] at no

theorem reduce (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (flat : Flat p q x (3*K+121)) (low : ¬ BranchBinarySlice.Large p q x (2*K+74))
    (pay : |r| ≤ 2^(K+7)) (h : Aligned (directions p x) (r • weights p q x))
    (link : Linked v w) (box : UnitBox w)
    (all : ∀ i, field p q (x + reach p x (K+29) • v i) = 0) : Reduced w 3 := by
  apply BranchQuarticRank.reduced
    (BranchQuarticLeak.fit h link ?_)
  intro a
  have raw := zeros (link.compression.box box) live root flat low all a
  refine ((raw.scale r).mono ?_).congr fun i => (component root.1 q r a (v i)).symm
  apply le_trans (mul_le_mul_of_nonneg_right pay (by positivity))
  rw [show K+23=K+7+16 by omega,pow_add _ (K+7) 16]
  field_simp
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticFit
