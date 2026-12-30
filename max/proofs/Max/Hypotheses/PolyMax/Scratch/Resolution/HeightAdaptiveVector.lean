import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveLine
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveComponent

/-! # A vector Taylor bound from the first n scalar orders

At w = 2nt/g ≤ 1 the kth vector coefficient along any real unit axis
costs at most 8(k+1)w^(k+1−n) times a uniform bound on the first n
axial coefficients. Convergence holds on the full ball 8t ≤ g, in
particular whenever w ≤ 1/4. Both assertions allow coincidence and
cancellation of arbitrary signed source labels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveVector

open Electrostatics Angular HeightAdaptiveLine HeightAdaptiveDecay SplitScale Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x b e : Space} {t s M : ℝ}

def vector (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (t : ℝ) (k : ℕ) (e : Space) :=
  (t^k / (k.factorial:ℝ)) • iteratedDeriv k (fun r : ℝ => field p q (x+r • e)) 0

theorem component (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (b : Space) (F : Frame)
    (t : ℝ) (k : ℕ) :
    ⟪b,vector p q x t k F.u⟫ = coeff p q x b t F k := by
  let f := fun r : ℝ => field p q (x+r • F.u)
  have off0 : ∀ i, x+(0:ℝ) • F.u ≠ p i := by simpa using off
  have line0 : ContDiffAt ℝ k (fun r : ℝ => x+r • F.u) 0 := by fun_prop
  have smooth := (analyticAt_field off0 q).contDiffAt.comp (f := fun r : ℝ => x+r • F.u) 0 line0
  change ContDiffAt ℝ k f 0 at smooth
  have eq : line p q x b F = (innerSL ℝ b) ∘ f := rfl
  rw [vector,real_inner_smul_right,derivative off,eq,iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_eq_iteratedFDeriv,(innerSL ℝ b).iteratedFDeriv_comp_left smooth le_rfl]
  rfl

theorem scalar (off : ∀ i, x ≠ p i) (one : ‖b‖ = 1) (tp : 0 < t) (mp : 0 ≤ M)
    (h : Initial p q x t M) (room : 2*n*t ≤ gap p x) (k : ℕ) (unit : ‖e‖ = 1) :
    |⟪b,vector p q x t k e⟫| ≤ 8*((k:ℝ)+1)*(2*n*t/gap p x)^(k+1-n)*M := by
  obtain ⟨F,rfl⟩ := Frame.through unit
  rw [component off,coeff]
  apply (Complex.abs_re_le_norm _).trans
  rw [Data.radial]
  apply norm_mean_le
  intro ζ hζ
  let z := F.null ζ hζ
  change ‖(data p q x b t).moment k z.coord‖ ≤ _
  rw [moment_eq off]
  exact HeightAdaptiveComponent.adapted (z := z) off one tp mp h room F.nu k

theorem adapted (off : ∀ i, x ≠ p i) (tp : 0 < t) (mp : 0 ≤ M)
    (h : Initial p q x t M) (room : 2*n*t ≤ gap p x) (k : ℕ) (unit : ‖e‖ = 1) :
    ‖vector p q x t k e‖ ≤ 8*((k:ℝ)+1)*(2*n*t/gap p x)^(k+1-n)*M := by
  let y := vector p q x t k e
  by_cases zero : y = 0
  · rw [show vector p q x t k e = 0 from zero,norm_zero]
    have := gap_pos off
    positivity
  have nz := norm_pos_iff.mpr zero
  have eq : ⟪NormedSpace.normalize y,y⟫ = ‖y‖ := by
    rw [NormedSpace.normalize,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ nz.ne']
  have bound := scalar off (NormedSpace.norm_normalize zero) tp mp h room k unit
  rw [show vector p q x t k e = y from rfl,eq,abs_of_pos nz] at bound
  exact bound

theorem series (off : ∀ i, x ≠ p i) (tp : 0 < t) (far : 8*t ≤ gap p x)
    (q : Fin n → ℝ) (unit : ‖e‖ = 1) (hs : |s| ≤ 1) :
    HasSum (fun k : ℕ => s^k • vector p q x t k e) (field p q (x+(s*t) • e)) := by
  obtain ⟨F,rfl⟩ := Frame.through unit
  have scalar_sum (j : Fin 3) :
      HasSum (fun k : ℕ => (s^k • vector p q x t k F.u) j) (field p q (x+(s*t) • F.u) j) := by
    have sum := expand tp (fun i => far.trans (nearest p x i)) hs q
      (EuclideanSpace.single j 1) F
    simp only [← component off,line,EuclideanSpace.inner_single_left,conj_trivial,one_mul] at sum
    exact sum
  have h : Filter.Tendsto (fun I : Finset ℕ =>
      (∑ k ∈ I, s^k • vector p q x t k F.u).ofLp) Filter.atTop
      (nhds (field p q (x+(s*t) • F.u)).ofLp) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [WithLp.ofLp_sum,Finset.sum_apply]
    exact scalar_sum j
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _).comp h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveVector
