import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.StrongLimit

/-! Weak profiles of approximate eigenvectors in a strongly convergent observation channel. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum

noncomputable section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} {l : Filter ι}

/-- Weak convergence tested against all fixed fields in the real Hilbert channel. -/
def WeakProfile (l : Filter ι) (v : ι → E) (p : E) : Prop :=
  ∀ f : E, Tendsto (fun j => inner ℝ f (v j)) l (𝓝 (inner ℝ f p))

/-- The entire eigenspace of each eigenvalue strictly below the cutoff is retained. -/
def lowModes (A : E →L[ℝ] E) (θ : ℝ) : Submodule ℝ E :=
  ⨆ b : {b : ℝ // b < θ}, Module.End.eigenspace A.toLinearMap b.val

/-- Cauchy-Schwarz permits strong motion of the test against a bounded weak profile. -/
theorem WeakProfile.moving_test {v f : ι → E} {p q : E} {C : ℝ}
    (hw : WeakProfile l v p) (hb : ∀ j, ‖v j‖ ≤ C) (hf : Tendsto f l (𝓝 q)) :
    Tendsto (fun j => inner ℝ (f j) (v j)) l (𝓝 (inner ℝ q p)) := by
  have hdiff : Tendsto (fun j => inner ℝ (f j - q) (v j)) l (𝓝 0) := by
    apply squeeze_zero_norm (a := fun j => ‖f j - q‖ * C)
    · intro j
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hb j) (norm_nonneg _))
    · simpa using (tendsto_sub_nhds_zero_iff.mpr hf).norm.mul_const C
  simpa only [inner_sub_left, sub_add_cancel, zero_add] using hdiff.add (hw q)

/-- Strong convergence on fixed tests and symmetry transport the full approximate
eigenvector equation to its weak profile. Symmetry of the limit follows in the proof. -/
theorem WeakProfile.eigen_eq [l.NeBot] {A : ι → E →L[ℝ] E} {T : E →L[ℝ] E}
    {v : ι → E} {p : E} {b : ι → ℝ} {d C : ℝ}
    (hw : WeakProfile l v p) (hb : ∀ j, ‖v j‖ ≤ C)
    (hsym : ∀ j, (A j).toLinearMap.IsSymmetric)
    (hstrong : ∀ f : E, Tendsto (fun j => A j f) l (𝓝 (T f)))
    (hd : Tendsto b l (𝓝 d)) (hr : Tendsto (fun j => A j (v j) - b j • v j) l (𝓝 0)) :
    T p = d • p := by
  apply ext_inner_left ℝ
  intro f
  have hsymT : inner ℝ (T f) p = inner ℝ f (T p) := by
    apply tendsto_nhds_unique ((hstrong f).inner tendsto_const_nhds)
    exact (tendsto_const_nhds.inner (hstrong p)).congr fun j => (hsym j f p).symm
  rw [← hsymT, real_inner_smul_right]
  apply tendsto_nhds_unique (hw.moving_test hb (hstrong f))
  have hz := (tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) hr
  have hval := hz.add (hd.mul (hw f))
  simp only [inner_zero_right, zero_add, inner_sub_right, real_inner_smul_right,
    sub_add_cancel] at hval
  exact hval.congr fun j => (hsym j f (v j)).symm

/-- A subthreshold weak profile vanishes if all low eigenvectors have strong representatives
asymptotically orthogonal to the moving fields. The recovered test may depend on the model vector. -/
theorem WeakProfile.eq_zero_of_low_recovery [l.NeBot]
    {A : ι → E →L[ℝ] E} {T : E →L[ℝ] E} {v : ι → E} {p : E} {b : ι → ℝ} {d θ C : ℝ}
    (hw : WeakProfile l v p) (hb : ∀ j, ‖v j‖ ≤ C)
    (hsym : ∀ j, (A j).toLinearMap.IsSymmetric)
    (hstrong : ∀ f : E, Tendsto (fun j => A j f) l (𝓝 (T f)))
    (hd : Tendsto b l (𝓝 d)) (hlt : d < θ)
    (hr : Tendsto (fun j => A j (v j) - b j • v j) l (𝓝 0))
    (hrec : ∀ f ∈ lowModes T θ, ∃ r : ι → E, Tendsto r l (𝓝 f) ∧
      Tendsto (fun j => inner ℝ (r j) (v j)) l (𝓝 0)) : p = 0 := by
  have heig := hw.eigen_eq hb hsym hstrong hd hr
  have hmem : p ∈ lowModes T θ :=
    (le_iSup (fun b : {b : ℝ // b < θ} => Module.End.eigenspace T.toLinearMap b.val) ⟨d, hlt⟩)
      (Module.End.mem_eigenspace_iff.mpr heig)
  obtain ⟨r, hconv, horth⟩ := hrec p hmem
  exact inner_self_eq_zero.mp (tendsto_nhds_unique (hw.moving_test hb hconv) horth)

/-- Every test pairing converges to zero along the given sequence. Weak subsequences are
extracted inside one channel at a time, without a countability assumption on the channel set. -/
theorem weakProfile_zero_of_low_recovery [CompleteSpace E]
    {A : ℕ → E →L[ℝ] E} {T : E →L[ℝ] E} {v : ℕ → E} {b : ℕ → ℝ} {d θ C : ℝ}
    (hb : ∀ j, ‖v j‖ ≤ C) (hsym : ∀ j, (A j).toLinearMap.IsSymmetric)
    (hstrong : ∀ f : E, Tendsto (fun j => A j f) atTop (𝓝 (T f)))
    (hd : Tendsto b atTop (𝓝 d)) (hlt : d < θ)
    (hr : Tendsto (fun j => A j (v j) - b j • v j) atTop (𝓝 0))
    (hrec : ∀ f ∈ lowModes T θ, ∃ r : ℕ → E, Tendsto r atTop (𝓝 f) ∧
      Tendsto (fun j => inner ℝ (r j) (v j)) atTop (𝓝 0)) : WeakProfile atTop v 0 := by
  intro f
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨p, ms, _, _, hms, hw⟩ := Navier.Semantics.FreeSurfaceWeakCompactness.exists_weak_subsequence
    (fun j => v (ns j)) C (fun j => hb (ns j))
  have hsub := hns.comp hms.tendsto_atTop
  have hprof : WeakProfile atTop (fun j => v (ns (ms j))) p := fun g => hw (innerSL ℝ g)
  have hp := hprof.eq_zero_of_low_recovery (fun j => hb _) (fun j => hsym (ns (ms j)))
    (fun g => (hstrong g).comp hsub) (hd.comp hsub) hlt (hr.comp hsub) (by
      intro g hg
      obtain ⟨r, hconv, horth⟩ := hrec g hg
      exact ⟨_, hconv.comp hsub, horth.comp hsub⟩)
  exact ⟨ms, hp ▸ hprof f⟩

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum
