import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum.DiagonalExample
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum.ResidualBlock

/-! Threshold reduction under finite residual minimization, vanishing core coupling,
and channel intertwining and recovery. The proof reduces a residual floor to exclusion of
normalized approximate eigenvectors with weakly vanishing observations. Applying it to the
five-cell patch requires instantiating the physical channels and proving that exclusion. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum

noncomputable section

open Filter Topology Submodule

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The observation, its local compression, and physical recovery of all low model tests.
The intertwining error controls the operator equation on the residual space. -/
structure ProfileChannel (T : ℕ → H →L[ℝ] H) (X Y : ℕ → Submodule ℝ H)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (θ : ℝ) where
  observe : ℕ → H →L[ℝ] E
  contractive : ∀ k y, ‖observe k y‖ ≤ ‖y‖
  operator : ℕ → E →L[ℝ] E
  model : E →L[ℝ] E
  symmetric : ∀ k, (operator k).toLinearMap.IsSymmetric
  strong : ∀ f, Tendsto (fun k => operator k f) atTop (𝓝 (model f))
  error : ℕ → ℝ
  error_zero : Tendsto error atTop (𝓝 0)
  intertwining : ∀ k y, y ∈ Y k →
    ‖operator k (observe k y) - observe k (T k y)‖ ≤ error k * ‖y‖
  recovery : ∀ f ∈ lowModes model θ, ∃ x : ℕ → H, (∀ k, x k ∈ X k) ∧
    Tendsto (fun k => (observe k).adjoint f - x k) atTop (𝓝 0)

/-- Below the cutoff every normalized physical approximate eigenfamily orthogonal to
the recovered core converges weakly to zero in this channel. -/
theorem ProfileChannel.weak_zero {T : ℕ → H →L[ℝ] H} {X Y : ℕ → Submodule ℝ H} {θ d : ℝ}
    (ch : ProfileChannel T X Y E θ) (horth : ∀ k, Y k ≤ (X k)ᗮ)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {y : ℕ → H}
    (hy : ∀ j, y j ∈ Y (s j)) (hu : ∀ j, ‖y j‖ = 1) (hd : d < θ)
    (hr : Tendsto (fun j => T (s j) (y j) - d • y j) atTop (𝓝 0)) :
    WeakProfile atTop (fun j => ch.observe (s j) (y j)) 0 := by
  have herr : Tendsto (fun j => ch.operator (s j) (ch.observe (s j) (y j)) -
      ch.observe (s j) (T (s j) (y j))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun j => ch.error (s j)) _ (ch.error_zero.comp hs)
    intro j
    simpa only [hu, mul_one] using ch.intertwining (s j) (y j) (hy j)
  have hobs : Tendsto (fun j => ch.observe (s j) (T (s j) (y j) - d • y j)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => ch.contractive (s j) _) (tendsto_zero_iff_norm_tendsto_zero.mp hr)
  apply weakProfile_zero_of_low_recovery (T := ch.model) (A := fun j => ch.operator (s j))
    (fun j => (ch.contractive _ _).trans (hu j).le) (fun j => ch.symmetric _)
    (fun f => (ch.strong f).comp hs) (b := fun _ => d) tendsto_const_nhds hd
  · simpa only [map_sub, map_smul, sub_add_sub_cancel, zero_add] using herr.add hobs
  · intro f hf
    obtain ⟨x, hx, hclose⟩ := ch.recovery f hf
    refine ⟨fun _ => f, tendsto_const_nhds, ?_⟩
    apply squeeze_zero_norm (a := fun j => ‖(ch.observe (s j)).adjoint f - x (s j)‖)
    · intro j
      have hz := Submodule.inner_right_of_mem_orthogonal (hx (s j)) (horth _ (hy j))
      rw [← ContinuousLinearMap.adjoint_inner_left]
      calc
        _ = ‖inner ℝ ((ch.observe (s j)).adjoint f - x (s j)) (y j)‖ := by rw [inner_sub_left, hz, sub_zero]
        _ ≤ _ := by simpa only [hu, mul_one] using norm_inner_le_norm (𝕜 := ℝ)
                      ((ch.observe (s j)).adjoint f - x (s j)) (y j)
    · exact tendsto_zero_iff_norm_tendsto_zero.mp (hclose.comp hs)

variable {I : Type*} {F : I → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  {T : ℕ → H →L[ℝ] H} {X Y : ℕ → Submodule ℝ H} {θ : ℝ}

/-- The physical obstruction left by the recovered models. A single subsequence and fixed
subthreshold eigenvalue are used for the full residual and all channel tests. -/
def InvisibleApproxSpectrum (ch : ∀ i, ProfileChannel T X Y (F i) θ) : Prop :=
  ∃ (s : ℕ → ℕ) (d : ℝ) (y : ℕ → H), StrictMono s ∧ d < θ ∧
    (∀ j, y j ∈ Y (s j)) ∧ (∀ j, ‖y j‖ = 1) ∧
    Tendsto (fun j => T (s j) (y j) - d • y j) atTop (𝓝 0) ∧
    ∀ i, WeakProfile atTop (fun j => (ch i).observe (s j) (y j)) 0

section

variable [∀ k, (X k).HasOrthogonalProjection] [∀ k, FiniteDimensional ℝ (Y k)] [∀ k, Nontrivial (Y k)]
    (ch : ∀ i, ProfileChannel T X Y (F i) θ) (hsym : ∀ k, (T k).toLinearMap.IsSymmetric)
    {K : ℝ} (hbounded : ∀ k, ‖T k‖ ≤ K) (horth : ∀ k, Y k ≤ (X k)ᗮ)
    (hphys : ∀ k y, y ∈ Y k → T k y ∈ X k ⊔ Y k)
    {γ : ℕ → ℝ} (hn : ∀ k, 0 ≤ γ k) (hzero : Tendsto γ atTop (𝓝 0))
    (hc : ∀ k x, x ∈ X k → ‖(Y k).starProjection (T k x)‖ ≤ γ k * ‖x‖)

include hsym hbounded horth hphys hn hzero hc

/-- A failure of the actual residual Rayleigh floor yields an invisible physical approximate
eigenfamily. The finite minimizers and the subsequence at the liminf are constructed here. -/
theorem invisible_of_liminf_residualFloor_lt
    (hlt : liminf (fun k => residualFloor (T k) (Y k)) atTop < θ) :
    InvisibleApproxSpectrum ch := by
  let b := fun k => residualFloor (T k) (Y k)
  have hb (k) : |b k| ≤ K := (abs_residualFloor_le_norm _ _ (hsym k)).trans (hbounded k)
  obtain ⟨n, hval, hnTop⟩ := exists_seq_tendsto_liminf (u := b)
    (isCoboundedUnder_ge_of_le atTop (fun k => (abs_le.mp (hb k)).2))
    (isBoundedUnder_of (r := (· ≥ ·)) ⟨-K, fun k => (abs_le.mp (hb k)).1⟩)
  obtain ⟨m, hm, hs⟩ := strictMono_subseq_of_tendsto_atTop hnTop
  let s := n ∘ m
  let d := liminf b atTop
  have hd : Tendsto (fun j => b (s j)) atTop (𝓝 d) := hval.comp hm.tendsto_atTop
  choose y hy hu he using fun j => exists_unit_residual_ground (T (s j)) (Y (s j)) (hsym (s j))
  have hres : Tendsto (fun j => T (s j) (y j) - b (s j) • y j) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun j => γ (s j)) _ (hzero.comp hs.tendsto_atTop)
    intro j
    rw [residual_eq_core_projection _ _ _ (horth _) (hphys _ _ (hy j)) (he j)]
    simpa only [hu, mul_one] using norm_core_projection_le _ _ _ (hsym _) (hn _) (hc _) (hy j)
  have hcoeff : Tendsto (fun j => (b (s j) - d) • y j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_smul, hu, mul_one, norm_zero] using (tendsto_sub_nhds_zero_iff.mpr hd).norm
  have hfixed : Tendsto (fun j => T (s j) (y j) - d • y j) atTop (𝓝 0) := by
    simpa only [sub_smul, sub_add_sub_cancel, zero_add] using hres.add hcoeff
  exact ⟨s, d, y, hs, hlt, hy, hu, hfixed, fun i =>
    (ch i).weak_zero horth hs.tendsto_atTop hy hu hlt hfixed⟩

/-- Excluding normalized invisible approximate eigenvectors below the cutoff is equivalent to
the threshold lower bound on the residual minima. -/
theorem le_liminf_residualFloor_iff :
    θ ≤ liminf (fun k => residualFloor (T k) (Y k)) atTop ↔ ¬ InvisibleApproxSpectrum ch := by
  constructor
  · rintro hfloor ⟨s, d, y, hs, hd, hy, hu, hr, _⟩
    have herr : Tendsto (fun j => inner ℝ (T (s j) (y j) - d • y j) (y j)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun j => ‖T (s j) (y j) - d • y j‖) _ (tendsto_zero_iff_norm_tendsto_zero.mp hr)
      intro j
      simpa only [hu, mul_one] using norm_inner_le_norm (𝕜 := ℝ) (T (s j) (y j) - d • y j) (y j)
    have heng : Tendsto (fun j => inner ℝ (T (s j) (y j)) (y j)) atTop (𝓝 d) := by
      simpa only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
        mul_one, sub_add_cancel, zero_add] using herr.add_const d
    apply hd.not_ge (hfloor.trans (liminf_le_of_le (isBoundedUnder_of (r := (· ≥ ·)) ⟨-K, fun k =>
      (abs_le.mp ((abs_residualFloor_le_norm _ _ (hsym k)).trans (hbounded k))).1⟩) ?_))
    intro a ha
    exact ge_of_tendsto heng ((hs.tendsto_atTop.eventually ha).mono fun j hj =>
      hj.trans (residualFloor_le_unit_energy _ _ (hy j) (hu j)))
  · exact fun hex => le_of_not_gt fun hlt =>
      hex (invisible_of_liminf_residualFloor_lt ch hsym hbounded horth hphys hn hzero hc hlt)

end

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum
