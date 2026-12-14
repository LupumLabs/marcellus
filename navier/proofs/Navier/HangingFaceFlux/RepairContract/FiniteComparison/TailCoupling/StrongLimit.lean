import Mathlib.Topology.MetricSpace.UniformConvergence
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Floor
import Navier.Semantics.FreeSurfaceWeakCompactness

/-! Strong convergence of orthogonal projections on a fixed real
Hilbert space. The ambient spaces may move without nesting. The native spaces lie in the
ambient spaces and in a common closed subspace. The physical identification of the limiting
projectors is a separate input. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

open Filter Submodule Topology

variable {E : Type*} [NormedAddCommGroup E]

private theorem tendsto_zero_of_norm_sq {ι : Type*} {l : Filter ι} {u : ι → E}
    (hu : Tendsto (fun i => ‖u i‖ ^ 2) l (𝓝 0)) : Tendsto u l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hu.sqrt

variable [InnerProductSpace ℝ E]

private theorem starProjection_norm_sq_eq_inner (S : Submodule ℝ E)
    [S.HasOrthogonalProjection] (x : E) :
    ‖S.starProjection x‖ ^ 2 = inner ℝ (S.starProjection x) x := by
  rw [← real_inner_self_eq_norm_sq, inner_projection_projection]

/-- Weak operator convergence to an orthogonal projector implies strong convergence on each
fixed field. The projection identity determines the squared norm from a fixed test. -/
theorem starProjection_tendsto_of_inner_tendsto {ι : Type*} {l : Filter ι}
    (S : ι → Submodule ℝ E) (V : Submodule ℝ E)
    [∀ i, (S i).HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hweak : ∀ x y : E, Tendsto (fun i => inner ℝ ((S i).starProjection x) y) l
      (𝓝 (inner ℝ (V.starProjection x) y))) (x : E) :
    Tendsto (fun i => (S i).starProjection x) l (𝓝 (V.starProjection x)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  apply tendsto_zero_of_norm_sq
  have limit := ((hweak x x).sub ((hweak x (V.starProjection x)).const_mul 2)).add_const
    (‖V.starProjection x‖ ^ 2)
  have cancel : inner ℝ (V.starProjection x) x -
      2 * inner ℝ (V.starProjection x) (V.starProjection x) + ‖V.starProjection x‖ ^ 2 = 0 := by
    rw [← starProjection_norm_sq_eq_inner, real_inner_self_eq_norm_sq]
    ring
  rw [cancel] at limit
  simpa only [norm_sub_sq_real, starProjection_norm_sq_eq_inner] using limit

/-- The matrix elements in Lemma 2 need only converge on pairs drawn from a dense set of
tests, such as the compactly supported fields. Contractivity extends each fixed-test pairing,
and self-adjointness gives the same extension in the other argument. -/
theorem starProjection_tendsto_of_dense_inner_tendsto {ι : Type*} {l : Filter ι}
    (S : ι → Submodule ℝ E) (V : Submodule ℝ E)
    [∀ i, (S i).HasOrthogonalProjection] [V.HasOrthogonalProjection]
    {T : Set E} (dense : Dense T)
    (htests : ∀ x ∈ T, ∀ y ∈ T, Tendsto (fun i => inner ℝ ((S i).starProjection x) y) l
      (𝓝 (inner ℝ (V.starProjection x) y))) (x : E) :
    Tendsto (fun i => (S i).starProjection x) l (𝓝 (V.starProjection x)) := by
  let pairs (a b : E) := Tendsto (fun i => inner ℝ ((S i).starProjection a) b) l
    (𝓝 (inner ℝ (V.starProjection a) b))
  have extend (a : E) (ha : ∀ b ∈ T, pairs a b) : ∀ b, pairs a b := by
    intro b
    refine dense.induction (P := pairs a) ha ?_ b
    have lip (i : ι) : LipschitzWith ‖a‖₊ (fun b : E => inner ℝ ((S i).starProjection a) b) :=
      ContinuousLinearMap.lipschitzWith_of_opNorm_le (f := innerSL ℝ ((S i).starProjection a))
        (by simpa only [innerSL_apply_norm, coe_nnnorm] using (S i).norm_starProjection_apply_le a)
    exact (LipschitzWith.uniformEquicontinuous _ _ lip).equicontinuous.isClosed_setOf_tendsto
      (innerSL ℝ (V.starProjection a)).continuous
  have swap (a b : E) (hab : pairs a b) : pairs b a := by
    have symm (U : Submodule ℝ E) [U.HasOrthogonalProjection] :
        inner ℝ (U.starProjection a) b = inner ℝ (U.starProjection b) a :=
      (U.inner_starProjection_left_eq_right a b).trans (real_inner_comm _ _)
    simpa only [pairs, fun i => symm (S i), symm V] using hab
  exact starProjection_tendsto_of_inner_tendsto S V
    (fun a => extend a fun b hb => swap b a (extend b (htests b hb) a)) x

/-- A bounded weak limit of fields in the moving spaces belongs to the range of the strong
projector limit. Test against the orthogonal complement, where the projected test tends to zero. -/
theorem mem_of_weak_limit_of_starProjection_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    (S : ι → Submodule ℝ E) (V : Submodule ℝ E)
    [∀ i, (S i).HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hstrong : ∀ f : E, Tendsto (fun i => (S i).starProjection f) l (𝓝 (V.starProjection f)))
    {u : ι → E} {w : E} {C : ℝ} (hS : ∀ i, u i ∈ S i) (hbound : ∀ i, ‖u i‖ ≤ C)
    (hweak : ∀ f : E, Tendsto (fun i => inner ℝ f (u i)) l (𝓝 (inner ℝ f w))) : w ∈ V := by
  rw [← V.orthogonal_orthogonal]
  intro f hf
  have proj : Tendsto (fun i => (S i).starProjection f) l (𝓝 0) := by
    simpa only [V.starProjection_apply_eq_zero_iff.mpr hf] using hstrong f
  have vanish : Tendsto (fun i => inner ℝ f (u i)) l (𝓝 0) := by
    apply squeeze_zero_norm (a := fun i => ‖(S i).starProjection f‖ * C)
    · intro i
      have pairing : inner ℝ f (u i) = inner ℝ ((S i).starProjection f) (u i) := by
        rw [(S i).inner_starProjection_left_eq_right,
          (S i).starProjection_eq_self_iff.mpr (hS i)]
      rw [pairing]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hbound i) (norm_nonneg _))
    · simpa only [norm_zero, zero_mul] using proj.norm.mul_const C
  exact tendsto_nhds_unique (hweak f) vanish

/-- The native projection of the ambient trial tends strongly to zero whenever the chosen field
is orthogonal to the limiting intersection. Every bounded subsequence has a weakly convergent
subsequence in its closed span, by sequential Banach–Alaoglu and Riesz representation. -/
theorem nativeCorrection_tendsto_zero [CompleteSpace E]
    (S N : ℕ → Submodule ℝ E) (V Z : Submodule ℝ E)
    [∀ i, (S i).HasOrthogonalProjection] [∀ i, (N i).HasOrthogonalProjection]
    [V.HasOrthogonalProjection]
    (hstrong : ∀ f : E, Tendsto (fun i => (S i).starProjection f) atTop (𝓝 (V.starProjection f)))
    (hNS : ∀ i, N i ≤ S i) (hNZ : ∀ i, N i ≤ Z) (closed : IsClosed (Z : Set E))
    {h : E} (horth : h ∈ (V ⊓ Z)ᗮ) :
    Tendsto (fun i => (N i).starProjection ((S i).starProjection h)) atTop (𝓝 0) := by
  have nested (i : ℕ) : (N i).starProjection ((S i).starProjection h) = (N i).starProjection h :=
    DFunLike.congr_fun (starProjection_comp_starProjection_of_le (hNS i)) h
  simp_rw [nested]
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let z := fun i => (N (ns i)).starProjection h
  have bounded (i : ℕ) : ‖z i‖ ≤ ‖h‖ := (N (ns i)).norm_starProjection_apply_le h
  obtain ⟨w, ms, inSpan, _, increasing, weak⟩ :=
    Navier.Semantics.FreeSurfaceWeakCompactness.exists_weak_subsequence z ‖h‖ bounded
  refine ⟨ms, ?_⟩
  have inZ : w ∈ Z := by
    apply (Submodule.topologicalClosure_minimal _ _ closed) inSpan
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hNZ (ns i) ((N (ns i)).starProjection_apply_mem h)
  have inV : w ∈ V :=
    mem_of_weak_limit_of_starProjection_tendsto (fun i => S (ns (ms i))) V
      (fun f => (hstrong f).comp (hns.comp increasing.tendsto_atTop))
      (fun i => hNS _ ((N _).starProjection_apply_mem h)) (fun i => bounded (ms i))
      (fun f => weak (innerSL ℝ f))
  have zero : inner ℝ h w = 0 := inner_left_of_mem_orthogonal (mem_inf.mpr ⟨inV, inZ⟩) horth
  apply tendsto_zero_of_norm_sq
  have pairing := weak (innerSL ℝ h)
  change Tendsto (fun i => inner ℝ h (z (ms i))) atTop (𝓝 (inner ℝ h w)) at pairing
  rw [zero] at pairing
  simpa only [z, starProjection_norm_sq_eq_inner, real_inner_comm h] using pairing

/-- Project to the finite ambient space and subtract the native component. -/
def nativeTrial (S N : Submodule ℝ E) [S.HasOrthogonalProjection] [N.HasOrthogonalProjection]
    (h : E) : E := S.starProjection h - N.starProjection (S.starProjection h)

/-- The recovered trial satisfies both finite constraints at each index. -/
theorem nativeTrial_mem {S N : Submodule ℝ E} [S.HasOrthogonalProjection]
    [N.HasOrthogonalProjection] (hNS : N ≤ S) (h : E) : nativeTrial S N h ∈ S ⊓ Nᗮ :=
  ⟨S.sub_mem (S.starProjection_apply_mem h) (hNS (N.starProjection_apply_mem _)),
    N.sub_starProjection_mem_orthogonal _⟩

/-- A field in the limiting ambient space and orthogonal to the limiting native intersection
has strongly convergent, exactly admissible finite trials. -/
theorem nativeTrial_tendsto [CompleteSpace E]
    (S N : ℕ → Submodule ℝ E) (V Z : Submodule ℝ E)
    [∀ i, (S i).HasOrthogonalProjection] [∀ i, (N i).HasOrthogonalProjection]
    [V.HasOrthogonalProjection]
    (hstrong : ∀ f : E, Tendsto (fun i => (S i).starProjection f) atTop (𝓝 (V.starProjection f)))
    (hNS : ∀ i, N i ≤ S i) (hNZ : ∀ i, N i ≤ Z) (closed : IsClosed (Z : Set E))
    {h : E} (hV : h ∈ V) (horth : h ∈ (V ⊓ Z)ᗮ) :
    Tendsto (fun i => nativeTrial (S i) (N i) h) atTop (𝓝 h) := by
  simpa only [nativeTrial, V.starProjection_eq_self_iff.mpr hV, sub_zero] using
    (hstrong h).sub (nativeCorrection_tendsto_zero S N V Z hstrong hNS hNZ closed horth)

/-- Applying strongly convergent orthogonal projectors to a strongly convergent family of
fields gives the projection of its limit. Contractivity controls the moving field. -/
theorem starProjection_tendsto_on_moving_field {ι : Type*} {l : Filter ι}
    (D : ι → Submodule ℝ E) (W : Submodule ℝ E)
    [∀ i, (D i).HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hstrong : ∀ f : E, Tendsto (fun i => (D i).starProjection f) l (𝓝 (W.starProjection f)))
    {u : ι → E} {h : E} (hu : Tendsto u l (𝓝 h)) :
    Tendsto (fun i => (D i).starProjection (u i)) l (𝓝 (W.starProjection h)) := by
  have diff : Tendsto (fun i => (D i).starProjection (u i - h)) l (𝓝 0) :=
    squeeze_zero_norm (fun i => (D i).norm_starProjection_apply_le _) <|
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hu)
  simpa only [map_sub, sub_add_cancel, zero_add] using diff.add (hstrong h)

/-- Recovery under domain exhaustion. The increasing stream spaces exhaust the fixed
closed stream space. Their orthogonal complements are the weak detectors. The recovered field
is admissible at every order, eventually nonzero, and its detector quotient has the model limit. -/
theorem nativeTrial_quotient_tendsto_of_exhaustion [CompleteSpace E]
    (S N D : ℕ → Submodule ℝ E) (V Z : Submodule ℝ E)
    [∀ i, (S i).HasOrthogonalProjection] [∀ i, (N i).HasOrthogonalProjection]
    [∀ i, (D i).HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hstrong : ∀ f : E, Tendsto (fun i => (S i).starProjection f) atTop (𝓝 (V.starProjection f)))
    (hNS : ∀ i, N i ≤ S i) (hNZ : ∀ i, N i ≤ Z)
    (hD : Monotone D) (exhausts : (⨆ i, D i).topologicalClosure = Z)
    {h : E} (hV : h ∈ V) (horth : h ∈ (V ⊓ Z)ᗮ) (hne : h ≠ 0) :
    let u := fun i => nativeTrial (S i) (N i) h
    (∀ i, u i ∈ S i ⊓ (N i)ᗮ) ∧ (∀ᶠ i in atTop, u i ≠ 0) ∧
      Tendsto (fun i => ‖(D i)ᗮ.starProjection (u i)‖ ^ 2 / ‖u i‖ ^ 2) atTop
        (𝓝 (‖Zᗮ.starProjection h‖ ^ 2 / ‖h‖ ^ 2)) := by
  intro u
  have closed : IsClosed (Z : Set E) := exhausts ▸ (⨆ i, D i).isClosed_topologicalClosure
  have field : Tendsto u atTop (𝓝 h) :=
    nativeTrial_tendsto S N V Z hstrong hNS hNZ closed hV horth
  refine ⟨fun i => nativeTrial_mem (hNS i) h, field.eventually_ne hne, ?_⟩
  have detector (f : E) : Tendsto (fun i => (D i)ᗮ.starProjection f) atTop
      (𝓝 (Zᗮ.starProjection f)) := by
    subst Z
    simpa only [starProjection_orthogonal_val] using
      (starProjection_tendsto_closure_iSup D hD f).const_sub f
  exact ((starProjection_tendsto_on_moving_field (fun i => (D i)ᗮ) Zᗮ detector field).norm.pow 2).div
    (field.norm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
