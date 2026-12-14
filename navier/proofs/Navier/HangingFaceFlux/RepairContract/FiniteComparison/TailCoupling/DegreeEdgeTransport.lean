import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CutoffCompression

/-! A nested polynomial flag controls transport on the exact native quotient. The
degree-shift inclusions and the continuum commutator concern the actual physical multiplier.
No decay of the two degree-band observations is assumed by the algebraic identities. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTransport

noncomputable section

open Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev quotient (V Z : Submodule ℝ H) : Submodule ℝ H := V ⊓ Zᗮ

def compress (U : Submodule ℝ H) [U.HasOrthogonalProjection] (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (U.starProjection.comp A).comp U.starProjection

def comm (A M : H →L[ℝ] H) : H →L[ℝ] H := A.comp M - M.comp A

def band (L V : Submodule ℝ H) [L.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    H →L[ℝ] H := V.starProjection - L.starProjection

private theorem nested (V Z : Submodule ℝ H) [V.HasOrthogonalProjection] [Z.HasOrthogonalProjection]
    (h : Z ≤ V) (x : H) : Z.starProjection (V.starProjection x) = Z.starProjection x :=
  DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h) x

/-- The quotient projection is the polynomial projection minus the exact native projection. -/
theorem quotient_projection (V Z : Submodule ℝ H) [V.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] [(quotient V Z).HasOrthogonalProjection] (h : Z ≤ V) (x : H) :
    (quotient V Z).starProjection x = V.starProjection x - Z.starProjection x := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · refine ⟨V.sub_mem (V.starProjection_apply_mem _) (h (Z.starProjection_apply_mem _)), ?_⟩
    rw [← nested V Z h x]
    exact Z.sub_starProjection_mem_orthogonal _
  · have hv := Submodule.orthogonal_le (show quotient V Z ≤ V from inf_le_left)
      (V.sub_starProjection_mem_orthogonal x)
    have hz : Z ≤ (quotient V Z)ᗮ := by
      intro z hZ u hu
      exact Submodule.inner_left_of_mem_orthogonal hZ hu.2
    rw [show x - (V.starProjection x - Z.starProjection x) =
      (x - V.starProjection x) + Z.starProjection x by abel]
    exact (quotient V Z)ᗮ.add_mem hv (hz (Z.starProjection_apply_mem _))

section Native

variable (V Z W : Submodule ℝ H) [V.HasOrthogonalProjection] [Z.HasOrthogonalProjection]
  [W.HasOrthogonalProjection] [(quotient V Z).HasOrthogonalProjection] (hZV : Z ≤ V) (hZW : Z ≤ Wᗮ)

include hZW

private theorem native_detect_zero (x : H) : W.starProjection (Z.starProjection x) = 0 :=
  W.starProjection_apply_eq_zero_iff.mpr (hZW (Z.starProjection_apply_mem _))

private theorem detect_native_zero (x : H) : Z.starProjection (W.starProjection x) = 0 := by
  apply Z.starProjection_apply_eq_zero_iff.mpr
  intro z hz
  rw [← W.inner_starProjection_left_eq_right, W.starProjection_apply_eq_zero_iff.mpr (hZW hz),
    inner_zero_left]

include hZV

theorem quotient_detect (x : H) :
    (quotient V Z).starProjection (W.starProjection x) = V.starProjection (W.starProjection x) := by
  rw [quotient_projection V Z hZV, detect_native_zero Z W hZW, sub_zero]

/-- The full zero-extended weak compression kills the native block on both sides. -/
theorem compression_eq : compress (quotient V Z) W.starProjection = compress V W.starProjection := by
  ext x
  change (quotient V Z).starProjection (W.starProjection ((quotient V Z).starProjection x)) = _
  rw [quotient_detect V Z W hZV hZW, quotient_projection V Z hZV, map_sub, native_detect_zero Z W hZW,
    sub_zero]
  rfl

omit hZW

/-- The ambient physical mass discarded by quotienting has two orthogonal components. -/
theorem quotient_mass (x : H) :
    ‖(quotient V Z).starProjection x‖ ^ 2 =
      ‖x‖ ^ 2 - ‖Z.starProjection x‖ ^ 2 - ‖Vᗮ.starProjection x‖ ^ 2 := by
  have h := Z.norm_sq_eq_add_norm_sq_starProjection (V.starProjection x)
  rw [Submodule.starProjection_orthogonal_val, nested V Z hZV, ← quotient_projection V Z hZV] at h
  linarith [V.norm_sq_eq_add_norm_sq_starProjection x]

end Native

/-- Reflection in the detector range gives the sharp off-diagonal one-half bound. -/
theorem norm_cross_le_half (V W : Submodule ℝ H) [V.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] {z : H} (hz : z ∈ Vᗮ) :
    ‖V.starProjection (W.starProjection z)‖ ≤ ‖z‖ / 2 := by
  have h := V.norm_starProjection_apply_le (W.reflection z)
  rw [W.reflection.norm_map] at h
  rw [Submodule.reflection_apply, map_sub, two_nsmul, map_add, V.starProjection_apply_eq_zero_iff.mpr hz,
    sub_zero, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith

private theorem compress_apply (U : Submodule ℝ H) [U.HasOrthogonalProjection] (A : H →L[ℝ] H)
    {u : H} (hu : u ∈ U) : compress U A u = U.starProjection (A u) := by
  simp only [compress, ContinuousLinearMap.comp_apply, U.starProjection_eq_self_iff.mpr hu]

private theorem compress_bound (U : Submodule ℝ H) [U.HasOrthogonalProjection] (M : H →L[ℝ] H)
    (x : H) : ‖compress U M x‖ ≤ ‖M‖ * ‖x‖ :=
  (U.norm_starProjection_apply_le _).trans <| (M.le_opNorm _).trans <|
    mul_le_mul_of_nonneg_left (U.norm_starProjection_apply_le x) (norm_nonneg _)

private theorem comm_apply (A M : H →L[ℝ] H) (x : H) : comm A M x = A (M x) - M (A x) := rfl

section Flag

variable (I V O Z W : Submodule ℝ H) [I.HasOrthogonalProjection] [V.HasOrthogonalProjection]
  [O.HasOrthogonalProjection] [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection]
  [(quotient V Z).HasOrthogonalProjection] (M : H →L[ℝ] H)
  (hZV : Z ≤ V) (hZW : Z ≤ Wᗮ) (hsym : M.toLinearMap.IsSymmetric)
  (hIV : ∀ x ∈ I, M x ∈ V) (hVO : ∀ x ∈ V, M x ∈ O)

include hIV in
/-- Multiplication of any core polynomial can shed mass only through the inner degree band. -/
theorem inner_band_exact {u : H} (hu : u ∈ V) :
    Vᗮ.starProjection (M u) = Vᗮ.starProjection (M (band I V u)) := by
  change _ = Vᗮ.starProjection (M (V.starProjection u - I.starProjection u))
  rw [V.starProjection_eq_self_iff.mpr hu, map_sub, map_sub,
    V.starProjection_orthogonal_apply_eq_zero (hIV _ (I.starProjection_apply_mem _)), sub_zero]

include hsym hVO in
/-- By symmetry the portion above the outer cap is invisible after testing in the indicated
polynomial subspace. This applies both to the native and to the quotient projections. -/
theorem outer_band_exact (D : Submodule ℝ H) [D.HasOrthogonalProjection] (hD : D ≤ V) (x : H) :
    D.starProjection (M (Vᗮ.starProjection x)) = D.starProjection (M (band V O x)) := by
  have hz : D.starProjection (M (x - O.starProjection x)) = 0 := by
    apply D.starProjection_apply_eq_zero_iff.mpr
    intro z hZ
    rw [← hsym.apply_clm]
    exact Submodule.inner_right_of_mem_orthogonal (hVO z (hD hZ)) (O.sub_starProjection_mem_orthogonal x)
  change _ = D.starProjection (M (O.starProjection x - V.starProjection x))
  rw [V.starProjection_orthogonal_val]
  have split : x - V.starProjection x =
      (x - O.starProjection x) + (O.starProjection x - V.starProjection x) := by abel
  rw [split, map_add, map_add, hz, zero_add]

include hZV hZW hsym hIV hVO

/-- Signed commutator identity. The inner band is applied to the input and the outer band to
the weakly projected input. Native components cancel before either term is estimated. -/
theorem commutator_bands {u : H} (hu : u ∈ quotient V Z) :
    let U := quotient V Z
    comm (compress U W.starProjection) (compress U M) u =
      U.starProjection (comm W.starProjection M u) -
      U.starProjection (W.starProjection (Vᗮ.starProjection (M (band I V u)))) +
      U.starProjection (M (band V O (W.starProjection u))) := by
  intro U
  have hleft : W.starProjection (M u - U.starProjection (M u)) =
      W.starProjection (Vᗮ.starProjection (M u)) := by
    rw [quotient_projection V Z hZV, V.starProjection_orthogonal_val]
    simp only [map_sub, native_detect_zero Z W hZW, sub_zero]
  have hright : W.starProjection u - U.starProjection (W.starProjection u) =
      Vᗮ.starProjection (W.starProjection u) := by
    rw [quotient_detect V Z W hZV hZW, V.starProjection_orthogonal_val]
  rw [comm_apply, compress_apply U M hu, compress_apply U W.starProjection hu,
    compress_apply U W.starProjection (U.starProjection_apply_mem _),
    compress_apply U M (U.starProjection_apply_mem _)]
  have h := projected_cutoff_commutator U W M ⟨u, hu⟩
  change U.starProjection (W.starProjection (U.starProjection (M u))) -
    U.starProjection (M (U.starProjection (W.starProjection u))) = _ at h
  rw [h, hleft, hright, inner_band_exact I V M hIV hu.1,
    outer_band_exact V O M hsym hVO U inf_le_left]
  rfl

/-- The coefficient-weighted estimate keeps the actually observed parts of both bands. -/
theorem commutator_weighted_bound {u : H} (hu : u ∈ quotient V Z) :
    let U := quotient V Z
    ‖comm (compress U W.starProjection) (compress U M) u‖ ≤
      ‖comm W.starProjection M u‖ + ‖Vᗮ.starProjection (M (band I V u))‖ / 2 +
      ‖U.starProjection (M (band V O (W.starProjection u)))‖ := by
  intro U
  rw [commutator_bands I V O Z W M hZV hZW hsym hIV hVO hu]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_sub_le _ _).trans (add_le_add (U.norm_starProjection_apply_le _) ?_)
  rw [quotient_detect V Z W hZV hZW]
  exact norm_cross_le_half V W (Vᗮ.starProjection_apply_mem _)

/-- Uniform transport on a selected space. The physical three-band flag is typically
V_(k-r) ≤ V_k ≤ V_(k+r). Its two multiplier inclusions suffice for the estimate. -/
theorem selected_commutator_bound (E : Submodule ℝ H) [E.HasOrthogonalProjection] (hE : E ≤ quotient V Z) :
    let U := quotient V Z
    ‖(comm (compress U W.starProjection) (compress U M)).comp E.starProjection‖ ≤
      ‖(comm W.starProjection M).comp E.starProjection‖ +
      ‖M‖ / 2 * ‖(band I V).comp E.starProjection‖ +
      ‖M‖ * ‖((band V O).comp W.starProjection).comp E.starProjection‖ := by
  intro U
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let u := E.starProjection x
  have h := commutator_weighted_bound I V O Z W M hZV hZW hsym hIV hVO (hE (E.starProjection_apply_mem x))
  have hi := (Vᗮ.norm_starProjection_apply_le _).trans (M.le_opNorm (band I V u))
  have ho := (U.norm_starProjection_apply_le _).trans (M.le_opNorm (band V O (W.starProjection u)))
  have hc := ((comm W.starProjection M).comp E.starProjection).le_opNorm x
  have hg := ((band I V).comp E.starProjection).le_opNorm x
  have hh := (((band V O).comp W.starProjection).comp E.starProjection).le_opNorm x
  change ‖comm W.starProjection M u‖ ≤ _ at hc
  change ‖band I V u‖ ≤ _ at hg
  change ‖band V O (W.starProjection u)‖ ≤ _ at hh
  change ‖comm (compress U W.starProjection) (compress U M) u‖ ≤ _
  calc
    _ ≤ ‖comm W.starProjection M u‖ + ‖M‖ / 2 * ‖band I V u‖ + ‖M‖ * ‖band V O (W.starProjection u)‖ := by
      linarith only [h, hi, ho]
    _ ≤ _ := by grw [hc, hg, hh]; ring_nf; exact le_rfl

omit hIV

/-- The native spreading identity on an approximate eigenfield includes its vector residual.
The two signed terms use the continuum commutator and the same outer weak band as transport. -/
theorem native_spreading_identity {u : H} (hu : u ∈ quotient V Z) (b : ℝ) :
    let T := compress (quotient V Z) W.starProjection
    b • Z.starProjection (M u) =
      -Z.starProjection (comm W.starProjection M u) -
      Z.starProjection (M (band V O (W.starProjection u))) - Z.starProjection (M (T u - b • u)) := by
  intro T
  have he : T u = V.starProjection (W.starProjection u) :=
    (compress_apply _ _ hu).trans (quotient_detect V Z W hZV hZW u)
  have hout := outer_band_exact V O M hsym hVO Z hZV (W.starProjection u)
  rw [V.starProjection_orthogonal_val] at hout
  rw [← hout, comm_apply, he]
  simp only [map_sub, map_smul, detect_native_zero Z W hZW]
  abel

/-- On a positive spectral annulus the outer weak band and the ambient commutator pay for
native spreading, with a separate charge for the approximate eigenvector residual. -/
theorem native_spreading_bound {u : H} (hu : u ∈ quotient V Z) {β b : ℝ} (hβ : 0 < β) (hb : β ≤ b) :
    let T := compress (quotient V Z) W.starProjection
    ‖Z.starProjection (M u)‖ ≤ (‖comm W.starProjection M u‖ +
      ‖M‖ * ‖band V O (W.starProjection u)‖ + ‖M‖ * ‖T u - b • u‖) / β := by
  intro T
  have eq := native_spreading_identity V O Z W M hZV hZW hsym hVO hu b
  have he := congrArg norm eq
  rw [norm_smul, Real.norm_of_nonneg (hβ.le.trans hb)] at he
  let c := Z.starProjection (comm W.starProjection M u)
  let s := Z.starProjection (M (band V O (W.starProjection u)))
  let r := Z.starProjection (M (T u - b • u))
  change b * ‖Z.starProjection (M u)‖ = ‖-c - s - r‖ at he
  have h1 := norm_sub_le (-c - s) r
  have h2 := norm_sub_le (-c) s
  rw [norm_neg] at h2
  apply (le_div_iff₀ hβ).mpr
  have h3 : ‖s‖ ≤ _ := (Z.norm_starProjection_apply_le _).trans (M.le_opNorm (band V O (W.starProjection u)))
  have h4 : ‖r‖ ≤ _ := (Z.norm_starProjection_apply_le _).trans (M.le_opNorm (T u - b • u))
  have h5 : ‖c‖ ≤ _ := Z.norm_starProjection_apply_le (comm W.starProjection M u)
  nlinarith only [he, h1, h2, h3, h4, h5, mul_le_mul_of_nonneg_right hb (norm_nonneg (Z.starProjection (M u)))]


end Flag

section Gram
variable [CompleteSpace H]
/-- The polynomial part discarded after applying an ambient operator to quotient inputs. -/
def offSpace (V U : Submodule ℝ H) [V.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    (A : H →L[ℝ] H) : H →L[ℝ] H := (Vᗮ.starProjection.comp A).comp U.starProjection

private theorem adjoint_pair (V U : Submodule ℝ H) [V.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    (A B : H →L[ℝ] H) (hA : A.toLinearMap.IsSymmetric) (x : H) :
    (offSpace V U A).adjoint (offSpace V U B x) =
      U.starProjection (A (Vᗮ.starProjection (B (U.starProjection x)))) := by
  simp only [offSpace, ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_starProjection U).adjoint_eq,
    (isSelfAdjoint_starProjection Vᗮ).adjoint_eq, hA.isSelfAdjoint.adjoint_eq,
    ContinuousLinearMap.comp_apply, Vᗮ.starProjection_eq_self_iff.mpr (Vᗮ.starProjection_apply_mem _)]

/-- The polynomial leakage Gram operator is exactly the defect of the weak compression. -/
theorem offSpace_gram (V Z W : Submodule ℝ H) [V.HasOrthogonalProjection] [Z.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] [(quotient V Z).HasOrthogonalProjection]
    (hZV : Z ≤ V) (hZW : Z ≤ Wᗮ) :
    let U := quotient V Z
    let A := W.starProjection
    let T := compress U A
    let D := offSpace V U A
    D.adjoint.comp D = T - T.comp T := by
  intro U A T D
  ext1 x
  change (offSpace V U W.starProjection).adjoint (offSpace V U W.starProjection x) = T x - T (T x)
  rw [adjoint_pair V U _ _ W.starProjection_isSymmetric, V.starProjection_orthogonal_val,
    map_sub, map_sub, W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem _)]
  change _ - _ = _ - U.starProjection (W.starProjection (U.starProjection (T x)))
  have hm : T x ∈ U := U.starProjection_apply_mem _
  have hd : T x = V.starProjection (W.starProjection (U.starProjection x)) :=
    quotient_detect V Z W hZV hZW (U.starProjection x)
  rw [U.starProjection_eq_self_iff.mpr hm, ← hd]
  rfl

/-- The two off-space contributions are opposite adjoint products. The statement keeps
both signs so cancellation can be tested without estimating the factors independently. -/
theorem commutator_offSpace (V Z W : Submodule ℝ H) [V.HasOrthogonalProjection] [Z.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] [(quotient V Z).HasOrthogonalProjection]
    (M : H →L[ℝ] H) (hZV : Z ≤ V) (hZW : Z ≤ Wᗮ) (hs : M.toLinearMap.IsSymmetric)
    {u : H} (hu : u ∈ quotient V Z) :
    let U := quotient V Z
    let A := W.starProjection
    let D := offSpace V U A
    let K := offSpace V U M
    comm (compress U A) (compress U M) u =
      U.starProjection (comm A M u) - D.adjoint (K u) + K.adjoint (D u) := by
  intro U A D K
  change _ = _ - (offSpace V U W.starProjection).adjoint (offSpace V U M u) +
    (offSpace V U M).adjoint (offSpace V U W.starProjection u)
  rw [adjoint_pair V U _ _ W.starProjection_isSymmetric, adjoint_pair V U _ _ hs,
    U.starProjection_eq_self_iff.mpr hu]
  have hin : band ⊥ V u = u := by
    simp [band, V.starProjection_eq_self_iff.mpr hu.1]
  have hout (y : H) : band V ⊤ y = Vᗮ.starProjection y := by
    change (⊤ : Submodule ℝ H).starProjection y - V.starProjection y = _
    rw [Submodule.starProjection_top, ContinuousLinearMap.id_apply, V.starProjection_orthogonal_val]
  have hzero : ∀ x ∈ (⊥ : Submodule ℝ H), M x ∈ V := by
    intro x hx
    simp only [Submodule.mem_bot] at hx
    simp [hx]
  simpa only [hin, hout] using commutator_bands ⊥ V ⊤ Z W M hZV hZW hs hzero (fun _ _ => Submodule.mem_top) hu

end Gram

section Limits

open Filter Topology

/-- A low Rayleigh cap gives a fixed-test disappearance estimate without controlling the
dimension of the selected space or requiring a gap at its upper boundary. -/
theorem fixed_test_bound (U E : Submodule ℝ H) [U.HasOrthogonalProjection] [E.HasOrthogonalProjection]
    (T : H →L[ℝ] H) (hE : E ≤ U) (reduce : ∀ x, T (E.starProjection x) = E.starProjection (T x))
    {θ : ℝ} (hθ : θ < 1) (cap : ∀ z ∈ E, inner ℝ (T z) z ≤ θ * ‖z‖^2) (x : H) :
    ‖E.starProjection x‖ ≤ ‖U.starProjection x - T x‖ / (1 - θ) := by
  let z := E.starProjection x
  have he : z - T z = E.starProjection (U.starProjection x - T x) := by
    have hn : E.starProjection (U.starProjection x) = E.starProjection x :=
      DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hE) x
    rw [map_sub, reduce, hn]
  have hi := real_inner_le_norm (z - T z) z
  rw [inner_sub_left, real_inner_self_eq_norm_sq, he] at hi
  have hc := cap z (E.starProjection_apply_mem x)
  have hd := mul_le_mul_of_nonneg_right (E.norm_starProjection_apply_le (U.starProjection x-T x)) (norm_nonneg z)
  apply (le_div_iff₀ (sub_pos.mpr hθ)).mpr
  change ‖z‖ * (1-θ) ≤ _
  by_cases hz : z = 0
  · simpa only [hz, norm_zero, zero_mul] using norm_nonneg (U.starProjection x - T x)
  exact le_of_mul_le_mul_left (a := ‖z‖) (by nlinarith only [hi, hc, hd]) (norm_pos_iff.mpr hz)

/-- Strong convergence of the quotient and its zero-extended weak compression to the same
limit implies strong disappearance of their reducing uniformly subunit low spaces. -/
theorem low_projections_tendsto (U E : ℕ → Submodule ℝ H) [(k : ℕ) → (U k).HasOrthogonalProjection]
    [(k : ℕ) → (E k).HasOrthogonalProjection] (T : ℕ → H →L[ℝ] H) (A : H →L[ℝ] H)
    (hE : ∀ k, E k ≤ U k) (reduce : ∀ k x, T k ((E k).starProjection x) = (E k).starProjection (T k x))
    {θ : ℝ} (hθ : θ < 1) (cap : ∀ k z, z ∈ E k → inner ℝ (T k z) z ≤ θ * ‖z‖^2)
    (hP : ∀ x, Tendsto (fun k => (U k).starProjection x) atTop (𝓝 (A x)))
    (hT : ∀ x, Tendsto (fun k => T k x) atTop (𝓝 (A x))) (x : H) :
    Tendsto (fun k => (E k).starProjection x) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun k => (U k).starProjection x - T k x) atTop (𝓝 0) := by
    simpa only [sub_self] using (hP x).sub (hT x)
  apply squeeze_zero_norm (fun k => fixed_test_bound (U k) (E k) (T k) (hE k) (reduce k) hθ (cap k) x)
  simpa only [zero_div] using (tendsto_zero_iff_norm_tendsto_zero.mp hdiff).div_const (1-θ)

/-- A fixed compact physical observation vanishes uniformly on strongly disappearing
orthogonal projections. The finite net is taken on the observed unit ball. -/
theorem compact_observation_tendsto [CompleteSpace H] (B : H →L[ℝ] H) (hB : IsCompactOperator B.toLinearMap)
    (E : ℕ → Submodule ℝ H) [(k : ℕ) → (E k).HasOrthogonalProjection]
    (hE : ∀ f, Tendsto (fun k => (E k).starProjection f) atTop (𝓝 0)) :
    Tendsto (fun k => ‖B.comp (E k).starProjection‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨K, hK, hBK⟩ := hB.image_closedBall_subset_compact 1
  obtain ⟨F, hF, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded d hd
  have hfin : ∀ᶠ k in atTop, ∀ c ∈ F, ‖(E k).starProjection (B.adjoint c)‖ < d^2 :=
    hF.eventually_all.mpr fun c _ => (tendsto_zero_iff_norm_tendsto_zero.mp (hE _)).eventually_lt_const (sq_pos_of_pos hd)
  filter_upwards [hfin] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (C := 2*d) (by positivity) ?_)
    (by dsimp [d]; linarith)
  intro x hx
  let v := B ((E k).starProjection x)
  have hv : v ∈ K := hBK ⟨(E k).starProjection x, by
    rw [Metric.mem_closedBall, dist_zero_right, ← hx]
    exact (E k).norm_starProjection_apply_le x, rfl⟩
  obtain ⟨c, hc, hvc⟩ := Set.mem_iUnion₂.mp (hcover hv)
  change dist v c < d at hvc
  rw [dist_eq_norm] at hvc
  have hp : inner ℝ v c ≤ d^2 := by
    change inner ℝ (B ((E k).starProjection x)) c ≤ _
    rw [← B.adjoint_inner_right, (E k).inner_starProjection_left_eq_right]
    exact (real_inner_le_norm x _).trans (by simpa only [hx, one_mul] using (hk c hc).le)
  have hperp := real_inner_le_norm v (v - c)
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hperp
  have herr := mul_le_mul_of_nonneg_left hvc.le (norm_nonneg v)
  change ‖v‖ ≤ 2*d
  by_contra! h
  nlinarith only [hperp, hp, herr, mul_pos (sub_pos.mpr h) (show 0 < ‖v‖ + d by positivity), sq_pos_of_pos hd]

end Limits

section Residual

variable (U E W : Submodule ℝ H) [U.HasOrthogonalProjection] [E.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (M : H →L[ℝ] H)

/-- The midpoint shift of a compressed projection is a compressed reflection on the quotient. -/
private theorem centered_bound {u : H} (hu : u ∈ U) :
    ‖(2 : ℝ) • compress U W.starProjection u - u‖ ≤ ‖u‖ := by
  have h := U.norm_starProjection_apply_le (W.reflection u)
  rw [W.reflection.norm_map, Submodule.reflection_apply, map_sub, two_nsmul, map_add,
    U.starProjection_eq_self_iff.mpr hu] at h
  simpa only [compress_apply U W.starProjection hu, two_smul] using h

/-- Centering at one half improves the full commutator bound on the quotient from 2‖M‖ to ‖M‖. -/
theorem commutator_on_quotient {u : H} (hu : u ∈ U) :
    ‖comm (compress U W.starProjection) (compress U M) u‖ ≤ ‖M‖ * ‖u‖ := by
  let T := compress U W.starProjection
  let L := compress U M
  let S (x : H) := (2 : ℝ) • T x - x
  have he : (2 : ℝ) • comm T L u = S (L u) - L (S u) := by
    simp only [S, comm_apply, map_sub, map_smul, smul_sub]
    abel
  have hn := congrArg norm he
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hn
  have h1 : ‖S (L u)‖ ≤ ‖L u‖ := centered_bound U W (U.starProjection_apply_mem _)
  have h2 : ‖L (S u)‖ ≤ ‖M‖ * ‖u‖ := (compress_bound U M _).trans
    (mul_le_mul_of_nonneg_left (centered_bound U W hu) (norm_nonneg _))
  change ‖comm T L u‖ ≤ _
  linarith only [hn, norm_sub_le (S (L u)) (L (S u)), h1, h2, compress_bound U M u]

omit [U.HasOrthogonalProjection] in
/-- A reducing selected projection and a Rayleigh floor on its complement bound the tail of
any approximate eigenfield below the cutoff. -/
theorem spectral_tail (T : H →L[ℝ] H) (hE : E ≤ U)
    (reduce : ∀ x, T (E.starProjection x) = E.starProjection (T x)) {θ b : ℝ} (hb : b < θ)
    (floor : ∀ z ∈ U ⊓ Eᗮ, θ * ‖z‖ ^ 2 ≤ inner ℝ (T z) z) {u : H} (hu : u ∈ U) :
    ‖Eᗮ.starProjection u‖ ≤ ‖T u - b • u‖ / (θ - b) := by
  let z := Eᗮ.starProjection u
  have hz : z ∈ U := by
    change Eᗮ.starProjection u ∈ U
    rw [Submodule.starProjection_orthogonal_val]
    exact U.sub_mem hu (hE (E.starProjection_apply_mem _))
  have he : T z - b • z = Eᗮ.starProjection (T u - b • u) := by
    simp only [z, Submodule.starProjection_orthogonal_val, map_sub, map_smul, reduce, smul_sub]
  have hf := floor z ⟨hz, Eᗮ.starProjection_apply_mem _⟩
  have hp := real_inner_le_norm (T z - b • z) z
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he] at hp
  have hbd := mul_le_mul_of_nonneg_right (Eᗮ.norm_starProjection_apply_le (T u - b • u)) (norm_nonneg z)
  apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
  change ‖z‖ * (θ-b) ≤ _
  by_cases h : z = 0
  · simpa only [h, norm_zero, zero_mul] using norm_nonneg (T u - b • u)
  exact le_of_mul_le_mul_left (a := ‖z‖) (by nlinarith only [hf, hp, hbd]) (norm_pos_iff.mpr h)

/-- Transport on a unit approximate eigenfield. The selected-space term can be replaced by
the continuum and degree bands using [selected_commutator_bound]. -/
theorem approximate_eigen_transport (hE : E ≤ U) {θ b : ℝ} (hb : b < θ)
    (reduce : ∀ x, compress U W.starProjection (E.starProjection x) =
      E.starProjection (compress U W.starProjection x))
    (floor : ∀ z ∈ U ⊓ Eᗮ, θ * ‖z‖ ^ 2 ≤ inner ℝ (compress U W.starProjection z) z)
    {u : H} (hu : u ∈ U) (hunit : ‖u‖ = 1) :
    let T := compress U W.starProjection
    let L := compress U M
    let ρ := ‖T u - b • u‖
    ‖T (L u) - b • L u‖ ≤ ‖M‖ * ρ + ‖(comm T L).comp E.starProjection‖ + ‖M‖ * (ρ / (θ - b)) := by
  intro T L ρ
  let z := Eᗮ.starProjection u
  have hz : z ∈ U := by
    change Eᗮ.starProjection u ∈ U
    rw [Submodule.starProjection_orthogonal_val]
    exact U.sub_mem hu (hE (E.starProjection_apply_mem _))
  have he : T (L u) - b • L u = L (T u - b • u) + comm T L (E.starProjection u) + comm T L z := by
    rw [show z = u - E.starProjection u from E.starProjection_orthogonal_val u]
    simp only [map_sub, map_smul, comm_apply]
    abel
  rw [he]
  have h1 := compress_bound U M (T u - b • u)
  have h2 := ((comm T L).comp E.starProjection).le_opNorm u
  rw [hunit, mul_one] at h2
  have h3 := (commutator_on_quotient U W M hz).trans <|
    mul_le_mul_of_nonneg_left (spectral_tail U E T hE reduce hb floor hu) (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- A unit quotient field retains at least its physical cutoff quadratic mass. -/
theorem retained_mass (U : Submodule ℝ H) [U.HasOrthogonalProjection] (M : H →L[ℝ] H) {u : H}
    (hu : u ∈ U) (hn : ‖u‖ = 1) : inner ℝ u (M u) ≤ ‖compress U M u‖ := by
  have h := real_inner_le_norm u (compress U M u)
  change inner ℝ u (U.starProjection (M (U.starProjection u))) ≤ _ at h
  rwa [U.starProjection_eq_self_iff.mpr hu, ← U.inner_starProjection_left_eq_right,
    U.starProjection_eq_self_iff.mpr hu, hn, one_mul] at h

/-- A lower bound on the retained norm gives the precise cost of normalizing the output. -/
theorem normalize_output (T : H →L[ℝ] H) (b : ℝ) {v : H} {α ε : ℝ}
    (ha : 0 < α) (hv : α ≤ ‖v‖) (hr : ‖T v - b • v‖ ≤ ε) :
    ‖‖v‖⁻¹ • v‖ = 1 ∧ ‖T (‖v‖⁻¹ • v) - b • (‖v‖⁻¹ • v)‖ ≤ ε / α := by
  have hn := ha.trans_le hv
  constructor
  · simp [norm_smul, hn.ne']
  · rw [map_smul, smul_comm b, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      ← div_eq_inv_mul]
    exact div_le_div₀ ((norm_nonneg _).trans hr) hr ha hv

end Residual

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTransport
