import Mathlib.Analysis.InnerProductSpace.Spectrum
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTransport

/-! Finite, multiplicity-complete spectral bands for the intact native quotient. The certificates
use Rayleigh bounds on the physical quotient. All observations are tested on the same band. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand

noncomputable section

open Submodule Module.End
open DegreeEdgeTransport

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The span of all exact eigenspaces whose eigenvalues lie in the specified closed interval. -/
def space (T : X →L[ℝ] X) (a b : ℝ) : Submodule ℝ X :=
  ⨆ μ : Set.Icc a b, eigenspace T.toLinearMap μ.val

theorem eigenspace_le (T : X →L[ℝ] X) {a b μ : ℝ} (h : μ ∈ Set.Icc a b) :
    eigenspace T.toLinearMap μ ≤ space T a b :=
  le_iSup (fun t : Set.Icc a b => eigenspace T.toLinearMap t.val) ⟨μ,h⟩

theorem invariant (T : X →L[ℝ] X) (a b : ℝ) {x : X} (hx : x ∈ space T a b) :
    T x ∈ space T a b := by
  have hi : space T a b ≤ (space T a b).comap T.toLinearMap := by
    apply iSup_le
    intro μ v hv
    change T v ∈ space T a b
    rw [show T v = μ.val • v from mem_eigenspace_iff.mp hv]
    exact (space T a b).smul_mem _ (eigenspace_le T μ.property hv)
  exact hi hx

/-- The exact band projection reduces the full operator, including repeated eigenvalues. -/
theorem reducing (T : X →L[ℝ] X) (hT : T.toLinearMap.IsSymmetric) (a b : ℝ)
    [(space T a b).HasOrthogonalProjection] (x : X) :
    T ((space T a b).starProjection x) = (space T a b).starProjection (T x) := by
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact invariant T a b ((space T a b).starProjection_apply_mem x)
  · rw [← map_sub]
    intro z hz
    rw [← hT.apply_clm]
    exact Submodule.inner_right_of_mem_orthogonal (invariant T a b hz)
      ((space T a b).sub_starProjection_mem_orthogonal x)

private theorem outside (T : X →L[ℝ] X) (hT : T.toLinearMap.IsSymmetric) {a b μ : ℝ}
    (hμ : μ ∉ Set.Icc a b) : space T a b ≤ (eigenspace T.toLinearMap μ)ᗮ := by
  apply iSup_le
  intro t u hu v hv
  exact hT.orthogonalFamily_eigenspaces (i := μ) (j := t.val)
    (fun he => hμ (he ▸ t.property)) ⟨v,hv⟩ ⟨u,hu⟩

/-- Bounds on the Rayleigh quotient hold for arbitrary mixtures of the entire band. -/
theorem rayleigh_band [FiniteDimensional ℝ X] (T : X →L[ℝ] X) (hT : T.toLinearMap.IsSymmetric)
    {a b : ℝ} {u : X} (hu : u ∈ space T a b) :
    a * ‖u‖^2 ≤ inner ℝ (T u) u ∧ inner ℝ (T u) u ≤ b * ‖u‖^2 := by
  let n := Module.finrank ℝ X
  let e := hT.eigenvectorBasis (n := n) rfl
  let vals := hT.eigenvalues (n := n) rfl
  let w (i : Fin n) := (inner ℝ (e i) u)^2
  have mass : ∑ i, w i = ‖u‖^2 := by
    simpa only [w, Real.norm_eq_abs, sq_abs] using e.sum_sq_norm_inner_right u
  have energy : ∑ i, vals i * w i = inner ℝ (T u) u := by
    rw [← e.sum_inner_mul_inner (T u) u]
    apply Finset.sum_congr rfl
    intro i _
    rw [hT.apply_clm, show T (e i) = vals i • e i from hT.apply_eigenvectorBasis rfl i,
      real_inner_smul_right]
    have hswap : inner ℝ u (e i) = inner ℝ (e i) u := real_inner_comm _ _
    simp only [w, hswap]
    ring
  have hw (i : Fin n) (hi : vals i ∉ Set.Icc a b) : w i = 0 := by
    have h := outside T hT hi hu (e i) (hT.hasEigenvector_eigenvectorBasis rfl i).1
    change inner ℝ (e i) u = 0 at h
    simp [w, h]
  rw [← mass, ← energy, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    by_cases h : vals i ∈ Set.Icc a b
    · exact mul_le_mul_of_nonneg_right h.1 (sq_nonneg _)
    · rw [hw i h, mul_zero, mul_zero]
  · apply Finset.sum_le_sum
    intro i _
    by_cases h : vals i ∈ Set.Icc a b
    · exact mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)
    · rw [hw i h, mul_zero, mul_zero]

section Physical

variable (U W : Submodule ℝ X) [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]

/-- An endomorphism of the physical quotient itself. Its ambient zero extension is
`DegreeEdgeTransport.compress U W.starProjection`. -/
def physical : U →L[ℝ] U := (U.orthogonalProjectionOnto.comp W.starProjection).comp U.subtypeL

private theorem physical_inner (x y : U) :
    inner ℝ (physical U W x) y = inner ℝ (W.starProjection (x : X)) (y : X) := by
  change inner ℝ (U.starProjection (W.starProjection (x : X))) (y : X) = _
  rw [U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr y.property]

theorem physical_symmetric : (physical U W).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (physical U W u) v = inner ℝ u (physical U W v)
  calc
    _ = inner ℝ (W.starProjection (u : X)) (v : X) := physical_inner U W u v
    _ = inner ℝ (u : X) (W.starProjection (v : X)) := W.inner_starProjection_left_eq_right _ _
    _ = inner ℝ (W.starProjection (v : X)) (u : X) := real_inner_comm _ _
    _ = inner ℝ (physical U W v) u := (physical_inner U W v u).symm
    _ = _ := real_inner_comm _ _

theorem physical_energy (u : U) : inner ℝ (physical U W u) u = ‖W.starProjection (u : X)‖^2 := by
  rw [physical_inner, ← inner_projection_projection W, real_inner_self_eq_norm_sq]

theorem physical_extension (u : U) : ((physical U W u : U) : X) = compress U W.starProjection (u : X) := by
  change _ = U.starProjection (W.starProjection (U.starProjection (u : X)))
  rw [U.starProjection_eq_self_iff.mpr u.property]
  rfl

end Physical

/-- A single conforming ambient stream supplies an upper trial. Its distance is evaluated in
the original physical norm, which permits a rational polynomial upper certificate. -/
theorem stream_upper (W : Submodule ℝ X) [W.HasOrthogonalProjection] (u : X) {z : X} (hz : z ∈ Wᗮ) :
    ‖W.starProjection u‖ ≤ ‖u - z‖ := by
  have h := W.norm_starProjection_apply_le (u-z)
  rwa [map_sub, W.starProjection_apply_eq_zero_iff.mpr hz, sub_zero] at h

/-- A centered physical multiplier gives native leakage and retained-norm bounds on every
unit quotient field, including all mixtures in a selected band. -/
theorem centered_window (V Z : Submodule ℝ X) [Z.HasOrthogonalProjection]
    [(quotient V Z).HasOrthogonalProjection] (M : X →L[ℝ] X) {c d : ℝ} (hc : 0 ≤ c)
    (window : ‖M - c • ContinuousLinearMap.id ℝ X‖ ≤ d) {u : X} (hu : u ∈ quotient V Z) (hn : ‖u‖ = 1) :
    ‖Z.starProjection (M u)‖ ≤ d ∧ c - d ≤ ‖(quotient V Z).starProjection (M u)‖ := by
  let C := M - c • ContinuousLinearMap.id ℝ X
  have hid : C u = M u - c • u := rfl
  have hbd : ‖C u‖ ≤ d := (C.le_opNorm u).trans (by rwa [hn, mul_one])
  have hZ := (Z.norm_starProjection_apply_le (C u)).trans hbd
  rw [hid, map_sub, map_smul, Z.starProjection_apply_eq_zero_iff.mpr hu.2, smul_zero, sub_zero] at hZ
  have hU := ((quotient V Z).norm_starProjection_apply_le (C u)).trans hbd
  rw [hid, map_sub, map_smul, (quotient V Z).starProjection_eq_self_iff.mpr hu] at hU
  have her := norm_sub_norm_le (c • u) ((quotient V Z).starProjection (M u))
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hc, hn, mul_one] at her
  exact ⟨hZ, by linarith⟩

/-- For every unit polynomial input with weak energy at most b ≤ 1/2, even the entire
outer weak leakage has squared norm at most b(1-b). No enlarged weak Gramian is needed
for this interval. More precise outer-band observations can use an enlarged Gramian. -/
theorem outer_band_universal (V O W : Submodule ℝ X) [V.HasOrthogonalProjection]
    [O.HasOrthogonalProjection] [W.HasOrthogonalProjection] (nested : V ≤ O)
    {b : ℝ} (hb : b ≤ 1/2) {u : X} (hu : u ∈ V) (hn : ‖u‖ = 1)
    (energy : ‖W.starProjection u‖^2 ≤ b) :
    ‖band V O (W.starProjection u)‖^2 ≤ b*(1-b) := by
  let y := W.starProjection u
  have hband : band V O y = O.starProjection (Vᗮ.starProjection y) := by
    change O.starProjection y - V.starProjection y = _
    rw [V.starProjection_orthogonal_val, map_sub,
      O.starProjection_eq_self_iff.mpr (nested (V.starProjection_apply_mem _))]
  have hobs := O.norm_starProjection_apply_le (Vᗮ.starProjection y)
  rw [← hband] at hobs
  have pair : inner ℝ (V.starProjection y) u = ‖y‖^2 := by
    rw [V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hu]
    exact (inner_projection_projection W u u).symm.trans (real_inner_self_eq_norm_sq _)
  have hinner := real_inner_le_norm (V.starProjection y) u
  rw [pair, hn, mul_one] at hinner
  let p := ‖y‖^2
  have sqbound := pow_le_pow_left₀ (sq_nonneg ‖y‖) hinner 2
  have hobs2 := pow_le_pow_left₀ (norm_nonneg _) hobs 2
  have hmass := V.norm_sq_eq_add_norm_sq_starProjection y
  have hfactor : 0 ≤ (b-p)*(1-b-p) := mul_nonneg (sub_nonneg.mpr energy) (by dsimp [p,y]; linarith)
  change ‖band V O y‖^2 ≤ _
  dsimp only [p] at hfactor
  nlinarith only [sqbound, hobs2, hmass, hfactor]

/-- Four simultaneous physical enclosures on every unit vector in the exact band. The
inner and outer observations are squared norms. The last two intervals report norms. -/
theorem four_intervals (I V O Z W : Submodule ℝ X) [I.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    [O.HasOrthogonalProjection] [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    [FiniteDimensional ℝ (quotient V Z)] (nest : V ≤ O) (M : X →L[ℝ] X) {a b c d : ℝ}
    (hb : b ≤ 1/2) (hc : 0 ≤ c) (window : ‖M - c • ContinuousLinearMap.id ℝ X‖ ≤ d)
    {u : quotient V Z} (hu : u ∈ space (physical (quotient V Z) W) a b) (hn : ‖u‖ = 1) :
    ‖band I V (u : X)‖^2 ∈ Set.Icc 0 1 ∧
    ‖band V O (W.starProjection (u : X))‖^2 ∈ Set.Icc 0 (b*(1-b)) ∧
    ‖Z.starProjection (M (u : X))‖ ∈ Set.Icc 0 d ∧
    ‖(quotient V Z).starProjection (M (u : X))‖ ∈ Set.Icc (c-d) ‖M‖ := by
  have energy := (rayleigh_band _ (physical_symmetric (quotient V Z) W) hu).2
  rw [physical_energy, hn, one_pow, mul_one] at energy
  have innerEq : band I V (u : X) = Iᗮ.starProjection (u : X) := by
    change V.starProjection (u : X) - I.starProjection (u : X) = _
    rw [V.starProjection_eq_self_iff.mpr u.property.1, I.starProjection_orthogonal_val]
  have innerBd := Iᗮ.norm_starProjection_apply_le (u : X)
  rw [show ‖(u : X)‖ = 1 from hn] at innerBd
  obtain ⟨native, kept⟩ := centered_window V Z M hc window u.property hn
  have kept' := ((quotient V Z).norm_starProjection_apply_le _).trans (M.le_opNorm (u : X))
  rw [show ‖(u : X)‖ = 1 from hn, mul_one] at kept'
  refine ⟨⟨sq_nonneg _, ?_⟩, ⟨sq_nonneg _, outer_band_universal V O W nest hb u.property.1 hn energy⟩,
    ⟨norm_nonneg _, native⟩, ⟨kept, kept'⟩⟩
  rw [innerEq]
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) innerBd 2

/-- Strict negativity of the quadratic spectral filter forces an eigenvalue strictly between
the endpoints. Modes below the lower endpoint contribute nonnegatively to the filter. -/
theorem exists_eigenvalue_of_filter [FiniteDimensional ℝ X] (T : X →L[ℝ] X) (hT : T.toLinearMap.IsSymmetric)
    {a c : ℝ} (hac : a < c) {u : X} (negative : inner ℝ (T u-a•u) (T u-c•u) < 0) :
    ∃ μ : ℝ, μ ∈ Set.Ioo a c ∧ HasEigenvalue T.toLinearMap μ := by
  classical
  by_contra! no
  let n := Module.finrank ℝ X
  let e := hT.eigenvectorBasis (n := n) rfl
  let val := hT.eigenvalues (n := n) rfl
  have left (d : ℝ) (i : Fin n) : inner ℝ (T u-d•u) (e i) = (val i-d)*inner ℝ u (e i) := by
    rw [inner_sub_left, real_inner_smul_left, hT.apply_clm,
      show T (e i) = val i • e i from hT.apply_eigenvectorBasis rfl i, real_inner_smul_right]
    ring
  have nonneg (i : Fin n) : 0 ≤ (val i - a)*(val i - c) := by
    by_cases h : val i ≤ a
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hac.le))
    have h' : c ≤ val i := by
      by_contra! ho
      exact no (val i) ⟨lt_of_not_ge h,ho⟩ (hT.hasEigenvalue_eigenvalues rfl i)
    exact mul_nonneg (sub_nonneg.mpr (hac.le.trans h')) (sub_nonneg.mpr h')
  apply negative.not_ge
  rw [← e.sum_inner_mul_inner (T u-a•u) (T u-c•u)]
  apply Finset.sum_nonneg
  intro i _
  rw [show inner ℝ (e i) (T u-c•u) = inner ℝ (T u-c•u) (e i) from real_inner_comm _ _, left, left]
  calc
    0 ≤ ((val i-a)*(val i-c)) * (inner ℝ u (e i))^2 := mul_nonneg (nonneg i) (sq_nonneg _)
    _ = _ := by ring

/-- A one-vector test with finite mass, squared residual, and signed energy enclosure.
Its conclusion contains an eigenvalue in the open interval and the full closed band. -/
theorem nonempty_of_residual_filter [FiniteDimensional ℝ X] (T : X →L[ℝ] X) (hT : T.toLinearMap.IsSymmetric)
    {a b c ρ₂ err : ℝ} (hac : a < c) (hsign : 0 ≤ 2*b-a-c) (u : X)
    (residual : ‖T u-b•u‖^2 ≤ ρ₂) (energy : inner ℝ (T u) u ≤ b*‖u‖^2 + err)
    (margin : ρ₂ + (b-a)*(b-c)*‖u‖^2 + (2*b-a-c)*err < 0) :
    (∃ μ : ℝ, μ ∈ Set.Ioo a c ∧ HasEigenvalue T.toLinearMap μ) ∧ space T a c ≠ ⊥ := by
  have identity : inner ℝ (T u-a•u) (T u-c•u) = ‖T u-b•u‖^2 + (b-a)*(b-c)*‖u‖^2 +
      (2*b-a-c)*(inner ℝ (T u) u-b*‖u‖^2) := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, show inner ℝ u (T u) = inner ℝ (T u) u from real_inner_comm _ _]
    ring
  have hneg : inner ℝ (T u-a•u) (T u-c•u) < 0 := by
    rw [identity]
    exact lt_of_le_of_lt (by linarith only [residual,
      mul_le_mul_of_nonneg_left (show inner ℝ (T u) u-b*‖u‖^2 ≤ err by linarith only [energy]) hsign]) margin
  obtain ⟨μ, hμ, he⟩ := exists_eigenvalue_of_filter T hT hac hneg
  refine ⟨⟨μ,hμ,he⟩, fun h => he (le_bot_iff.mp ((eigenspace_le T ⟨hμ.1.le, hμ.2.le⟩).trans_eq h))⟩

/-- A conforming stream s and a conforming gradient g give a residual estimate for the
true quotient compression. The first term is computed on the original polynomial space. -/
theorem residual_of_stream_gradient (V Z W : Submodule ℝ X) [V.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection] [(quotient V Z).HasOrthogonalProjection]
    (hZV : Z ≤ V) (hZW : Z ≤ Wᗮ) (u : quotient V Z) (b : ℝ) {s g : X} (hs : s ∈ Wᗮ) (hg : g ∈ W) :
    ‖physical (quotient V Z) W u - b • u‖ ≤
      ‖V.starProjection ((1-b) • (u : X)-s)‖ + ‖(u : X)-s-g‖ := by
  have hsplit : ((physical (quotient V Z) W u : quotient V Z) : X) - b • (u : X) =
      V.starProjection ((1-b) • (u : X)-s) - V.starProjection (Wᗮ.starProjection ((u : X)-s-g)) := by
    change (quotient V Z).starProjection (W.starProjection (u : X)) - _ = _
    rw [quotient_detect V Z W hZV hZW, W.starProjection_orthogonal_val]
    simp only [map_sub, map_smul, W.starProjection_apply_eq_zero_iff.mpr hs,
      W.starProjection_eq_self_iff.mpr hg, V.starProjection_eq_self_iff.mpr u.property.1, sub_smul, one_smul, map_zero]
    abel
  change ‖((physical (quotient V Z) W u : quotient V Z) : X) - b • (u : X)‖ ≤ _
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add_right
    ((V.norm_starProjection_apply_le _).trans (Wᗮ.norm_starProjection_apply_le _)) _)

/-- A floor on the terminal shell after removing its own native kernel gives a strict inner
guard. Here p and q bound weak-projection norms. The lower-degree part controls the distance
from a unit low vector to that shell. -/
theorem inner_guard_of_contraction_floor (I V Z : Submodule ℝ X) [I.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (D : X →L[ℝ] X) (contract : ∀ x, ‖D x‖ ≤ ‖x‖) (nest : I ≤ V)
    {p q : ℝ} (hp : 0 ≤ p) (hgap : q < p)
    (floor : ∀ z ∈ (V ⊓ Iᗮ) ⊓ ((V ⊓ Iᗮ) ⊓ Z)ᗮ, p*‖z‖ ≤ ‖D z‖)
    {u : X} (hu : u ∈ quotient V Z) (hn : ‖u‖ = 1) (weak : ‖D u‖ ≤ q) :
    ‖band I V u‖^2 ≤ 1 - ((p-q)/(1+p))^2 := by
  let z := Iᗮ.starProjection u
  have hz : z = u - I.starProjection u := I.starProjection_orthogonal_val u
  have hzV : z ∈ V := hz ▸ V.sub_mem hu.1 (nest (I.starProjection_apply_mem _))
  have hzN : z ∈ ((V ⊓ Iᗮ) ⊓ Z)ᗮ := by
    intro w hw
    rw [hz, inner_sub_right, hu.2 w hw.2,
      Submodule.inner_left_of_mem_orthogonal (I.starProjection_apply_mem _) hw.1.2, sub_self]
  have hfloor := floor z ⟨⟨hzV,Iᗮ.starProjection_apply_mem _⟩,hzN⟩
  have hwork : ‖D z‖ ≤ q + ‖I.starProjection u‖ := by
    rw [hz, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add weak (contract _))
  have hdist := norm_sub_norm_le u (I.starProjection u)
  rw [hn, ← hz] at hdist
  have hpos : 0 < 1+p := by linarith
  have hinner : (p-q)/(1+p) ≤ ‖I.starProjection u‖ := by
    apply (div_le_iff₀ hpos).mpr
    linarith only [hfloor, hwork, mul_le_mul_of_nonneg_left hdist hp]
  have hs := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hgap.le) hpos.le) hinner 2
  have hm := I.norm_sq_eq_add_norm_sq_starProjection u
  have hguard : band I V u = z := by
    change V.starProjection u-I.starProjection u = _
    rw [V.starProjection_eq_self_iff.mpr hu.1, hz]
  rw [hguard]
  rw [hn, one_pow] at hm
  change _ = _ + ‖z‖^2 at hm
  linarith

/-- Specialization to the physical weak projection alone. -/
theorem inner_guard_of_shell_floor (I V Z W : Submodule ℝ X) [I.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (nest : I ≤ V)
    {p q : ℝ} (hp : 0 ≤ p) (hgap : q < p)
    (floor : ∀ z ∈ (V ⊓ Iᗮ) ⊓ ((V ⊓ Iᗮ) ⊓ Z)ᗮ, p*‖z‖ ≤ ‖W.starProjection z‖)
    {u : X} (hu : u ∈ quotient V Z) (hn : ‖u‖ = 1) (weak : ‖W.starProjection u‖ ≤ q) :
    ‖band I V u‖^2 ≤ 1 - ((p-q)/(1+p))^2 :=
  inner_guard_of_contraction_floor I V Z W.starProjection W.norm_starProjection_apply_le nest hp hgap floor hu hn weak

/-- Testing A+R on the shell credits its native component exactly. On quotient fields the
sum agrees with A. Its norm is at most one because the two projection ranges are orthogonal. -/
theorem inner_guard_of_augmented_floor (I V Z W : Submodule ℝ X) [I.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (nest : I ≤ V) (hZW : Z ≤ Wᗮ) {p q : ℝ} (hp : 0 ≤ p) (hgap : q < p)
    (floor : ∀ z ∈ V ⊓ Iᗮ, p*‖z‖ ≤ ‖W.starProjection z + Z.starProjection z‖)
    {u : X} (hu : u ∈ quotient V Z) (hn : ‖u‖ = 1) (weak : ‖W.starProjection u‖ ≤ q) :
    ‖band I V u‖^2 ≤ 1 - ((p-q)/(1+p))^2 := by
  let D := W.starProjection + Z.starProjection
  have contr (x : X) : ‖D x‖ ≤ ‖x‖ := by
    have zero : Z.starProjection (W.starProjection x) = 0 :=
      Z.starProjection_apply_eq_zero_iff.mpr (Submodule.le_orthogonal_iff_le_orthogonal.mp hZW (W.starProjection_apply_mem _))
    have eq : Z.starProjection (Wᗮ.starProjection x) = Z.starProjection x := by
      rw [W.starProjection_orthogonal_val, map_sub, zero, sub_zero]
    have h := Z.norm_starProjection_apply_le (Wᗮ.starProjection x)
    rw [eq] at h
    have orth := Submodule.inner_right_of_mem_orthogonal
      (W.starProjection_apply_mem x) (hZW (Z.starProjection_apply_mem x))
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖W.starProjection x + Z.starProjection x‖^2 ≤ _
    rw [norm_add_sq_real, orth, mul_zero, add_zero]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, W.norm_sq_eq_add_norm_sq_starProjection x]
  apply inner_guard_of_contraction_floor I V Z D contr nest hp hgap (fun z hz => floor z hz.1) hu hn
  change ‖W.starProjection u + Z.starProjection u‖ ≤ q
  rwa [Z.starProjection_apply_eq_zero_iff.mpr hu.2, add_zero]

/-- Exact arithmetic margin for the two residual budgets in the degree-320 experiment. -/
theorem experiment_margin :
    (3/1000 + 151/10000 : ℝ)^2 + (11393/50000-1/20)*(11393/50000-2299/10000) =
      -(88061/2500000000) := by norm_num

/-- The three physical moment tests used by the experiment. All inequalities allow an
unnormalized nonzero witness with its exact mass. The same stream occurs in every test. -/
theorem experiment_nonempty (V Z W : Submodule ℝ X) [V.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection] [FiniteDimensional ℝ (quotient V Z)]
    (hZV : Z ≤ V) (hZW : Z ≤ Wᗮ) (u : quotient V Z) (hu : u ≠ 0)
    {s g : X} (hs : s ∈ Wᗮ) (hg : g ∈ W)
    (energy : ‖(u : X)-s‖^2 ≤ (11393/50000)*‖u‖^2)
    (polynomial : ‖V.starProjection ((1-11393/50000 : ℝ) • (u : X)-s)‖^2 ≤ (3/1000)^2*‖u‖^2)
    (reconstruction : ‖(u : X)-s-g‖^2 ≤ (151/10000)^2*‖u‖^2) :
    let T := physical (quotient V Z) W
    (∃ μ : ℝ, μ ∈ Set.Ioo (1/20) (2299/10000) ∧ HasEigenvalue T.toLinearMap μ) ∧
    space T (1/20) (2299/10000) ≠ ⊥ := by
  intro T
  have hpol := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3/1000) (norm_nonneg u))).mp
    (by simpa only [mul_pow] using polynomial)
  have hrec := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 151/10000) (norm_nonneg u))).mp
    (by simpa only [mul_pow] using reconstruction)
  have hres := (residual_of_stream_gradient V Z W hZV hZW u (11393/50000) hs hg).trans (add_le_add hpol hrec)
  rw [← add_mul] at hres
  have he : inner ℝ (T u) u ≤ 11393/50000*‖u‖^2 + 0 := by
    rw [add_zero, show inner ℝ (T u) u = _ from physical_energy _ _ _]
    exact (pow_le_pow_left₀ (norm_nonneg _) (stream_upper W (u : X) hs) 2).trans energy
  apply nonempty_of_residual_filter T (physical_symmetric _ _) (by norm_num) (by norm_num) u
    (pow_le_pow_left₀ (norm_nonneg _) hres 2) he
  rw [mul_pow, mul_zero, add_zero, ← add_mul, experiment_margin]
  exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hu))

/-- Squared physical intervals on the nonempty candidate band when its moment tests pass.
The outer norm is then strictly below 421/1000. -/
theorem experiment_intervals (I V O Z W : Submodule ℝ X) [I.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    [O.HasOrthogonalProjection] [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    [FiniteDimensional ℝ (quotient V Z)] (nest : V ≤ O) (M : X →L[ℝ] X)
    (center : ‖M - (3/4 : ℝ) • ContinuousLinearMap.id ℝ X‖ ≤ 1/4) (normM : ‖M‖ ≤ 1)
    {u : quotient V Z} (hu : u ∈ space (physical (quotient V Z) W) (1/20) (2299/10000)) (hn : ‖u‖ = 1) :
    ‖band I V (u : X)‖^2 ∈ Set.Icc 0 1 ∧
    ‖band V O (W.starProjection (u : X))‖^2 ∈ Set.Icc 0 (17704599/100000000) ∧
    ‖band V O (W.starProjection (u : X))‖ < 421/1000 ∧
    ‖Z.starProjection (M (u : X))‖^2 ∈ Set.Icc 0 (1/16) ∧
    ‖(quotient V Z).starProjection (M (u : X))‖^2 ∈ Set.Icc (1/4) 1 := by
  obtain ⟨hi,ho,hz,hr⟩ := four_intervals I V O Z W nest M (show (2299/10000 : ℝ) ≤ 1/2 by norm_num)
    (show (0 : ℝ) ≤ 3/4 by norm_num) center hu hn
  have hfrac : (2299/10000 : ℝ)*(1-2299/10000) = 17704599/100000000 := by norm_num
  rw [hfrac] at ho
  refine ⟨hi, ho, (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (ho.2.trans_lt (by norm_num)),
    ⟨sq_nonneg _, ?_⟩, ⟨?_,?_⟩⟩
  · exact (pow_le_pow_left₀ hz.1 hz.2 2).trans (by norm_num)
  · exact le_trans (by norm_num : (1/4 : ℝ) ≤ (3/4-1/4)^2) (pow_le_pow_left₀ (by norm_num) hr.1 2)
  · simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hr.2.trans normM) 2

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand
