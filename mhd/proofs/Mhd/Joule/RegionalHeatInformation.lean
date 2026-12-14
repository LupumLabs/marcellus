import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regional heat from a total energy and signed linear readings

`G x x` is the total energy and `H x x` is a regional quadratic output. The
reference metric can be the resistance itself; no whitening map is needed.
On one translated hidden sphere only the restriction of the form and the
cross term at that center matter. A fixed collection of readings that works
for every possible transcript must also control the cross term at every center.
-/

namespace Mhd.RegionalHeatInformation

open LinearMap (BilinForm)

variable {V Y : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]

/-- Equality on the shell of *squared* hidden radius `b` about `center`. -/
def ConstantOnShell (G H : BilinForm ℝ V) (K : Submodule ℝ V)
    (center : V) (b value : ℝ) : Prop :=
  ∀ z ∈ K, G z z = b → H (center + z) (center + z) = value

/-- The same readouts and total energy always give the same regional heat. -/
def Determines (readout : V →ₗ[ℝ] Y) (G H : BilinForm ℝ V) : Prop :=
  ∀ x y, readout x = readout y → G x x = G y y → H x x = H y y

private theorem translate (H : BilinForm ℝ V) (hs : H.IsSymm) (x z : V) :
    H (x+z) (x+z) = H x x + 2 * H x z + H z z := by
  simp only [BilinForm.add_left, BilinForm.add_right, hs.eq z x]
  ring

/-- For a metric-orthogonal center, an observed transcript cuts out exactly this shell. -/
theorem transcript_iff_shell (G : BilinForm ℝ V) (hg : G.IsSymm)
    (readout : V →ₗ[ℝ] Y) (center x : V) (b : ℝ)
    (orthogonal : ∀ z ∈ readout.ker, G center z = 0) :
    (readout x = readout center ∧ G x x = G center center + b) ↔
      x - center ∈ readout.ker ∧ G (x-center) (x-center) = b := by
  have read : x-center ∈ readout.ker ↔ readout x = readout center := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  have decomp : center + (x-center) = x := by abel
  have energy := translate G hg center (x-center)
  rw [decomp] at energy
  constructor
  · rintro ⟨same, total⟩
    have kernel := read.mpr same
    have cross := orthogonal _ kernel
    exact ⟨kernel, by linarith⟩
  · rintro ⟨kernel, radius⟩
    have cross := orthogonal _ kernel
    exact ⟨read.mp kernel, by linarith⟩

/-- The odd part on the sphere is the cross functional. Its even part determines the
    compressed bilinear form by scaling and polarization. The form need only be
    positive definite on the hidden space, and the regional form need only be symmetric. -/
theorem constantOnShell_iff (G H : BilinForm ℝ V) (hg : G.IsSymm) (hh : H.IsSymm)
    (K : Submodule ℝ V) (positive : ∀ z ∈ K, z ≠ 0 → 0 < G z z)
    (center : V) {b : ℝ} (hb : 0 < b) (value : ℝ) :
    ConstantOnShell G H K center b value ↔
      (∀ z ∈ K, H center z = 0) ∧
      ∀ z ∈ K, ∀ w ∈ K, H z w = ((value-H center center)/b) * G z w := by
  constructor
  · intro constant
    have shellParts (z : V) (hz : z ∈ K) (energy : G z z = b) :
        H center z = 0 ∧ H z z = value-H center center := by
      have plus := constant z hz energy
      have minus := constant (-z) (K.neg_mem hz) (by
        simpa only [BilinForm.neg_left, BilinForm.neg_right, neg_neg] using energy)
      rw [translate H hh] at plus minus
      simp only [BilinForm.neg_left, BilinForm.neg_right, neg_neg] at minus
      constructor <;> linarith
    have parts (z : V) (hz : z ∈ K) :
        H center z = 0 ∧ H z z = ((value-H center center)/b) * G z z := by
      by_cases hz0 : z = 0
      · simp [hz0]
      have gz := positive z hz hz0
      let t := Real.sqrt (b / G z z)
      have ht : 0 < t := Real.sqrt_pos.2 (div_pos hb gz)
      have scale : t^2 * G z z = b := by
        rw [show t^2 = b / G z z from Real.sq_sqrt (div_pos hb gz).le,
          div_mul_cancel₀ _ gz.ne']
      have scaled := shellParts (t • z) (K.smul_mem t hz) (by
        simpa only [BilinForm.smul_left, BilinForm.smul_right, sq, mul_assoc] using scale)
      simp only [BilinForm.smul_left, BilinForm.smul_right] at scaled
      refine ⟨(mul_eq_zero.mp scaled.1).resolve_left ht.ne', ?_⟩
      have numerator : t^2 * H z z = value-H center center := by
        simpa only [sq, mul_assoc] using scaled.2
      rw [← numerator, ← scale]
      field_simp
    refine ⟨fun z hz => (parts z hz).1, ?_⟩
    intro z hz w hw
    have add := (parts (z+w) (K.add_mem hz hw)).2
    rw [translate H hh, translate G hg] at add
    rw [(parts z hz).2, (parts w hw).2] at add
    linarith only [add]
  · rintro ⟨cross, compression⟩ z hz energy
    rw [translate H hh, cross z hz, compression z hz z hz, energy, div_mul_cancel₀ _ hb.ne']
    ring

private theorem difference (H : BilinForm ℝ V) (hh : H.IsSymm) (x y : V) :
    H (x-y) (x+y) = H x x - H y y := by
  simp only [BilinForm.sub_left, BilinForm.add_right, hh.eq y x]
  ring

/-- Comparing the two reflected states isolates all undetected orthogonal cross terms. -/
theorem determines_iff_orthogonal (G H : BilinForm ℝ V) (hg : G.IsSymm) (hh : H.IsSymm)
    (readout : V →ₗ[ℝ] Y) :
    Determines readout G H ↔
      ∀ z ∈ readout.ker, ∀ v, G z v = 0 → H z v = 0 := by
  constructor
  · intro det z hz v perpendicular
    have lz := LinearMap.mem_ker.mp hz
    have energy (B : BilinForm ℝ V) (sym : B.IsSymm) :
        B (v+z) (v+z) - B (v-z) (v-z) = 4 * B z v := by
      simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.sub_left,
        BilinForm.sub_right, sym.eq v z]
      ring
    have eqHeat := det (v+z) (v-z) (by simp [map_add, map_sub, lz]) (by
      have e := energy G hg
      rw [perpendicular] at e
      linarith)
    linarith [energy H hh]
  · intro test x y readings total
    have kernel : x-y ∈ readout.ker := by
      rw [LinearMap.mem_ker, map_sub, readings, sub_self]
    have e := test (x-y) kernel (x+y) (by rw [difference G hg, total, sub_self])
    rwa [difference H hh, sub_eq_zero] at e

/-- Uniform identification requires one generalized eigenvalue on the whole hidden
    space, including pairings against arbitrary ambient vectors. -/
theorem determines_iff_kernel (G H : BilinForm ℝ V) (hg : G.IsSymm) (hh : H.IsSymm)
    (positive : ∀ z : V, z ≠ 0 → 0 < G z z) (readout : V →ₗ[ℝ] Y) :
    Determines readout G H ↔ ∃ μ : ℝ, readout.ker ≤ (H - μ • G).ker := by
  constructor
  · intro det
    by_cases hidden : ∃ u : V, u ∈ readout.ker ∧ u ≠ 0
    · obtain ⟨u, hu, un⟩ := hidden
      have gu := positive u un
      have shell : ConstantOnShell G H readout.ker 0 (G u u) (H u u) := by
        intro z hz energy
        rw [zero_add]
        exact det z u (by rw [LinearMap.mem_ker.mp hz, LinearMap.mem_ker.mp hu]) energy
      have parts := (constantOnShell_iff G H hg hh readout.ker (fun z _ => positive z)
        0 gu (H u u)).mp shell
      have cross := (determines_iff_orthogonal G H hg hh readout).mp det
      let μ := H u u / G u u
      refine ⟨μ, ?_⟩
      intro z hz
      apply LinearMap.mem_ker.mpr
      ext v
      change H z v - μ * G z v = 0
      by_cases zn : z = 0
      · simp [zn]
      have gz := positive z zn
      have diag : H z z = μ * G z z := by simpa [μ] using parts.2 z hz z hz
      let t := G z v / G z z
      have perp : G z (v - t • z) = 0 := by
        rw [BilinForm.sub_right, BilinForm.smul_right, div_mul_cancel₀ _ gz.ne', sub_self]
      have erased := cross z hz _ perp
      rw [BilinForm.sub_right, BilinForm.smul_right, diag] at erased
      have cancel : t * G z z = G z v := div_mul_cancel₀ _ gz.ne'
      calc
        _ = H z v - t * (μ * G z z) := by rw [← cancel]; ring
        _ = 0 := erased
    · refine ⟨0, fun z hz => ?_⟩
      have zero : z = 0 := by by_contra hn; exact hidden ⟨z, hz, hn⟩
      rw [zero]
      exact Submodule.zero_mem _
  · rintro ⟨μ, ker⟩
    apply (determines_iff_orthogonal G H hg hh readout).mpr
    intro z hz v perp
    have e := DFunLike.congr_fun (LinearMap.mem_ker.mp (ker hz)) v
    change H z v - μ * G z v = 0 at e
    simpa only [perp, mul_zero, sub_zero] using e

section ProbeBudget

variable {Region : Type*}

/-- Pack all shifted owner forms as a single linear observation. -/
noncomputable def shiftedRows (G : BilinForm ℝ V) (H : Region → BilinForm ℝ V)
    (μ : Region → ℝ) : V →ₗ[ℝ] (Region → (V →ₗ[ℝ] ℝ)) :=
  LinearMap.pi fun i => H i - μ i • G

theorem family_iff_kernel (G : BilinForm ℝ V) (H : Region → BilinForm ℝ V)
    (hg : G.IsSymm) (hh : ∀ i, (H i).IsSymm) (positive : ∀ z : V, z ≠ 0 → 0 < G z z)
    (readout : V →ₗ[ℝ] Y) :
    (∀ i, Determines readout G (H i)) ↔
      ∃ μ, readout.ker ≤ (shiftedRows G H μ).ker := by
  classical
  constructor
  · intro det
    choose μ ker using fun i => (determines_iff_kernel G (H i) hg (hh i) positive readout).mp (det i)
    exact ⟨μ, by rw [shiftedRows, LinearMap.ker_pi]; exact le_iInf ker⟩
  · rintro ⟨μ, ker⟩ i
    rw [shiftedRows, LinearMap.ker_pi] at ker
    exact (determines_iff_kernel G (H i) hg (hh i) positive readout).mpr ⟨μ i, ker.trans (iInf_le _ i)⟩

private theorem rows_fit_budget [FiniteDimensional ℝ V] (rows : V →ₗ[ℝ] Y) (budget : ℕ) :
    (∃ n ≤ budget, ∃ readout : V →ₗ[ℝ] (Fin n → ℝ), readout.ker ≤ rows.ker) ↔
      Module.finrank ℝ (LinearMap.range rows) ≤ budget := by
  classical
  constructor
  · rintro ⟨n, hn, readout, ker⟩
    have dimensions := Submodule.finrank_mono ker
    have before := readout.finrank_range_add_finrank_ker
    have after := rows.finrank_range_add_finrank_ker
    have cheap : Module.finrank ℝ (LinearMap.range readout) ≤ n := by
      simpa only [Module.finrank_fin_fun] using (LinearMap.range readout).finrank_le
    omega
  · intro hn
    let n := Module.finrank ℝ (LinearMap.range rows)
    letI : Module.Free ℝ (LinearMap.range rows) := by
      set_option backward.isDefEq.respectTransparency false in
        exact Module.Free.of_divisionRing ℝ (LinearMap.range rows)
    let coordinates := (Module.finBasis ℝ (LinearMap.range rows)).equivFun
    let readout : V →ₗ[ℝ] (Fin n → ℝ) := coordinates.toLinearMap.comp rows.rangeRestrict
    refine ⟨n, hn, readout, ?_⟩
    intro z hz
    have hzero : coordinates (rows.rangeRestrict z) = 0 := LinearMap.mem_ker.mp hz
    have inRange := coordinates.injective (hzero.trans coordinates.map_zero.symm)
    exact LinearMap.mem_ker.mpr (congrArg Subtype.val inRange)

/-- Exact budget for fixed scalar linear readings when their rows can be freely chosen.
    The rank of the stacked shifted forms counts shared information across regions. -/
theorem scalar_probe_budget_iff [FiniteDimensional ℝ V]
    (G : BilinForm ℝ V) (H : Region → BilinForm ℝ V) (hg : G.IsSymm)
    (hh : ∀ i, (H i).IsSymm) (positive : ∀ z : V, z ≠ 0 → 0 < G z z) (budget : ℕ) :
    (∃ n ≤ budget, ∃ readout : V →ₗ[ℝ] (Fin n → ℝ), ∀ i, Determines readout G (H i)) ↔
      ∃ μ, Module.finrank ℝ (LinearMap.range (shiftedRows G H μ)) ≤ budget := by
  constructor
  · rintro ⟨n, hn, readout, det⟩
    obtain ⟨μ, ker⟩ := (family_iff_kernel G H hg hh positive readout).mp det
    exact ⟨μ, (rows_fit_budget _ _).mp ⟨n, hn, readout, ker⟩⟩
  · rintro ⟨μ, rank⟩
    obtain ⟨n, hn, readout, ker⟩ := (rows_fit_budget _ _).mpr rank
    exact ⟨n, hn, readout, (family_iff_kernel G H hg hh positive readout).mpr ⟨μ, ker⟩⟩

/-- Existing signed readings are retained. Only the rank of the shifted rows on the
    existing hidden space consumes the additional independently chosen scalar readings. -/
theorem additional_probe_budget_iff [FiniteDimensional ℝ V]
    (G : BilinForm ℝ V) (H : Region → BilinForm ℝ V) (hg : G.IsSymm)
    (hh : ∀ i, (H i).IsSymm) (positive : ∀ z : V, z ≠ 0 → 0 < G z z)
    (existing : V →ₗ[ℝ] Y) (budget : ℕ) :
    (∃ n ≤ budget, ∃ extra : V →ₗ[ℝ] (Fin n → ℝ),
      ∀ i, Determines (existing.prod extra) G (H i)) ↔
      ∃ μ, Module.finrank ℝ (LinearMap.range ((shiftedRows G H μ).domRestrict existing.ker)) ≤ budget := by
  classical
  constructor
  · rintro ⟨n, hn, extra, det⟩
    obtain ⟨μ, ker⟩ := (family_iff_kernel G H hg hh positive _).mp det
    refine ⟨μ, (rows_fit_budget _ _).mp ⟨n, hn, extra.domRestrict existing.ker, ?_⟩⟩
    intro z hz
    exact ker (by rw [LinearMap.ker_prod]; exact ⟨z.property, hz⟩)
  · rintro ⟨μ, rank⟩
    obtain ⟨n, hn, onKernel, ker⟩ := (rows_fit_budget _ _).mpr rank
    obtain ⟨project, leftInverse⟩ := existing.ker.subtype.exists_leftInverse_of_injective existing.ker.ker_subtype
    let extra := onKernel.comp project
    refine ⟨n, hn, extra, (family_iff_kernel G H hg hh positive _).mpr ⟨μ, ?_⟩⟩
    intro z hz
    rw [LinearMap.ker_prod] at hz
    let v : existing.ker := ⟨z, hz.1⟩
    have fixedPoint : project z = v := DFunLike.congr_fun leftInverse v
    have invisible : onKernel (project z) = 0 := LinearMap.mem_ker.mp hz.2
    rw [fixedPoint] at invisible
    exact ker (LinearMap.mem_ker.mpr invisible)

end ProbeBudget

/-- A relative form bound certifies the decoder against represented currents.
The total-energy read and the evaluated readout quadratic have separate error bounds. -/
theorem decoder_error (G H : BilinForm ℝ V) (readout : V →ₗ[ℝ] Y) (C : BilinForm ℝ Y)
    (μ ε : ℝ) (model : ∀ x, |H x x - μ * G x x - C (readout x) (readout x)| ≤ ε * G x x)
    (x : V) {energy correction energyError correctionError : ℝ}
    (measuredEnergy : |G x x - energy| ≤ energyError)
    (measuredCorrection : |C (readout x) (readout x) - correction| ≤ correctionError) :
    |H x x - (μ * energy + correction)| ≤ ε * G x x + |μ| * energyError + correctionError := by
  let observed := C (readout x) (readout x)
  have split : H x x - (μ * energy + correction) =
      (H x x - μ * G x x - observed + μ * (G x x - energy)) + (observed - correction) := by
    ring
  have scaled : |μ * (G x x - energy)| ≤ |μ| * energyError := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left measuredEnergy (abs_nonneg _)
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (model x) scaled)) measuredCorrection)

/-- Measurement error is amplified by the observed readout as well as its own radius. -/
theorem quadratic_readout_error {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (C : BilinForm ℝ Z) (symmetric : C.IsSymm) {bound radius : ℝ}
    (nonnegative : 0 ≤ bound) (bilinear : ∀ u v, |C u v| ≤ bound * ‖u‖ * ‖v‖)
    (exactReadout observed : Z) (noise : ‖exactReadout - observed‖ ≤ radius) :
    |C exactReadout exactReadout - C observed observed| ≤
      bound * radius * (2 * ‖observed‖ + radius) := by
  let d := exactReadout - observed
  have split : exactReadout = observed + d := by
    dsimp [d]
    abel
  have difference : C exactReadout exactReadout - C observed observed =
      2 * C observed d + C d d := by
    rw [split, translate C symmetric]
    ring
  have mixed : |C observed d| ≤ bound * ‖observed‖ * radius :=
    (bilinear _ _).trans (mul_le_mul_of_nonneg_left noise (mul_nonneg nonnegative (norm_nonneg _)))
  have own : |C d d| ≤ bound * radius * radius :=
    (bilinear _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left noise nonnegative) noise (norm_nonneg _)
      (mul_nonneg nonnegative ((norm_nonneg _).trans noise)))
  rw [difference]
  calc
    _ ≤ |2 * C observed d| + |C d d| := abs_add_le _ _
    _ ≤ 2 * (bound * ‖observed‖ * radius) + bound * radius * radius := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left mixed (by norm_num)) own
    _ = _ := by ring

/-- The heat of one scalar current functional, as a positive semidefinite owner form. -/
noncomputable def squareForm (f : V →ₗ[ℝ] ℝ) : BilinForm ℝ V := f.smulRight f

theorem squareForm_apply (f : V →ₗ[ℝ] ℝ) (x y : V) :
    squareForm f x y = f x * f y := rfl

theorem squareForm_symmetric (f : V →ₗ[ℝ] ℝ) : (squareForm f).IsSymm :=
  ⟨fun x y => mul_comm (f x) (f y)⟩

/-- An exact scalar factor with a quarter-unit readout error attains the quadratic noise bound. -/
theorem exact_factor_readout_control :
    let readout : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    let H := squareForm readout
    (∀ x : ℝ, H x x = H (readout x) (readout x)) ∧
      |H 1 1 - H (3 / 4) (3 / 4)| = (1 / 4 : ℝ) * (2 * (3 / 4) + 1 / 4) ∧
      (1 / 4 : ℝ) * (2 * (3 / 4) + 1 / 4) = 7 / 16 := by
  dsimp [squareForm_apply]
  norm_num

/-- In a hidden space of dimension at least two, even the centered positive-radius
    shell determines a rank-one owner's heat only if the signed factor vanishes there. -/
theorem rank_one_centered_iff [FiniteDimensional ℝ V] (G : BilinForm ℝ V) (hg : G.IsSymm)
    (positive : ∀ z : V, z ≠ 0 → 0 < G z z) (K : Submodule ℝ V)
    (large : 1 < Module.finrank ℝ K) (f : V →ₗ[ℝ] ℝ) {b : ℝ} (hb : 0 < b) :
    (∃ value, ConstantOnShell G (squareForm f) K 0 b value) ↔ K ≤ f.ker := by
  constructor
  · rintro ⟨value, shell⟩
    have parts := (constantOnShell_iff G (squareForm f) hg (squareForm_symmetric f) K
      (fun z _ => positive z) 0 hb value).mp shell
    have diagonal (z : V) (hz : z ∈ K) : f z * f z = (value/b)*G z z := by
      simpa only [squareForm_apply, map_zero, mul_zero, sub_zero] using parts.2 z hz z hz
    let restricted := f.domRestrict K
    have one : Module.finrank ℝ (LinearMap.range restricted) ≤ 1 := by
      simpa using (LinearMap.range restricted).finrank_le
    have dim := restricted.finrank_range_add_finrank_ker
    have kernelPositive : 0 < Module.finrank ℝ restricted.ker := by omega
    obtain ⟨v, vn⟩ := (Module.finrank_pos_iff_exists_ne_zero.mp kernelPositive)
    have nonzero : (v.val : V) ≠ 0 := fun eq => vn (Subtype.ext (Subtype.ext eq))
    have gone : f (v.val : V) = 0 := LinearMap.mem_ker.mp v.property
    have sample := diagonal (v.val : V) v.val.property
    rw [gone, zero_mul] at sample
    have zeroSlope := (mul_eq_zero.mp sample.symm).resolve_right (positive _ nonzero).ne'
    intro z hz
    have vanishes := diagonal z hz
    rw [zeroSlope, zero_mul] at vanishes
    exact LinearMap.mem_ker.mpr (mul_self_eq_zero.mp vanishes)
  · intro ker
    refine ⟨0, fun z hz _ => ?_⟩
    simp [squareForm_apply, LinearMap.mem_ker.mp (ker hz)]

/-- If the rank-one regional factors jointly separate every current, a single
    centered shell can identify all their squares only with at most one hidden dimension. -/
theorem rank_one_family_hidden_le_one {Region : Type*} [FiniteDimensional ℝ V]
    (G : BilinForm ℝ V) (hg : G.IsSymm) (positive : ∀ z : V, z ≠ 0 → 0 < G z z)
    (K : Submodule ℝ V) (f : Region → V →ₗ[ℝ] ℝ)
    (separate : ∀ z, (∀ i, f i z = 0) → z = 0) {b : ℝ} (hb : 0 < b)
    (known : ∀ i, ∃ value, ConstantOnShell G (squareForm (f i)) K 0 b value) :
    Module.finrank ℝ K ≤ 1 := by
  by_contra! large
  have gone (i) := (rank_one_centered_iff G hg positive K large (f i) hb).mp (known i)
  have bottom : K = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    exact (Submodule.mem_bot ℝ).mpr (separate z fun i => LinearMap.mem_ker.mp (gone i hz))
  have zeroDim : Module.finrank ℝ K = 0 := by rw [bottom]; exact finrank_bot ..
  omega

namespace ThreeCoordinates

abbrev Current := Fin 3 → ℝ

def coord (i : Fin 3) : Current →ₗ[ℝ] ℝ := LinearMap.proj i

noncomputable def owner (i : Fin 3) : BilinForm ℝ Current := squareForm (coord i)
noncomputable def total : BilinForm ℝ Current := owner 0 + owner 1 + owner 2
noncomputable def regional : BilinForm ℝ Current := (1/2 : ℝ) • owner 1 + owner 2
noncomputable def mixed : Current →ₗ[ℝ] ℝ := coord 0 - coord 2

theorem owner_apply (i : Fin 3) (x y : Current) : owner i x y = x i * y i := rfl

theorem total_apply (x y : Current) : total x y = x 0*y 0 + x 1*y 1 + x 2*y 2 := rfl

theorem regional_apply (x y : Current) : regional x y = (1/2 : ℝ)* (x 1*y 1) + x 2*y 2 := rfl

theorem coordinate_partition (x : Current) :
    (∀ i, 0 ≤ owner i x x) ∧ owner 0 x x + owner 1 x x + owner 2 x x = total x x :=
  ⟨fun i => mul_self_nonneg (x i), rfl⟩

theorem regional_bounds (x : Current) : 0 ≤ regional x x ∧ regional x x ≤ total x x := by
  rw [regional_apply, total_apply]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem third_entry (a b c : ℝ) : (![a,b,c] : Current) 2 = c := rfl

private theorem total_symm : total.IsSymm :=
  ((squareForm_symmetric (coord 0)).add (squareForm_symmetric (coord 1))).add
    (squareForm_symmetric (coord 2))

private theorem total_positive (x : Current) (ne : x ≠ 0) : 0 < total x x := by
  rw [total_apply]
  by_contra! nonpos
  have zeros (i : Fin 3) : x i = 0 := by
    apply mul_self_eq_zero.mp
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact ne (funext zeros)

/-- A mixed reading leaves two independent hidden coordinates on its zero fiber. -/
theorem mixed_plane (a b : ℝ) :
    mixed ![a,b,a] = 0 ∧ regional ![a,b,a] ![a,b,a] = total ![a,b,a] ![a,b,a] / 2 := by
  change a-a = 0 ∧ (1/2 : ℝ)*(b*b) + a*a = (a*a+b*b+a*a)/2
  constructor <;> ring

theorem mixed_centered_shell (b : ℝ) : ConstantOnShell total regional mixed.ker 0 b (b/2) := by
  intro z hz energy
  have eq : z 0 - z 2 = 0 := LinearMap.mem_ker.mp hz
  rw [zero_add, regional_apply, ← energy, total_apply, sub_eq_zero.mp eq]
  ring

/-- The same mixed readout fails at a nonzero reading: both currents have total
    energy four and signed reading two, while the regional heat ranges from zero to four. -/
theorem mixed_nonzero_transcript :
    let x : Current := ![2,0,0]
    let y : Current := ![0,0,-2]
    mixed x = 2 ∧ mixed y = 2 ∧ total x x = 4 ∧ total y y = 4 ∧
      regional x x = 0 ∧ regional y y = 4 := by
  norm_num [mixed, coord, regional_apply, total_apply, third_entry]

private theorem scalar_readout_leaves_plane (readout : Current →ₗ[ℝ] ℝ) :
    1 < Module.finrank ℝ readout.ker := by
  have rank := readout.finrank_range_add_finrank_ker
  have one : Module.finrank ℝ (LinearMap.range readout) ≤ 1 := by
    simpa using (LinearMap.range readout).finrank_le
  rw [show Module.finrank ℝ Current = 3 from Module.finrank_fin_fun ℝ] at rank
  omega

/-- The mixed centered success cannot be made uniform by choosing a different scalar
    reading. The three distinct diagonal weights leave at most one hidden eigendirection. -/
theorem regional_no_single_uniform_probe (readout : Current →ₗ[ℝ] ℝ) :
    ¬ Determines readout total regional := by
  intro det
  have rs : regional.IsSymm :=
    ((squareForm_symmetric (coord 1)).smul (1/2 : ℝ)).add (squareForm_symmetric (coord 2))
  obtain ⟨μ, ker⟩ := (determines_iff_kernel total regional total_symm rs total_positive readout).mp det
  let weight : Fin 3 → ℝ := ![0,1/2,1]
  have distinct : Function.Injective weight := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [weight, third_entry] at eq
  have eigen (z : Current) (hz : z ∈ readout.ker) (i : Fin 3) : (weight i-μ) * z i = 0 := by
    have row (v : Current) : regional z v - μ * total z v = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp (ker hz)) v
    have x := row ![1,0,0]
    have y := row ![0,1,0]
    have t := row ![0,0,1]
    norm_num [regional_apply, total_apply, third_entry] at x y t
    fin_cases i
    · change (0-μ)*z 0=0
      rcases x with h | h <;> rw [h] <;> ring
    · change (1/2-μ)*z 1=0; linarith only [y]
    · change (1-μ)*z 2=0; linarith only [t]
  obtain ⟨i, remaining⟩ : ∃ i : Fin 3, ∀ j ≠ i, weight j ≠ μ := by
    by_cases found : ∃ i, weight i = μ
    · obtain ⟨i, matchAt⟩ := found
      exact ⟨i, fun j ne eq => ne (distinct (eq.trans matchAt.symm))⟩
    · exact ⟨0, fun j _ eq => found ⟨j, eq⟩⟩
  have onlyOne : Function.Injective ((coord i).domRestrict readout.ker) := by
    intro z w eq
    apply Subtype.ext
    funext j
    by_cases ji : j = i
    · subst j; exact eq
    · have kill (v : readout.ker) : v.val j = 0 :=
        (mul_eq_zero.mp (eigen v v.property j)).resolve_left (sub_ne_zero.mpr (remaining j ji))
      rw [kill z, kill w]
  have small : Module.finrank ℝ readout.ker ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective onlyOne
  exact (not_lt_of_ge small) (scalar_readout_leaves_plane readout)

theorem regional_two_uniform_probes : Determines ((coord 0).prod (coord 2)) total regional := by
  intro x y readings energy
  have first : x 0 = y 0 := congrArg Prod.fst readings
  have last : x 2 = y 2 := congrArg Prod.snd readings
  simp only [total_apply, first, last] at energy
  simp only [regional_apply, last]
  linarith

/-- Exact total energy, the measured middle coordinate, and identical zero signed
    regional corrections can all coincide while the regional heat differs. -/
theorem zero_adjoint_correction :
    let c : Current := ![0,1,0]
    let x : Current := ![1,1,0]
    let y : Current := ![0,1,1]
    coord 1 x = coord 1 y ∧ total x x = 2 ∧ total y y = 2 ∧
      regional c (x-c) = 0 ∧ regional c (y-c) = 0 ∧
      regional x x = 1/2 ∧ regional y y = 3/2 := by
  norm_num [coord, regional_apply, total_apply, Pi.sub_apply, third_entry]

theorem each_owner_one_probe (i : Fin 3) : Determines (coord i) total (owner i) := by
  intro x y same _
  change x i = y i at same
  simp only [owner_apply, same]

/-- Two individual coordinates each suffice for their own owner square. No single
    scalar reading can determine both squares even on its zero-readout unit shell.
    The three nonnegative coordinate squares partition the supplied total. -/
theorem two_owners_no_single_probe (readout : Current →ₗ[ℝ] ℝ) :
    ¬ ((∃ a, ConstantOnShell total (owner 0) readout.ker 0 1 a) ∧
       (∃ b, ConstantOnShell total (owner 1) readout.ker 0 1 b)) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have all (i : Fin 3) : ∃ c, ConstantOnShell total (owner i) readout.ker 0 1 c := by
    fin_cases i
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩
    · refine ⟨1-a-b, fun z hz e => ?_⟩
      have e₀ := ha z hz e
      have e₁ := hb z hz e
      simp only [zero_add, owner_apply] at e₀ e₁ ⊢
      change z 2 * z 2 = 1-a-b
      rw [total_apply] at e
      linarith
  have small := rank_one_family_hidden_le_one total total_symm total_positive readout.ker coord
    (fun z h => funext h) zero_lt_one all
  exact (not_lt_of_ge small) (scalar_readout_leaves_plane readout)

end ThreeCoordinates

namespace JointImage

/-- A homogeneous positive regional partition on two current coordinates. -/
noncomputable def first (x y : ℝ) : ℝ := (3*x^2+y^2)/6
noncomputable def second (x y : ℝ) : ℝ := (x^2+(x+y)^2+y^2)/6
noncomputable def third (x y : ℝ) : ℝ := ((x-y)^2+2*y^2)/6

theorem partition (x y : ℝ) : 0 ≤ first x y ∧ 0 ≤ second x y ∧ 0 ≤ third x y ∧
    first x y + second x y + third x y = x^2+y^2 := by
  dsimp only [first, second, third]
  exact ⟨by positivity, by positivity, by positivity, by ring⟩

theorem circle_constraint (x y : ℝ) (energy : x^2+y^2=1) :
    (first x y-1/3)^2 + (second x y-1/3)^2 = 1/36 := by
  calc
    _ = (first x y-(x^2+y^2)/3)^2 + (second x y-(x^2+y^2)/3)^2 := by rw [energy]
    _ = (x^2+y^2)^2/36 := by unfold first second; ring
    _ = _ := by rw [energy]; norm_num

theorem equal_allocation_unattainable :
    ¬ ∃ x y, x^2+y^2=1 ∧ first x y=1/3 ∧ second x y=1/3 := by
  rintro ⟨x,y,e,h₁,h₂⟩
  have h := circle_constraint x y e
  norm_num [h₁,h₂] at h

/-- Every valid linear interval over the same unit sphere admits the equal
    allocation. Its midpoint is witnessed by the two coordinate currents. -/
theorem equal_allocation_passes_linear_bounds (a b c lo hi : ℝ)
    (valid : ∀ x y : ℝ, x^2+y^2=1 →
      lo ≤ a*first x y + b*second x y + c*third x y ∧
        a*first x y + b*second x y + c*third x y ≤ hi) :
    lo ≤ (a+b+c)/3 ∧ (a+b+c)/3 ≤ hi := by
  have left := valid 1 0 (by norm_num)
  have right := valid 0 1 (by norm_num)
  norm_num [first, second, third] at left right
  constructor <;> linarith [left.1, left.2, right.1, right.2]

end JointImage

end Mhd.RegionalHeatInformation
