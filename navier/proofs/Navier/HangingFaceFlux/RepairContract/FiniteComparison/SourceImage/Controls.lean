import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.Image
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.LiftCertificate
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0BudgetGeometry
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0BudgetWitness
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Detection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Exact source-image controls. In `ℝ³` the angle `4/3` and unique lift cost `3/2` differ, so the
relative tail is sufficient and not necessary; the lift certificate passes at `4/3`. Sign and
residual controls show what the lift factor, the tail factor and the witness rule need. A projected
line leaves `V ⊓ G`. The frozen RT₀ witness is scored on the physical broken RT₀ projection of the
measured gradient of `xy`. The order-zero rationals here are arithmetic only. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.Controls

noncomputable section

section Lines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sq_hyperplane (k u : E) :
    ‖(ℝ ∙ k)ᗮ.starProjection u‖ ^ 2 = ‖u‖ ^ 2 - inner ℝ k u ^ 2 / ‖k‖ ^ 2 := by
  have h := (ℝ ∙ k).norm_sq_eq_add_norm_sq_starProjection u
  rw [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at h
  rcases eq_or_ne ‖k‖ 0 with hk | hk
  · rw [hk] at h ⊢
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, mul_zero,
      zero_add] at h ⊢
    linarith
  · field_simp at h ⊢
    linarith

end Lines

namespace AngleLift

abbrev Space := EuclideanSpace ℝ (Fin 3)

def e₀ : Space := !₂[1, 0, 0]
def e₁ : Space := !₂[0, 1, 0]
def e₂ : Space := !₂[0, 0, 1]
/-- The second spanning vector `(1, 0, 1)` of `W`. -/
def diagonal : Space := !₂[1, 0, 1]
/-- The normal `(1, 0, -1)` of `W`. -/
def tilt : Space := !₂[1, 0, -1]
/-- The source `g = (1, 1, 1)`. -/
def source : Space := !₂[1, 1, 1]
/-- The projected output `u = (1, 1, 0)`. -/
def output : Space := !₂[1, 1, 0]

/-- The represented plane `span {e₀, e₁}`, as a hyperplane. -/
abbrev V : Submodule ℝ Space := (ℝ ∙ e₂)ᗮ
/-- The weak plane `span {(1, 0, 1), e₁}`, as a hyperplane. -/
abbrev W : Submodule ℝ Space := (ℝ ∙ tilt)ᗮ

private theorem mem_V (x : Space) : x ∈ V ↔ x 2 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [e₂, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem mem_W (x : Space) : x ∈ W ↔ x 0 = x 2 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [tilt, PiLp.inner_apply, Fin.sum_univ_succ]
  constructor <;> intro h <;> linarith

theorem V_eq_span : V = Submodule.span ℝ {e₀, e₁} := by
  apply le_antisymm
  · intro x hx
    rw [mem_V] at hx
    refine Submodule.mem_span_pair.mpr ⟨x 0, x 1, ?_⟩
    ext i
    fin_cases i <;> simp [e₀, e₁, hx]
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl) <;> simp [mem_V, e₀, e₁]

theorem W_eq_span : W = Submodule.span ℝ {diagonal, e₁} := by
  apply le_antisymm
  · intro x hx
    rw [mem_W] at hx
    refine Submodule.mem_span_pair.mpr ⟨x 0, x 1, ?_⟩
    ext i
    fin_cases i <;> simp [diagonal, e₁, hx]
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl) <;> simp [mem_W, diagonal, e₁]

private theorem projV (x : Space) : V.starProjection x = !₂[x 0, x 1, 0] := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · simp [mem_V]
  · have h : x - !₂[x 0, x 1, 0] = x 2 • e₂ := by
      ext i
      fin_cases i <;> simp [e₂]
    rw [h]
    exact Submodule.le_orthogonal_orthogonal _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem source_mem : source ∈ W := by simp [mem_W, source]

private theorem project_source : V.starProjection source = output := by
  rw [projV]
  ext i
  fin_cases i <;> simp [source, output]

private theorem output_sq : ‖output‖ ^ 2 = 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [output, Fin.sum_univ_succ]

private theorem source_sq : ‖source‖ ^ 2 = 3 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [source, Fin.sum_univ_succ]

private theorem tail_sq : ‖source - output‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [source, output, Fin.sum_univ_succ]

private theorem weak_output_sq : ‖W.starProjection output‖ ^ 2 = 3 / 2 := by
  rw [norm_sq_hyperplane, output_sq, EuclideanSpace.real_norm_sq_eq]
  norm_num [tilt, output, PiLp.inner_apply, Fin.sum_univ_succ]

/-- Angle and lift cost differ. `g = (1, 1, 1)` is the unique weak lift of `u = (1, 1, 0)`, with
`‖u‖² / ‖P_W u‖² = 4/3` and `‖g‖² / ‖u‖² = 3/2`. The tail test fails at `c² = 4/3` although the
comparison holds there, with equality. -/
theorem liftCost_ne_angle_control :
    source ∈ W ∧ V.starProjection source = output ∧
      (∀ g ∈ W, V.starProjection g = output → g = source) ∧
      3 * ‖output‖ ^ 2 = 4 * ‖W.starProjection output‖ ^ 2 ∧
      2 * ‖source‖ ^ 2 = 3 * ‖output‖ ^ 2 ∧
      ¬ ‖source - output‖ ^ 2 ≤ (4 / 3 - 1) * ‖output‖ ^ 2 ∧
      ‖output‖ ^ 2 = 4 / 3 * ‖W.starProjection output‖ ^ 2 := by
  refine ⟨source_mem, project_source, fun g hg hp => ?_, ?_, ?_, ?_, ?_⟩
  · rw [projV] at hp
    have h0 := congrArg (fun v : Space => v 0) hp
    have h1 := congrArg (fun v : Space => v 1) hp
    simp only [output, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h2 := (mem_W g).mp hg
    ext i
    fin_cases i <;> simp [source, h0, h1, ← h2]
  · rw [output_sq, weak_output_sq]
    norm_num
  · rw [source_sq, output_sq]
    norm_num
  · rw [tail_sq, output_sq]
    norm_num
  · rw [output_sq, weak_output_sq]
    norm_num

/-- The one-dimensional image basis `u`. -/
def image : Fin 1 → Space := ![output]
/-- The conforming tests `(1, 0, 1)` and `e₁`. -/
def tests : Fin 2 → Space := ![diagonal, e₁]

def imageGram : Matrix (Fin 1) (Fin 1) ℝ := !![2]
def testGram : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
def crossGram : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
/-- The exact solve `H⁻¹ B`. -/
def solve : Matrix (Fin 2) (Fin 1) ℝ := !![1 / 2; 1]

private theorem image_rows (i l : Fin 1) : imageGram i l = inner ℝ (image i) (image l) := by
  fin_cases i
  fin_cases l
  norm_num [imageGram, image, output, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

private theorem test_rows (j k : Fin 2) : testGram j k = inner ℝ (tests j) (tests k) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [testGram, tests, diagonal, e₁, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_succ]

private theorem cross_rows (j : Fin 2) (i : Fin 1) :
    crossGram j i = inner ℝ (tests j) (image i) := by
  fin_cases j <;> fin_cases i <;>
    norm_num [crossGram, tests, image, diagonal, e₁, output, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem tests_conform (j : Fin 2) : tests j ∈ W := by
  fin_cases j <;> simp [tests, mem_W, diagonal, e₁]

/-- The lift certificate on the same data with `R = H⁻¹ B`: `(4/3) L - A = 0`. -/
def passCertificate : LiftCertificate W image tests (4 / 3) where
  A := imageGram
  H := testGram
  B := crossGram
  R := solve
  image := image_rows
  test := test_rows
  cross := cross_rows
  conforming := tests_conform
  nonneg := by norm_num
  domination := by
    have h : (4 / 3 : ℝ) • liftLower crossGram solve testGram - imageGram = 0 := by
      ext i l
      fin_cases i
      fin_cases l
      norm_num [liftLower, crossGram, solve, testGram, imageGram, Matrix.mul_apply,
        Fin.sum_univ_succ]
    rw [h]
    exact Matrix.PosSemidef.zero

/-- The lift certificate passes at `c² = 4/3`. No certificate on these rows exists at `5/4`, and
no certificate at any admissible factor has `R = 0`. -/
theorem lift_certificate_control :
    passCertificate.R = solve ∧
      ‖output‖ ^ 2 ≤ 4 / 3 * ‖W.starProjection output‖ ^ 2 ∧
      IsEmpty (LiftCertificate W image tests (5 / 4)) ∧
      ∀ (κ : ℝ) (cert : LiftCertificate W image tests κ), cert.R ≠ 0 := by
  have hu : output ∈ Submodule.span ℝ (Set.range image) :=
    Submodule.subset_span ⟨0, rfl⟩
  refine ⟨rfl, passCertificate.detects_span hu, ⟨fun cert => ?_⟩, fun κ cert hR => ?_⟩
  · have h := cert.detects_span hu
    rw [output_sq, weak_output_sq] at h
    norm_num at h
  · have hd := cert.domination
    rw [hR] at hd
    have h := hd.diag_nonneg (i := 0)
    have hA : cert.A 0 0 = 2 := by
      rw [cert.image, real_inner_self_eq_norm_sq]
      exact output_sq
    simp [liftLower, hA] at h
    norm_num at h

/-- Why `LiftCertificate.nonneg` is needed. At `κ = -1` all other fields hold on exact rows and
domination is even strict. A zero image vector then has rank zero, and a unit image vector with
`R = 3` fails the comparison. -/
theorem negative_factor_domination_control :
    ((∀ i l : Fin 1, !![(0 : ℝ)] i l = inner ℝ (![(0 : Space)] i) (![(0 : Space)] l)) ∧
      (∀ j k : Fin 1, !![(1 : ℝ)] j k = inner ℝ (![e₁] j) (![e₁] k)) ∧
      (∀ j i : Fin 1, !![(0 : ℝ)] j i = inner ℝ (![e₁] j) (![(0 : Space)] i)) ∧ e₁ ∈ W ∧
      ((-1 : ℝ) • liftLower !![(0 : ℝ)] !![1] !![1] - !![0]).PosDef ∧
      ¬ LinearIndependent ℝ ![(0 : Space)]) ∧
    ((∀ i l : Fin 1, !![(1 : ℝ)] i l = inner ℝ (![e₁] i) (![e₁] l)) ∧
      ((-1 : ℝ) • liftLower !![(1 : ℝ)] !![3] !![1] - !![1]).PosDef ∧
      ¬ ‖e₁‖ ^ 2 ≤ -1 * ‖W.starProjection e₁‖ ^ 2) := by
  have he : ‖e₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [e₁, Fin.sum_univ_succ]
  have hunit (j k : Fin 1) : !![(1 : ℝ)] j k = inner ℝ (![e₁] j) (![e₁] k) := by
    fin_cases j
    fin_cases k
    simp [he]
  have hrank : ((-1 : ℝ) • liftLower !![(0 : ℝ)] !![1] !![1] - !![0]) =
      Matrix.diagonal fun _ => 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [liftLower, Matrix.mul_apply]
  have hcomp : ((-1 : ℝ) • liftLower !![(1 : ℝ)] !![3] !![1] - !![1]) =
      Matrix.diagonal fun _ => 2 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [liftLower, Matrix.mul_apply]
  refine ⟨⟨fun i l => ?_, hunit, fun j i => ?_, by simp [mem_W, e₁], ?_, fun hli => ?_⟩,
    hunit, ?_, fun hle => ?_⟩
  · fin_cases i
    fin_cases l
    simp
  · fin_cases j
    fin_cases i
    simp
  · rw [hrank]
    exact Matrix.PosDef.diagonal fun _ => one_pos
  · exact hli.ne_zero 0 rfl
  · rw [hcomp]
    exact Matrix.PosDef.diagonal fun _ => two_pos
  · rw [he] at hle
    nlinarith [sq_nonneg ‖W.starProjection e₁‖]

/-- The sign in `comparison_of_relative_tail` is necessary. For `g = e₁ ∈ V ⊓ W` the tail holds at
`c = -2` while `‖u‖ ≤ -2 ‖P_W u‖` fails. -/
theorem tail_sign_control :
    e₁ ∈ W ∧ ‖e₁ - V.starProjection e₁‖ ^ 2 ≤ ((-2 : ℝ) ^ 2 - 1) * ‖V.starProjection e₁‖ ^ 2 ∧
      ¬ ‖V.starProjection e₁‖ ≤ -2 * ‖W.starProjection (V.starProjection e₁)‖ := by
  have hp : V.starProjection e₁ = e₁ := by
    rw [projV]
    ext i
    fin_cases i <;> simp [e₁]
  have he : ‖e₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [e₁, Fin.sum_univ_succ]
  refine ⟨by simp [mem_W, e₁], ?_, fun h => ?_⟩
  · rw [hp, sub_self, norm_zero, he]
    norm_num
  · rw [hp] at h
    nlinarith [norm_nonneg (W.starProjection e₁), norm_nonneg e₁]

end AngleLift

namespace ResidualIdentification

abbrev Space := EuclideanSpace ℝ (Fin 2)

def a₁ : Space := !₂[1, 0]
def a₂ : Space := !₂[0, 1]
/-- The represented and weak line `V = W = span {a₁}`. -/
abbrev L : Submodule ℝ Space := ℝ ∙ a₁

/-- `relative_tail_witness_check` bounds the projected residual, not a candidate's mismatch. With
`g = a₁`, `ξ = a₁ + a₂` and `c = 1` the tail holds and the check passes with score `1`, but a
candidate equal to the anchor has squared mismatch `‖ξ‖² = 2` and fails the submitted check. -/
theorem tail_witness_needs_residual_identification :
    a₁ ∈ L ∧ a₁ + a₂ - L.starProjection a₁ ∈ Lᗮ ∧
      ‖a₁ - L.starProjection a₁‖ ^ 2 ≤ ((1 : ℝ) ^ 2 - 1) * ‖L.starProjection a₁‖ ^ 2 ∧
      dualLower (a₁ + a₂) ((‖L.starProjection a₁‖ ^ 2 / ‖a₁‖ ^ 2) • a₁) = 1 ∧
      ‖L.starProjection a₁‖ ^ 2 ≤
        (1 : ℝ) ^ 2 * dualLower (a₁ + a₂) ((‖L.starProjection a₁‖ ^ 2 / ‖a₁‖ ^ 2) • a₁) ∧
      ¬ ‖a₁ + a₂‖ ^ 2 ≤ (1 : ℝ) ^ 2 *
        max 0 (dualLower (a₁ + a₂) ((‖L.starProjection a₁‖ ^ 2 / ‖a₁‖ ^ 2) • a₁)) := by
  have hmem : a₁ ∈ L := Submodule.mem_span_singleton_self a₁
  have hp : L.starProjection a₁ = a₁ := L.starProjection_eq_self_iff.mpr hmem
  have h1 : ‖a₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [a₁, Fin.sum_univ_succ]
  have h12 : inner ℝ a₁ a₂ = 0 := by
    norm_num [a₁, a₂, PiLp.inner_apply, Fin.sum_univ_succ]
  have hsum : ‖a₁ + a₂‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [a₁, a₂, Fin.sum_univ_succ]
  have hd : dualLower (a₁ + a₂) ((‖L.starProjection a₁‖ ^ 2 / ‖a₁‖ ^ 2) • a₁) = 1 := by
    rw [hp, h1, div_one, one_smul, dualLower, inner_add_left, real_inner_self_eq_norm_sq, h1,
      real_inner_comm, h12]
    norm_num
  refine ⟨hmem, ?_, ?_, hd, ?_, ?_⟩
  · rw [hp, add_sub_cancel_left, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact h12
  · rw [hp, sub_self, norm_zero]
    norm_num
  · rw [hd, hp, h1]
    norm_num
  · rw [hd, hsum]
    norm_num

end ResidualIdentification

namespace ImageLine

open AngleLift

/-- The line `G = span {(1, 0, 1)}`. -/
abbrev G : Submodule ℝ Space := ℝ ∙ diagonal

/-- `P_V G = span {e₀}` agrees with the image identity, while `V ⊓ G = ⊥`. -/
theorem image_control :
    G.map (V.starProjection : Space →ₗ[ℝ] Space) = ℝ ∙ e₀ ∧
      G.map (V.starProjection : Space →ₗ[ℝ] Space) = V ⊓ (V ⊓ Gᗮ)ᗮ ∧
      V ⊓ G = ⊥ ∧ e₀ ≠ 0 := by
  have hp : V.starProjection diagonal = e₀ := by
    rw [AngleLift.projV]
    ext i
    fin_cases i <;> simp [diagonal, e₀]
  refine ⟨?_, starProjection_map_eq_inf_orthogonal V G, ?_, ?_⟩
  · rw [Submodule.map_span, Set.image_singleton, ContinuousLinearMap.coe_coe, hp]
  · refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    obtain ⟨hxV, hxG⟩ := Submodule.mem_inf.mp hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hxG
    have h := (AngleLift.mem_V _).mp hxV
    simp [diagonal] at h
    rw [h, zero_smul]
  · intro h
    have := congrArg (fun v : Space => v 0) h
    simp [e₀] at this

end ImageLine

section OrderZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A weak trial `ψ ∈ Z` gives `M_Z² ‖ψ‖² ≤ ‖ξ‖² ‖ψ‖² - ⟪ξ, ψ⟫²` with `ξ = q - a`. -/
theorem weak_sq_le_of_trial (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] {a q ψ : E}
    (hψ : ψ ∈ Z) :
    minimumError Z a q ^ 2 * ‖ψ‖ ^ 2 ≤ ‖q - a‖ ^ 2 * ‖ψ‖ ^ 2 - inner ℝ (q - a) ψ ^ 2 := by
  rcases eq_or_ne ‖ψ‖ 0 with h0 | hne
  · rw [norm_eq_zero] at h0
    simp [h0]
  set s := inner ℝ (q - a) ψ / ‖ψ‖ ^ 2
  have hfeas : a + s • ψ - a ∈ Z := by
    rw [add_sub_cancel_left]
    exact Z.smul_mem s hψ
  have hle := minimumError_le Z (q := q) hfeas
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hexp : ‖q - (a + s • ψ)‖ ^ 2 = ‖q - a‖ ^ 2 - inner ℝ (q - a) ψ ^ 2 / ‖ψ‖ ^ 2 := by
    rw [show q - (a + s • ψ) = (q - a) - s • ψ by abel, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [s]
    field_simp
    ring
  have hpos : 0 < ‖ψ‖ ^ 2 := by positivity
  rw [hexp] at hsq
  have := mul_le_mul_of_nonneg_right hsq hpos.le
  rw [sub_mul, div_mul_cancel₀ _ hpos.ne'] at this
  exact this

/-- Rational identities behind the order-zero controls, as pure arithmetic: `10/3 = 25/8 + 5/24`,
the scaled-source score `375/128` meeting `25/8` at `16/15`, and the trial reductions to
`4585/1472` and `271/276`. The physical statements are in `OrderZero`. -/
theorem order_zero_rationals :
    (10 / 3 : ℝ) = 25 / 8 + 5 / 24 ∧ (5 / 24 : ℝ) = (16 / 15 - 1) * (25 / 8) ∧
      (25 / 8 : ℝ) / (10 / 3) = 15 / 16 ∧
      2 * (15 / 16) * (25 / 8) - (15 / 16 : ℝ) ^ 2 * (10 / 3) = 375 / 128 ∧
      (25 / 8 : ℝ) ^ 2 / (10 / 3) = 375 / 128 ∧ (16 / 15) * (375 / 128 : ℝ) = 25 / 8 ∧
      (25 / 8 : ℝ) - (1 / 64) ^ 2 / (23 / 960) = 4585 / 1472 ∧
      (920 / 917) * (4585 / 1472 : ℝ) = 25 / 8 ∧
      (1 : ℝ) - (1 / 48) ^ 2 / (23 / 960) = 271 / 276 ∧ (276 / 271) * (271 / 276 : ℝ) = 1 := by
  norm_num

end OrderZero

namespace RT0Frozen

open MeasureTheory
open RectangularSweep RectangularSweep.RT0BudgetGeometry
open RectangularSweep.Reflection (V square)
open OldOptimum (Faces)
open FrozenTrace (Square)

/-- The measured gradient of the potential `xy` on the five cells. -/
def gradXY : Broken V :=
  RT0Weak.gradientField (PhysicalRT0.tensor id id)
    (PhysicalRT0.tensor_smooth contDiff_id contDiff_id)

theorem gradXY_mem : gradXY ∈ RT0Weak.gradients := RT0Weak.gradient_mem _ _

/-- On every cell the measured gradient is `(y, x)`. -/
theorem gradXY_ae (i : Cell) :
    (gradXY i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] fun z => ⟨z.im, z.re⟩ := by
  filter_upwards [RT0Weak.gradientField_ae (PhysicalRT0.tensor id id)
    (PhysicalRT0.tensor_smooth contDiff_id contDiff_id) i] with z hz
  refine hz.trans ?_
  rw [PhysicalRT0.tensor_gradient contDiff_id contDiff_id]
  simp

/-- Face values of the projection (`xyMeans_eq_projection`), in the chronological cell order:
the cell means of `y` on the vertical faces and of `x` on the horizontal faces. -/
def xyMeans : Cell → Faces :=
  ![⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩, ⟨1 / 4, 1 / 4, 5 / 4, 5 / 4⟩, ⟨1 / 4, 1 / 4, 7 / 4, 7 / 4⟩,
    ⟨3 / 4, 3 / 4, 7 / 4, 7 / 4⟩, ⟨3 / 4, 3 / 4, 5 / 4, 5 / 4⟩]

private theorem sum_cells (f : Cell → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The measured gradient and the face field `xyMeans` have the same work on every RT₀ field. -/
private theorem gradXY_inner (p : Cell → Faces) :
    inner ℝ gradXY (faceField p) = inner ℝ (faceField xyMeans) (faceField p) := by
  rw [faceField_inner, PiLp.inner_apply, sum_cells]
  simp only [gradXY, faceField, PiLp.toLp_apply,
    RT0Weak.tensor_pairing _ _ contDiff_id contDiff_id, id_eq, integral_id]
  rw [show (2 : Cell) = ⟨2, by decide⟩ from rfl, show (3 : Cell) = ⟨3, by decide⟩ from rfl,
    show (4 : Cell) = ⟨4, by decide⟩ from rfl]
  norm_num [square, Square.right, Square.top, xyMeans, pairingForm, Faces.net]
  ring

/-- `xyMeans` is the physical broken RT₀ projection of the measured gradient of `xy`: it lies in
`brokenRT0` and the residual annihilates every cellwise RT₀ field. -/
theorem xyMeans_eq_projection : (RT0Weak.brokenRT0).starProjection gradXY = faceField xyMeans := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · let s : RT0Schedule.Solution := ⟨xyMeans 0, xyMeans 1, xyMeans 2, xyMeans 3, xyMeans 4⟩
    have hs : solutionFaces s = xyMeans := by
      funext i
      fin_cases i <;> rfl
    rw [← hs, solutionFaces_eq_targetFaces]
    exact RT0Weak.target_mem_brokenRT0 ⟨s.coarse, s.coeff⟩
  · intro w hw
    obtain ⟨u, rfl⟩ := hw
    change inner ℝ (gradXY - faceField xyMeans)
      (faceField fun i => (⟨u i 0, u i 1, u i 2, u i 3⟩ : Faces)) = 0
    rw [inner_sub_left, gradXY_inner, sub_self]

private theorem witness_faces : RT0BudgetWitness.field =
    faceField ![⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 1, 0, 0⟩] := rfl

/-- The frozen witness `h₀` on the projected `xy` source `u = P_V ∇(xy)`, whose computed value is
`xyMeans`. Mismatch `25/8`, work `5/8`, best score `25/64` at `s = 5/8`. Every relative check
`‖u‖² ≤ c² max 0 (dualLower u (s h₀))` needs `8 ≤ c²`, for every real `s`, so for every word
scale of `RT0Repair.witness`. -/
theorem frozen_witness_control :
    let u := (RT0Weak.brokenRT0).starProjection gradXY
    u = faceField xyMeans ∧ ‖u‖ ^ 2 = 25 / 8 ∧ inner ℝ u RT0BudgetWitness.field = 5 / 8 ∧
      ‖RT0BudgetWitness.field‖ ^ 2 = 1 ∧
      dualLower u ((5 / 8 : ℝ) • RT0BudgetWitness.field) = 25 / 64 ∧
      (∀ s : ℝ, dualLower u (s • RT0BudgetWitness.field) ≤ 25 / 64) ∧
      ‖u‖ ^ 2 = 8 * (25 / 64) ∧
      ∀ c s : ℝ, ‖u‖ ^ 2 ≤ c ^ 2 * max 0 (dualLower u (s • RT0BudgetWitness.field)) →
        8 ≤ c ^ 2 := by
  intro u
  have hu : u = faceField xyMeans := xyMeans_eq_projection
  have hn : ‖u‖ ^ 2 = 25 / 8 := by
    rw [hu, faceField_norm_sq]
    norm_num [form, xyMeans, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  have hw : inner ℝ u RT0BudgetWitness.field = 5 / 8 := by
    rw [hu, witness_faces, faceField_inner_witness]
    norm_num [xyMeans, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  have hd (s : ℝ) : dualLower u (s • RT0BudgetWitness.field) = 25 / 64 - (s - 5 / 8) ^ 2 := by
    rw [dualLower, real_inner_smul_right, hw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      RT0BudgetWitness.field_norm_sq]
    ring
  refine ⟨hu, hn, hw, RT0BudgetWitness.field_norm_sq, by rw [hd]; norm_num,
    fun s => by rw [hd]; nlinarith [sq_nonneg (s - 5 / 8)], by rw [hn]; norm_num,
    fun c s h => ?_⟩
  rw [hn, hd] at h
  have hm : max 0 (25 / 64 - (s - 5 / 8) ^ 2) ≤ 25 / 64 :=
    max_le (by norm_num) (by nlinarith [sq_nonneg (s - 5 / 8)])
  have hm0 := le_max_left (0 : ℝ) (25 / 64 - (s - 5 / 8) ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg c)]

end RT0Frozen

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.Controls
