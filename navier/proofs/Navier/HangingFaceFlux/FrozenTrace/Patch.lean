import Navier.HangingFaceFlux.FrozenTrace.Flux

/-! The coordinate test detects a fixed patch cost even with a free exterior. -/

open MeasureTheory Set
open scoped BigOperators

namespace Navier.HangingFaceFlux.FrozenTrace

noncomputable section

private def lo (i : Fin 2) : ℝ := 1 + (i.val : ℝ) / 2
private def hi (i : Fin 2) : ℝ := lo i + 1 / 2
private theorem ordered (i : Fin 2) : lo i < hi i := by unfold hi; linarith
private theorem middle : hi 0 = lo 1 := by norm_num [hi, lo]

/-- Coordinate normals on every boundary half-edge, equal to the restrictions
of the old field (1,0). Outward signs are negative on the west and south. -/
structure Frozen (t : Leaf → ℂ → ℂ) : Prop where
  west : ∀ j y, y ∈ Icc (childSquare (0,j)).bottom (childSquare (0,j)).top →
    (t (.inr (0,j)) ⟨(childSquare (0,j)).left, y⟩).re = 1
  east : ∀ j y, y ∈ Icc (childSquare (1,j)).bottom (childSquare (1,j)).top →
    (t (.inr (1,j)) ⟨(childSquare (1,j)).right, y⟩).re = 1
  south : ∀ i x, x ∈ Icc (childSquare (i,0)).left (childSquare (i,0)).right →
    (t (.inr (i,0)) ⟨x, (childSquare (i,0)).bottom⟩).im = 0
  north : ∀ i x, x ∈ Icc (childSquare (i,1)).left (childSquare (i,1)).right →
    (t (.inr (i,1)) ⟨x, (childSquare (i,1)).top⟩).im = 0

theorem inherited_frozen : Frozen (constantFlux 1) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private def eastI (t : Leaf → ℂ → ℂ) (i j : Fin 2) :=
  verticalIntegral Complex.re (t (.inr (i,j))) (hi i) (lo j) (hi j)
private def westI (t : Leaf → ℂ → ℂ) (i j : Fin 2) :=
  verticalIntegral Complex.re (t (.inr (i,j))) (lo i) (lo j) (hi j)
private def northI (t : Leaf → ℂ → ℂ) (i j : Fin 2) :=
  horizontalIntegral Complex.re (t (.inr (i,j))) (hi j) (lo i) (hi i)
private def southI (t : Leaf → ℂ → ℂ) (i j : Fin 2) :=
  horizontalIntegral Complex.re (t (.inr (i,j))) (lo j) (lo i) (hi i)

private theorem vertical_cancel {t} (ht : Admitted square t) (j : Fin 2) :
    eastI t 0 j = westI t 1 j := by
  have face : (childSquare (0,j)).verticalFace (childSquare (1,j)) := by
    change hi 0 = lo 1 ∧ max (lo j) (lo j) < min (hi j) (hi j)
    simpa using And.intro middle (ordered j)
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (ordered j).le] at hy
  have hn := ht.vertical (.inr (0,j)) (.inr (1,j)) face y (by
    change y ∈ Icc (max (lo j) (lo j)) (min (hi j) (hi j))
    simpa using hy)
  change hi 0 * _ = lo 1 * _
  exact congrArg₂ (· * ·) middle hn

private theorem horizontal_cancel {t} (ht : Admitted square t) (i : Fin 2) :
    northI t i 0 = southI t i 1 := by
  have face : (childSquare (i,0)).horizontalFace (childSquare (i,1)) := by
    change hi 0 = lo 1 ∧ max (lo i) (lo i) < min (hi i) (hi i)
    simpa using And.intro middle (ordered i)
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (ordered i).le] at hx
  have hn := ht.horizontal (.inr (i,0)) (.inr (i,1)) face x (by
    change x ∈ Icc (max (lo i) (lo i)) (min (hi i) (hi i))
    simpa using hx)
  exact congrArg (x * ·) hn

private theorem outer_east {t} (hf : Frozen t) (j : Fin 2) : eastI t 1 j = 1 := by
  calc
    _ = ∫ _ : ℝ in lo j..hi j, hi 1 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le (ordered j).le] at hy
      change hi 1 * _ = hi 1
      exact (congrArg (hi 1 * ·) (hf.east j y hy)).trans (mul_one _)
    _ = _ := by norm_num [hi, lo]

private theorem outer_west {t} (hf : Frozen t) (j : Fin 2) : westI t 0 j = 1/2 := by
  calc
    _ = ∫ _ : ℝ in lo j..hi j, lo 0 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le (ordered j).le] at hy
      change lo 0 * _ = lo 0
      exact (congrArg (lo 0 * ·) (hf.west j y hy)).trans (mul_one _)
    _ = _ := by norm_num [hi, lo]

private theorem outer_north {t} (hf : Frozen t) (i : Fin 2) : northI t i 1 = 0 := by
  calc
    _ = ∫ _ : ℝ in lo i..hi i, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (ordered i).le] at hx
      change x * _ = 0
      exact (congrArg (x * ·) (hf.north i x hx)).trans (mul_zero _)
    _ = _ := by simp

private theorem outer_south {t} (hf : Frozen t) (i : Fin 2) : southI t i 0 = 0 := by
  calc
    _ = ∫ _ : ℝ in lo i..hi i, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (ordered i).le] at hx
      change x * _ = 0
      exact (congrArg (x * ·) (hf.south i x hx)).trans (mul_zero _)
    _ = _ := by simp

/-- Testing each child with x cancels both internal coordinate faces. -/
theorem frozen_horizontal_mean {t} (ht : Admitted square t) (hf : Frozen t) :
    (∑ c : Child, ∫ z in (childSquare c).cell, (t (.inr c) z).re) = 1 := by
  have cellTest (i j : Fin 2) :
      (∫ z in (childSquare (i,j)).cell, (t (.inr (i,j)) z).re) =
        (eastI t i j - westI t i j) + (northI t i j - southI t i j) := by
    have test := ht.test_cell (.inr (i,j)) (u := Complex.re) Complex.reCLM.contDiff
    have grad (z : ℂ) : gradient Complex.re z = 1 := by
      change (⟨fderiv ℝ Complex.reCLM z 1, fderiv ℝ Complex.reCLM z Complex.I⟩ : ℂ) = 1
      rw [Complex.reCLM.fderiv]
      rfl
    simpa only [square, eastI, westI, northI, southI, hi, lo, childSquare, Square.right,
      Square.top, grad, dot, Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero] using test
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, cellTest, vertical_cancel ht, horizontal_cancel ht,
    outer_east hf, outer_west hf, outer_north hf, outer_south hf]
  ring

/-- Squared mismatch on the four children, where the potential vanishes. -/
def patchEnergy (t : Leaf → ℂ → ℂ) : ℝ :=
  ∑ c : Child, ∫ z in (childSquare c).cell, ‖t (.inr c) z‖ ^ 2

theorem inherited_patch_energy : patchEnergy (constantFlux 1) = 1 := by
  simp only [patchEnergy, constantFlux, norm_one, one_pow, Square.integral_one, childSquare]
  norm_num [Fintype.card_prod]

theorem frozen_patch_lower {t} (ht : Admitted square t) (hf : Frozen t) : 1 ≤ patchEnergy t := by
  have cellBound (c : Child) :
      2 * (∫ z in (childSquare c).cell, (t (.inr c) z).re) - (1/2 : ℝ)^2 ≤
        ∫ z in (childSquare c).cell, ‖t (.inr c) z‖ ^ 2 := by
    have hc := ht.continuousOn (.inr c)
    have h1 : ContinuousOn (fun z => (2:ℝ) * (t (.inr c) z).re) (childSquare c).closed :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc)
    have h2 : ContinuousOn (fun _ : ℂ => (1:ℝ)) (childSquare c).closed := continuousOn_const
    have mono := integral_mono ((childSquare c).integrable_cell (h1.sub h2))
      ((childSquare c).integrable_cell (hc.norm.pow 2)) (fun z => by
        change 2 * (t (.inr c) z).re - 1 ≤ ‖t (.inr c) z‖ ^ 2
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_nonneg ((t (.inr c) z).re - 1), sq_nonneg (t (.inr c) z).im])
    change (∫ z in (childSquare c).cell, 2 * (t (.inr c) z).re - 1) ≤ _ at mono
    rw [integral_sub ((childSquare c).integrable_cell h1) ((childSquare c).integrable_cell h2),
      integral_const_mul, Square.integral_one] at mono
    exact mono
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun c _ => cellBound c)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, frozen_horizontal_mean ht hf] at bound
  norm_num [patchEnergy, Fintype.card_prod] at bound ⊢
  exact bound

end

end Navier.HangingFaceFlux.FrozenTrace
