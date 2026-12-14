import Navier.HangingFaceFlux.RepairContract.TargetGap.Fields

/-! Green's formula supplies weak Neumann moments on the four-child patch. -/

open MeasureTheory Set InnerProductSpace
open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.TargetGap

open FrozenTrace (Square gradient dot verticalIntegral horizontalIntegral)

noncomputable section

def boundaryWork (u : ℂ → ℝ) (b : ℝ → ℝ) : ℝ :=
  ∑ j : Fin 2, ∫ y in lo j..hi j, u ⟨1,y⟩ * b y

/-- The weak zero-load, fully prescribed normal-trace equations on the square. -/
def ContinuousFeasible (q : Field) : Prop :=
  ∀ (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u), ⟪gradientField u hu, q⟫_ℝ = boundaryWork u datum

def trialField (p : Child → RT1) : Field := field (trial p) (fun _ => (rtSmooth _ _).continuous)

def DiscreteFeasible : Set Field := {q | ∃ p, Frozen (trial p) datum ∧ q = trialField p}

private theorem cell_green {t : Child → ℂ → ℂ} {b} (h : Frozen t b) (i j : Fin 2)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫ z in (box (i,j)).cell, dot (gradient u z) (t (i,j) z)) =
    (verticalIntegral u (t (i,j)) (hi i) (lo j) (hi j) -
     verticalIntegral u (t (i,j)) (lo i) (lo j) (hi j)) +
    (horizontalIntegral u (t (i,j)) (hi j) (lo i) (hi i) -
     horizontalIntegral u (t (i,j)) (lo j) (lo i) (hi i)) := by
  have adm : FrozenTrace.Admitted (fun _ : Unit => box (i,j)) (fun _ => t (i,j)) := {
    smooth := fun _ => ⟨univ, isOpen_univ, subset_univ _, (h.smooth _).contDiffOn⟩
    div_zero := fun _ => h.div_zero _
    vertical := fun _ _ hf y _ => congrArg (fun x => (t (i,j) ⟨x,y⟩).re) hf.1
    horizontal := fun _ _ hf x _ => congrArg (fun y => (t (i,j) ⟨x,y⟩).im) hf.1 }
  exact adm.test_cell () hu

private theorem ordered (i : Fin 2) : lo i ≤ hi i := by unfold hi; linarith

theorem frozen_green {t : Child → ℂ → ℂ} {b} (h : Frozen t b)
    (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    ⟪gradientField u hu, field t (fun c => (h.smooth c).continuous)⟫_ℝ = boundaryWork u b := by
  let W := fun (i j : Fin 2) => verticalIntegral u (t (i,j)) (lo i) (lo j) (hi j)
  let E := fun (i j : Fin 2) => verticalIntegral u (t (i,j)) (hi i) (lo j) (hi j)
  let S := fun (i j : Fin 2) => horizontalIntegral u (t (i,j)) (lo j) (lo i) (hi i)
  let N := fun (i j : Fin 2) => horizontalIntegral u (t (i,j)) (hi j) (lo i) (hi i)
  have left (j) : W 0 j = 0 := by
    change (∫ y in lo j..hi j, _) = _
    rw [← intervalIntegral.integral_zero (a := lo j) (b := hi j) (E := ℝ)]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (ordered j)] at hy
    norm_num [lo, h.west j y hy]
  have right (j) : E 1 j = ∫ y in lo j..hi j, u ⟨1,y⟩ * b y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (ordered j)] at hy
    norm_num [hi, lo, h.east j y hy]
  have bottom (i) : S i 0 = 0 := by
    change (∫ x in lo i..hi i, _) = _
    rw [← intervalIntegral.integral_zero (a := lo i) (b := hi i) (E := ℝ)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (ordered i)] at hx
    norm_num [lo, h.south i x hx]
  have top (i) : N i 1 = 0 := by
    change (∫ x in lo i..hi i, _) = _
    rw [← intervalIntegral.integral_zero (a := lo i) (b := hi i) (E := ℝ)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (ordered i)] at hx
    norm_num [hi, lo, h.north i x hx]
  have middleX (j) : E 0 j = W 1 j := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (ordered j)] at hy
    norm_num [hi, lo, h.vertical j y hy]
  have middleY (i) : N i 0 = S i 1 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (ordered i)] at hx
    norm_num [hi, lo, h.horizontal i x hx]
  have cell (i j) : (∫ z in (box (i,j)).cell, dot (gradient u z) (t (i,j) z)) =
      (E i j - W i j) + (N i j - S i j) := cell_green h i j hu
  rw [gradientField, inner_field, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, cell, middleX, middleY, left, right, bottom, top,
    boundaryWork]
  ring

theorem discrete_continuous {q : Field} (h : q ∈ DiscreteFeasible) : ContinuousFeasible q := by
  obtain ⟨p, hp, rfl⟩ := h
  exact frozen_green hp

theorem inherited_discrete : trialField inherited ∈ DiscreteFeasible :=
  ⟨inherited, inherited_frozen, rfl⟩

end
end Navier.HangingFaceFlux.RepairContract.TargetGap
