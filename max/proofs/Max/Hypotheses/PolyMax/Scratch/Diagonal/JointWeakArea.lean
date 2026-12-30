import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakEntry
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakPrice

/-! # Bounding every named start's exposure in one sum

Charge the weak part of each active comparison surface. All original
labels are retained through the sum, including arbitrary overlaps of
their angular images. The same estimate works for any subset selected
after the array, tolerance and precision are fixed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakArea

open Electrostatics JointWeak JointWeakFloor JointWeakWall JointWeakEntry RayAtlas RayIntegral
open JointWallArea JointSpatialMass JointLimited RayRationalFrame RayShiftModel
open Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {τ : ℝ} {T : Finset Space}

def budget (n d : ℕ) := Fintype.card (Tag n) * JointWeakPrice.budget n d

theorem one (hn : 2 ≤ n) (floor : Floor p q τ) (T : Finset Space) (d : ℕ) (r : Tag n) :
    ∑ x ∈ T, volume (view p q (sectionAt p q τ d r) x) ≤
      (JointWeakPrice.budget n d : ℝ≥0∞) := by
  let w := wall p q τ d r.1 r.2
  by_cases live : Live p q w
  case neg =>
    have e : sectionAt p q τ d r = ∅ := if_neg live
    simp [e,view]
  have e : sectionAt p q τ d r = sheet p q w ∩ weak p q τ d := if_pos live
  rw [e]
  obtain ⟨A⟩ := JointWallArea.atlas live
  have ms := (JointWallArea.measured p q w).inter (JointWeakWall.measurable p q τ d)
  let B : Atlas (sheet p q w ∩ weak p q τ d) := trim A inter_subset_left ms
  have sub : sheet p q w ∩ weak p q τ d ⊆ Above p q := fun _ h => h.1.1
  apply (JointSpatialMass.sum T sub B).trans
  apply JointWeakPrice.over floor sub B _ inter_subset_right
  have ha : Fintype.card (Option (Fin n)) ≤ n^3 := by
    have h := JointThresholdArea.terms hn
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  have hi := JointWeakWall.high (NeZero.pos n) (d+3)
  exact smaller (JointPowerArea.system (JointThresholdDomain.above_open p q)
    (fun _ h => h.1) (JointWall.formula p q (small p q τ d r.1 r.2)) le_rfl ha A _
      (by omega)) inter_subset_left

theorem sum (hn : 2 ≤ n) (floor : Floor p q τ) (d : ℕ)
    (start : ∀ x ∈ T, x ∉ weak p q τ d) :
    ∑ x ∈ T, volume (exposed p q τ d x) ≤ (budget n d : ℝ≥0∞) := by
  let m (x : Space) (r : Tag n) := volume (view p q (sectionAt p q τ d r) x)
  have row (x) (hx : x ∈ T) : volume (exposed p q τ d x) ≤ ∑ r, m x r := by
    apply (measure_mono (cover (start _ hx))).trans
    simpa only [tsum_fintype] using measure_iUnion_le
      (fun r => view p q (sectionAt p q τ d r) x)
  apply (Finset.sum_le_sum row).trans
  rw [Finset.sum_comm]
  have cap := Finset.sum_le_sum (s := Finset.univ) (fun r _ => one hn floor T d r)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,budget,Nat.cast_mul] using cap

theorem all (hn : 2 ≤ n) (floor : Floor p q τ) (d : ℕ)
    (reg : ∀ x ∈ T, Nondegenerate p q x) :
    ∑ x ∈ T, volume (exposed p q τ d x) ≤ (budget n d : ℝ≥0∞) :=
  sum hn floor d (fun x hx => initial floor (reg x hx).1 d)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakArea
