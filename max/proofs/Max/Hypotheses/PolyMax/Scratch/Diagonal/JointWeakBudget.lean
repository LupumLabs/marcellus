import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakEvery

/-! # A necessary condition for overlap on any named sample

Count starts with a certified inverse derivative against the two
eighths. Each such start must either be removed initially or pay area
one. This applies even to a tolerance that was not supplied by a
global floor. For fixed data the depth cannot grow without limit.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakBudget

open Electrostatics RaySurface RayTrace RayAngle Resolution.SplitScale JointWeak JointWeakFloor
open JointWeakDebit JointWeakEntry Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d L J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {τ σ : ℝ} {T : Finset Space}

def Fits (p : Fin n → Space) (q : Fin n → ℝ) (σ : ℝ) (d L : ℕ) (T : Finset Space) :=
  let W := starts p q σ d T
  8 * (T.card - W.card) ≤ T.card ∧
    8 * (2^L * ∑ x ∈ W, volume (exposed p q σ d x)) ≤ (T.card : ℝ≥0∞)

def resolved (p : Fin n → Space) (q : Fin n → ℝ) (J : ℕ) (T : Finset Space) :=
  T.filter (fun x => Gain p q x J)

theorem lower (floor : Floor p q τ) (sp : 0 < σ)
    (reg : ∀ x ∈ T, Nondegenerate p q x) (hd : 2*J+32 ≤ d) :
    ((resolved p q J T).card : ℝ≥0∞) ≤ ∑ x ∈ T, volume (exposed p q σ d x) := by
  have h (x) (hx : x ∈ resolved p q J T) :
      (1:ℝ≥0∞) ≤ volume (exposed p q σ d x) := by
    obtain ⟨xt,g⟩ := Finset.mem_filter.mp hx
    rw [JointWeakEvery.entire floor sp (reg x xt) g hd,JointWeakEvery.unit]
  simpa using (Finset.sum_le_sum h).trans
    (Finset.sum_le_sum_of_subset (show resolved p q J T ⊆ T from Finset.filter_subset ..))

theorem necessary (floor : Floor p q τ) (sp : 0 < σ)
    (reg : ∀ x ∈ T, Nondegenerate p q x) (hd : 2*J+32 ≤ d) (fit : Fits p q σ d L T) :
    8 * 2^L * (resolved p q J T).card ≤ (2^L+1) * T.card := by
  let W := starts p q σ d T
  let G := resolved p q J T
  let H := resolved p q J W
  have wt : W ⊆ T := Finset.filter_subset ..
  have pay := lower floor sp (T := W) (fun _ hx => reg _ (wt hx)) hd
  have tail : 8 * (2^L * H.card) ≤ T.card := by
    exact_mod_cast (mul_le_mul_right (mul_le_mul_right pay ((2:ℝ≥0∞)^L)) 8).trans fit.2
  have inc : G ⊆ H ∪ (T \ W) := by
    intro x hx
    obtain ⟨xt,good⟩ := Finset.mem_filter.mp hx
    by_cases h : x ∈ W
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,good⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨xt,h⟩)
  have size := (Finset.card_le_card inc).trans (Finset.card_union_le ..)
  rw [Finset.card_sdiff_of_subset wt] at size
  apply (Nat.mul_le_mul_left _ size).trans
  have start : 8 * (T.card-W.card) ≤ T.card := fit.1
  calc
    _ = 2^L * (8 * (T.card-W.card)) + 8 * (2^L * H.card) := by ring
    _ ≤ 2^L * T.card + T.card := Nat.add_le_add (Nat.mul_le_mul_left _ start) tail
    _ = _ := by ring

theorem impossible (floor : Floor p q τ) (pop : T.Nonempty)
    (reg : ∀ x ∈ T, Nondegenerate p q x) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ L, ∀ σ > 0, ¬Fits p q σ d L T := by
  obtain ⟨J,all⟩ := RayShiftCross.common (z := fun x : T => x.val) fun x => reg x x.property
  refine ⟨2*J+32,?_⟩
  intro d hd L σ sp fit
  have low := necessary floor sp reg hd fit
  have eq : resolved p q J T = T :=
    Finset.filter_true_of_mem fun x hx => all ⟨x,hx⟩
  rw [eq] at low
  have fee := Nat.le_of_mul_le_mul_right low (Finset.card_pos.mpr pop)
  have := Nat.one_le_two_pow (n := L)
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakBudget
