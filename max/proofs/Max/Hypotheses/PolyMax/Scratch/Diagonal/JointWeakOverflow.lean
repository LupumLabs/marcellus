import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakArea

/-! # Price many first losses on one bearing

The personal exceptional sets need no measurability assumption.
Each row gets its own measurable envelope of equal outer area.
Counting rows in those envelopes majorizes the actual multiplicity.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakOverflow

open Electrostatics RaySurface JointWeakFloor JointWeakEntry
open Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {τ : ℝ} {T : Finset Space}

def affected (E : Space → Set Plane) (T : Finset Space) (a : Plane) :=
  T.filter fun x => a ∈ E x

theorem bound (E : Space → Set Plane) (T : Finset Space) (J : ℕ) :
    (↑(J+1) : ℝ≥0∞) * volume {a | J < (affected E T a).card} ≤
      ∑ x ∈ T, volume (E x) := by
  let H := fun x => toMeasurable volume (E x)
  let f := fun x => (H x).indicator (1 : Plane → ℝ≥0∞)
  have mh (x) : MeasurableSet (H x) := measurableSet_toMeasurable ..
  have mf (x) : Measurable (f x) := measurable_one.indicator (mh x)
  have val (x) : volume (E x) = ∫⁻ a, f x a := by
    rw [← measure_toMeasurable (μ := volume) (E x)]
    exact (lintegral_indicator_one (mh x)).symm
  simp_rw [val]
  rw [← lintegral_finsetSum _ (fun x _ => mf x)]
  apply le_trans _ (mul_meas_ge_le_lintegral
    (Finset.measurable_sum T (fun x _ => mf x)) (↑(J+1) : ℝ≥0∞))
  apply mul_le_mul_right _ _
  apply measure_mono
  intro a ha
  have sub : affected E T a ⊆ affected H T a :=
    fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      subset_toMeasurable volume (E x) (Finset.mem_filter.mp hx).2⟩
  have sz : J+1 ≤ (affected H T a).card :=
    Nat.succ_le_of_lt (lt_of_lt_of_le ha (Finset.card_le_card sub))
  have eq : (∑ x ∈ T, f x a) = ↑(affected H T a).card := by
    simp [f, affected, indicator, Finset.sum_boole]
  change (↑(J+1) : ℝ≥0∞) ≤ ∑ x ∈ T, f x a
  rw [eq]
  exact_mod_cast sz

theorem price (hn : 2 ≤ n) (floor : Floor p q τ) (d J : ℕ)
    (reg : ∀ x ∈ T, Nondegenerate p q x) :
    (↑(J+1) : ℝ≥0∞) *
      volume {a | J < (affected (exposed p q τ d) T a).card} ≤
        (JointWeakArea.budget n d : ℝ≥0∞) :=
  (bound _ _ _).trans (JointWeakArea.all hn floor d reg)

theorem trim (E : Space → Set Plane) {U : Finset Space} (sub : U ⊆ T) {a : Plane} {J : ℕ}
    (few : (affected E T a).card ≤ J) :
    ∃ V ⊆ U, U.card ≤ J + V.card ∧ ∀ x ∈ V, a ∉ E x := by
  let W := affected E T a
  refine ⟨U \ W,Finset.sdiff_subset,?_,?_⟩
  · have cap := Finset.card_le_card (show U ⊆ W ∪ (U \ W) by
      intro x hx
      exact Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun h =>
        Finset.mem_sdiff.mpr ⟨hx,h⟩))
    exact cap.trans ((Finset.card_union_le ..).trans (Nat.add_le_add_right few _))
  · intro x hx ha
    have h := Finset.mem_sdiff.mp hx
    exact h.2 (Finset.mem_filter.mpr ⟨sub h.1,ha⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakOverflow
