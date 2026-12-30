import Max.Hypotheses.PolyMax.Projective.Arc
import Max.Hypotheses.PolyMax.Projective.Compact.Trapping
import Max.Hypotheses.PolyMax.Projective.Mixed

/-! # Real arcs as locally constant sign data on the pole-free chart -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n b : ℕ} {d : Fin n → ℝ} {s : Finset (Fin b)} {y : Fin b → ℂ}

private theorem arc_near (hn : NoPole d (project s y)) (i : Fin b) (hi : i ∈ s) :
    ∀ᶠ v in 𝓝 y, arc d (v i) = arc d (y i) := by
  have h (j : Fin n) : ∀ᶠ v in 𝓝 y, (form (d j) (v i)).re < 0 ↔ (form (d j) (y i)).re < 0 := by
    have nz : (form (d j) (y i)).re ≠ 0 := by
      have ne := hn i j
      rw [project_apply,if_pos hi,realPart_apply] at ne
      simpa [form,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_add] using ne
    have cont : ContinuousAt (fun v : Fin b → ℂ => (form (d j) (v i)).re) y := by
      unfold form
      fun_prop
    rcases nz.lt_or_gt with lt|gt
    · filter_upwards [cont.eventually_lt continuousAt_const lt] with v hv
      exact iff_of_true hv lt
    · filter_upwards [continuousAt_const.eventually_lt cont gt] with v hv
      exact iff_of_false (not_lt_of_ge hv.le) gt.not_gt
  filter_upwards [eventually_all.mpr h] with v hv
  exact filter_congr fun j _ => hv j

theorem sector_open (d : Fin n → ℝ) (s : Finset (Fin b))
    (p : (Fin b → Finset (Fin n)) → Prop) :
    IsOpen {y | NoPole d (project s y) ∧ p (labels d s y)} := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  have h (i : Fin b) : ∀ᶠ v in 𝓝 y, labels d s v i = labels d s y i := by
    by_cases hi : i ∈ s
    · simpa only [labels,if_pos hi] using arc_near hy.1 i hi
    · simp [labels,hi]
  filter_upwards [((noPole_open d).preimage (project s).continuous).mem_nhds hy.1,
    eventually_all.mpr h] with v hv eq
  exact ⟨hv,(funext eq).symm ▸ hy.2⟩

/-- Compactness survives restriction to any collection of label patterns. -/
theorem sector_trap {K : Set (Fin b → ℂ)} (compact : IsCompact K)
    (pole : ∀ y ∈ K, NoPole d y) (s : Finset (Fin b))
    (p : (Fin b → Finset (Fin n)) → Prop) :
    IsCompact {y ∈ K | project s y = y ∧ p (labels d s y)} := by
  have h := (compact.inter_right (isClosed_eq (project s).continuous continuous_id)).diff
    (sector_open d s (fun a => ¬p a))
  convert h using 1
  ext y
  symm
  change (y ∈ K ∧ project s y = y) ∧ ¬ (NoPole d (project s y) ∧ ¬ p (labels d s y)) ↔ _
  constructor
  · rintro ⟨⟨hy,eq⟩,no⟩
    exact ⟨hy,eq,by_contra fun bad => no ⟨eq.symm ▸ pole y hy,bad⟩⟩
  exact fun hy => ⟨⟨hy.1,hy.2.1⟩,fun bad => bad.2 hy.2.2⟩

end
end Max.Hypotheses.PolyMax.Projective
