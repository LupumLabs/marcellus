import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Slab

/-! # Existence without convexity

`exists_minimizer` assumes only closedness of `K`, ellipticity of `G` on `K` and a nonempty
class. The unit square with the open square `(5/8, 7/8) × (1/8, 3/8)` removed is closed and not
convex, and for the concave metric `(2 - x₁²) I` the diagonal chord from `(0, 0)` to `(1, 1)` is
admissible in it, so a slab minimizer exists there.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

open PotentialLower (Coord rate AC)
open SlabRegularity

noncomputable section

/-- The unit square with the open square `(5/8, 7/8) × (1/8, 3/8)` removed. -/
def notchedSquare : Set Coord :=
  unitSquare \ (Ioo (5 / 8 : ℝ) (7 / 8) ×ˢ Ioo (1 / 8 : ℝ) (3 / 8))

theorem notchedSquare_closed : IsClosed notchedSquare :=
  (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)

theorem notchedSquare_not_convex : ¬ Convex ℝ notchedSquare := by
  intro h
  have p : ((5 / 8 : ℝ), (1 / 4 : ℝ)) ∈ notchedSquare := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, fun hp => ?_⟩
    exact lt_irrefl _ hp.1.1
  have q : ((7 / 8 : ℝ), (1 / 4 : ℝ)) ∈ notchedSquare := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, fun hq => ?_⟩
    exact lt_irrefl _ hq.1.2
  have m := h p q (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  apply m.2
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_prod, mem_Ioo]
  norm_num

/-- **X5, convexity is not needed.** `notchedSquare` is closed and not convex, and for the
concave metric a slab minimizer on `[0, 1]` in `notchedSquare` from `(0, 0)` to `(1, 1)`
exists. -/
theorem nonconvex_minimizer :
    IsClosed notchedSquare ∧ ¬ Convex ℝ notchedSquare ∧
      ∃ r, Minimizer concaveMetric notchedSquare 0 1 r ∧ r 0 = (0, 0) ∧ r 1 = (1, 1) := by
  refine ⟨notchedSquare_closed, notchedSquare_not_convex, ?_⟩
  set seg : Set Coord := {x | x ∈ unitSquare ∧ x.1 = x.2}
  have segSq : seg ⊆ unitSquare := fun x hx => hx.1
  have segConv : Convex ℝ seg := by
    intro x hx y hy a b ha hb hab
    refine ⟨(convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1) hx.1 hy.1 ha hb hab, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hx.2, hy.2]
  have segNotch : seg ⊆ notchedSquare := by
    rintro x ⟨hx, he⟩
    refine ⟨hx, fun h => ?_⟩
    rw [mem_prod, mem_Ioo, mem_Ioo, he] at h
    linarith [h.1.1, h.2.2]
  have hG := concaveMetric_hypotheses.1
  have p0 : ((0 : ℝ), (0 : ℝ)) ∈ seg := ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
  have p1 : ((1 : ℝ), (1 : ℝ)) ∈ seg := ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩, rfl⟩
  obtain ⟨adm, -⟩ := chord_admissible (elliptic_mono hG segSq) segConv p0 p1
    ⟨zero_le_one, zero_le_one⟩ (zero_lt_one : (0 : ℝ) < 1)
  exact exists_minimizer (elliptic_mono hG sdiff_subset) notchedSquare_closed
    ⟨_, adm.mono_set segNotch, chord_left _ _, chord_right _ _ zero_lt_one⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
