import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Corner
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Language

/-! # Exact dual charges on a guard segment

A linear jump charge is largest at an endpoint of a closed segment. The two endpoint
tests also characterize equality at a supplied contact. The same charge is read by the
rational certificate language when its contact set has two rational generators.
-/

open MeasureTheory Set Filter

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard

open PotentialLower (Coord dot rate AC)

noncomputable section

/-- A proposed charge dominates the jump throughout the segment exactly when it dominates
the two endpoint evaluations. -/
theorem segment_charge_le_iff {z₀ z₁ J : Coord} {charge : ℝ} :
    (∀ x ∈ segment ℝ z₀ z₁, dot J x ≤ charge) ↔ dot J z₀ ≤ charge ∧ dot J z₁ ≤ charge := by
  constructor
  · intro h
    exact ⟨h _ (left_mem_segment ℝ _ _), h _ (right_mem_segment ℝ _ _)⟩
  · rintro ⟨h₀, h₁⟩ x ⟨a, b, ha, hb, hab, rfl⟩
    rw [DualArc.dot_add, DualArc.dot_smul, DualArc.dot_smul]
    calc
      a * dot J z₀ + b * dot J z₁ ≤ a * charge + b * charge :=
        add_le_add (mul_le_mul_of_nonneg_left h₀ ha) (mul_le_mul_of_nonneg_left h₁ hb)
      _ = charge := by rw [← add_mul, hab, one_mul]

/-- The least charge uses the same calculation for ordinary and singleton segments. -/
theorem leastCharge_segment (z₀ z₁ J : Coord) :
    leastCharge (segment ℝ z₀ z₁) J = max (dot J z₀) (dot J z₁) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases le_total (dot J z₀) (dot J z₁) with h | h
    · exact ⟨z₁, right_mem_segment ℝ _ _, (max_eq_right h).symm⟩
    · exact ⟨z₀, left_mem_segment ℝ _ _, (max_eq_left h).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact segment_charge_le_iff.mpr ⟨le_max_left _ _, le_max_right _ _⟩ x hx

/-- Tightness at a supplied contact is equivalent to the two endpoint displacement tests. -/
theorem leastCharge_segment_eq_iff {z₀ z₁ z J : Coord} (hz : z ∈ segment ℝ z₀ z₁) :
    leastCharge (segment ℝ z₀ z₁) J = dot J z ↔
      dot J (z₀ - z) ≤ 0 ∧ dot J (z₁ - z) ≤ 0 := by
  have dot_sub (x : Coord) : dot J (x - z) = dot J x - dot J z := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [leastCharge_segment, dot_sub, dot_sub, sub_nonpos, sub_nonpos]
  refine ⟨fun h => max_le_iff.mp h.le, fun h => le_antisymm (max_le_iff.mpr h) ?_⟩
  exact segment_charge_le_iff.mpr ⟨le_max_left _ _, le_max_right _ _⟩ z hz

/-- The existing rational support calculation on two generators equals the least real charge. -/
theorem leastCharge_hull_pair (z₀ z₁ J : ℚ × ℚ) :
    leastCharge (DualArc.hull [z₀, z₁]) (DualArc.toCoord J) = (DualArc.support [z₀, z₁] J : ℝ) := by
  have hpoints : {w | w ∈ [z₀, z₁]} = ({z₀, z₁} : Set (ℚ × ℚ)) := by
    ext w
    simp
  have hhull : DualArc.hull [z₀, z₁] = segment ℝ (DualArc.toCoord z₀) (DualArc.toCoord z₁) := by
    rw [DualArc.hull, hpoints, image_pair, convexHull_pair]
  have hsupport := DualArc.support_hull (V := [z₀, z₁]) J
  rw [hhull] at hsupport
  rw [hhull, leastCharge_segment]
  refine le_antisymm (max_le (hsupport _ (left_mem_segment ℝ _ _))
    (hsupport _ (right_mem_segment ℝ _ _))) ?_
  rw [DualArc.dot_toCoord, DualArc.dot_toCoord]
  have hbound : DualArc.support [z₀, z₁] J ≤ max (DualArc.dotQ J z₀) (DualArc.dotQ J z₁) :=
    max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_left _ _))
  exact_mod_cast hbound

/-- Two certified slab paths through `z` give costates feasible on the segment. The price
subtracts the difference between the least charge and the score at `z`. This difference is a
nonnegative gap when `z` belongs to the segment. -/
theorem certified_segment_price {L : Coord → Coord → ℝ} {K₁ K₂ C : Set Coord}
    {r₁ r₂ f₁ M₁ f₂ M₂ P₁ P₂ : ℝ → Coord} {a τ b : ℝ} {A B z : Coord}
    (z₀ z₁ : Coord) (hr₁ : Admissible L K₁ C a τ A z r₁) (hs₁ : Supports L K₁ C r₁ f₁ M₁ a τ)
    (hP₁ : CostateSystem K₁ C r₁ f₁ M₁ P₁ a τ) (hr₂ : Admissible L K₂ C τ b z B r₂)
    (hs₂ : Supports L K₂ C r₂ f₂ M₂ τ b)
    (hP₂ : CostateSystem K₂ C r₂ f₂ M₂ P₂ τ b) :
    FeasibleAE L C K₁ K₂ (segment ℝ z₀ z₁) a τ b P₁ P₂ ∧
      dualValue L C K₁ K₂ (segment ℝ z₀ z₁) A B a τ b P₁ P₂ =
        cost L r₁ a τ + cost L r₂ τ b -
          (leastCharge (segment ℝ z₀ z₁) (P₂ τ - P₁ τ) - dot (P₂ τ - P₁ τ) z) := by
  have hz : z ∈ ({z} : Set Coord) := mem_singleton z
  have hn : ∀ x ∈ ({z} : Set Coord), dot (P₂ τ - P₁ τ) (x - z) ≤ 0 := by
    intro x hx
    rw [mem_singleton_iff.mp hx, sub_self]
    simp [dot]
  have h := certified_feasible hr₁.ordered hr₂.ordered hr₁ hs₁ hP₁ hr₂ hs₂ hP₂ hz hn
  refine ⟨⟨h.costate₁, h.costate₂, h.integrable₁, h.integrable₂, h.envelope₁, h.envelope₂,
    ?_, h.first_le, h.le_last⟩, ?_⟩
  · rw [leastCharge_segment]
    exact segment_charge_le_iff.mpr ⟨le_max_left _ _, le_max_right _ _⟩
  · have he := dual_eq_cost hr₁.ordered hr₂.ordered hr₁ hs₁ hP₁ hr₂ hs₂ hP₂ hz hn
    have hc : leastCharge ({z} : Set Coord) (P₂ τ - P₁ τ) = dot (P₂ τ - P₁ τ) z := by
      rw [← segment_same ℝ z, leastCharge_segment, max_self]
    unfold dualValue at he ⊢
    rw [hc] at he
    linarith

/-- For certified slab paths meeting on the segment, the full dual is exact precisely when
the two endpoint displacement tests hold. -/
theorem dual_eq_cost_iff_segment {L : Coord → Coord → ℝ} {K₁ K₂ C : Set Coord}
    {r₁ r₂ f₁ M₁ f₂ M₂ P₁ P₂ : ℝ → Coord} {a τ b : ℝ} {A B z z₀ z₁ : Coord}
    (hz : z ∈ segment ℝ z₀ z₁) (hr₁ : Admissible L K₁ C a τ A z r₁)
    (hs₁ : Supports L K₁ C r₁ f₁ M₁ a τ) (hP₁ : CostateSystem K₁ C r₁ f₁ M₁ P₁ a τ)
    (hr₂ : Admissible L K₂ C τ b z B r₂) (hs₂ : Supports L K₂ C r₂ f₂ M₂ τ b)
    (hP₂ : CostateSystem K₂ C r₂ f₂ M₂ P₂ τ b) :
    dualValue L C K₁ K₂ (segment ℝ z₀ z₁) A B a τ b P₁ P₂ = cost L r₁ a τ + cost L r₂ τ b ↔
      dot (P₂ τ - P₁ τ) (z₀ - z) ≤ 0 ∧ dot (P₂ τ - P₁ τ) (z₁ - z) ≤ 0 := by
  rw [(certified_segment_price z₀ z₁ hr₁ hs₁ hP₁ hr₂ hs₂ hP₂).2, sub_eq_self, sub_eq_zero]
  exact leastCharge_segment_eq_iff hz

namespace AnisotropicCorner

/-- The constant positive definite matrix `[[2, 1], [1, 1]]` in sum of squares form. -/
def density (_ : Coord) (v : Coord) : ℝ := v.1 ^ 2 + (v.1 + v.2) ^ 2

private def momentum (v : Coord) : Coord := (4 * v.1 + 2 * v.2, 2 * v.1 + 2 * v.2)

/-- The first trace with a nonnegative downward shift in the frozen coordinate. -/
def before (δ : ℝ) : Coord := (12, 6 - δ)

/-- The second trace, with both rates positive. -/
def after : Coord := (4, 10 / 3)

private theorem guard_eq_segment : Corner.guard = segment ℝ (3 / 4, 0) (1, 1 / 4) := by
  have hincr : ((1, 1 / 4) : Coord) - (3 / 4, 0) = (1 / 4, 1 / 4) := by
    ext <;> norm_num
  rw [segment_eq_image' ℝ, hincr]
  ext x
  simpa only [mem_image, eq_comm] using Corner.guard_param x

private theorem chord_system {a b : ℝ} {A B v p : Coord} {K : Set Coord} (hab : a ≤ b)
    (hac : AC Corner.route a b) (hA : Corner.route a = A) (hB : Corner.route b = B)
    (hK : ∀ t ∈ Icc a b, Corner.route t ∈ K) (hv : v ∈ quadrant)
    (hrate : ∀ t ∈ Ioo a b, rate Corner.route t = v)
    (hp : ∀ w ∈ quadrant, dot (p - momentum v) (w - v) ≤ 0) :
    Admissible density K quadrant a b A B Corner.route ∧
      Supports density K quadrant Corner.route (fun _ => 0) (fun _ => momentum v) a b ∧
      CostateSystem K quadrant Corner.route (fun _ => 0) (fun _ => momentum v) (fun _ => p) a b ∧
      cost density Corner.route a b = density 0 v * (b - a) := by
  have hv_ae : ∀ᵐ t ∂volume.restrict (Ioc a b), rate Corner.route t = v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne b)] with t ht hne
    exact hrate t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
  obtain ⟨hfin, hcost⟩ := const_integral (c := density 0 v) hab
    (fun t ht => show density (Corner.route t) (rate Corner.route t) = density 0 v from by
      rw [hrate t ht]
      rfl)
  refine ⟨⟨hab, hac, hA, hB, hK, hv_ae.mono (fun t ht => ht.symm ▸ hv),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hfin⟩, ?_, ?_, hcost⟩
  · filter_upwards [hv_ae] with t ht y _ w _
    rw [ht]
    simp only [density, momentum, dot, Prod.fst_zero, Prod.snd_zero, Prod.fst_sub, Prod.snd_sub,
      zero_mul, add_zero]
    nlinarith [sq_nonneg (w.1 - v.1), sq_nonneg (w.1 + w.2 - (v.1 + v.2))]
  · refine ⟨⟨(LipschitzWith.const p.1).lipschitzOnWith.absolutelyContinuousOnInterval,
      (LipschitzWith.const p.2).lipschitzOnWith.absolutelyContinuousOnInterval⟩,
      Eventually.of_forall (fun t y _ => by simp [rate, dot]), ?_⟩
    exact hv_ae.mono (fun t ht => ht ▸ hp)

/-- For every nonnegative shift the constant pair is dual feasible. Its only gap below
`20/3` is the guard charge beyond the contact score. -/
theorem feasible_and_price {δ : ℝ} (hδ : 0 ≤ δ) :
    FeasibleAE density quadrant Corner.prefixStates square Corner.guard 0 (1 / 4) 1
      (fun _ => before δ) (fun _ => after) ∧
    dualValue density quadrant Corner.prefixStates square Corner.guard (0, 0) (1, 1) 0 (1 / 4) 1
      (fun _ => before δ) (fun _ => after) = 20 / 3 - max 0 (δ - 32 / 3) / 4 := by
  obtain ⟨_, r₀, r₁, hbox, hclip, rz, _, _, _, _⟩ := Corner.route_admitted
  have c₀ : ∀ w ∈ quadrant, dot (before δ - momentum (3, 0)) (w - (3, 0)) ≤ 0 := by
    intro w hw
    simp only [before, momentum, dot, Prod.fst_sub, Prod.snd_sub]
    nlinarith [mul_nonneg hδ hw.2]
  have c₁ : ∀ w ∈ quadrant, dot (after - momentum (1 / 3, 4 / 3)) (w - (1 / 3, 4 / 3)) ≤ 0 := by
    intro w _
    norm_num [after, momentum, dot]
  obtain ⟨adm₀, sup₀, cs₀, cost₀⟩ := chord_system (by norm_num) (twoChord_ac (by norm_num))
    r₀ rz hclip (by norm_num [quadrant]) (fun t ht => twoChord_rate_left ht.2) c₀
  obtain ⟨adm₁, sup₁, cs₁, cost₁⟩ := chord_system (by norm_num) (twoChord_ac (by norm_num))
    rz r₁ (fun t ht => hbox t ⟨by linarith [ht.1], ht.2⟩) (by norm_num [quadrant])
    (fun t ht => twoChord_rate_right ht.1) c₁
  obtain ⟨hfeas, hval⟩ := certified_segment_price (3 / 4, 0) (1, 1 / 4) adm₀ sup₀ cs₀ adm₁ sup₁ cs₁
  rw [guard_eq_segment]
  refine ⟨hfeas, hval.trans ?_⟩
  rw [cost₀, cost₁, leastCharge_segment]
  rcases le_total δ (32 / 3) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left]
    · norm_num [before, after, density, dot]
    · norm_num [before, after, dot]
      linarith
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right]
    · norm_num [before, after, density, dot]
      ring
    · norm_num [before, after, dot]
      linarith

/-- The action of the admitted two chords in the anisotropic metric. -/
theorem route_cost : cost density Corner.route 0 1 = 20 / 3 := by
  obtain ⟨_, h⟩ := twoChord_integral (g := density 0) (τ := 1 / 4)
    (v := (3, 0)) (w := (1 / 3, 4 / 3)) (by norm_num) (by norm_num)
  change (∫ t in (0 : ℝ)..1, density 0 (rate (twoChord _ _ _) t)) = _
  rw [h]
  norm_num [density]

/-- The exact shifts are the nonnegative shifts through `32/3`. Larger shifts still give a
feasible dual and a positive gap. -/
theorem exact_iff {δ : ℝ} (hδ : 0 ≤ δ) :
    dualValue density quadrant Corner.prefixStates square Corner.guard (0, 0) (1, 1) 0 (1 / 4) 1
      (fun _ => before δ) (fun _ => after) = cost density Corner.route 0 1 ↔ δ ≤ 32 / 3 := by
  rw [(feasible_and_price hδ).2, route_cost]
  constructor
  · intro h
    have hmax := le_max_right (0 : ℝ) (δ - 32 / 3)
    linarith
  · intro h
    rw [max_eq_left (sub_nonpos.mpr h)]
    ring

/-- The largest first trace in this family attains the full action with a strict inward
jump projection at the contact. -/
theorem exact_nonperpendicular :
    FeasibleAE density quadrant Corner.prefixStates square Corner.guard 0 (1 / 4) 1
      (fun _ => before 0) (fun _ => after) ∧
    dualValue density quadrant Corner.prefixStates square Corner.guard (0, 0) (1, 1) 0 (1 / 4) 1
      (fun _ => before 0) (fun _ => after) = cost density Corner.route 0 1 ∧
    dot (after - before 0) (1 / 4, 1 / 4) = -8 / 3 := by
  exact ⟨(feasible_and_price le_rfl).1, (exact_iff le_rfl).mpr (by norm_num),
    by norm_num [before, after, dot]⟩

/-- On the shift family, perpendicularity selects `32/3`. The squared jump has its unique
minimum at `8/3`. Both shifts lie in the exact interval. -/
theorem selection_formulas (δ : ℝ) :
    dot (after - before δ) (1 / 4, 1 / 4) = (δ - 32 / 3) / 4 ∧
    dot (after - before δ) (after - before δ) = 64 + (δ - 8 / 3) ^ 2 := by
  constructor <;> norm_num [before, after, dot] <;> ring

end AnisotropicCorner

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard
