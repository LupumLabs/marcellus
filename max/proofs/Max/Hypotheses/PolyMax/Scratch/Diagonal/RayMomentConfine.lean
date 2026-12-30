import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentCompact
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentResidual

/-! # Confining all unpaid mass after introducing spectators

On a compact set away from the old poles and higher degeneracies, only
small neighborhoods of current labels need to remain unpaid. Elsewhere
on this set the grouped mass is bounded at the price of one grid. The
compact set, old array and clearance precede the number of new inputs.
The assertion applies to actual reached positions and to the full domain.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentConfine

open RayMomentCompact RayMomentProtect RayMomentZone RayMomentSignal RaySignedPlan
open RayExposeExtend RaySignedEmbed RayAtlas Metric Filter Topology Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n m l k b : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {a : Plan m l} {S V K : Set Space} {r C : ℝ}

def clear (P : Fin m → Space) (r : ℝ) (V : Set Space) :=
  V \ ⋃ i, ball (P i) (2*r)

theorem measurable (P : Fin m → Space) (r : ℝ) (op : IsOpen V) :
    MeasurableSet (clear P r V) :=
  op.measurableSet.diff (isOpen_iUnion fun _ => isOpen_ball).measurableSet

theorem price [NeZero m] (budget : RayMomentPhysical.Budget C b)
    (sub : S ⊆ Domain P (add Q a)) (A : Atlas S) (op : IsOpen V)
    (hit : ∀ y ∈ V, (∀ i, 2*r ≤ dist y (P i)) → Discriminant.critical P (add Q a) y →
      eligible P Q a k y) :
    RaySpatial.mass P (add Q a) A (clear P r V) ≤ RayFoldZone.price m k b := by
  have hi := single budget sub A k
  rw [RaySpatial.apply A sub (measurable P r op)]
  rw [one,RaySpatial.apply A sub (RayFoldCover.opened ..).measurableSet] at hi
  apply le_trans _ hi
  apply RayApart.mono
  rintro y ⟨hy,inside,out⟩
  have gap (i) : 2*r ≤ dist y (P i) :=
    le_of_not_gt fun h => out (mem_iUnion.mpr ⟨i,mem_ball.mpr h⟩)
  have pass := hit y inside gap (sub hy).1
  have pos := Resolution.SplitScale.reach_pos (sub hy).1.1 (k+b)
  exact ⟨hy,mem_iUnion₂.mpr ⟨y,pass,mem_ball_self (div_pos pos (by norm_num))⟩⟩

theorem uniform (budget : RayMomentPhysical.Budget C b) (compact : IsCompact K)
    (good : ∀ x ∈ K, x ∉ bad p q) (rp : 0 < r) :
    ∃ V : Set Space, IsOpen V ∧ K ⊆ V ∧ ∃ ε > 0, ∃ L : ℕ,
    ∀ᶠ t : Input n in 𝓝 (p,q),
      ∀ (m l : ℕ) [NeZero m] (P : Fin m → Space) (Q : Fin m → ℝ) (a : Plan m l)
        (f : Fin n → Fin m), Extends f t.1 t.2 P Q → moment P a < ε →
        ∀ S ⊆ Domain P (add Q a), ∀ A : Atlas S,
          RaySpatial.mass P (add Q a) A (clear P r V) ≤ RayFoldZone.price m L b := by
  obtain ⟨V,op,sub,ε,pos,L,h⟩ := protect compact good rp
  refine ⟨V,op,sub,ε,pos,L,?_⟩
  filter_upwards [h] with t ht
  intro m l inst P Q T f ext small S legal A
  exact price budget legal A op fun y hy gap crit =>
    ht m l P Q T f ext small y hy gap crit L le_rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentConfine
