import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowSolve
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Rectangle

/-! # The compact test in physical coordinates

Take a prescribed pair of observation points and two marked sites. The pair
of compact rays depends continuously on all four positions as long as each
mark avoids the distinct observations. A successful matrix test excludes two
dominant jets and hence two actual physical crests.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowChart

open Electrostatics Challenge Jet Inversion Pencil Cone Exclusion Actual WindowBlock
open Rectangle (direction)
open WindowSolve (solve)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x y a b p : V}

/-- Compact ray of a marked source at the two observation points. -/
def coordRay (x y p : V) := ray (y - x) (ratio x y p) (direction x y p)

/-- Ray interpolation variables attached to the four physical points. -/
def params (x y a b : V) : Pair := (coordRay x y a, coordRay x y b)

private theorem cont_invert {z : V} (h : z ≠ 0) : ContinuousAt invert z := by
  have r : ContinuousAt radius z := by unfold radius; fun_prop
  exact (continuousAt_const.div (r.pow 2) (pow_ne_zero _ (radius_pos h).ne')).smul continuousAt_id

theorem cont_ray {T : Type*} [TopologicalSpace T] {o : T} {X Y A : T → V}
    (cx : ContinuousAt X o) (cy : ContinuousAt Y o) (ca : ContinuousAt A o)
    (xy : X o ≠ Y o) (ax : A o ≠ X o) (ay : A o ≠ Y o) :
    ContinuousAt (fun t => coordRay (X t) (Y t) (A t)) o := by
  have r : Continuous radius := by unfold radius; fun_prop
  have g : ContinuousAt (fun t => ratio (X t) (Y t) (A t)) o :=
    (r.continuousAt.comp (ca.sub cx)).div (r.continuousAt.comp (ca.sub cy))
      (radius_pos (sub_ne_zero.mpr ay)).ne'
  have pos := ratio_pos ax ay
  have c : ContinuousAt (fun t => chart (X t) (Y t) (A t)) o :=
    ((cont_invert (sub_ne_zero.mpr xy.symm)).comp (f := fun t => Y t - X t) (cy.sub cx)).add
      ((cont_invert (sub_ne_zero.mpr ay)).comp (f := fun t => A t - Y t) (ca.sub cy))
  have e : ContinuousAt (fun t => direction (X t) (Y t) (A t)) o :=
    (g.inv₀ pos.ne').smul c
  refine ContinuousAt.prodMk ((g.sub continuousAt_const).div (g.add continuousAt_const)
    (add_pos pos one_pos).ne') ?_
  have d := cy.sub cx
  exact ((d.fst.mul e.fst).add (d.snd.mul e.snd)).prodMk
    ((d.snd.neg.mul e.fst).add (d.fst.mul e.snd))

/-- The compact matrix hypotheses in geometric coordinates. -/
def Pass (W : Data) (x y a b : V) : Prop :=
  Ready (solve W (params x y a b)) (params x y a b)

theorem separates {W : Data} (opp : Opposite a b x y) (h : Pass W x y a b) :
    ∃ L, Certificate x y a b L := by
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  have w := fits (W := solve W (params x y a b))
    (sub_ne_zero.mpr xy.symm) (ratio_pos ax ay) (ratio_pos bx by')
    (Rectangle.unit xy ax ay) (Rectangle.unit xy bx by') h
  rw [direction, direction, smul_inv_smul₀ (ratio_pos ax ay).ne',
    smul_inv_smul₀ (ratio_pos bx by').ne'] at w
  exact ⟨_, (certificate_iff opp).mpr w⟩

theorem no_dominant_pair {W : Data} {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ}
    (opp : Opposite a b x y) (h : Pass W x y a b)
    (nx : ∀ j, p j ≠ x) (ny : ∀ j, p j ≠ y)
    (hq : ∀ j, p j ≠ a → p j ≠ b → 0 ≤ q j)
    (hx : Dominant (load p x q)) (hy : Dominant (load p y q)) : False := by
  obtain ⟨L, c⟩ := separates opp h
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  exact Exclusion.no_dominant c xy ax ay bx by' nx ny hq hx hy

/-- Physical opposite-side exclusion if the compact matrix test passes in
one orthonormal frame. -/
theorem no_opposite_crest {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {v x y e : Space} {b : ℝ} {k l : Fin n} {W : Data}
    {B : Axes v}
    (level : ∀ j, ⟪v, p j⟫ = b)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j) (perp : ⟪e, p l - p k⟫ = 0)
    (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (up : 0 < ⟪e, x - p k⟫) (dn : ⟪e, y - p k⟫ < 0)
    (test : Pass W (coord B x) (coord B y) (coord B (p k)) (coord B (p l)))
    (ex : x ∈ equilibria q p) (ey : y ∈ equilibria q p)
    (dx : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0)
    (dy : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) y ![u, u] < 0) :
    False := by
  refine no_dominant_pair (project_opposite B level hx hy perp up dn) test ?_ ?_ ?_
    (dominant_of_max (max_of_crest B level hx ex dx))
    (dominant_of_max (max_of_crest B level hy ey dy))
  · exact fun j => coord_ne B (level j) hx ((mem_iff.mp ex).1 j).symm
  · exact fun j => coord_ne B (level j) hy ((mem_iff.mp ey).1 j).symm
  exact fun j h₁ h₂ => pos j (fun e => h₁ (congrArg (coord B ∘ p) e))
    (fun e => h₂ (congrArg (coord B ∘ p) e))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowChart
