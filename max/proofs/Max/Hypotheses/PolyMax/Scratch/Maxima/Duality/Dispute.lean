import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DisputePlanar
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Converse

/-! # Two round planar maxima on opposite sides of the negative line

This ten-site configuration refutes the universal two-point exclusion S1.
It uses the original potential and the same two rational observations and
charges as DisputePlanar. It makes no claim that the total maximum count
exceeds the number of positive sites, or that either side violates S2.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Dispute

open Challenge Jet Actual ConverseLift DisputePlanar
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {v : Space} (B : Axes v)

/-- Embed the rational coordinates in a chosen orthonormal frame. -/
def sites (B : Axes v) (i : Fin 10) := vector B (p i)

theorem injective : Function.Injective (sites B) :=
  (Function.LeftInverse.injective (coord_vector B)).comp example_pair.inj

theorem plane (i : Fin 10) : ⟪v, sites B i⟫ = 0 := flat B _

theorem first : Round (sites B) q v 0 0 := by
  have a : ∀ i, p i ≠ coord B 0 := by simpa using example_pair.away₁
  have h := round_lift B (o := 0) (b := 0) (by simp) (by simp) a
    (q := q) (by simpa using example_pair.first)
  unfold sites
  simpa [lift,Function.comp_def] using h

theorem second : Round (sites B) q v 0 B.e := by
  have he : coord B B.e = e := by simpa [vector,e] using coord_vector B e
  have a : ∀ i, p i ≠ coord B B.e := by simpa only [he] using example_pair.away₂
  have h := round_lift B (o := 0) (b := 0) (by simp) B.flat₁ a
    (q := q) (by rw [he]; exact example_pair.second)
  unfold sites
  simpa [lift,Function.comp_def] using h

private theorem project (n a c : V) :
    ⟪vector B n, vector B c - vector B a⟫ = dot n (c - a) := by
  rw [inner_sub_right,← coord_dot,← coord_dot,coord_vector]
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

/-- The line through the two negative labels strictly separates the two points. -/
theorem orientation :
    ∃ z : Space, ⟪v, z⟫ = 0 ∧ ⟪z, sites B 1 - sites B 0⟫ = 0 ∧
      0 < ⟪z, (0 : Space) - sites B 0⟫ ∧ ⟪z, B.e - sites B 0⟫ < 0 := by
  obtain ⟨n,d,a,b⟩ := example_pair.opp
  refine ⟨vector B n,flat B n,(project B _ _ _).trans d,?_,?_⟩
  · simpa [sites,vector] using a.trans_eq (project B n (p 0) 0).symm
  simpa [sites,vector,e] using (project B n (p 0) e).trans_lt b

/-- No appeal to a separation theorem or a perturbation theorem is needed. -/
theorem not_eight : ¬Converse.Eight := by
  intro h
  have unit : ‖(!₂[0, 0, 1] : Space)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    simp [Fin.sum_univ_three]
  obtain ⟨C⟩ := axes unit
  obtain ⟨z,tan,perp,up,dn⟩ := orientation C
  have g := example_pair
  exact h (m := 8) le_rfl (injective C) g.ne g.neg₁ g.neg₂ g.pos unit (plane C)
    tan perp up dn (first C) (second C)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Dispute
