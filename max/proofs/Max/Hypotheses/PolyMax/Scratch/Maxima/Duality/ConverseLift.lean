import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseSigned
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Actual

/-! # Physical realization of the two round jets

Lift a signed chart realization into the plane of any chosen orthonormal
axes. Both equilibria then have Hessian minus the identity on that plane.
The marked locations, test points and the separating line are preserved.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseLift

open Electrostatics Challenge Jet Actual Exclusion ConverseSigned
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {v o x y : Space} {b : ℝ} (B : Axes v) {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ}

/-- Affine inverse to the projection, using a point o of the plane. -/
def lift (B : Axes v) (o : Space) (z : V) : Space := o + vector B (z - coord B o)

theorem level_lift (ho : ⟪v, o⟫ = b) (z : V) : ⟪v, lift B o z⟫ = b := by
  rw [lift, inner_add_right, ho, flat, add_zero]

theorem coord_lift (o : Space) (z : V) : coord B (lift B o z) = z := by
  rw [lift, map_add, coord_vector, add_sub_cancel]

theorem lift_coord (ho : ⟪v, o⟫ = b) (hx : ⟪v, x⟫ = b) : lift B o (coord B x) = x := by
  have t : ⟪v, x - o⟫ = 0 := by rw [inner_sub_right, hx, ho, sub_self]
  rw [lift, ← map_sub, vector_coord B t, add_sub_cancel]

theorem injective (o : Space) : Function.Injective (lift B o) :=
  Function.LeftInverse.injective (coord_lift B o)

/-- One very particular nondegenerate maximum on the site plane. The equality
includes all tangential directions and in particular gives both Hessian eigenvalues. -/
def Round (P : Fin n → Space) (q : Fin n → ℝ) (v : Space) (b : ℝ) (x : Space) : Prop :=
  x ∈ equilibria q P ∧ ⟪v, x⟫ = b ∧ ∀ u : Space, ⟪v, u⟫ = 0 →
    iteratedFDeriv ℝ 2 (potential q P) x ![u, u] = -(‖u‖ ^ 2)

theorem Round.down {P : Fin n → Space} (h : Round P q v b x) (u : Space)
    (hu : ⟪v, u⟫ = 0) (ne : u ≠ 0) :
    iteratedFDeriv ℝ 2 (potential q P) x ![u, u] < 0 := by
  rw [h.2.2 u hu]
  exact neg_neg_of_pos (pow_pos (norm_pos_iff.mpr ne) _)

theorem round_lift (ho : ⟪v, o⟫ = b) (hx : ⟪v, x⟫ = b) (away : ∀ i, p i ≠ coord B x)
    (round : load p (coord B x) q = roundJet) :
    Round (lift B o ∘ p) q v b x := by
  let P := lift B o ∘ p
  have level (j) : ⟪v, P j⟫ = b := level_lift B ho _
  have off (j) : x ≠ P j := by
    intro e
    apply away j
    rw [e]
    exact (coord_lift B o _).symm
  have eq : load (coord B ∘ P) (coord B x) q = roundJet := by
    rwa [show coord B ∘ P = p from funext fun i => coord_lift B o _]
  have h : MaxJet (load (coord B ∘ P) (coord B x) q) := eq.symm ▸ max_round
  refine ⟨(crest_of_max B level hx off h).1, hx, fun u hu => ?_⟩
  have hg := hess_eq B level hx off q (coord B u)
  rw [vector_coord B hu, eq] at hg
  rw [← hg]
  have norm : dot (coord B u) (coord B u) = ‖u‖ ^ 2 := by
    rw [coord_dot, vector_coord B hu, real_inner_self_eq_norm_sq]
  rw [← norm]
  norm_num [quad_apply, Jet.hess, roundJet, dot]
  ring

/-- A configuration on prescribed physical points. It has exactly two negative
labels. The upper bound of ten includes those two labels. -/
def Instance (a c x y v : Space) (b : ℝ) : Prop :=
  ∃ (n : ℕ) (_ : n ≤ 10) (P : Fin n → Space) (Q : Fin n → ℝ) (k l : Fin n),
    Function.Injective P ∧ (∀ i, ⟪v, P i⟫ = b) ∧ P k = a ∧ P l = c ∧
      k ≠ l ∧ Q k < 0 ∧ Q l < 0 ∧ (∀ j, j ≠ k → j ≠ l → 0 < Q j) ∧
        Round P Q v b x ∧ Round P Q v b y

/-- The negative marks are used with their original positions. The other
positions are distinct from both marks, both observations and each other. -/
theorem instance_of_pair {a c : Space} (ac : a ≠ c) (ha : ⟪v, a⟫ = b) (hc : ⟪v, c⟫ = b)
    (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (pair : RoundPair (coord B a) (coord B c) (coord B x) (coord B y)) :
    Instance a c x y v b := by
  obtain ⟨N, bound, P, Q, k, l, sites, hk, hl, ex, ey⟩ := pair
  have ne := coord_ne B ha hc ac
  refine ⟨N, bound, lift B a ∘ P, Q, k, l, (injective B a).comp sites.inj,
    fun _ => level_lift B ha _, ?_, ?_, ?_, sites.negative k (.inl hk),
    sites.negative l (.inr hl), ?_, round_lift B ha hx sites.avoid₁ ex,
    round_lift B ha hy sites.avoid₂ ey⟩
  · rw [Function.comp_apply, hk, lift_coord B ha ha]
  · rw [Function.comp_apply, hl, lift_coord B ha hc]
  · exact fun e => ne (hk.symm.trans ((congrArg P e).trans hl))
  · exact fun i ik il => sites.positive i
      (fun h => ik (sites.inj (h.trans hk.symm))) (fun h => il (sites.inj (h.trans hl.symm)))

/-- Copy of a planar geometry in any plane of given axes through zero. -/
theorem copy {a c X Y : V} (ac : a ≠ c) (pair : RoundPair a c X Y) :
    Instance (vector B a) (vector B c) (vector B X) (vector B Y) v 0 := by
  apply instance_of_pair B _ (flat B a) (flat B c) (flat B X) (flat B Y)
  · simpa only [coord_vector] using pair
  intro h
  exact ac (by simpa only [coord_vector] using congrArg (coord B) h)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseLift
