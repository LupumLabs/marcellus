import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseLift
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Pencil

/-! # A bounded test for universal two-point exclusion

Failure of a certificate at a pair is equivalent to a physical realization
with the same two observations and marked positions, at most eight positive
sites, and the same prescribed round Hessian −I at both observations.
It follows that the universal certificate problem is equivalent to S1.
The implication using at most eight positives does not need perturbation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Converse

open Electrostatics Challenge Jet Cone Exclusion Actual ConverseSigned ConverseLift
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {v a c x y e : Space} {b : ℝ} (B : Axes v)

/-- The signed-side condition projects into the chart, without introducing a
particular ambient configuration of source labels. -/
theorem project (ha : ⟪v, a⟫ = b) (hc : ⟪v, c⟫ = b) (hx : ⟪v, x⟫ = b)
    (hy : ⟪v, y⟫ = b) (perp : ⟪e, c - a⟫ = 0)
    (up : 0 < ⟪e, x - a⟫) (dn : ⟪e, y - a⟫ < 0) :
    Opposite (coord B a) (coord B c) (coord B x) (coord B y) := by
  have h (z : Space) (hz : ⟪v, z⟫ = b) :
      dot (coord B e) (coord B z - coord B a) = ⟪e, z - a⟫ := by
    rw [← map_sub, coord_dot, vector_coord B (by rw [inner_sub_right, hz, ha, sub_self])]
  exact ⟨coord B e, (h _ hc).trans perp, (h _ hx).symm ▸ up, (h _ hy).symm ▸ dn⟩

/-- Equivalence at prescribed physical points, including the prescribed marks. -/
theorem fixed (ac : a ≠ c) (ha : ⟪v, a⟫ = b) (hc : ⟪v, c⟫ = b)
    (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b) (perp : ⟪e, c - a⟫ = 0)
    (up : 0 < ⟪e, x - a⟫) (dn : ⟪e, y - a⟫ < 0) :
    (¬∃ L, Certificate (coord B x) (coord B y) (coord B a) (coord B c) L) ↔
      Instance a c x y v b := by
  have opp := project B ha hc hx hy perp up dn
  constructor
  · exact fun no => instance_of_pair B ac ha hc hx hy ((alternative opp).mp no)
  rintro ⟨n, _, P, Q, k, l, inj, level, hk, hl, _, _, _, pos, mx, my⟩ ⟨L, cert⟩
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  refine no_dominant cert xy ax ay bx by' ?_ ?_ ?_
    (dominant_of_max (max_of_crest B level hx mx.1 mx.down))
    (dominant_of_max (max_of_crest B level hy my.1 my.down))
  · exact fun i => coord_ne B (level i) hx ((mem_iff.mp mx.1).1 i).symm
  · exact fun i => coord_ne B (level i) hy ((mem_iff.mp my.1).1 i).symm
  · exact fun i hi hj => (pos i (fun e => hi (by rw [Function.comp_apply, e, hk]))
      (fun e => hj (by rw [Function.comp_apply, e, hl]))).le

/-- Restricted S1. Only the first nine positive-site counts and the two specified
isotropic Hessians are tested. No finiteness or genericity is required elsewhere. -/
def Eight : Prop :=
  ∀ {m : ℕ} {P : Fin (m + 2) → Space} {Q : Fin (m + 2) → ℝ} {k l : Fin (m + 2)}
    {v e x y : Space} {b : ℝ},
    m ≤ 8 → Function.Injective P → k ≠ l → Q k < 0 → Q l < 0 →
    (∀ j, j ≠ k → j ≠ l → 0 < Q j) → ‖v‖ = 1 → (∀ j, ⟪v, P j⟫ = b) →
    ⟪v, e⟫ = 0 → ⟪e, P l - P k⟫ = 0 → 0 < ⟪e, x - P k⟫ → ⟪e, y - P k⟫ < 0 →
    Round P Q v b x → Round P Q v b y → False

theorem small_of_separates (h : Separates) : Eight := by
  intro m P Q k l v e x y b _ inj ne _ _ pos unit level _ perp up dn mx my
  exact Actual.s1 h unit level (inj.ne ne) (fun i hk hl => (pos i hk hl).le)
    perp mx.2.1 my.2.1 up dn mx.1 my.1 mx.down my.down

/-- The size bound includes the two distinct negative labels, also in the empty
and singleton exceptional cases. -/
theorem exclude_small (h : Eight) (unit : ‖v‖ = 1) (tan : ⟪v, e⟫ = 0)
    (perp : ⟪e, c - a⟫ = 0) (up : 0 < ⟪e, x - a⟫) (dn : ⟪e, y - a⟫ < 0) :
    ¬Instance a c x y v b := by
  rintro ⟨n, bound, P, Q, k, l, inj, level, rfl, rfl, ne, hk, hl, pos, mx, my⟩
  match n with
  | 0 => exact Fin.elim0 k
  | 1 => exact ne (Subsingleton.elim ..)
  | m + 2 => exact h (by omega) inj ne hk hl pos unit level tan perp up dn mx my

private theorem sub_inner (B : Axes v) (n z w : V) :
    ⟪vector B n, vector B z - vector B w⟫ = dot n (z - w) := by
  rw [inner_sub_right, ← coord_dot, ← coord_dot, coord_vector]
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The converse constructs the two observations in a plane through zero. -/
theorem separates_of_small (h : Eight) : Separates := by
  intro a c x y ac opp
  by_contra no
  have hv : ‖(!₂[0, 0, 1] : Space)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [Fin.sum_univ_three]
  obtain ⟨C⟩ := axes hv
  obtain ⟨e, perp, up, dn⟩ := opp
  have pair := (alternative (show Opposite a c x y from ⟨e, perp, up, dn⟩)).mp no
  exact exclude_small h hv (flat C e) ((sub_inner C e c a).trans perp)
    (up.trans_eq (sub_inner C e x a).symm) ((sub_inner C e y a).trans_lt dn) (copy C ac pair)

/-- The finite positive-site reduction and the original dual goal are equivalent. -/
theorem separates_iff_eight : Separates ↔ Eight :=
  ⟨small_of_separates, separates_of_small⟩

/-- The same bounded statement is equivalent to the inversion formulation. -/
theorem radial_iff_eight : Pencil.CircleTest ↔ Eight :=
  Pencil.separates_iff.symm.trans separates_iff_eight

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Converse
