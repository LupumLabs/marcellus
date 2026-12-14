import Max.Hypotheses.Electrostatics.AxialCapture
import Max.Hypotheses.Electrostatics.CoulombShells
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # From an accepted cover to a unique nondegenerate shell equilibrium -/

namespace Max.Hypotheses.Electrostatics.AxialCapture

open MaxAxialSource.axial Set Symmetry.Shells

set_option autoImplicit false
noncomputable section

def interval (r : AxialRange) (unit : ℝ) : Set ℝ :=
  Icc (unit * r.lo.val) (unit * r.hi.val)

private def Direction (rise : Bool) (x : ℝ) : Prop := if rise then 0 < x else x < 0

private theorem direction {r : AxialRange} {s x : ℝ} {pos : Bool}
    (hp : 0 < s) (h : Signed r pos) (hx : x ∈ interval r s) : Direction pos x := by
  cases pos
  · have hn : r.hi.val < 0 := h.2
    exact hx.2.trans_lt (mul_neg_of_pos_of_neg hp (by exact_mod_cast hn))
  · have hn : 0 < r.lo.val := h.2
    exact (mul_pos hp (by exact_mod_cast hn : (0 : ℝ) < r.lo.val)).trans_le hx.1

private theorem covered {rise : Bool} {a b : ℤ} {cs : List AxialCell} {z g : ℝ}
    (h : Cover rise b a cs) (hz : z ∈ Ioc (g * a) (g * b)) :
    ∃ c ∈ cs, z ∈ interval c.span g ∧ Signs c rise := by
  induction cs generalizing a with
  | nil =>
    rw [Cover] at h
    exact ((h ▸ hz : z ∈ Ioc (g * b) (g * b)).1.not_ge (h ▸ hz.2)).elim
  | cons c cs ih =>
    obtain ⟨rfl, _, _, signs, rest⟩ := h
    rcases le_or_gt z (g * c.span.hi.val) with le | gt
    · exact ⟨c, List.mem_cons_self, ⟨hz.1.le, le⟩, signs⟩
    obtain ⟨d, hd, he⟩ := ih rest ⟨gt, hz.2⟩
    exact ⟨d, List.mem_cons_of_mem _ hd, he⟩

/-- The evaluator must certify these inclusions in physical units for the
same layout and fixed decrement on every cell. -/
structure Encloses (L : Layout) (u : ℝ) (b : AxialBracket) (cs : List AxialCell)
    (grid fieldUnit jacUnit : ℝ) : Prop where
  grid_pos : 0 < grid
  field_pos : 0 < fieldUnit
  jac_pos : 0 < jacUnit
  gap : interval b.span grid ⊆ Ioo L.a 1
  left : L.profileAt u (grid * b.span.lo.val) ∈ interval b.left fieldUnit
  right : L.profileAt u (grid * b.span.hi.val) ∈ interval b.right fieldUnit
  entries : ∀ c ∈ cs, ∀ z ∈ interval c.span grid,
    L.diagonal u z 0 ∈ interval c.x jacUnit ∧
    L.diagonal u z 1 ∈ interval c.y jacUnit ∧
    L.diagonal u z 2 ∈ interval c.z jacUnit

private theorem unique {a b : ℝ} {f : ℝ → ℝ} {rise : Bool}
    (lt : a < b) (cont : ContinuousOn f (Icc a b))
    (l : Direction (!rise) (f a)) (r : Direction rise (f b))
    (d : ∀ z ∈ Ioo a b, Direction rise (deriv f z)) :
    ∃! z, z ∈ Ioo a b ∧ f z = 0 := by
  have hi : 0 ∈ f '' Ioo a b ∧ Set.InjOn f (Icc a b) := by
    cases rise
    · exact ⟨intermediate_value_Ioo' lt.le cont ⟨r, l⟩,
        (strictAntiOn_of_deriv_neg (convex_Icc a b) cont (by rw [interior_Icc]; exact d)).injOn⟩
    · exact ⟨intermediate_value_Ioo lt.le cont ⟨l, r⟩,
        (strictMonoOn_of_deriv_pos (convex_Icc a b) cont (by rw [interior_Icc]; exact d)).injOn⟩
  obtain ⟨⟨z, hz, he⟩, inj⟩ := hi
  exact ⟨z, ⟨hz, he⟩, fun _ hw =>
    inj (Ioo_subset_Icc_self hw.1) (Ioo_subset_Icc_self hz) (hw.2.trans he.symm)⟩

/-- Uniqueness concerns all axial equilibria in the bracket, including
any potentially singular competitors. -/
theorem certified {L : Layout} {u grid fieldUnit jacUnit : ℝ} {b : AxialBracket}
    {cs : Aeneas.Std.Slice AxialCell} (ok : b.verify cs = Aeneas.Std.Result.ok (.Ok ()))
    (e : Encloses L u b cs.val grid fieldUnit jacUnit) :
    ∃ z ∈ Ioo (grid * b.span.lo.val) (grid * b.span.hi.val),
      Nondegenerate (L.cloud.sites L.height) (L.cloud.charges L.mass (L.weakened u))
        (z • L.cloud.e) ∧
      ∀ w ∈ Ioo (grid * b.span.lo.val) (grid * b.span.hi.val), L.equilibriumAt u w → w = z := by
  obtain ⟨r, eq, valid⟩ := verify b cs
  obtain ⟨size, left, right, cover⟩ := valid.mp (Aeneas.Std.Result.ok.inj (eq.symm.trans ok))
  let I := Ioo (grid * b.span.lo.val) (grid * b.span.hi.val)
  have gap : I ⊆ Ioo L.a 1 := Ioo_subset_Icc_self.trans e.gap
  have hd (z) (hz : z ∈ I) :
      Direction (rising b) (deriv (L.profileAt u) z) ∧ ∀ j, L.diagonal u z j ≠ 0 := by
    obtain ⟨c, hc, h, x, y, t⟩ := covered cover (Ioo_subset_Ioc_self hz)
    obtain ⟨hx, hy, ht⟩ := e.entries c hc z h
    have ne {s : Bool} {v : ℝ} (dir : Direction s v) : v ≠ 0 := by
      cases s
      · exact ne_of_lt (show v < 0 from dir)
      · exact ne_of_gt (show 0 < v from dir)
    have axial := direction e.jac_pos t ht
    rw [(L.hasDerivAt_profileAt u (gap hz)).deriv]
    refine ⟨axial, fun j => ?_⟩
    fin_cases j
    · exact ne (direction e.jac_pos x hx)
    · exact ne (direction e.jac_pos y hy)
    · exact ne axial
  obtain ⟨z, ⟨hz, he⟩, uniqueAt⟩ := unique
    (mul_lt_mul_of_pos_left (by exact_mod_cast size : (b.span.lo.val : ℝ) < b.span.hi.val) e.grid_pos)
    (fun _ h => (L.hasDerivAt_profileAt u (e.gap h)).continuousAt.continuousWithinAt)
    (direction e.field_pos left e.left) (direction e.field_pos right e.right) (fun z h => (hd z h).1)
  have root : L.equilibriumAt u z := by
    refine ⟨L.away_gap (gap hz), ?_⟩
    rw [L.field_profileAt u (gap hz), he, zero_smul]
  refine ⟨z, hz, (L.nondegenerate_iff (gap hz) root).mpr (hd z hz).2, ?_⟩
  intro w hw h
  have zero := h.2
  rw [L.field_profileAt u (gap hw), smul_eq_zero] at zero
  exact uniqueAt w ⟨hw, zero.resolve_right (norm_pos_iff.mp (by rw [L.cloud.unit]; norm_num))⟩

end
end Max.Hypotheses.Electrostatics.AxialCapture
