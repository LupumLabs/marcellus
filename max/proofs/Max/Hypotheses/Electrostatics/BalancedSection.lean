import Max.Hypotheses.Electrostatics.BalancedMaximum
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.Connected

/-! # Bounded holes force interior maxima -/

namespace Max.Hypotheses.Electrostatics.Balanced

open Set Bornology

set_option autoImplicit false

variable {Q : (ℝ × ℝ) × ℝ → ℝ} {s : ℝ}

def sublevel (Q : (ℝ × ℝ) × ℝ → ℝ) (s : ℝ) :=
  {p ∈ diamond | restrict Q p ≤ s}

/-- It suffices that the ambient sublevel project strictly inside the diamond. -/
theorem compact_sublevel (hQ : Continuous Q) (compact : IsCompact {z | Q z ≤ s})
    (inside : ∀ z, Q z ≤ s → z.1 ∈ diamond) : IsCompact (sublevel Q s) := by
  let K := Prod.fst '' {z | Q z ≤ s}
  have hk : IsCompact K := compact.image continuous_fst
  have hd : K ⊆ diamond := by
    rintro _ ⟨z, hz, rfl⟩
    exact inside z hz
  have eq : sublevel Q s = K ∩ restrict Q ⁻¹' Iic s := by
    ext p
    exact ⟨fun h => ⟨⟨(p, height p.1 p.2), h.2, rfl⟩, h.2⟩, fun h => ⟨hd h.1, h.2⟩⟩
  rw [eq]
  exact hk.of_isClosed_subset
    (((restrict_continuous hQ).mono hd).preimage_isClosed_of_isClosed hk.isClosed isClosed_Iic)
    inter_subset_left

/-- Outside the diamond the entire outward ray avoids the section. -/
private theorem ray {p : ℝ × ℝ} (hp : p ∉ diamond) :
    ¬ IsBounded (connectedComponentIn (sublevel Q s)ᶜ p) := by
  let f := fun t : ℝ => t • p
  have outside : f '' Ici 1 ⊆ (sublevel Q s)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ h
    have ht' : 1 ≤ t := ht
    have hd : 1 ≤ |p.1| + |p.2| := le_of_not_gt hp
    have lt : |t * p.1| + |t * p.2| < 1 := h.1
    rw [abs_mul, abs_mul, ← mul_add, abs_of_pos (by linarith : 0 < t)] at lt
    exact lt.not_ge (one_le_mul_of_one_le_of_one_le ht' hd)
  have ray := (isPreconnected_Ici.image f (by unfold f; fun_prop)).subset_connectedComponentIn
    (show p ∈ f '' Ici 1 from ⟨1, mem_Ici.mpr le_rfl, one_smul _ _⟩) outside
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hb.subset ray)
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr (fun h => hp (by simp [h, diamond]))
  obtain ⟨t, ht⟩ := exists_gt (max 1 (C / ‖p‖))
  obtain ⟨lo, hi⟩ := max_lt_iff.mp ht
  have le := hC _ ⟨t, mem_Ici.mpr lo.le, rfl⟩
  change ‖t • p‖ ≤ C at le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t)] at le
  exact ((div_lt_iff₀ hn).mp hi).not_ge le

theorem maximum_of_hole (hQ : Continuous Q) (closed : IsClosed (sublevel Q s))
    {p : ℝ × ℝ} (hp : p ∉ sublevel Q s)
    (hole : IsBounded (connectedComponentIn (sublevel Q s)ᶜ p)) :
    ∃ x ∈ diamond, IsLocalMax (restrict Q) x := by
  let C := connectedComponentIn (sublevel Q s)ᶜ p
  have pc : p ∈ C := mem_connectedComponentIn hp
  have rel : closure C ∩ (sublevel Q s)ᶜ ⊆ C :=
    (isPreconnected_connectedComponentIn.subset_closure
      (subset_inter subset_closure (connectedComponentIn_subset _ _)) inter_subset_left
      ).subset_connectedComponentIn ⟨subset_closure pc, hp⟩ inter_subset_right
  have hd : closure C ⊆ diamond := by
    intro x hx
    by_contra out
    have xc := rel ⟨hx, fun h => out h.1⟩
    exact ray out (connectedComponentIn_eq xc ▸ hole)
  have compact : IsCompact (closure C) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hole.closure⟩
  obtain ⟨x, hx, hmax⟩ := compact.exists_isMaxOn ⟨p, subset_closure pc⟩
    ((restrict_continuous hQ).mono hd)
  have xc : x ∈ C := rel ⟨hx, fun h =>
    hp ⟨hd (subset_closure pc), (hmax (subset_closure pc)).trans h.2⟩⟩
  exact ⟨x, hd hx, hmax.isLocalMax
    (Filter.mem_of_superset (closed.isOpen_compl.connectedComponentIn.mem_nhds xc) subset_closure)⟩

/-- No bounded complementary component, even at a singular height. -/
theorem no_holes (hQ : StrictConvexOn ℝ univ Q) (compact : IsCompact {z | Q z ≤ s})
    (inside : ∀ z, Q z ≤ s → z.1 ∈ diamond) {p : ℝ × ℝ} (hp : p ∉ sublevel Q s) :
    ¬ IsBounded (connectedComponentIn (sublevel Q s)ᶜ p) := by
  have hc := continuousOn_univ.mp (hQ.convexOn.continuousOn isOpen_univ)
  intro hole
  obtain ⟨x, hx, hm⟩ := maximum_of_hole hc (compact_sublevel hc compact inside).isClosed hp hole
  exact no_local_max hQ hx hm

end Max.Hypotheses.Electrostatics.Balanced
