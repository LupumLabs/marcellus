import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeArcs

/-! # Maximum arcs issuing from background maxima

A nondegenerate background maximum in the open region, away from the marked pole,
is the endpoint of exactly one maximum arc as the charge decreases to zero.
Consequently the total number of such arcs is bounded by the number of background
maxima. The proof does not impose regularity at other limits, sites or boundary points.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBase

open Electrostatics Challenge Filter Topology Function Ridge RidgeBranch RidgeLocal RidgeArcs Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k : Fin n}
  {v x : Space} {b a : ℝ} {U C : Set Space}

/-- The B arcs of the pole family. Their closures contain nondegenerate maxima at
zero pole charge, inside the open region and distinct from all sites including the pole. -/
def old (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space) (b : ℝ)
    (U : Set Space) :=
  {A ∈ arcs (peaks p q k v b U) | ∃ x ∈ maximaAt p q k v b 0 U, x ∈ closure A}

/-- The remaining maximum arcs, also called A arcs. An arc of this class could still
approach zero charge at a singular or boundary point. -/
def fresh (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space) (b : ℝ)
    (U : Set Space) :=
  arcs (peaks p q k v b U) \ old p q k v b U

/-- The charge is continuous at every nonsite, even without angular stationarity. -/
theorem charge_cont (away : ∀ j, x ≠ p j) (q : Fin n → ℝ) (k : Fin n) :
    ContinuousAt (charge p q k) x := by
  have h : ContDiffAt ℝ 1 (charge p q k) x :=
    (contDiffAt_id.dist ℝ contDiffAt_const (away k)).neg.mul
      ((analyticAt_field away (update q k 0)).contDiffAt.inner ℝ
        (contDiffAt_id.sub contDiffAt_const))
  exact h.continuousAt

private theorem local_piece (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (hx : x ∈ maximaAt p q k v b 0 U) :
    ∃ C : Set Space, C.Nonempty ∧ IsPreconnected C ∧ C ⊆ peaks p q k v b U ∧
      x ∈ closure C ∧ ∀ᶠ y in 𝓝 x, y ∈ peaks p q k v b U → y ∈ C := by
  obtain ⟨X, D, h, hr, origin, unique⟩ := exists_branch hv level (point_of_maximum level hx.2)
  let r := dist x (p k)
  have h0 : Maximum p (update q k 0) v b (X r) := by
    rw [show X r = x from origin]
    exact hx.2
  obtain ⟨zero, neg⟩ := (maximum_iff h hr).mp h0
  have hc := ((strength_smooth h hr).derivWithin (m := 0) (by decide)).continuousAt
  have near : ∀ᶠ s in 𝓝 r, s ∈ D ∧ X s ∈ U ∧ deriv (strength p q k X) s < 0 := by
    have mem : X r ∈ U := by rw [show X r = x from origin]; exact hx.1
    filter_upwards [h.isOpen.mem_nhds hr, hc.eventually (gt_mem_nhds neg),
      (h.smooth r hr).continuousAt.preimage_mem_nhds (ho.mem_nhds mem)] with s hs hd hu
    exact ⟨hs, hu, hd⟩
  obtain ⟨l, u, inside, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  have anti : StrictAntiOn (strength p q k X) (Ioo l u) :=
    strictAntiOn_of_deriv_neg (convex_Ioo ..)
      (fun _ hs => (strength_smooth h (sub hs).1).continuousAt.continuousWithinAt)
      (fun _ hs => (sub (interior_subset hs)).2.2)
  have left : Ioo l r ⊆ Ioo l u := fun _ hz => ⟨hz.1, hz.2.trans inside.2⟩
  refine ⟨X '' Ioo l r, (nonempty_Ioo.mpr inside.1).image X, ?_, ?_, ?_, ?_⟩
  · exact isPreconnected_Ioo.image X (fun _ hs =>
      (h.smooth _ (sub (left hs)).1).continuousAt.continuousWithinAt)
  · rintro _ ⟨s, hs, rfl⟩
    have h' := sub (left hs)
    have hp := anti (left hs) inside hs.2
    rw [zero] at hp
    exact ⟨h'.2.1, hp, (maximum_iff h h'.1).mpr ⟨rfl, h'.2.2⟩⟩
  · have hcl : r ∈ closure (Ioo l r) := by
      rw [closure_Ioo inside.1.ne]
      exact right_mem_Icc.mpr inside.1.le
    have hc := (h.smooth _ hr).continuousAt.continuousWithinAt.mem_closure_image hcl
    rwa [origin] at hc
  · have hd : Continuous (fun z => dist z (p k)) := by fun_prop
    filter_upwards [unique, (hd.tendsto x).eventually
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds inside))] with y hy hs py
    have eq := hy (peaks_subset level py).2
    have hp : 0 < strength p q k X (dist y (p k)) := by
      rw [strength, comp_apply, eq]
      exact py.2.1
    have lt := (anti.lt_iff_gt inside hs).mp (zero.trans_lt hp)
    exact ⟨_, ⟨hs.1, lt⟩, eq⟩

/-- Each actual background maximum is a limit of exactly one connected maximum arc. -/
theorem unique_arc (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (hx : x ∈ maximaAt p q k v b 0 U) :
    ∃! A : Set Space, A ∈ arcs (peaks p q k v b U) ∧ x ∈ closure A := by
  obtain ⟨C, ⟨y, hy⟩, hc, sub, cl, near⟩ := local_piece hv level ho hx
  have incl := hc.subset_connectedComponentIn hy sub
  refine ⟨_, ⟨⟨y, sub hy, rfl⟩, closure_mono incl cl⟩, ?_⟩
  rintro _ ⟨⟨z, _, rfl⟩, hz⟩
  obtain ⟨w, hw, hm⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually near).exists
  exact (connectedComponentIn_eq hw).trans
    (connectedComponentIn_eq (incl (hm (connectedComponentIn_subset _ _ hw)))).symm

/-- Charge tends to zero from above along the arc at a background endpoint. -/
theorem tends_to_zero (hx : x ∈ maximaAt p q k v b 0 U)
    (ha : C ∈ arcs (peaks p q k v b U)) (_ : x ∈ closure C) :
    Tendsto (charge p q k) (𝓝[C] x) (𝓝[>] 0) := by
  obtain ⟨y, _, rfl⟩ := ha
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hc := charge_cont (mem_iff.mp hx.2.1).1 q k
    rw [← charge_eq hx.2.1]
    exact hc.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (connectedComponentIn_subset _ y hz).2.1

/-- An arc issued from a background maximum has an interval accumulating at zero. -/
theorem old_zero (ha : C ∈ old p q k v b U) : 0 ∈ closure (interval p q k C) := by
  obtain ⟨_, x, hx, cl⟩ := ha
  have hc := charge_cont (mem_iff.mp hx.2.1).1 q k
  rw [← charge_eq hx.2.1]
  exact hc.continuousWithinAt.mem_closure_image cl

/-- The total number of B arcs is bounded by the number of background maxima,
independently of the charge selected afterward. -/
theorem old_bound (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U) :
    (old p q k v b U).encard ≤ (maximaAt p q k v b 0 U).encard := by
  classical
  let F (A : Set Space) :=
    if h : A ∈ old p q k v b U then Classical.choose h.2 else (0 : Space)
  have spec (A) (h : A ∈ old p q k v b U) :
      F A ∈ maximaAt p q k v b 0 U ∧ F A ∈ closure A := by
    rw [show F A = Classical.choose h.2 from dif_pos h]
    exact Classical.choose_spec h.2
  refine encard_le_encard_of_injOn (f := F) (fun _ h => (spec _ h).1) ?_
  intro A ha B hb eq
  have hx := unique_arc hv level ho (spec A ha).1
  exact hx.unique ⟨ha.1, (spec _ ha).2⟩ ⟨hb.1, eq.symm ▸ (spec _ hb).2⟩

/-- The active split counts all maxima, including arcs that end at boundary or
singular points. -/
theorem split_count (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (ha : 0 < a) :
    (maximaAt p q k v b a U).encard =
      (active p q k v b a U ∩ fresh p q k v b U).encard +
        (active p q k v b a U ∩ old p q k v b U).encard := by
  rw [RidgeArcs.count hv level ho ha, ← encard_union_eq]
  · congr 1
    ext C
    simp only [active, fresh, mem_union, mem_inter_iff, mem_setOf_eq, Set.mem_sdiff]
    tauto
  · rw [Set.disjoint_left]
    exact fun _ h h' => h.2.2 h'.2

/-- With at most one background maximum, at most one A arc at a given charge
suffices for a depth bound of two. -/
theorem two_of_fresh (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (ha : 0 < a) (base : (maximaAt p q k v b 0 U).Subsingleton)
    (one : (active p q k v b a U ∩ fresh p q k v b U).Subsingleton) :
    (maximaAt p q k v b a U).encard ≤ 2 := by
  rw [split_count hv level ho ha]
  have old_one := (old_bound (q := q) (k := k) hv level ho).trans
    (encard_le_one_iff_subsingleton.mpr base)
  exact (add_le_add (encard_le_one_iff_subsingleton.mpr one)
    ((encard_mono inter_subset_right).trans old_one)).trans_eq (by norm_num)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBase
