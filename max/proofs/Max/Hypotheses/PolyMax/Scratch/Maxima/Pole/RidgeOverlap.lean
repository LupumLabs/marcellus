import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeFar

/-! # An overlap test on a single ridge

The staircase proposal asks for disjoint charge intervals on one regular ridge.
Its restriction to A arcs is weaker, since it allows overlap with the arc from
a background maximum. To test that restriction, a compact connected piece with
positive candidate charge and a sufficiently high return value can exclude
continuation to charge zero. It is enough to control that one piece. Other
ridge components and behavior at the boundary need no regularity hypothesis.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeOverlap

open Challenge Function Set Ridge RidgeBranch RidgeArcs RidgeBase RidgeFar
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k : Fin n}
  {v x y z : Space} {b a : ℝ} {U T A B : Set Space}

/-- The two indicated sets of actual points lie on one connected component of R. -/
def Together (R A B : Set Space) : Prop :=
  ∃ C ∈ arcs R, A ⊆ C ∧ B ⊆ C

/-- Disjoint charge intervals for distinct members of F on a common regular ridge. -/
def Separated (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space) (b : ℝ)
    (U : Set Space) (F : Set (Set Space)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Together (ridges p q k v b U) A B →
    Disjoint (interval p q k A) (interval p q k B)

/-- The staircase proposal for all maximum arcs, specialized to one near charge. -/
def Staircase : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
    {v e : Space} {b : ℝ}, Single p q i l k v e b →
      Separated p q k v b (side p i e) (arcs (peaks p q k v b (side p i e)))

/-- The weaker staircase proposal only for arcs that do not issue from a regular
background maximum in the open half-plane. -/
def FreshStaircase : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
    {v e : Space} {b : ℝ}, Single p q i l k v e b →
      Separated p q k v b (side p i e) (fresh p q k v b (side p i e))

theorem fresh_of_staircase (h : Staircase) : FreshStaircase := by
  intro n p q i l k v e b f A ha B hb
  exact h f A ha.1 B hb.1

/-- Radius is injective on each full connected ridge component. -/
theorem radius_inj (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (x : Space) :
    InjOn (fun y => dist y (p k)) (connectedComponentIn (ridges p q k v b U) x) := by
  obtain ⟨X, D, h, eq⟩ := ridge_graph (q := q) (k := k) hv level ho x
  rw [← eq]
  rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ he
  exact congrArg X ((h.rad r hr).symm.trans (he.trans (h.rad s hs)))

/-- Charge and radius give strictly opposite orders on one maximum arc. -/
theorem reverse_order (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (ha : A ∈ arcs (peaks p q k v b U)) (hx : x ∈ A) (hy : y ∈ A) :
    charge p q k x < charge p q k y ↔ dist y (p k) < dist x (p k) := by
  obtain ⟨u, _, rfl⟩ := ha
  obtain ⟨X, D, h, eq⟩ := peak_graph (q := q) (k := k) hv level ho u
  have sub := connectedComponentIn_subset (peaks p q k v b U) u
  rw [← eq] at hx hy sub
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hy
  rw [h.rad r hr, h.rad s hs]
  exact (decreasing h sub).lt_iff_gt hr hs

/-- A maximum arc lies within the same open-region ridge component as its base point. -/
theorem connected_subset (level : ∀ j, ⟪v, p j⟫ = b) (hx : x ∈ peaks p q k v b U) :
    connectedComponentIn (peaks p q k v b U) x ⊆
      connectedComponentIn (ridges p q k v b U) x :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) ((connectedComponentIn_subset _ _).trans (peaks_subset level))

/-- A later return to at least the original charge blocks approach to zero
anywhere along the whole maximum arc. Only the connecting piece must be compact
and have strictly positive recovered charge. -/
theorem zero_excluded (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (compact : IsCompact T) (conn : IsPreconnected T) (sub : T ⊆ ridges p q k v b U)
    (pos : ∀ z ∈ T, 0 < charge p q k z) (hx : x ∈ peaks p q k v b U)
    (tx : x ∈ T) (ty : y ∈ T) (later : dist x (p k) < dist y (p k))
    (high : charge p q k x ≤ charge p q k y) :
    0 ∉ closure (interval p q k (connectedComponentIn (peaks p q k v b U) x)) := by
  let A := connectedComponentIn (peaks p q k v b U) x
  have hA : A ∈ arcs (peaks p q k v b U) := ⟨x, hx, rfl⟩
  have ax : x ∈ A := mem_connectedComponentIn hx
  have ac : IsPreconnected A := isPreconnected_connectedComponentIn
  have cT := conn.subset_connectedComponentIn tx sub
  have cA := connected_subset level hx
  have inj := radius_inj (q := q) (k := k) hv level ho x
  let d (w : Space) := dist w (p k)
  have cd : Continuous d := by unfold d; fun_prop
  have lower (z) (hz : z ∈ A) (lt : charge p q k z < charge p q k x) : z ∈ T := by
    have l := (reverse_order hv level ho hA hz ax).mp lt
    have r : d z < d y := by
      by_contra! le
      obtain ⟨u, hu, eq⟩ := ac.intermediate_value ax hz cd.continuousOn ⟨later.le, le⟩
      have same : u = y := inj (cA hu) (cT ty) eq
      subst u
      exact high.not_gt ((reverse_order hv level ho hA hu ax).mpr later)
    obtain ⟨u, hu, eq⟩ := conn.intermediate_value tx ty cd.continuousOn ⟨l.le, r.le⟩
    exact (inj (cT hu) (cA hz) eq : u = z) ▸ hu
  have hc : ContinuousOn (charge p q k) T := fun z hz =>
    (charge_cont (sub hz).2.1 q k).continuousWithinAt
  obtain ⟨u, hu, hmin⟩ := compact.exists_isMinOn ⟨x, tx⟩ hc
  have image : interval p q k A ⊆ Ici (charge p q k u) := by
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_or_ge (charge p q k z) (charge p q k x) with lt | le
    · exact hmin (lower z hz lt)
    · exact (hmin tx).trans le
  exact fun h => (pos u hu).not_ge (closure_minimal image isClosed_Ici h)

/-- A later point on the same connected ridge with no lower charge blocks continuation
to a regular zero-charge maximum if a compact connecting piece has positive charge.
The conclusion is freshness relative to the entire region U. -/
theorem fresh_of_return (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (compact : IsCompact T) (conn : IsPreconnected T) (sub : T ⊆ ridges p q k v b U)
    (pos : ∀ z ∈ T, 0 < charge p q k z) (hx : x ∈ peaks p q k v b U)
    (tx : x ∈ T) (ty : y ∈ T) (later : dist x (p k) < dist y (p k))
    (high : charge p q k x ≤ charge p q k y) :
    connectedComponentIn (peaks p q k v b U) x ∈ fresh p q k v b U := by
  refine ⟨⟨x, hx, rfl⟩, fun hold => ?_⟩
  exact zero_excluded hv level ho compact conn sub pos hx tx ty later high (old_zero hold)

/-- Two distinct peaks of equal charge in one connected ridge lie on distinct
maximum arcs sharing that charge. -/
theorem overlap (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (conn : IsPreconnected T) (sub : T ⊆ ridges p q k v b U)
    (hx : x ∈ peaks p q k v b U) (hy : y ∈ peaks p q k v b U)
    (tx : x ∈ T) (ty : y ∈ T) (ne : x ≠ y) (eq : charge p q k x = charge p q k y) :
    let A := connectedComponentIn (peaks p q k v b U) x
    let B := connectedComponentIn (peaks p q k v b U) y
    A ≠ B ∧ Together (ridges p q k v b U) A B ∧
      ¬Disjoint (interval p q k A) (interval p q k B) := by
  dsimp only
  have cc := connectedComponentIn_eq (conn.subset_connectedComponentIn tx sub ty)
  have ax := mem_connectedComponentIn hx
  have by' := mem_connectedComponentIn hy
  refine ⟨?_, ⟨_, ⟨x, sub tx, rfl⟩, connected_subset level hx, ?_⟩, ?_⟩
  · intro same
    rw [← same] at by'
    exact ne (charge_injective hv level ho ⟨x, hx, rfl⟩ ax by' eq)
  · rw [cc]
    exact connected_subset level hy
  · exact not_disjoint_iff.mpr ⟨_, ⟨x, ax, rfl⟩, y, by', eq.symm⟩

/-- Two distinct maxima in one positive-charge compact piece and a common later
point above their charge give a counterexample even to the A-arc restriction. -/
theorem not_fresh_of_piece {i l : Fin n} {e : Space} (f : Single p q i l k v e b)
    (compact : IsCompact T) (conn : IsPreconnected T)
    (sub : T ⊆ ridges p q k v b (side p i e)) (pos : ∀ u ∈ T, 0 < charge p q k u)
    (hx : Maximum p q v b x) (hy : Maximum p q v b y)
    (tx : x ∈ T) (ty : y ∈ T) (tz : z ∈ T) (ne : x ≠ y)
    (laterX : dist x (p k) < dist z (p k)) (laterY : dist y (p k) < dist z (p k))
    (high : q k ≤ charge p q k z) : ¬ FreshStaircase := by
  have mx : Maximum p (update q k (q k)) v b x := by simpa using hx
  have my : Maximum p (update q k (q k)) v b y := by simpa using hy
  have px : x ∈ peaks p q k v b (side p i e) :=
    ⟨(sub tx).1, pos x tx, by rw [charge_eq mx.1]; exact mx⟩
  have py : y ∈ peaks p q k v b (side p i e) :=
    ⟨(sub ty).1, pos y ty, by rw [charge_eq my.1]; exact my⟩
  have freshX := fresh_of_return f.unit f.level side_open compact conn sub pos px tx tz laterX
    ((charge_eq mx.1).trans_le high)
  have freshY := fresh_of_return f.unit f.level side_open compact conn sub pos py ty tz laterY
    ((charge_eq my.1).trans_le high)
  obtain ⟨diff, same, meet⟩ := overlap f.unit f.level side_open conn sub px py tx ty ne
    ((charge_eq mx.1).trans (charge_eq my.1).symm)
  exact fun h => meet (h f _ freshX _ freshY diff same)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeOverlap
