import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeLocal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Maximal arcs for one Coulomb pole

Restrict to any open region, for instance the open half-plane above the two negative
sites. Take the actual connected components of the regular ridge and of the part
with positive charge and negative definite planar Hessian. Each whole component
is a graph over an open radius interval. On a maximum arc the charge decreases
strictly, taking values in an open interval. The number of maxima for a prescribed
positive charge is the number of arcs whose charge intervals contain it.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeArcs

open Challenge Filter Topology Function Ridge RidgeBranch RidgeLocal Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k : Fin n}
  {v x y : Space} {b r a : ℝ} {U S C : Set Space} {X : ℝ → Space} {D : Set ℝ}

/-- The regular circle maxima in U, allowing the candidate charge to change sign. -/
def ridges (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space) (b : ℝ)
    (U : Set Space) :=
  {x ∈ U | Point p q k v b x}

/-- The locus swept out by the nondegenerate maxima in U at positive strengths. -/
def peaks (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space) (b : ℝ)
    (U : Set Space) :=
  {x ∈ U | 0 < charge p q k x ∧ Maximum p (update q k (charge p q k x)) v b x}

/-- The locus counted by the global reduction, restricted to U. -/
def maximaAt (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space) (b a : ℝ)
    (U : Set Space) :=
  {x ∈ U | Maximum p (update q k a) v b x}

/-- Every peak is on the regular ridge. -/
theorem peaks_subset (level : ∀ j, ⟪v, p j⟫ = b) :
    peaks p q k v b U ⊆ ridges p q k v b U :=
  fun _ hx => ⟨hx.1, point_of_maximum level hx.2.2⟩

/-- Prescribing the charge cuts out the corresponding level set of the peak locus. -/
theorem mem_maximaAt (ha : 0 < a) :
    x ∈ maximaAt p q k v b a U ↔ x ∈ peaks p q k v b U ∧ charge p q k x = a := by
  constructor
  · intro h
    have eq := charge_eq h.2.1
    exact ⟨⟨h.1, by rwa [eq], by rw [eq]; exact h.2⟩, eq⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨hx.1, hx.2.2⟩

private def Atlas (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space) (b : ℝ)
    (S : Set Space) : Prop :=
  ∀ x ∈ S, ∃ (X : ℝ → Space) (D : Set ℝ), Branch p q k v b X D ∧
    X '' D ⊆ S ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ X '' D

private theorem atlas_of_near (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (ridge : ∀ x ∈ S, Point p q k v b x)
    (near : ∀ (X : ℝ → Space) (D : Set ℝ), Branch p q k v b X D →
      ∀ r ∈ D, X r ∈ S → ∀ᶠ s in 𝓝 r, X s ∈ S) : Atlas p q k v b S := by
  intro x hx
  obtain ⟨X, D, h, hr, origin, unique⟩ := exists_branch hv level (ridge x hx)
  have h0 : X (dist x (p k)) ∈ S := by rwa [origin]
  have both := (near X D h _ hr h0).and (eventually_mem_set.mpr (h.isOpen.mem_nhds hr))
  obtain ⟨l, u, inside, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp both
  refine ⟨X, Ioo l u, ⟨level, isOpen_Ioo, convex_Ioo .., fun s hs => h.smooth s (sub hs).2,
    fun s hs => h.rad s (sub hs).2, fun s hs => h.point s (sub hs).2⟩, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (sub hs).1
  · have hd : Continuous (fun z => dist z (p k)) := by fun_prop
    filter_upwards [unique, (hd.tendsto x).eventually
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds inside))] with z hz hz' hs
    exact ⟨_, hz', hz (ridge z hs)⟩

private theorem ridges_atlas (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U) :
    Atlas p q k v b (ridges p q k v b U) := by
  apply atlas_of_near hv level (fun _ hx => hx.2)
  intro X D h r hr hx
  filter_upwards [h.isOpen.mem_nhds hr,
    (h.smooth r hr).continuousAt.preimage_mem_nhds (ho.mem_nhds hx.1)] with s hs hu
  exact ⟨hu, h.point s hs⟩

/-- The regular maximum inequalities persist on a branch in an open region. -/
theorem peaks_near (ho : IsOpen U) (h : Branch p q k v b X D)
    (hr : r ∈ D) (hx : X r ∈ peaks p q k v b U) :
    ∀ᶠ s in 𝓝 r, X s ∈ peaks p q k v b U := by
  have hq := strength_smooth h hr
  have hp : 0 < strength p q k X r := hx.2.1
  have hd := ((maximum_iff h hr).mp hx.2.2).2
  have hc := (hq.derivWithin (m := 0) (by decide)).continuousAt
  filter_upwards [h.isOpen.mem_nhds hr, hq.continuousAt.eventually (lt_mem_nhds hp),
    hc.eventually (gt_mem_nhds hd),
    (h.smooth r hr).continuousAt.preimage_mem_nhds (ho.mem_nhds hx.1)] with s hs ps ds us
  exact ⟨us, ps, (maximum_iff h hs).mpr ⟨rfl, ds⟩⟩

private theorem peaks_atlas (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U) :
    Atlas p q k v b (peaks p q k v b U) :=
  atlas_of_near hv level (fun _ hx => (peaks_subset level hx).2)
    (fun _ _ h _ hr hx => peaks_near ho h hr hx)

private def Joined (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space) (b : ℝ)
    (S : Set Space) (x y : Space) : Prop :=
  ∃ (X : ℝ → Space) (D : Set ℝ), Branch p q k v b X D ∧
    X '' D ⊆ S ∧ x ∈ X '' D ∧ y ∈ X '' D

private theorem joined (hv : ‖v‖ = 1) (ha : Atlas p q k v b S) (hc : IsPreconnected C)
    (sub : C ⊆ S) (hx : x ∈ C) (hy : y ∈ C) : Joined p q k v b S x y := by
  apply hc.induction₂ (Joined p q k v b S) _ _ _ hx hy
  · intro z hz
    obtain ⟨X, D, h, hs, cover⟩ := ha z (sub hz)
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [cover] with w hw cw
    exact ⟨X, D, h, hs, cover.self_of_nhds (sub hz), hw (sub cw)⟩
  · rintro u z w _ _ _ ⟨X, D, hX, sX, hu, hz⟩ ⟨Z, E, hZ, sZ, hz', hw⟩
    obtain ⟨W, hW, image⟩ := glue hv hX hZ ⟨z, hz, hz'⟩
    exact ⟨W, _, hW, image ▸ union_subset sX sZ, by rw [image]; exact Or.inl hu,
      by rw [image]; exact Or.inr hw⟩
  · rintro u w _ _ ⟨X, D, h, hs, hu, hw⟩
    exact ⟨X, D, h, hs, hw, hu⟩

private theorem component_graph (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (ha : Atlas p q k v b S) (x : Space) :
    ∃ X D, Branch p q k v b X D ∧ X '' D = connectedComponentIn S x := by
  let C := connectedComponentIn S x
  let d (z : Space) := dist z (p k)
  have hc : IsPreconnected C := isPreconnected_connectedComponentIn
  have sub : C ⊆ S := connectedComponentIn_subset S x
  have inj : InjOn d C := by
    intro y hy z hz eq
    obtain ⟨X, D, h, _, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩ := joined hv ha hc sub hy hz
    have same : s = t := (h.rad s hs).symm.trans (eq.trans (h.rad t ht))
    rw [same]
  let X := invFunOn d C
  let D := d '' C
  have left : LeftInvOn X d C := inj.leftInvOn_invFunOn
  have localData (y) (hy : y ∈ C) : D ∈ 𝓝 (d y) ∧ ContDiffAt ℝ 1 X (d y) ∧
      dist (X (d y)) (p k) = d y ∧ Point p q k v b (X (d y)) := by
    obtain ⟨Z, E, h, hs, cover⟩ := ha y (sub hy)
    have mem := cover.self_of_nhds (sub hy)
    have img := h.convex.isPreconnected.image Z
      (fun r hr => (h.smooth r hr).continuousAt.continuousWithinAt)
    have he : Z '' E ⊆ C := by
      rw [show C = connectedComponentIn S y from connectedComponentIn_eq hy]
      exact img.subset_connectedComponentIn mem hs
    obtain ⟨r, hr, rfl⟩ := mem
    have eq : d (Z r) = r := h.rad r hr
    have matchX (s : ℝ) (hs : s ∈ E) : X s = Z s := by
      have e : X (dist (Z s) (p k)) = Z s := left (he ⟨s, hs, rfl⟩)
      rwa [h.rad s hs] at e
    rw [eq]
    refine ⟨?_, (h.smooth r hr).congr_of_eventuallyEq ?_, ?_, ?_⟩
    · filter_upwards [h.isOpen.mem_nhds hr] with s hs
      exact ⟨Z s, he ⟨s, hs, rfl⟩, h.rad s hs⟩
    · filter_upwards [h.isOpen.mem_nhds hr] with s hs
      exact matchX s hs
    · rw [matchX r hr, h.rad r hr]
    · rw [matchX r hr]
      exact h.point r hr
  refine ⟨X, D, ⟨level, ?_, ?_, ?_, ?_, ?_⟩, inj.invFunOn_image Subset.rfl⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact (localData y hy).1
  · exact (hc.image d (by unfold d; fun_prop)).convex
  · rintro _ ⟨y, hy, rfl⟩
    exact (localData y hy).2.1
  · rintro _ ⟨y, hy, rfl⟩
    exact (localData y hy).2.2.1
  · rintro _ ⟨y, hy, rfl⟩
    exact (localData y hy).2.2.2

/-- A whole connected component of the regular ridge is one graph over radius. -/
theorem ridge_graph (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U) (x : Space) :
    ∃ X D, Branch p q k v b X D ∧ X '' D = connectedComponentIn (ridges p q k v b U) x :=
  component_graph hv level (ridges_atlas hv level ho) x

/-- Each connected component of the positive peaks is a maximum arc. -/
theorem peak_graph (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U) (x : Space) :
    ∃ X D, Branch p q k v b X D ∧ X '' D = connectedComponentIn (peaks p q k v b U) x :=
  component_graph hv level (peaks_atlas hv level ho) x

/-- The nonempty connected components of S, regarded as sets of actual points. -/
def arcs (S : Set Space) : Set (Set Space) :=
  connectedComponentIn S '' S

/-- The charge interval of an arc. -/
def interval (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (A : Set Space) : Set ℝ :=
  charge p q k '' A

/-- Every radius in a graph of peaks has strictly negative charge derivative. -/
theorem slope_neg (h : Branch p q k v b X D) (hs : X '' D ⊆ peaks p q k v b U)
    (hr : r ∈ D) : deriv (strength p q k X) r < 0 :=
  ((maximum_iff h hr).mp (hs ⟨r, hr, rfl⟩).2.2).2

/-- The charge strictly decreases on a graph of peaks, so no such graph contributes
twice at any fixed strength. -/
theorem decreasing (h : Branch p q k v b X D) (hs : X '' D ⊆ peaks p q k v b U) :
    StrictAntiOn (strength p q k X) D :=
  strictAntiOn_of_deriv_neg h.convex
    (fun _ hr => (strength_smooth h hr).continuousAt.continuousWithinAt)
    (fun _ hr => slope_neg h hs (interior_subset hr))

/-- The inverse parametrization by charge is regular and has negative derivative. -/
theorem inverse_deriv (h : Branch p q k v b X D) (hs : X '' D ⊆ peaks p q k v b U)
    (hr : r ∈ D) :
    HasStrictDerivAt (invFunOn (strength p q k X) D)
      (deriv (strength p q k X) r)⁻¹ (strength p q k X r) ∧
        (deriv (strength p q k X) r)⁻¹ < 0 := by
  have hd := (strength_smooth h hr).hasStrictDerivAt one_ne_zero
  have hn := slope_neg h hs hr
  refine ⟨hd.to_local_left_inverse hn.ne ?_, inv_lt_zero.mpr hn⟩
  filter_upwards [h.isOpen.mem_nhds hr] with s hs'
  exact (decreasing h hs).injOn.leftInvOn_invFunOn hs'

/-- Every maximum arc has a nonempty open interval of positive charges. No endpoint
is presumed finite, and the interval need not have zero as its lower endpoint. -/
theorem charge_interval (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (ha : C ∈ arcs (peaks p q k v b U)) :
    (interval p q k C).Nonempty ∧ IsOpen (interval p q k C) ∧
      Convex ℝ (interval p q k C) ∧ interval p q k C ⊆ Ioi 0 := by
  obtain ⟨x, hx, rfl⟩ := ha
  have sub := connectedComponentIn_subset (peaks p q k v b U) x
  obtain ⟨X, D, h, eq⟩ := peak_graph hv level ho x (q := q) (k := k)
  have hs := eq.symm ▸ sub
  have im : interval p q k (connectedComponentIn (peaks p q k v b U) x) =
      strength p q k X '' D := by
    rw [interval, ← eq, image_image]
    rfl
  refine ⟨⟨_, x, mem_connectedComponentIn hx, rfl⟩, ?_, ?_, ?_⟩
  · rw [im]
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨r, hr, rfl⟩
    have hd := (strength_smooth h hr).hasStrictDerivAt one_ne_zero
    rw [← hd.map_nhds_eq (slope_neg h hs hr).ne, Filter.mem_map]
    filter_upwards [h.isOpen.mem_nhds hr] with s hs'
    exact ⟨s, hs', rfl⟩
  · rw [im]
    exact (h.convex.isPreconnected.image _ (fun r hr =>
      (strength_smooth h hr).continuousAt.continuousWithinAt)).convex
  · rintro _ ⟨y, hy, rfl⟩
    exact (sub hy).2.1

/-- The charge is injective on each whole maximum arc. -/
theorem charge_injective (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U)
    (ha : C ∈ arcs (peaks p q k v b U)) : InjOn (charge p q k) C := by
  obtain ⟨x, _, rfl⟩ := ha
  have sub := connectedComponentIn_subset (peaks p q k v b U) x
  obtain ⟨X, D, h, eq⟩ := peak_graph hv level ho x (q := q) (k := k)
  rw [← eq] at sub ⊢
  rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ he
  exact congrArg X ((decreasing h sub).injOn hr hs he)

/-- The arcs active at a prescribed charge. -/
def active (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space)
    (b a : ℝ) (U : Set Space) : Set (Set Space) :=
  {C ∈ arcs (peaks p q k v b U) | a ∈ interval p q k C}

/-- The exact count. It includes all regular maxima in U at the given positive charge,
without any finiteness assumption on the number of critical points or folds. -/
theorem count (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (ho : IsOpen U) (ha : 0 < a) :
    (maximaAt p q k v b a U).encard = (active p q k v b a U).encard := by
  let S := peaks p q k v b U
  let F := connectedComponentIn S
  let M := maximaAt p q k v b a U
  have inj : InjOn F M := by
    intro x hx y hy he
    obtain ⟨px, ax⟩ := (mem_maximaAt ha).mp hx
    obtain ⟨py, ay⟩ := (mem_maximaAt ha).mp hy
    have cy : y ∈ F x := by rw [he]; exact mem_connectedComponentIn py
    exact charge_injective hv level ho (C := F x) ⟨x, px, rfl⟩
      (mem_connectedComponentIn px) cy (ax.trans ay.symm)
  have image : F '' M = active p q k v b a U := by
    ext C
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨px, ax⟩ := (mem_maximaAt ha).mp hx
      exact ⟨⟨x, px, rfl⟩, x, mem_connectedComponentIn px, ax⟩
    · rintro ⟨⟨x, _, rfl⟩, y, hy, ay⟩
      exact ⟨y, (mem_maximaAt ha).mpr ⟨connectedComponentIn_subset S x hy, ay⟩,
        (connectedComponentIn_eq hy).symm⟩
  rw [← image, inj.encard_image]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeArcs
