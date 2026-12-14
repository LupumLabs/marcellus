import Navier.CyclicTail.StrongWitness.Sector
import Navier.CyclicTail.FiveEntryCore

/-! Local formulas for the two Gram matrices. The overlap has at most seven
retained sites. The only exterior sites needed are the immediate exterior
neighbors of this same overlap, even for the second Gram matrix. -/

namespace Navier.CyclicTail.Lattice.StrongTest.Witness

open scoped InnerProductSpace
open ContinuousLinearMap Five

set_option autoImplicit false

def patch (u : Key) : Finset Wave :=
  (insert u.1 (Finset.univ.image fun p : Fin 3 × Bool => neighbor u.1 p.1 p.2)).filter
    (fun k => ¬outsideCube 5 k)

def overlap (u v : Key) := patch u ∩ patch v

def halo (u v : Key) := (overlap u v).biUnion (exteriorNeighbors 5)

noncomputable section

def point (u : Key) (k : Wave) : Vec :=
  if k = u.1 then EuclideanSpace.single u.2 1 else 0

/-- The adjoint stencil, including the identity, via twice the symmetric
part minus the forward stencil. All three sums are on single-mode data. -/
def adjointAt (u : Key) (k : Wave) : Vec :=
  point u k + (20 / 6 : ℝ) •
    ((2 : ℝ) • (∑ j, ∑ s, symBlock k j s (point u (neighbor k j s))) -
      ∑ j, ∑ s, block k j s (point u (neighbor k j s)))

def dualAt (u : Key) (k : Wave) : Vec :=
  if outsideCube 5 k then 0 else adjointAt u k

/-- On the exterior the identity acting on the retained output vanishes. -/
def portAt (u : Key) (l : Wave) : Vec :=
  adjointAt u l + (20 / 6 : ℝ) • ∑ j, ∑ s, block l j s (dualAt u (neighbor l j s))

private theorem point_eq (u : Key) (k : Wave) : impulse u k = point u k := by
  simp only [impulse, lp.single_apply, Pi.single_apply, point]

private theorem adjoint_eq (u : Key) (k : Wave) :
    adjoint (atAmplitude 20) (impulse u) k = adjointAt u k := by
  have eq (x : Lattice) : adjoint drift x = (2 : ℝ) • symDrift x - drift x := by
    simp only [symDrift, smul_apply, add_apply]
    module
  simp only [atAmplitude, map_add, map_smul, adjoint_id, add_apply, id_apply, smul_apply,
    eq, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    symDrift_apply, action, point_eq, adjointAt]

theorem dual_eq (u : Key) (k : Wave) :
    dual 5 (atAmplitude 20) (impulse u) k = dualAt u k := by
  simp only [dual, comp_apply, inside, sub_apply, id_apply, lp.coeFn_sub, Pi.sub_apply,
    exterior_apply, adjoint_eq, dualAt, outsideCube]
  split <;> simp

private theorem port_eq (u : Key) (l : Wave) :
    directed 5 (atAmplitude 20) (impulse u) l = if outsideCube 5 l then portAt u l else 0 := by
  simp only [directed, comp_apply, add_apply, exterior_apply, outsideCube]
  split
  · rename_i hl
    have zero : dual 5 (atAmplitude 20) (impulse u) l = 0 := by
      rw [dual_eq, dualAt, if_pos (show outsideCube 5 l from hl)]
    have act (x : Lattice) : atAmplitude 20 x l = x l + (20 / 6 : ℝ) • drift x l := rfl
    simp only [lp.coeFn_add, Pi.add_apply, adjoint_eq, act, zero, zero_add, action, dual_eq,
      portAt]
  · rfl

private theorem no_step {u : Key} {k : Wave}
    (h : ∀ j s, neighbor k j s ≠ u.1) : adjointAt u k = point u k := by
  have hz (j s) : point u (neighbor k j s) = 0 := if_neg (h j s)
  have bz (j s) : block k j s 0 = 0 := by simp [block, project]
  simp [adjointAt, hz, bz]

private theorem dual_support {u : Key} {k : Wave} (h : k ∉ patch u) : dualAt u k = 0 := by
  unfold dualAt
  split
  · rfl
  next hk =>
    have off : ∀ j s, neighbor k j s ≠ u.1 := by
      rintro j s he
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(j, !s), Finset.mem_univ _, by simp only [← he, neighbor_reverse]⟩), hk⟩)
    rw [no_step off, point, if_neg]
    rintro rfl
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hk⟩)

private theorem port_support {u : Key} {l : Wave} (hu : ¬outsideCube 5 u.1)
    (hl : outsideCube 5 l) (h : portAt u l ≠ 0) : ∃ j s, neighbor l j s ∈ patch u := by
  by_contra! off
  have hn : ∀ j s, neighbor l j s ≠ u.1 := by
    intro j s he
    exact off j s (he.symm ▸ (show u.1 ∈ patch u from
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hu⟩))
  have ne : l ≠ u.1 := fun he => hu (he ▸ hl)
  have hz (j s) : dualAt u (neighbor l j s) = 0 := dual_support (off j s)
  have bz (j s) : block l j s 0 = 0 := by simp [block, project]
  exact h (by simp [portAt, no_step hn, point, ne, hz, bz])

private theorem one_inward {l : Wave} (hl : outsideCube 5 l)
    {i j : Fin 3} {s t : Bool} (hi : ¬outsideCube 5 (neighbor l i s))
    (hj : ¬outsideCube 5 (neighbor l j t)) : neighbor l i s = neighbor l j t := by
  obtain ⟨a, ha⟩ := hl
  have axis (b : Fin 3) (r : Bool) (h : ¬outsideCube 5 (neighbor l b r)) : a = b := by
    by_contra ne
    exact h ⟨a, by simpa only [neighbor, if_neg ne] using ha⟩
  obtain rfl := axis i s hi
  obtain rfl := axis j t hj
  have hs : (l a - sign s).natAbs ≤ 5 :=
    le_of_not_gt fun bad => hi ⟨a, by simpa [neighbor] using bad⟩
  have ht : (l a - sign t).natAbs ≤ 5 :=
    le_of_not_gt fun bad => hj ⟨a, by simpa [neighbor] using bad⟩
  have : s = t := by cases s <;> cases t <;> simp [sign] at * <;> omega
  rw [this]

private theorem halo_outside {u v : Key} {l : Wave} (h : l ∈ halo u v) : outsideCube 5 l := by
  simp only [halo, Finset.mem_biUnion, exteriorNeighbors, Finset.mem_filter] at h
  obtain ⟨_, _, _, hl⟩ := h
  exact hl

private theorem halo_zero {u v : Key} (hu : ¬outsideCube 5 u.1) (hv : ¬outsideCube 5 v.1)
    {l : Wave} (hl : outsideCube 5 l) (h : l ∉ halo u v) :
    ⟪portAt u l, portAt v l⟫_ℝ = 0 := by
  by_cases hx : portAt u l = 0
  · rw [hx, inner_zero_left]
  by_cases hy : portAt v l = 0
  · rw [hy, inner_zero_right]
  obtain ⟨i, s, hi⟩ := port_support hu hl hx
  obtain ⟨j, t, hj⟩ := port_support hv hl hy
  have eq := one_inward hl (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  rw [← eq] at hj
  apply False.elim
  apply h
  simp only [halo, Finset.mem_biUnion, overlap, Finset.mem_inter, exteriorNeighbors, Finset.mem_filter]
  exact ⟨neighbor l i s, ⟨hi, hj⟩, Finset.mem_image.mpr ⟨(i, !s), Finset.mem_univ _,
    neighbor_reverse l i s⟩, hl⟩

private theorem dual_inner (u v : Key) :
    ⟪dual 5 (atAmplitude 20) (impulse u), dual 5 (atAmplitude 20) (impulse v)⟫_ℝ =
      ∑ k ∈ overlap u v, ⟪dualAt u k, dualAt v k⟫_ℝ := by
  rw [lp.inner_eq_tsum]
  simp only [dual_eq]
  apply tsum_eq_sum
  intro k hk
  by_cases h : k ∈ patch u
  · rw [dual_support (u := v) (fun hv => hk (Finset.mem_inter.mpr ⟨h, hv⟩)), inner_zero_right]
  · rw [dual_support h, inner_zero_left]

private theorem port_inner {u v : Key} (hu : ¬outsideCube 5 u.1) (hv : ¬outsideCube 5 v.1) :
    ⟪directed 5 (atAmplitude 20) (impulse u), directed 5 (atAmplitude 20) (impulse v)⟫_ℝ =
      ∑ l ∈ halo u v, ⟪portAt u l, portAt v l⟫_ℝ := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := halo u v)]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hp : outsideCube 5 l := halo_outside (u := u) (v := v) (l := l) hl
    rw [port_eq, port_eq, if_pos hp, if_pos hp]
  · intro l hl
    rw [port_eq, port_eq]
    split
    · exact halo_zero hu hv (by assumption) hl
    · exact inner_zero_left _

/-- No lattice operators or infinite sums are needed to calculate a single entry. -/
def localKernel (b : Bool) (u v : Key) : ℝ :=
  let g := ∑ k ∈ overlap u v, ⟪dualAt u k, dualAt v k⟫_ℝ
  if b then (441 / 625) * g - ∑ l ∈ halo u v, ⟪portAt u l, portAt v l⟫_ℝ
  else g - (16 / 49) * ⟪point u v.1, EuclideanSpace.single v.2 (1 : ℝ)⟫_ℝ

theorem kernel_local (b : Bool) {u v : Key} (hu : ¬outsideCube 5 u.1)
    (hv : ¬outsideCube 5 v.1) : kernel b u v = localKernel b u v := by
  dsimp only [kernel, form, localKernel]
  rw [dual_inner, port_inner hu hv, ← point_eq]
  simp only [impulse, lp.inner_single_right]

theorem entry_local (b : Bool) (σ : Sector) {u v : Key} (hu : inCore u.1) (hv : inCore v.1) :
    entry b σ u v = (mult u.1 : ℝ) * mult v.1 / 8 *
      ∑ f : Sector, amp σ f v * localKernel b u (reflect f v) := by
  unfold entry
  refine congrArg (fun t : ℝ => (mult u.1 : ℝ) * mult v.1 / 8 * t) ?_
  refine Finset.sum_congr rfl fun f _ => ?_
  exact congrArg (fun t : ℝ => amp σ f v * t) (kernel_local b (u := u) (v := reflect f v)
    hu.2.2 (mt (outside_mode 0 f 5 v.1).mp hv.2.2))

private theorem patch_distance {u : Key} {k : Wave} (h : k ∈ patch u) :
    distance u.1 k ≤ 1 := by
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp h).1 with rfl | hn
  · simp [distance]
  obtain ⟨⟨j,s⟩, _, rfl⟩ := Finset.mem_image.mp hn
  exact (Entry.distance_neighbor u.1 j s).le

private theorem no_overlap {u v : Key} (h : 2 < distance u.1 v.1) :
    overlap u v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hu := patch_distance (u := u) (Finset.mem_inter.mp hk).1
  have hv := patch_distance (u := v) (Finset.mem_inter.mp hk).2
  have coord (i : Fin 3) :
      (u.1 i - v.1 i).natAbs ≤ (u.1 i - k i).natAbs + (v.1 i - k i).natAbs := by omega
  have c₀ := coord 0
  have c₁ := coord 1
  have c₂ := coord 2
  unfold distance at h hu hv
  exact (by omega : ¬ 2 < (u.1 0 - v.1 0).natAbs + (u.1 1 - v.1 1).natAbs +
    (u.1 2 - v.1 2).natAbs) h

/-- Both matrices are exactly zero beyond two lattice steps. The two extra
directed factors do not enlarge the support, by uniqueness of the inward edge. -/
theorem entry_far (b : Bool) (σ : Sector) {u v : Key} (hu : inCore u.1) (hv : inCore v.1)
    (h : 2 < distance u.1 v.1) : entry b σ u v = 0 := by
  rw [entry_local b σ hu hv]
  suffices hz : ∀ f, localKernel b u (reflect f v) = 0 by simp [hz]
  intro f
  have he (i : Fin 3) :
      (u.1 i - v.1 i).natAbs ≤ (u.1 i - (reflect f v).1 i).natAbs := by
    rw [reflect_coord]
    have a := hu.1 i
    have c := hv.1 i
    cases f i <;> simp [sign]
    omega
  have far : 2 < distance u.1 (reflect f v).1 :=
    h.trans_le (Nat.add_le_add (Nat.add_le_add (he 0) (he 1)) (he 2))
  have ne : (reflect f v).1 ≠ u.1 := by
    intro eq
    simp [distance, eq] at far
  simp [localKernel, halo, no_overlap (u := u) (v := reflect f v) far, point, ne]

end
end Navier.CyclicTail.Lattice.StrongTest.Witness

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Witness.entry_local' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Witness.entry_local

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Witness.entry_far' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Witness.entry_far
