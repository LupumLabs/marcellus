import Navier.CyclicTail.FiveSector
import Navier.CyclicTail.FiveEntryCore

/-! Sparse sums over one signed sector of the cube-five stencil. -/

namespace Navier.CyclicTail.Lattice.Five

set_option autoImplicit false

private instance (σ : Sector) (u : Key) : Decidable (valid σ u) := by
  unfold valid inCore
  infer_instance

private def steps : List (Fin 3 × Bool × Fin 3) :=
  [0, 1, 2] ×ˢ ([false, true] ×ˢ [0, 1, 2])

private def adjacentKey (v : Key) (p : Fin 3 × Bool × Fin 3) : Key :=
  (neighbor v.1 p.1 p.2.1, p.2.2)

/-- The center and the valid polarizations at each of its six neighbors. -/
def star (σ : Sector) (v : Key) : List Key :=
  (v :: steps.map (adjacentKey v)).filter fun u => decide (valid σ u)

private theorem adjacentKey_injective (v : Key) : Function.Injective (adjacentKey v) := by
  rintro ⟨i, s, a⟩ ⟨j, t, b⟩ h
  have hi : neighbor v.1 i s i = neighbor v.1 j t i :=
    congrFun (congrArg Prod.fst h) i
  have hab : a = b := congrArg Prod.snd h
  by_cases e : i = j
  · subst j
    cases s <;> cases t <;> simp [neighbor, sign, hab] at hi ⊢ <;> omega
  · cases s <;> simp [neighbor, sign, e] at hi

private theorem adjacent_distance (v : Key) (p : Fin 3 × Bool × Fin 3) :
    distance (adjacentKey v p).1 v.1 = 1 := by
  have h := Entry.distance_neighbor (neighbor v.1 p.1 p.2.1) p.1 (!p.2.1)
  rw [neighbor_reverse] at h
  exact h

theorem star_nodup (σ : Sector) (v : Key) : (star σ v).Nodup := by
  refine List.Nodup.filter _ (List.nodup_cons.mpr ⟨?_,
    List.Nodup.map (adjacentKey_injective v) (by decide : steps.Nodup)⟩)
  intro h
  obtain ⟨p, _, hp⟩ := List.mem_map.mp h
  have hd := adjacent_distance v p
  simp [hp, distance] at hd

theorem star_length (σ : Sector) (v : Key) : (star σ v).length ≤ 19 := by
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_cons, List.length_map]
  decide

theorem mem_star (σ : Sector) (v u : Key) :
    u ∈ star σ v ↔ valid σ u ∧ (u = v ∨ distance u.1 v.1 = 1) := by
  rw [star, List.mem_filter, decide_eq_true_eq, and_comm, List.mem_cons]
  refine and_congr_right fun _ => or_congr_right ?_
  constructor
  · intro h
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    exact adjacent_distance v p
  · intro h
    let j := Entry.axis u.1 v.1
    let s := Entry.side u.1 v.1 j
    have hv : neighbor u.1 j s = v.1 := Entry.distance_one h
    have all : ∀ p, p ∈ steps := by decide
    refine List.mem_map.mpr ⟨(j, !s, u.2), all _, Prod.ext ?_ rfl⟩
    change neighbor v.1 j (!s) = u.1
    rw [← hv, neighbor_reverse]

theorem sum_star {σ : Sector} {v : Key} (hv : valid σ v) (f : Key → ℚ)
    (off : ∀ u, distance u.1 v.1 ≠ 1 → u ≠ v → f u = 0) :
    (∑ u ∈ keys σ, f u) = ((star σ v).map f).sum := by
  rw [← List.sum_toFinset f (star_nodup σ v)]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro u hu
    exact (mem_keys σ u).mpr ((mem_star σ v u).mp (List.mem_toFinset.mp hu)).1
  · intro u hu hn
    rw [List.mem_toFinset, mem_star] at hn
    exact off u (fun h => hn ⟨(mem_keys σ u).mp hu, Or.inr h⟩)
      (fun h => hn ⟨h.symm ▸ hv, Or.inl h⟩)

example : (star ![false, false, false] (![4, 4, 4], 0)).length = 19 := by decide +kernel
example : (star ![false, false, false] (![5, 5, 5], 0)).length = 10 := by decide +kernel
example : (star ![false, false, false] (![3, 0, 0], 1)).length = 4 := by decide +kernel

end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.star

/-- info: 'Navier.CyclicTail.Lattice.Five.sum_star' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.sum_star
