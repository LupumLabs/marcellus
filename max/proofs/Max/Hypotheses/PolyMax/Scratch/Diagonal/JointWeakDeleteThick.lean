import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteThree

/-! # One positive strip width at every equilibrium of a full array

The width is uniform over observations, unit normals and directed
receivers. The array simultaneously has all reversal and transfer
preparations and retains the initial maximizing inventory. The width
depends on the chosen array. No dimension-only lower bound is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteThick

open Electrostatics Challenge SignSpread MeasureTheory Metric Set Filter Topology
open JointWeakDeletePlane JointWeakDeleteGeneric RayPruneProjectionAtom

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem one (ok : Apart p q 0) {x : Space} (root : Equilibrium p q x)
    (j : Fin n) (i : Fin 3 ↪ Fin n) :
    ∀ᶠ c in 𝓝 (0:ℝ), ∀ e : Space, ‖e‖ = 1 → (∀ a, i a ≠ j) →
      ∃ a, c < |delta p q x e j (i a)| := by
  let S := sphere (0:Space) 1
  let P (w : ℝ × Space) := (∀ a, i a ≠ j) →
      ∃ a, w.1 < |delta p q x w.2 j (i a)|
  suffices ∀ᶠ c in 𝓝 (0:ℝ), ∀ e ∈ S, P (c,e) from
    this.mono fun _ hc e he => hc e (mem_sphere_zero_iff_norm.mpr he)
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro e he
  by_cases miss : ∀ a, i a ≠ j
  · obtain ⟨a,live⟩ := ok x root e (mem_sphere_zero_iff_norm.mp he) j i miss
    have ct : Continuous (fun w : ℝ × Space => |delta p q x w.2 j (i a)|) := by
      unfold delta axial
      fun_prop
    exact (continuous_fst.continuousAt.eventually_lt ct.continuousAt
      (show (0:ℝ) < |delta p q x e j (i a)| from live)).mono fun _ lt _ => ⟨a,lt⟩
  exact Eventually.of_forall fun _ bad => (miss bad).elim

theorem width (r : Ready p q) (ok : Apart p q 0) : ∃ c > 0, Thick p q c := by
  let T := JointWeakDeleteIndex.all p q
  have near : ∀ᶠ c in 𝓝 (0:ℝ), ∀ x ∈ T, ∀ j (i : Fin 3 ↪ Fin n),
      ∀ e : Space, ‖e‖ = 1 → (∀ a, i a ≠ j) → ∃ a, c < |delta p q x e j (i a)| :=
    T.eventually_all.mpr fun x hx => eventually_all.mpr fun j => eventually_all.mpr
      (one ok (JointWeakDeleteIndex.mem_all.mp hx).1 j)
  obtain ⟨c,hc,cp⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioi 0)).exists
  refine ⟨c,cp,thick fun x root e unit j i => ?_⟩
  have mem := (JointWeakDeletePartition.member r.prepared.initial).mpr root
  exact hc x mem j i e unit

theorem joint {E : Path.P n → Prop} (extra : ∀ᵐ A ∂volume, E A)
    (hn : 4 ≤ n) (A : Path.P n) :
    ∃ᶠ B in 𝓝 A, Ready B.1 B.2 ∧ (∃ c > 0, Thick B.1 B.2 c) ∧ E B := by
  refine (JointWeakDeleteGeneric.joint ((JointWeakDeleteThree.generic n).and extra) hn A).mono ?_
  exact fun _ h => ⟨h.1,width h.1 (h.2.1 h.1.net h.1.prepared.active),h.2.2⟩

theorem nearby (hn : 4 ≤ n) (A : Path.P n) :
    ∃ᶠ B in 𝓝 A, Ready B.1 B.2 ∧ ∃ c > 0, Thick B.1 B.2 c :=
  (joint (E := fun _ => True) (Eventually.of_forall fun _ => trivial) hn A).mono
    fun _ h => ⟨h.1,h.2.1⟩

theorem maximum (hn : 4 ≤ n) :
    ∃ (a : Path.P n) (z : Fin (maxCount n) → Space), Ready a.1 a.2 ∧
      DeleteStart.Full a.1 a.2 ∧ Level.Sample a.1 a.2 0 z ∧ ∃ c > 0, Thick a.1 a.2 c := by
  obtain ⟨p,q,inst⟩ := Physical.record (by omega : 0 < n)
  have eq := ChamberShift.preserved inst.regular ∅
  simp only [Physical.start] at eq
  obtain ⟨B,⟨ready,cap⟩,h⟩ := ((nearby hn _).and_eventually eq).exists
  have full : DeleteStart.Full B.1 B.2 := by
    simpa only [DeleteStart.Full,Physical.count,Physical.start] using
      (congrFun h.2 ∅).trans inst.initial
  obtain ⟨z,s⟩ := sample ready full
  exact ⟨B,z,ready,full,s,cap⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteThick
