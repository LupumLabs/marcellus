import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePin
import Mathlib.Topology.MetricSpace.Thickening

/-! # A full regular inventory excludes all additional equilibria

The array needs one nonzero strength. Its sites need not be distinct.
Pinning a single extra equilibrium would give too many regular roots
after a perturbation. Thus near a full regular list even an unobserved
nonisolated equilibrium is impossible. The exclusion is uniform near
compact families of such lists.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSaturated

open Electrostatics Topology Filter Challenge Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}

theorem exhaustive {J : Type} [Fintype J] {z : J → Space} (hi : q i ≠ 0)
    (inj : Function.Injective z) (reg : ∀ j, Nondegenerate p q (z j))
    (full : Fintype.card J = maxCount n) (extra : Equilibrium p q x) : ∃ j, z j = x := by
  by_contra! sep
  obtain ⟨t,y,_,mono,ok⟩ := (JointWeakDeletePin.simultaneous hi extra inj reg sep).exists
  have over := JointWeakDeleteCount.regular_bound (Nat.zero_lt_of_lt i.isLt) mono ok
  rw [Fintype.card_option,full] at over
  omega

def Saturated (p : Fin n → Space) (q : Fin n → ℝ) :=
  (∃ i, q i ≠ 0) ∧ ∃ z : Fin (maxCount n) → Space,
    Function.Injective z ∧ ∀ j, Nondegenerate p q (z j)

theorem regular (h : Saturated p q) (old : Equilibrium p q x) : Nondegenerate p q x := by
  obtain ⟨⟨_,hi⟩,z,inj,reg⟩ := h
  obtain ⟨j,rfl⟩ := exhaustive hi inj reg (Fintype.card_fin _) old
  exact reg j

theorem family {J : Type} [Fintype J] {z : J → Space} (hi : q i ≠ 0)
    (inj : Function.Injective z) (reg : ∀ j, Nondegenerate p q (z j))
    (full : Fintype.card J = maxCount n) :
    ∃ f : J → Path.P n → Space, (∀ j, f j (p,q) = z j) ∧
      (∀ j, ContinuousAt (f j) (p,q)) ∧ ∀ᶠ A in 𝓝 (p,q), A.2 i ≠ 0 ∧
        Function.Injective (fun j => f j A) ∧ (∀ j, Nondegenerate A.1 A.2 (f j A)) ∧
        ∀ y, Equilibrium A.1 A.2 y → ∃ j, f j A = y := by
  choose f init cont stay using fun j => regular_branch (reg j)
  have distinct := eventually_injective_family cont (by simpa only [init] using inj)
  have active : ∀ᶠ A in 𝓝 (p,q), A.2 i ≠ 0 :=
    ((continuous_apply i).comp continuous_snd).continuousAt.eventually_ne hi
  refine ⟨f,init,cont,?_⟩
  filter_upwards [active,distinct,eventually_all.mpr stay] with A live mono ok
  exact ⟨live,mono,ok,fun _ h => exhaustive live mono ok full h⟩

theorem open_set : IsOpen {A : Path.P n | Saturated A.1 A.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p,q⟩ ⟨⟨i,hi⟩,z,inj,reg⟩
  obtain ⟨f,_,_,near⟩ := family hi inj reg (Fintype.card_fin _)
  filter_upwards [near] with A h
  exact ⟨⟨i,h.1⟩,fun j => f j A,h.2.1,h.2.2.1⟩

theorem uniform {X : Type*} [TopologicalSpace X] {U : Set X} (cp : IsCompact U)
    {a : X → Path.P n} (ct : ContinuousOn a U)
    (sat : ∀ s ∈ U, Saturated (a s).1 (a s).2) :
    ∃ ε > (0:ℝ), ∀ s ∈ U, ∀ B : Path.P n, dist B (a s) ≤ ε → Saturated B.1 B.2 := by
  have sub : a '' U ⊆ {A : Path.P n | Saturated A.1 A.2} := by
    rintro _ ⟨s,hs,rfl⟩
    exact sat s hs
  obtain ⟨ε,pos,ok⟩ := (cp.image_of_continuousOn ct).exists_cthickening_subset_open open_set sub
  exact ⟨ε,pos,fun s hs B small =>
    ok (Metric.mem_cthickening_of_dist_le B (a s) ε _ ⟨s,hs,rfl⟩ small)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSaturated
