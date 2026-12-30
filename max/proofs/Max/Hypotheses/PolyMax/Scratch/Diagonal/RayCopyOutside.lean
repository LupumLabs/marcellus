import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyQuiet
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldLoss

/-! # Removing all nearby paid centres

Enlarge a compact pole-free set by balls with radii half the nearest
original source distance. This set is still compact and pole-free.
It contains every centre of a paid neighborhood touching the original
compact set, uniformly in all sufficiently small site perturbations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyOutside

open Resolution.SplitScale Challenge.Record RayExposeExtend RayCopyRegion RayCopyQuiet
open RayFoldLoss Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {K : Set Space}

theorem buffer (cp : IsCompact K) (off : Away p K) (i : Fin n) :
    ∃ B : Set Space, IsCompact B ∧ Away p B ∧
      ∀ x ∈ K, ∀ y, (∀ j, 2 * dist x y ≤ dist x (p j)) → y ∈ B := by
  let f (x : Space) := dist x (p i) + ‖x‖
  have ct : Continuous f := by unfold f; fun_prop
  obtain ⟨R,le⟩ := (cp.image ct).bddAbove
  let S := {w : Space × Space | ∀ j, 2 * dist w.1 w.2 ≤ dist w.1 (p j)}
  have closed : IsClosed S := by
    simp only [S,setOf_forall]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  have c := (cp.prod (isCompact_closedBall (0:Space) R)).inter_right closed
  refine ⟨_,c.image continuous_snd,?_,?_⟩
  · rintro _ ⟨⟨x,y⟩,⟨⟨hx,_⟩,h⟩,rfl⟩ j eq
    change y = p j at eq
    have h' : 2 * dist x y ≤ dist x (p j) := h j
    rw [eq] at h'
    linarith only [h',dist_pos.mpr (off x hx j)]
  intro x hx y h
  have a : dist x (p i) + ‖x‖ ≤ R := le (mem_image_of_mem f hx)
  have b := dist_triangle y x 0
  rw [dist_zero_right,dist_zero_right,dist_comm y x] at b
  exact ⟨(x,y),⟨⟨hx,mem_closedBall.mpr (by
    rw [dist_zero_right]; linarith only [a,b,h i,dist_nonneg (x := x) (y := y)])⟩,h⟩,rfl⟩

def Miss (L : ℕ) (p : Fin (n+1) → Space) (q : Fin (n+1) → ℝ) (K : Set Space) :=
  ∀ k ≤ L, ∀ b D, K ⊆ (paid p q k b D)ᶜ

theorem unpaid (cp : IsCompact K) (off : Away p K) (q : Fin n → ℝ) (i : Fin n) (L : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ a in 𝓝 (duplicate p i,split q i t), Miss L a.1 a.2 K := by
  obtain ⟨B,hB,far,sub⟩ := buffer cp off i
  have hold : ∀ᶠ u in 𝓝 (duplicate p i),
      ∀ x ∈ K, ∀ j, dist x (u (Fin.succ j)) < 2 * dist x (p j) := by
    refine cp.eventually_forall_of_forall_eventually ?_
    intro x hx
    refine eventually_all.mpr fun j => ?_
    have a : Continuous (fun w : (Fin (n+1) → Space) × Space =>
        dist w.2 (w.1 (Fin.succ j))) := by fun_prop
    have b : Continuous (fun w : (Fin (n+1) → Space) × Space =>
        2 * dist w.2 (p j)) := by fun_prop
    exact a.continuousAt.eventually_lt b.continuousAt
      (by simp only [duplicate,Fin.cons_succ]; linarith only [dist_pos.mpr (off x hx j)])
  filter_upwards [persist hB far q i L] with t ht
  filter_upwards [ht,continuousAt_fst.eventually hold] with a silent near k hk b D x hx
  have close {y : Space} {s : ℕ} (hy : ∀ j, y ≠ a.1 j)
      (hit : x ∈ ball y (reach a.1 y s / 4)) : y ∈ B := by
    refine sub x hx y fun j => ?_
    have tri := dist_triangle y x (a.1 (Fin.succ j))
    rw [dist_comm y x] at tri
    rw [mem_ball] at hit
    linarith only [hit,near x hx j,tri,tight hy s,nearest a.1 y (Fin.succ j),
      dist_nonneg (x := x) (y := y)]
  rintro (fold|support)
  · obtain ⟨y,⟨crit,e,v⟩,hy⟩ := mem_iUnion₂.mp fold
    exact (silent y (close crit.1 hy) k hk).not_ge (RayFoldSignal.visible crit.1 v).linear
  obtain ⟨y,⟨crit,M,v⟩,hy⟩ := mem_iUnion₂.mp support
  exact (silent y (close crit.1 hy) k hk).not_ge (RayClusterModel.visible crit.1 v).linear

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyOutside
