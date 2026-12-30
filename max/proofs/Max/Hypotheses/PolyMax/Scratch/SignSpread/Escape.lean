import Max.Hypotheses.PolyMax.Scratch.SignSpread.Component
import Max.Hypotheses.PolyMax.Challenge.Stability

/-! # Noncompact branches have an ordinary or an infinite limit

An unbounded sequence of observations on a single regular component
can escape at a time only if the total charge vanishes there. The
statement requires arbitrarily large observations arbitrarily close
to that time. A distant root on a different component cannot witness it.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Escape

open Set Topology Filter Electrostatics Graph Transport Component

set_option autoImplicit false
noncomputable section

variable {S : Set (unitInterval × Space)} {t : unitInterval}

def Far (S : Set (unitInterval × Space)) (t : unitInterval) : Prop :=
  ∀ R : ℝ, ∃ᶠ u in 𝓝 t, ∃ y, (u,y) ∈ S ∧ R < ‖y‖

theorem bounded (h : ∀ t, ¬ Far S t) :
    ∃ R : ℝ, ∀ z ∈ S, ‖z.2‖ ≤ R := by
  let U (R : ℝ) := interior {u | ∀ y : Space, (u,y) ∈ S → ‖y‖ ≤ R}
  have cover : univ ⊆ ⋃ R, U R := by
    intro t _
    have no := h t
    unfold Far at no
    rw [not_forall] at no
    obtain ⟨R,limit⟩ := no
    apply mem_iUnion.mpr
    refine ⟨R,mem_interior_iff_mem_nhds.mpr ?_⟩
    rw [not_frequently] at limit
    filter_upwards [limit] with u hu
    exact fun y hy => le_of_not_gt fun big => hu ⟨y,hy,big⟩
  have directed : Directed (· ⊆ ·) U := by
    have mono : Monotone U := fun a b le =>
      interior_mono fun _ h y hy => (h y hy).trans le
    exact mono.directed_le
  obtain ⟨R,bd⟩ := isCompact_univ.elim_directed_cover U (fun _ => isOpen_interior) cover directed
  exact ⟨R,fun z hz => interior_subset (bd (mem_univ z.1)) z.2 hz⟩

theorem boundary (bad : ¬ IsCompact S) :
    (∃ z ∈ closure S, z ∉ S) ∨ ∃ t, Far S t := by
  by_cases h : IsClosed S
  · right
    by_contra! no
    obtain ⟨R,bd⟩ := bounded no
    have cp := (isCompact_univ (X := ↥unitInterval)).prod (isCompact_closedBall (0:Space) R)
    refine bad (cp.of_isClosed_subset h fun z hz => ⟨mem_univ _,?_⟩)
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bd z hz
  left
  by_contra! all
  exact h (isClosed_of_closure_subset all)

theorem far_noncompact (far : Far S t) : ¬ IsCompact S := by
  intro cp
  let g (z : unitInterval × Space) := ‖z.2‖
  have c : Continuous g := continuous_snd.norm
  obtain ⟨R,bd⟩ := (cp.image c).bddAbove
  obtain ⟨u,y,hy,big⟩ := (far R).exists
  have le : g (u,y) ≤ R := bd (mem_image_of_mem g hy)
  exact big.not_ge le

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {i : Fin n}

theorem neutral (h : Nondegenerate p q x) (far : Far (arc h i) t) :
    ∑ j, move q i t j = 0 := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  by_contra nonzero
  obtain ⟨R,_,bound⟩ := exterior_exclusion p nonzero
  have c : Continuous (fun u => (p,move q i u)) := continuous_const.prodMk (continuous q i)
  obtain ⟨u,⟨y,hy,big⟩,hu⟩ := ((far R).and_eventually (c.continuousAt.eventually bound)).exists
  exact big.not_ge (hu y (Component.member h i hy).1)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Escape
