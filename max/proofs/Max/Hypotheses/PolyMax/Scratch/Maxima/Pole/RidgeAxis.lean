import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisCenter
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisField

/-! # S2 for arbitrary positive charges on the bisector of two equal marks

The bound is unconditional in this configuration. Neither distinct site labels
nor a genericity condition on the strengths are needed. Sources at the midpoint
are permitted and count on neither open side.

* The horizontal balance and tilted Hessian estimate force every counted maximum
  onto the perpendicular bisector.
* The scaled derivative chain gives at most one upward crossing between sources.
* Ranking by the number of positive labels strictly below the maximum on its side
  gives an injection into the d + 1 gaps for d labels on that side.

This solves the one-near budget and the arbitrary-depth side bound under these
symmetry hypotheses. For positive sites outside the bisector the centering test
and the third derivative sign both need new arguments.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxis

open DefectBasic Ridge RidgeFar RidgeAxisFrame RidgeAxisCenter Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
  {v e X : Space} {b : ℝ}

/-- All unmarked sites are on the perpendicular bisector. -/
def Bisected (p : Fin n → Space) (i l : Fin n) : Prop :=
  ∀ j, j ≠ i → j ≠ l → dist (p j) (p i) = dist (p j) (p l)

theorem Bisected.rest {j : Fin n} (sites : Bisected p i l) (hj : j ∈ rest i l) :
    dist (p j) (p i) = dist (p j) (p l) := by
  obtain ⟨hi, hl⟩ := mem_rest.mp hj
  exact sites j hi hl

/-- Every counted point is equidistant from the two marks. -/
theorem equidistant (f : Frame p i l v e b) (same : q l = q i) (neg : q i ≤ 0)
    (pos : ∀ j, j ≠ i → j ≠ l → 0 < q j) (sites : Bisected p i l)
    (up : X ∈ side p i e) (h : Maximum p q v b X) : dist X (p i) = dist X (p l) := by
  let A := axes f
  have hit := center A same neg (fun j hj => (pos j (mem_rest.mp hj).1 (mem_rest.mp hj).2).le)
    (fun _ => sites.rest) up h
  obtain ⟨left, right⟩ := A.mark_dist (A.height X)
  rw [hit] at left right
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (left.trans right.symm)

private theorem rank_bound {α : Type*} {S : Set α} {J : Set (Fin n)}
    (h : α → ℝ) (z : Fin n → ℝ) (inj : InjOn h S)
    (sep : ∀ X ∈ S, ∀ Y ∈ S, h X < h Y → ∃ j ∈ J, h X < z j ∧ z j < h Y) :
    S.encard ≤ J.encard + 1 := by
  let low (X : α) := {j ∈ J | z j < h X}
  let rank (X : α) : Fin (J.ncard + 1) :=
    ⟨(low X).ncard, Nat.lt_succ_of_le (ncard_le_ncard (fun _ hj => hj.1))⟩
  have strict (X) (hx : X ∈ S) (Y) (hy : Y ∈ S) (lt : h X < h Y) : rank X < rank Y := by
    obtain ⟨j, hj, lowj, highj⟩ := sep X hx Y hy lt
    change (low X).ncard < (low Y).ncard
    exact ncard_lt_ncard ⟨fun _ hm => ⟨hm.1, hm.2.trans lt⟩,
      fun sub => lowj.not_gt (sub (show j ∈ low Y from ⟨hj, highj⟩)).2⟩
  have unique : InjOn rank S := by
    intro X hx Y hy eq
    rcases lt_trichotomy (h X) (h Y) with lt | he | gt
    · exact ((strict X hx Y hy lt).ne eq).elim
    · exact inj hx hy he
    exact ((strict Y hy X hx gt).ne eq.symm).elim
  refine (encard_le_encard_of_injOn (mapsTo_univ rank S) unique).trans_eq ?_
  rw [encard_univ]
  simp

/-- The one-sided S2 budget holds for arbitrary numbers of positive sites
on either side. It counts the actual in-plane maxima of the full potential. -/
theorem budget (f : Frame p i l v e b) (same : q l = q i) (neg : q i ≤ 0)
    (pos : ∀ j, j ≠ i → j ≠ l → 0 < q j) (sites : Bisected p i l) :
    {X ∈ side p i e | Maximum p q v b X}.encard ≤
      {j | 0 < q j ∧ p j ∈ side p i e}.encard + 1 := by
  let A := axes f
  let S := {X ∈ side p i e | Maximum p q v b X}
  have hq (j) (hj : j ∈ rest i l) : 0 < q j :=
    pos j (mem_rest.mp hj).1 (mem_rest.mp hj).2
  have hit (X) (hx : X ∈ S) : A.axis (A.height X) = X :=
    center A same neg (fun j hj => (hq j hj).le) (fun _ => sites.rest) hx.1 hx.2
  apply rank_bound A.height A.z
  · intro X hx Y hy eq
    exact (hit X hx).symm.trans ((congrArg A.axis eq).trans (hit Y hy))
  intro X hx Y hy lt
  have hp := (A.mem_side X).mp hx.1
  obtain ⟨j, hj, low, high⟩ := RidgeAxisField.separate A hq (fun _ => sites.rest) hp lt
    (by rw [hit X hx]; exact hx.2) (by rw [hit Y hy]; exact hy.2)
  exact ⟨j, ⟨hq j hj, (A.mem_side _).mpr (hp.trans low)⟩, low, high⟩

/-- With a single near charge this rules out any third simultaneous maximum. -/
theorem one_near (h : Single p q i l k v e b) (same : q l = q i) (sites : Bisected p i l) :
    {X ∈ side p i e | Maximum p q v b X}.encard ≤ 2 := by
  have le := budget h.toFrame same h.left.le h.pos sites
  rw [sources h, encard_singleton] at le
  exact le.trans_eq (by norm_num)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxis
