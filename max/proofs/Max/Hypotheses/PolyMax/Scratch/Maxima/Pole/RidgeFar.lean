import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBase
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Defect

/-! # The pole count with a closed far side

For two marked sites, choose the open side containing the pole. All other
unmarked charges are nonnegative and those of positive strength are on the
closed opposite side. The zeroed pole is an extra label of strength zero.
The physical comparison then bounds the number of B arcs by one. The gap
for a depth bound of two is exactly the remaining count of active A arcs.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeFar

open Challenge Function Set Ridge RidgeArcs RidgeBase DefectBasic Defect
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
  {v e : Space} {b a : ℝ}

/-- The ambient open half-space. A maximum in this set also lies on the plane. -/
def side (p : Fin n → Space) (i : Fin n) (e : Space) :=
  {x : Space | 0 < ⟪e, x - p i⟫}

theorem side_open : IsOpen (side p i e) :=
  isOpen_lt continuous_const (by fun_prop)

/-- Physical data for the one-near case of S2. Other positive sites may lie on
the marked line. The charged label k is on the chosen strict side. -/
structure Single (p : Fin n → Space) (q : Fin n → ℝ) (i l k : Fin n) (v e : Space)
    (b : ℝ) : Prop extends Frame p i l v e b where
  inj : Function.Injective p
  left : q i < 0
  right : q l < 0
  ki : k ≠ i
  kl : k ≠ l
  pos : ∀ j, j ≠ i → j ≠ l → 0 < q j
  near : p k ∈ side p i e
  far : ∀ j, j ≠ i → j ≠ l → j ≠ k → ⟪e, p j - p i⟫ ≤ 0

/-- The exact depth-two target for one near source. -/
def OneNear : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
    {v e : Space} {b : ℝ}, Single p q i l k v e b →
      {x ∈ side p i e | Maximum p q v b x}.encard ≤ 2

/-- The positive sources in the selected side comprise precisely the pole. -/
theorem sources (h : Single p q i l k v e b) :
    {j | 0 < q j ∧ p j ∈ side p i e} = {k} := by
  ext j
  constructor
  · rintro ⟨pos, up⟩
    have ji : j ≠ i := fun eq => pos.not_ge (eq.symm ▸ h.left.le)
    have jl : j ≠ l := fun eq => pos.not_ge (eq.symm ▸ h.right.le)
    by_contra jk
    exact (h.far j ji jl jk).not_gt up
  · rintro rfl
    exact ⟨h.pos _ h.ki h.kl, h.near⟩

theorem single_far (h : Single p q i l k v e b) : FarOutside p q i l e {k} := by
  intro j hj ji jl
  exact ⟨(h.pos j ji jl).le, fun _ => h.far j ji jl (by simpa using hj)⟩

/-- A zeroed pole does not obstruct the closed-side uniqueness theorem. -/
theorem base_unique (f : Frame p i l v e b) (h : FarOutside p q i l e {k}) :
    (maximaAt p q k v b 0 (side p i e)).Subsingleton := by
  apply empty_near f
  intro j ji jl
  by_cases jk : j = k
  · simp [jk]
  rw [Function.update_of_ne jk]
  exact h j (by simp [jk]) ji jl

/-- Across all positive charges there is at most one B arc. -/
theorem old_unique (f : Frame p i l v e b) (h : FarOutside p q i l e {k}) :
    (old p q k v b (side p i e)).Subsingleton :=
  encard_le_one_iff_subsingleton.mp
    ((old_bound f.unit f.level side_open).trans
      (encard_le_one_iff_subsingleton.mpr (base_unique f h)))

/-- With a B arc active the remaining budget is one. Without it the budget is two. -/
theorem two_iff (f : Frame p i l v e b) (h : FarOutside p q i l e {k}) (ha : 0 < a) :
    (maximaAt p q k v b a (side p i e)).encard ≤ 2 ↔
      let activeHere := active p q k v b a (side p i e)
      let A := activeHere ∩ fresh p q k v b (side p i e)
      let B := activeHere ∩ old p q k v b (side p i e)
      A.encard ≤ 2 ∧ (B.Nonempty → A.Subsingleton) := by
  dsimp only
  rw [split_count f.unit f.level side_open ha]
  let act := active p q k v b a (side p i e)
  let A := act ∩ fresh p q k v b (side p i e)
  let B := act ∩ old p q k v b (side p i e)
  change A.encard + B.encard ≤ 2 ↔ A.encard ≤ 2 ∧ (B.Nonempty → A.Subsingleton)
  rcases eq_empty_or_nonempty B with empty | present
  · simp [empty]
  have unique : B.Subsingleton := fun _ hx _ hy => old_unique f h hx.2 hy.2
  have eq : B.encard = 1 :=
    le_antisymm (encard_le_one_iff_subsingleton.mpr unique)
      (one_le_encard_iff_nonempty.mpr present)
  rw [eq]
  constructor
  · intro le
    refine ⟨le_self_add.trans le, fun _ => encard_le_one_iff_subsingleton.mp ?_⟩
    apply ENat.addLECancellable_of_ne_top (by norm_num : (1 : ℕ∞) ≠ ⊤)
    rwa [add_comm 1, show (1 : ℕ∞) + 1 = 2 by norm_num]
  · intro hb
    exact (add_le_add_left (encard_le_one_iff_subsingleton.mpr (hb.2 present)) 1).trans_eq
      (by norm_num)

/-- Sufficiency of the stronger test of at most one active A arc in the whole side. -/
theorem oneNear_of_fresh
    (one : ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
      {v e : Space} {b : ℝ}, Single p q i l k v e b →
      (active p q k v b (q k) (side p i e) ∩ fresh p q k v b (side p i e)).Subsingleton) :
    OneNear := by
  intro n p q i l k v e b h
  have bound := two_of_fresh h.unit h.level side_open (h.pos k h.ki h.kl)
    (base_unique h.toFrame (single_far h)) (one h)
  simpa [maximaAt] using bound

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeFar
