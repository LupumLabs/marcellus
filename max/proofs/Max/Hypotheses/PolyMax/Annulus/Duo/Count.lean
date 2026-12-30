import Max.Hypotheses.PolyMax.Annulus.Duo.Saddle

/-! # Exact signed count with two strong labels

Each active weak label accounts for one regular equilibrium, as with a
single dominant label. The two strong labels add exactly one more, near
the zero of their own field selected by the relative sign. Inactive weak
labels and an arbitrary choice of signs are allowed. The count is proved
in the wide class at the relative sign of the two strong charges. For
like signs this reaches equal strengths.
-/

namespace Max.Hypotheses.PolyMax.Annulus

open Electrostatics Finset Metric

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ} {x : Space}

namespace Duo

namespace Peer

variable (h : Peer p q a b M (like (q a) (q b)))

include h

/-- Every equilibrium lies in a weak ball or close to the selected zero. -/
theorem localize (root : Equilibrium p q x) :
    (∃ i, i ≠ a ∧ i ≠ b ∧ x ∈ closedBall (p i) (1/(2*M))) ∨
      dist x (saddle p q a b) ≤ 1/M^35 := by
  by_cases out : Outer p a b M x
  · exact Or.inr (h.outer_near root out)
  simp only [Outer, not_forall, not_le] at out
  obtain ⟨i, ia, ib, lt⟩ := out
  exact Or.inl ⟨i, ia, ib, mem_closedBall.mpr lt.le⟩

/-- The close neighborhood of the selected zero is inside its ball. -/
theorem core_mem (near : dist x (saddle p q a b) ≤ 1/M^35) :
    x ∈ closedBall (saddle p q a b) (1/(2*M)) := by
  have g := h.pow_gain (j := 1) (k := 34) (m := 35) rfl (c := 2) (by norm_num)
  rw [pow_one, div_le_div_iff₀ (pow_pos h.pos 35) h.pos, one_mul] at g
  refine mem_closedBall.mpr (near.trans ?_)
  rw [div_le_div_iff₀ (pow_pos h.pos 35) (mul_pos two_pos h.pos), one_mul]
  linarith only [g]

/-- A root in a weak ball belongs to an active site and sits deep inside. -/
theorem weak_root {i : Fin n} (ia : i ≠ a) (ib : i ≠ b)
    (hx : x ∈ closedBall (p i) (1/(2*M))) (root : Equilibrium p q x) :
    q i ≠ 0 ∧ dist x (p i) ≤ 1/M^20 := by
  have bg := h.background ia ib
  obtain ⟨act, eq⟩ := bg.of_root hx root
  refine ⟨act, ?_⟩
  rw [dist_eq_norm, ← eq]
  exact (bg.step_small act hx).trans_eq (by rw [← pow_mul])

end Peer

variable (h : Duo p q a b M)

include h

/-- Every equilibrium lies in a weak ball or close to the selected zero. -/
theorem localize (root : Equilibrium p q x) :
    (∃ i, i ≠ a ∧ i ≠ b ∧ x ∈ closedBall (p i) (1/(2*M))) ∨
      dist x (saddle p q a b) ≤ 1/M^37 := by
  by_cases out : Outer p a b M x
  · exact Or.inr (h.outer_near root out)
  simp only [Outer, not_forall, not_le] at out
  obtain ⟨i, ia, ib, lt⟩ := out
  exact Or.inl ⟨i, ia, ib, mem_closedBall.mpr lt.le⟩

/-- The close neighborhood of the selected zero is inside its ball. -/
theorem core_mem (near : dist x (saddle p q a b) ≤ 1/M^37) :
    x ∈ closedBall (saddle p q a b) (1/(2*M)) :=
  (h.peer _).core_mem (near.trans (h.pow_gain (k := 2) rfl (by norm_num)))

/-- A root in a weak ball belongs to an active site and sits deep inside. -/
theorem weak_root {i : Fin n} (ia : i ≠ a) (ib : i ≠ b)
    (hx : x ∈ closedBall (p i) (1/(2*M))) (root : Equilibrium p q x) :
    q i ≠ 0 ∧ dist x (p i) ≤ 1/M^20 :=
  (h.peer _).weak_root ia ib hx root

end Duo

/-- Every equilibrium is regular, for every choice of signs of the weak charges. -/
theorem peer_regular (h : Duo.Peer p q a b M (Duo.like (q a) (q b)))
    (hx : Equilibrium p q x) : Nondegenerate p q x := by
  rcases h.localize hx with ⟨i, ia, ib, mem⟩ | near
  · exact (h.background ia ib).regular mem hx
  · exact h.damped.regular (h.core_mem near) hx

/-- The exact number of equilibria is the number of active weak labels plus one. -/
theorem peer_count (h : Duo.Peer p q a b M (Duo.like (q a) (q b))) :
    {x | Equilibrium p q x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) + 1 := by
  have hm := h.pos
  let s := ((univ.erase a).erase b).filter fun i => q i ≠ 0
  have ne (i) (hi : i ∈ s) : i ≠ a ∧ i ≠ b :=
    ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp hi).1).2).1,
      (mem_erase.mp (mem_filter.mp hi).1).1⟩
  have one (i) (hi : i ∈ s) :=
    (h.background (ne i hi).1 (ne i hi).2).unique (mem_filter.mp hi).2
  choose! z near root unique using one
  obtain ⟨c, cnear, creg, conly⟩ := h.saddle_unique
  have inj : Set.InjOn z (s : Set (Fin n)) := by
    intro i hi j hj eq
    by_contra neq
    have e := h.ball_off (near i hi) j (Ne.symm neq)
    rw [eq] at e
    have r := mem_closedBall.mp (near j hj)
    rw [show 3/M = 1/(2*M) + 5/(2*M) by field_simp; ring] at e
    have pos : 0 < 5/(2*M) := by positivity
    linarith only [e, r, pos]
  have fresh : c ∉ z '' (s : Set (Fin n)) := by
    rintro ⟨i, hi, eq⟩
    have d := (h.weak_root (ne i hi).1 (ne i hi).2 (near i hi) (root i hi)).2
    rw [eq] at d
    have clear : 1/M ≤ dist (p i) (Duo.saddle p q a b) :=
      h.clear i (ne i hi).1 (ne i hi).2
    have t := dist_triangle (p i) c (Duo.saddle p q a b)
    rw [dist_comm (p i) c] at t
    have g₁ : 1/M^20 ≤ 1/4 * (1/M) := by
      have g := h.pow_gain (j := 1) (k := 19) (m := 20) rfl (c := 4) (by norm_num)
      rw [pow_one, show (4:ℝ) / M^20 = 4 * (1/M^20) by ring] at g
      linarith only [g]
    have g₂ : 1/M^35 ≤ 1/4 * (1/M) := by
      have g := h.pow_gain (j := 1) (k := 34) (m := 35) rfl (c := 4) (by norm_num)
      rw [pow_one, show (4:ℝ) / M^35 = 4 * (1/M^35) by ring] at g
      linarith only [g]
    have pos : 0 < 1/M := by positivity
    linarith only [d, clear, t, cnear, g₁, g₂, pos]
  have all : {x | Equilibrium p q x} = insert c (z '' (s : Set (Fin n))) := by
    ext x
    constructor
    · intro hx
      rcases h.localize hx with ⟨i, ia, ib, mem⟩ | close
      · have act := (h.weak_root ia ib mem hx).1
        have hi : i ∈ s := mem_filter.mpr
          ⟨mem_erase.mpr ⟨ib, mem_erase.mpr ⟨ia, mem_univ _⟩⟩, act⟩
        exact Or.inr ⟨i, hi, (unique i hi x mem hx).symm⟩
      · exact Or.inl (conly x (h.core_mem close) hx)
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact creg.1
      · exact root i hi
  rw [all, Set.encard_insert_of_notMem fresh, inj.encard_image,
    Set.encard_coe_eq_coe_finsetCard]

/-- There are at most n - 1 equilibria. -/
theorem peer_bound (h : Duo.Peer p q a b M (Duo.like (q a) (q b))) :
    {x | Equilibrium p q x}.encard ≤ ((n - 1 : ℕ) : ℕ∞) := by
  have two := h.two_le
  have size : (((univ.erase a).erase b).filter fun i => q i ≠ 0).card ≤ n - 2 := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨h.distinct.symm, mem_univ b⟩),
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    omega
  have cast : ((n - 1 : ℕ) : ℕ∞) = ((n - 2 : ℕ) : ℕ∞) + 1 := by
    rw [show n - 1 = n - 2 + 1 by omega]
    rfl
  rw [peer_count h, cast]
  gcongr

/-- Like signs of the two strong charges, with the second up to the first in
absolute value. The weak sites keep away from the zero between the two
strong sites. The other signs are arbitrary. The number of equilibria is
the number of active weak labels plus one. -/
theorem like_count (h : Duo.Wide p q a b M) (same : 0 < q a * q b)
    (clear : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (Duo.zero p q a b true)) :
    {x | Equilibrium p q x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) + 1 :=
  peer_count (h.alike same clear)

/-- Opposite signs of the two strong charges, with the first larger by the
factor 1 + 1/M in absolute value. The weak sites keep away from the zero
beyond the weaker strong site. The other signs are arbitrary. The number of
equilibria is the number of active weak labels plus one. -/
theorem unlike_count (h : Duo.Wide p q a b M) (differ : q a * q b < 0)
    (apart : (1 + 1/M) * |q b| ≤ |q a|)
    (clear : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (Duo.zero p q a b false)) :
    {x | Equilibrium p q x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) + 1 :=
  peer_count (h.unlike differ apart clear)

/-- Every equilibrium is regular, including for mixed signs. -/
theorem duo_regular (h : Duo p q a b M) (hx : Equilibrium p q x) :
    Nondegenerate p q x :=
  peer_regular (h.peer _) hx

/-- The exact number of equilibria is the number of active weak labels plus one. -/
theorem duo_count (h : Duo p q a b M) :
    {x | Equilibrium p q x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) + 1 :=
  peer_count (h.peer _)

theorem duo_bound (h : Duo p q a b M) :
    {x | Equilibrium p q x}.encard ≤ ((n - 1 : ℕ) : ℕ∞) :=
  peer_bound (h.peer _)

end Max.Hypotheses.PolyMax.Annulus
