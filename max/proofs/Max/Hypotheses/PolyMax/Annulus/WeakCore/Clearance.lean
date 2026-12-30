import Max.Hypotheses.PolyMax.Annulus.WeakCore.Family
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Threshold

/-! # Uniform avoidance of every sign threshold -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift ComplexDegree
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {o : Fin n} {T : Finset (Fin n)}
  {c : Fin n → ℂ} {M : ℝ}

/-- The coordinates of the reference remain fixed when the tail is signed. -/
structure Core (T : Finset (Fin n)) (o : Fin n) (c : Fin n → ℂ) : Prop where
  anchor : o ∈ T
  peak : ‖c o‖ = 1
  cap : ∀ j, ‖c j‖ ≤ 1
  support : ∀ j, j ∉ T → c j = 0

def Avoids (p : Fin n → Space) (c : Fin n → ℂ) (ε : ℝ) (o i : Fin n) (t : ℝ) :=
  ∀ {a : Fin n → ℂ} {z : Point n}, (∀ j, ‖a j - c j‖ ≤ ε) →
    Simple (system p a) z → |(ratio o i z).re| ≠ t

private theorem reference (scale : Scale p o M) (core : Core T o c) (i : Fin n)
    {R : ℝ} (big : 1 < R) (S : Finset (Fin n)) (ho : o ∈ S) (hi : i ∈ S) :
    ∃ (A : Finset (Point S.card)) (x : Point S.card → ℝ), A.card ≤ degree S.card ∧
      ∀ {d : Fin n → ℂ} {z : Point n}, (∀ j, ‖d j - c j‖ ≤ 1/(8*R)) →
        Simple (system (p ∘ labels S) (d ∘ labels S)) (project S z) →
        (∏ w ∈ A, abs (|(ratio o i z).re| - x w)) ≤ (2*M^100)^A.card * (1/R) := by
  obtain ⟨k,hk⟩ := labels_hit ho
  obtain ⟨l,hl⟩ := labels_hit hi
  let P := p ∘ labels S
  let C := c ∘ labels S
  have pr : 0 < R := zero_lt_one.trans big
  obtain ⟨b,good,near⟩ := near_good P C (by positivity : 0 < 1/(8*R))
  refine ⟨(universal P).fiber b,fun w => |(ratio k l w).re|,(universal P).card b,?_⟩
  intro d z start root
  have sc : Scale P k M := Scale.restrict (labels S) k (by rwa [hk])
  have peak : ‖C k‖ = 1 := by simp only [C,Function.comp_apply,hk,core.peak]
  have proj : ratio k l (project S z) = ratio o i z := by
    rw [ratio_eq,ratio_eq,radii_project,Function.comp_apply,Function.comp_apply,hk,hl]
  rw [← proj]
  exact projection (a := d ∘ labels S) (h := universal P) sc big peak
    (fun j => core.cap (labels S j)) (fun j => start (labels S j)) near root good l

/-- Pick one forbidden level for each label, valid throughout the coefficient
polydisc. The compressed reference fibers can have different cardinalities. -/
theorem clearance (scale : Scale p o M) (core : Core T o c) (i : Fin n) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / M^4 ∧ Avoids p c (5 * radius T.card M) o i t := by
  let S := adjoin T i
  have inside (u) : o ∈ S u := mem_insert_of_mem (mem_union_left _ core.anchor)
  have test (u) : i ∈ S u := mem_insert_self _ _
  let R : ℝ := (M^128)^order T.card
  have big : 1 < R := one_lt_pow₀
    (one_lt_pow₀ (by linarith [scale.large] : 1 < M) (by decide : 128 ≠ (0:ℕ))) (order_pos T.card).ne'
  choose A x card upper using fun u => reference scale core i big (S u) (inside u) (test u)
  have size : (Fintype.card (Fin 12 → Fin n) : ℝ) ≤ M^12 := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) scale.size 12
  have degree_bound (u) : (A u).card ≤ order T.card :=
    (card u).trans (degree_le_order (adjoin_card T i u))
  obtain ⟨t,pt,short,lower⟩ := common_threshold scale.large (order_pos T.card)
    size A degree_bound x
  refine ⟨t,pt,short,?_⟩
  intro a z small root eq
  letI : Nonempty (Fin n) := ⟨o⟩
  obtain ⟨d,sparse,cost,retain⟩ := compress root c small
  obtain ⟨u,cover⟩ := covered T i _ sparse
  have off (j) (hj : j ∉ S u) : d j = 0 := by
    have h := mt (@cover j) hj
    simp only [mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at h
    exact h.2.trans (core.support j h.1)
  have start (j) : ‖d j - c j‖ ≤ 1 / (8 * R) :=
    (cost j).trans (compressed_radius scale.large scale.size T.card)
  have conflict := upper u (z := z) start (retain (S u) off)
  rw [eq] at conflict
  exact (lower u).not_ge conflict

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
