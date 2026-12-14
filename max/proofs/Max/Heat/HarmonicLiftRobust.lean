import Max.Heat.HarmonicLiftFeedback
import Max.Heat.RobustProbes

/-! Sharp one-batch error and erasure budgets for the harmonic ladders. -/

namespace Max.HarmonicLiftRobust

open HarmonicLiftBatches HarmonicLiftExterior HarmonicLiftFeedback HarmonicLiftSeparation
open RobustProbes

set_option autoImplicit false

abbrev Bounded (n : ℕ) := {d : Divider // d.source < 2^(4*n+6) ∧ d.sink < 2^(4*n+6) ∧
  d.shunt < 2^(4*n+6)}

def bounded (n : ℕ) (d : Bounded n) := Lift d.val

theorem bounded_selects (n : ℕ) : Selects (bounded n) n := by
  intro p hp
  obtain ⟨d, hs, hk, hy, test⟩ := bounded_divider_selects n p hp
  exact ⟨⟨d, hs, hk, hy⟩, test⟩

def words (n : ℕ) := Finset.univ.image (List.ofFn (α := Bool) (n := n))

theorem words_eq (n : ℕ) : (words n : Set Word) = {w | w.length = n} := by
  ext w
  simp only [Set.mem_setOf_eq, Finset.mem_coe, words, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · intro h
    subst n
    exact ⟨w.get, List.ofFn_get _⟩

theorem words_card (n : ℕ) : (words n).card = 2^n := by
  rw [words, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_pi_const, Fintype.card_bool]

theorem mem_words {n : ℕ} {w : Word} : w ∈ words n ↔ w.length = n := by
  rw [← Finset.mem_coe, words_eq]
  rfl

variable {Q : Type*} {ask : Q → Word → Prop} {n : ℕ}

def Singletons (ask : Q → Word → Prop) (n : ℕ) : Prop :=
  ∀ x ∈ words n, ∃ q, ∀ y ∈ words n, ask q y ↔ y = x

theorem singletons (h : Selects ask n) : Singletons ask n := by
  intro x hx
  have len := mem_words.mp hx
  obtain ⟨q, test⟩ := h x len.le
  refine ⟨q, fun y hy => ?_⟩
  rw [test y (mem_words.mp hy), List.take_of_length_le ((mem_words.mp hy).trans len.symm).le]

theorem twoEdge_singletons (n : ℕ) : Singletons twoEdge n := by
  intro x hx
  obtain ⟨g, h, hg, hh, _, test⟩ := exterior_selects x
  exact ⟨⟨(g, h), hg, hh⟩, fun y hy => test y ((mem_words.mp hy).trans (mem_words.mp hx).symm)⟩

theorem twoEdge_unique (n : ℕ) (q) :
    {x ∈ (words n : Set Word) | twoEdge q x}.Subsingleton := by
  intro x hx y hy
  exact exterior_unique q.property.1 q.property.2
    ((mem_words.mp hx.1).trans (mem_words.mp hy.1).symm) hx.2 hy.2

private theorem twoEdge_represented (n : ℕ) : Represented twoEdge n := by
  intro q
  by_cases hit : ∃ x ∈ words n, twoEdge q x
  · obtain ⟨x, hx, hxq⟩ := hit
    obtain ⟨⟨a, b, c⟩, test⟩ := singletons (mixed_selects n) x hx
    refine .inl ⟨a, b, c, fun y hy => ?_⟩
    have h := mem_words.mpr hy
    exact Iff.trans ⟨fun p => twoEdge_unique n q ⟨h, p⟩ ⟨hx, hxq⟩, fun eq => eq.symm ▸ hxq⟩
      (test y h).symm
  exact .inr fun y hy p => hit ⟨y, mem_words.mpr hy, p⟩

/-- At length zero there is only one candidate, even if every bit is erased. -/
theorem exact_budget (model : Represented ask n) (sel : Singletons ask n) (k u t : ℕ) :
    Batch ask {w | w.length = n} k u t ↔ n = 0 ∨ (2^n - 1) * high u t + low u t ≤ k := by
  have ne : (words n).Nonempty := Finset.card_pos.mp (by rw [words_card]; exact Nat.pow_pos (by decide))
  constructor
  · intro batch
    by_cases zero : n = 0
    · exact .inl zero
    rw [← extensions_nil] at batch
    exact .inr (necessary (tree [] n (by simpa using model)) (Nat.pos_of_ne_zero zero) batch)
  rw [← words_eq]
  rintro (rfl | le)
  · obtain ⟨x, hx⟩ := ne
    obtain ⟨q, _⟩ := sel x hx
    have small : (words 0).card ≤ 1 := by simp [words_card]
    exact ⟨fun _ => q, fun _ _ _ _ hx _ hy => Finset.card_le_one_iff.mp small hx.1 hy.1⟩
  exact sufficient ne sel (by rwa [words_card])

theorem fixed_port (n k u t : ℕ) :
    Batch twoEdge {w | w.length = n} k u t ↔ n = 0 ∨ (2^n - 1) * high u t + low u t ≤ k :=
  exact_budget (twoEdge_represented n) (twoEdge_singletons n) k u t

theorem mixed_drives (n k u t : ℕ) :
    Batch mixed {w | w.length = n} k u t ↔ n = 0 ∨ (2^n - 1) * high u t + low u t ≤ k :=
  exact_budget (fun ⟨a, b, c⟩ => .inl ⟨a, b, c, fun _ _ => Iff.rfl⟩)
    (singletons (mixed_selects n)) k u t

theorem free_ports (n k u t : ℕ) :
    Batch Lift {w | w.length = n} k u t ↔ n = 0 ∨ (2^n - 1) * high u t + low u t ≤ k :=
  exact_budget (divider_drive n) (singletons (divider_selects n)) k u t

theorem bounded_ports (n k u t : ℕ) :
    Batch (bounded n) {w | w.length = n} k u t ↔
      n = 0 ∨ (2^n - 1) * high u t + low u t ≤ k :=
  exact_budget (fun d => divider_drive n d.val) (singletons (bounded_selects n)) k u t

end Max.HarmonicLiftRobust
