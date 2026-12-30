import Max.Hypotheses.PolyMax.Sheet.Packing.Metric

/-! # Insertion scales for a finite reference set

Starting at the anchor, insert a farthest uncovered point each time.
At every positive scale the anchor and the points inserted with at
least that scale are separated and cover the reference set.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Packing

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {T : Finset (Fin n)}

/-- The anchor belongs at every scale. -/
def Active (j : Fin n) (a : Fin n → ℝ) (s : ℝ) (i : Fin n) : Prop :=
  i = j ∨ s ≤ a i

/-- Before the construction ends we demand coverage only where the
selected set already has a representative within the given distance. -/
structure Net (p : Fin n → Space) (T : Finset (Fin n)) (j : Fin n)
    (A : Finset (Fin n)) (a : Fin n → ℝ) : Prop where
  sub : A ⊆ T
  mem : j ∈ A
  pos : ∀ i ∈ A, i ≠ j → 0 < a i
  sep : ∀ i ∈ A, ∀ l ∈ A, i ≠ l → ∀ s, Active j a s i → Active j a s l → s ≤ dist (p i) (p l)
  cover : ∀ k ∈ T, ∀ s : ℝ, (∃ i ∈ A, dist (p k) (p i) ≤ s) →
    ∃ i ∈ A, Active j a s i ∧ dist (p k) (p i) ≤ s

private theorem extend (inj : Function.Injective p) {A : Finset (Fin n)} {a : Fin n → ℝ}
    (ok : Net p T j A a) (neq : A ≠ T) :
    ∃ (i : Fin n) (b : Fin n → ℝ), i ∉ A ∧ Net p T j (insert i A) b := by
  have near (k : Fin n) := exists_min_image A (fun i => dist (p k) (p i)) ⟨j, ok.mem⟩
  choose h mem low using near
  let f (k : Fin n) := dist (p k) (p (h k))
  obtain ⟨i, hi, high⟩ := exists_max_image T f ⟨j, ok.sub ok.mem⟩
  obtain ⟨u, hu, miss⟩ :=
    (ssubset_iff_of_subset ok.sub).mp (Finset.ssubset_iff_subset_ne.mpr ⟨ok.sub, neq⟩)
  have pos : 0 < f i := by
    have ne : u ≠ h u := fun eq => miss (eq.symm ▸ mem u)
    exact (dist_pos.mpr (inj.ne ne)).trans_le (high u hu)
  have fresh : i ∉ A := by
    intro hit
    have lower := low i i hit
    rw [dist_self] at lower
    exact pos.not_ge lower
  let b (l : Fin n) := if l = i then f i else a l
  have old {l} (hl : l ∈ A) : b l = a l := if_neg (fun eq : l = i => fresh (eq ▸ hl))
  have active {l s} (hl : l ∈ A) : Active j b s l ↔ Active j a s l := by
    simp only [Active, old hl]
  have new {s} (ha : Active j b s i) : s ≤ f i := by
    rcases ha with eq | le
    · exact (fresh (eq.symm ▸ ok.mem)).elim
    simpa [b] using le
  refine ⟨i, b, fresh, insert_subset hi ok.sub, mem_insert_of_mem ok.mem, ?_, ?_, ?_⟩
  · intro l hl ne
    rcases mem_insert.mp hl with rfl | prev
    · simpa [b] using pos
    rw [old prev]
    exact ok.pos l prev ne
  · intro l hl k hk ne s al ak
    rcases mem_insert.mp hl with eq | prev
    · subst l
      exact (new al).trans (low i k ((mem_insert.mp hk).resolve_left ne.symm))
    rcases mem_insert.mp hk with eq | prev'
    · subst k
      rw [dist_comm]
      exact (new ak).trans (low i l prev)
    exact ok.sep l prev k prev' ne s ((active prev).mp al) ((active prev').mp ak)
  intro k hk s hit
  by_cases before : ∃ l ∈ A, dist (p k) (p l) ≤ s
  · obtain ⟨l, hl, al, close⟩ := ok.cover k hk s before
    exact ⟨l, mem_insert_of_mem hl, (active hl).mpr al, close⟩
  have sm : s ≤ f i := le_of_not_gt fun lt =>
    before ⟨h k, mem k, (high k hk).trans lt.le⟩
  obtain ⟨l, hl, close⟩ := hit
  have eq := (mem_insert.mp hl).resolve_right (fun prev => before ⟨l, prev, close⟩)
  subst l
  exact ⟨i, mem_insert_self _ _, Or.inr (by simpa [b] using sm), close⟩

private theorem complete (inj : Function.Injective p) (m : ℕ)
    {A : Finset (Fin n)} {a : Fin n → ℝ} (ok : Net p T j A a) (room : T.card ≤ A.card + m) :
    ∃ b, Net p T j T b := by
  induction m generalizing A a with
  | zero =>
    rw [eq_of_subset_of_card_le ok.sub (by omega)] at ok
    exact ⟨a, ok⟩
  | succ m ih =>
    by_cases eq : A = T
    · rw [eq] at ok
      exact ⟨a, ok⟩
    obtain ⟨i, b, fresh, next⟩ := extend inj ok eq
    exact ih next (by rw [card_insert_of_notMem fresh]; omega)

theorem greedy (inj : Function.Injective p) (hj : j ∈ T) :
    ∃ a, Net p T j T a := by
  have start : Net p T j {j} (fun _ => 0) := by
    refine ⟨singleton_subset_iff.mpr hj, mem_singleton_self _, ?_, ?_, ?_⟩
    · simp
    · simp
    intro k _ s hit
    obtain ⟨i, hi, close⟩ := hit
    exact ⟨i, hi, Or.inl (mem_singleton.mp hi), close⟩
  exact complete inj T.card start (by omega)

end
end Max.Hypotheses.PolyMax.Sheet.Packing
