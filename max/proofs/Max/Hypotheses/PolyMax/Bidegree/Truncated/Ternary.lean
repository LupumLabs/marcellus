import Max.Hypotheses.PolyMax.Bidegree.Truncated.Binary

/-! # The three force rows

For each chosen second-block factor the remaining second degree can only
decrease. It suffices to reserve two degrees per ternary row and use the
original cutoff in the binary count.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated

open Set

set_option autoImplicit false
noncomputable section

variable {α β ι : Type} [Fintype α] [Fintype β] {S : Rows α β} {x h H : ℕ}

/-- There are r remaining ternary rows and u second-block factors chosen. -/
def ternaryWith (w m H : ℕ) : ℕ → ℕ → ℕ
  | 0, u => binaryWith w m u H
  | r+1, u => ternaryWith w m H r u + 3 * ternaryWith w m H r (u+1)

theorem cutWith_eq (w m H : ℕ) : cutWith w m H = 2 * ternaryWith w m H 3 0 := by
  simp only [cutWith, Finset.sum_range_succ, Finset.sum_range_zero, ternaryWith]
  norm_num [Nat.choose]
  ring

/-- Ternary cost at the original spatial degree. -/
def ternary (m H : ℕ) := ternaryWith 7 m H

theorem cut_eq (m H : ℕ) : cut m H = 2 * ternary m H 3 0 :=
  cutWith_eq 7 m H

/-- When each remaining force row can spend two ratio degrees and all
binary rows can spend one more each without exhausting the cutoff,
the spatial degree no longer needs an upper bound. -/
theorem force_rows_slack {w : ℕ} [Fintype ι] {t : ι → ℝ} (inj : Function.Injective t)
    (enough : Fintype.card α ≤ Fintype.card ι)
    (s u f v : Finset ι)
    (sx : Fintype.card α = s.card + u.card + f.card)
    (sy : Fintype.card β = v.card)
    (lo : v.card + f.card ≤ x) (top : x + u.card ≤ v.card + w ∨ v.card + 2*f.card < h)
    (room : 2 * f.card ≤ h) (le : h ≤ H)
    (fresh : ∀ i ∈ f, i ∉ s ∧ i ∉ u)
    (other : ∀ i ∈ v, i ∉ s ∧ i ∉ u ∧ i ∉ f)
    (hx : ∀ i ∈ s, xrow (t i) ∈ S) (hy : ∀ i ∈ u, yrow (t i) ∈ S)
    (force : ∀ i ∈ f, model (t i) (1,3) ∈ S)
    (rows : ∀ i ∈ v, model (t i) (1,2) ∈ S) :
    ReducesAt S (x,h) (ternaryWith w v.card H f.card u.card) := by
  classical
  induction f using Finset.induction_on generalizing s u S x h with
  | empty =>
    simp only [Finset.card_empty, Nat.add_zero,ternaryWith] at *
    exact (binary_rows_slack (w := w) inj enough s u v sx (by omega) lo (by omega)
      (fun i hi => ⟨(other i hi).1,(other i hi).2.1⟩) hx hy rows).mono (binaryWith_mono _ _ _ le)
  | @insert i f hi ih =>
    rw [Finset.card_insert_of_notMem hi] at sx lo room top ⊢
    obtain ⟨a,b⟩ := fresh i (Finset.mem_insert_self _ _)
    have rest (j) (hj : j ∈ f) := fresh j (Finset.mem_insert_of_mem hj)
    have neq (j) (hj : j ∈ f) : j ≠ i := fun e => hi (e ▸ hj)
    have old (j) (hj : j ∈ f) := force j (Finset.mem_insert_of_mem hj)
    have sep (j) (hj : j ∈ v) : j ≠ i ∧ j ∉ f := by
      simpa using (other j hj).2.2
    have prod := force i (Finset.mem_insert_self _ _)
    cases x with
    | zero => omega
    | succ x =>
      rw [ternaryWith]
      apply mixed prod
      · refine ih (insert i s) u (by rw [Finset.card_insert_of_notMem a]; omega)
          (by omega) (by omega) (by omega) le
          (fun j hj => ⟨by simp [neq j hj,(rest j hj).1],(rest j hj).2⟩)
          (fun j hj => ⟨by simp [(sep j hj).1,(other j hj).1],
            (other j hj).2.1,(sep j hj).2⟩)
          ?_ (fun j hj => mem_insert_of_mem _ (hy _ hj))
          (fun j hj => mem_insert_of_mem _ (old _ hj))
          (fun j hj => mem_insert_of_mem _ (rows _ hj))
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|m
        · exact mem_insert _ _
        exact mem_insert_of_mem _ (hx _ m)
      apply ReducesAt.copies (a := yrow (t i)) (n := 2) (e := (x,h-2)) (mem_insert _ _)
      · apply Prod.ext
        · simp [yrow]
        change h = h-2 + 2 • (1 : ℕ)
        rw [smul_eq_mul]
        omega
      rintro ⟨y,g⟩ ⟨lx,lh⟩ ⟨ux,uh⟩
      change x ≤ y at lx
      change y ≤ x at ux
      change h-2 ≤ g at lh
      change g ≤ h at uh
      obtain rfl := le_antisymm lx ux
      rw [← Finset.card_insert_of_notMem b]
      refine ih s (insert i u) (by rw [Finset.card_insert_of_notMem b]; omega)
        (by omega) (by rw [Finset.card_insert_of_notMem b]; omega) (by omega) (uh.trans le)
        (fun j hj => ⟨(rest j hj).1,by simp [neq j hj,(rest j hj).2]⟩)
        (fun j hj => ⟨(other j hj).1,by simp [(sep j hj).1,(other j hj).2.1],(sep j hj).2⟩)
        (fun j hj => mem_insert_of_mem _ (mem_insert_of_mem _ (hx _ hj))) ?_
        (fun j hj => mem_insert_of_mem _ (mem_insert_of_mem _ (old _ hj)))
        (fun j hj => mem_insert_of_mem _ (mem_insert_of_mem _ (rows _ hj)))
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|m
      · exact mem_insert _ _
      exact mem_insert_of_mem _ (mem_insert_of_mem _ (hy _ m))

theorem force_rows [Fintype ι] {t : ι → ℝ} (inj : Function.Injective t)
    (enough : Fintype.card α ≤ Fintype.card ι)
    (s u f v : Finset ι)
    (sx : Fintype.card α = s.card + u.card + f.card)
    (sy : Fintype.card β = v.card)
    (lo : v.card + f.card ≤ x) (top : x + u.card ≤ v.card + 7)
    (room : 2 * f.card ≤ h) (le : h ≤ H)
    (fresh : ∀ i ∈ f, i ∉ s ∧ i ∉ u)
    (other : ∀ i ∈ v, i ∉ s ∧ i ∉ u ∧ i ∉ f)
    (hx : ∀ i ∈ s, xrow (t i) ∈ S) (hy : ∀ i ∈ u, yrow (t i) ∈ S)
    (force : ∀ i ∈ f, model (t i) (1,3) ∈ S)
    (rows : ∀ i ∈ v, model (t i) (1,2) ∈ S) :
    ReducesAt S (x,h) (ternary v.card H f.card u.card) :=
  force_rows_slack inj enough s u f v sx sy lo (.inl top) room le fresh other hx hy force rows

end
end Max.Hypotheses.PolyMax.Bidegree.Truncated
