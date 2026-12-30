import Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp.Binary

/-! # The force rows with larger spatial degree

Selecting a spatial copy costs at most a−1 preceding factors. Selecting
a ratio copy skips every spatial factor, of which there is at least one.
Thus each new unfilled spatial slot is paid by a drop in spatial degree.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp

open Set

set_option autoImplicit false
noncomputable section

/-- Remaining budget after earlier force rows selected u ratio factors. -/
def force (a w m H : ℕ) : ℕ → ℕ → ℕ
  | 0, u => upper w m u H
  | r+1, u => a * force a w m H r u + 3 * force a w m H r (u+1)

variable {α β ι : Type} [Fintype α] [Fintype β] {t : ι → ℝ}
    {x h H a w k l : ℕ}

namespace Frame

variable (p : Frame α β t)

private theorem mixed_power (i : ι) (prod : model (t i) (a,3) ∈ p.rows)
    (pa : 0 < a) (room : a ≤ x) (ratio : 2 ≤ h)
    (left : ∀ y, x-(a-1) ≤ y → y ≤ x → ReducesAt (p.spatialStep i).rows (y,h) k)
    (right : ∀ b, h-2 ≤ b → b ≤ h → ReducesAt (p.ratioStep i).rows (x-a,b) l) :
    ReducesAt p.rows (x,h) (a*k + 3*l) := by
  obtain _|a := a
  · omega
  apply ReducesAt.split (a := (xrow (t i)).power (a+1)) (b := (yrow (t i)).power 3)
    (e := (x-(a+1),h)) _ prod
  · apply ReducesAt.copies (a := xrow (t i)) (n := a) (e := (x-a,h)) (mem_insert _ _)
    · ext <;> simp [xrow]
      omega
    rintro ⟨y,b⟩ ⟨lx,lh⟩ ⟨ux,uh⟩
    change h ≤ b at lh
    change b ≤ h at uh
    obtain rfl := le_antisymm lh uh
    exact enlarge (insert_subset_insert (subset_insert _ _)) (left y lx ux)
  · apply ReducesAt.copies (a := yrow (t i)) (n := 2) (e := (x-(a+1),h-2)) (mem_insert _ _)
    · ext <;> simp [yrow]
      omega
    rintro ⟨y,b⟩ ⟨lx,lh⟩ ⟨ux,uh⟩
    change x-(a+1) ≤ y at lx
    change y ≤ x-(a+1) at ux
    obtain rfl := le_antisymm lx ux
    exact enlarge (insert_subset_insert (subset_insert _ _)) (right b lh uh)
  ext <;> simp [xrow,Row.power]
  omega

theorem reduce_force [Fintype ι] (inj : Function.Injective t)
    (enough : Fintype.card α ≤ Fintype.card ι) (f v : Finset ι)
    (pa : 0 < a)
    (sx : Fintype.card α = p.a.card + p.b.card + f.card)
    (sy : Fintype.card β = v.card)
    (lo : v.card + a*f.card ≤ x) (top : x + p.b.card ≤ v.card + w)
    (room : 2*f.card ≤ h) (le : h ≤ H)
    (fresh : ∀ i ∈ f, p.free i)
    (other : ∀ i ∈ v, p.free i ∧ i ∉ f)
    (forces : ∀ i ∈ f, model (t i) (a,3) ∈ p.rows)
    (rows : ∀ i ∈ v, model (t i) (1,2) ∈ p.rows) :
    ReducesAt p.rows (x,h) (force a w v.card H f.card p.b.card) := by
  classical
  induction f using Finset.induction_on generalizing p x h with
  | empty =>
    simp only [Finset.card_empty, Nat.mul_zero, Nat.add_zero, force] at *
    exact (p.reduce_binary (w := w) inj enough v sx (by omega) lo top
      (fun i hi => (other i hi).1) rows).mono (binary_le _ _ _ le)
  | @insert i f hi ih =>
    have cs := p.cards (fresh i (Finset.mem_insert_self _ _))
    have rest (j) (hj : j ∈ f) :=
      p.fresh (i := i) (fresh j (Finset.mem_insert_of_mem hj)) (fun e => hi (e ▸ hj))
    have sep (j) (hj : j ∈ v) : j ≠ i ∧ j ∉ f := by simpa using (other j hj).2
    have next (j) (hj : j ∈ v) := p.fresh (other j hj).1 (sep j hj).1
    have old (j) (hj : j ∈ f) := forces j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem hi] at sx lo room ⊢
    rw [Nat.mul_succ] at lo
    rw [force]
    apply p.mixed_power i (forces _ (Finset.mem_insert_self _ _)) pa (by omega) (by omega)
    · intro y ly uy
      exact ih (p.spatialStep i) (by change _ = _ + p.b.card + _; omega)
        (by omega) (by change y + p.b.card ≤ _; omega) (by omega) le
        (fun j hj => (rest j hj).1) (fun j hj => ⟨(next j hj).1,(sep j hj).2⟩)
        (fun j hj => mem_insert_of_mem _ (old j hj)) (fun j hj => mem_insert_of_mem _ (rows j hj))
    intro b lb ub
    rw [← cs.2]
    exact ih (p.ratioStep i) (by change _ = p.a.card + _ + _; omega)
      (by omega) (by omega) (by omega) (ub.trans le)
      (fun j hj => (rest j hj).2) (fun j hj => ⟨(next j hj).2,(sep j hj).2⟩)
      (fun j hj => mem_insert_of_mem _ (old j hj)) (fun j hj => mem_insert_of_mem _ (rows j hj))

end Frame
end
end Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp
