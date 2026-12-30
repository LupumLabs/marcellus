import Max.Hypotheses.PolyMax.Bidegree.Truncated.Binary
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp.Cost

/-! # The binary rows with a boundary charge

Retain the current ratio degree throughout this recursion. Only after
the last step can the single coefficient in the boundary term be
replaced by the middle one.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp

open Set

set_option autoImplicit false
noncomputable section

variable {α β ι : Type} {S : Rows α β} {x h k l : ℕ}

theorem enlarge {d : Degree} {T : Rows α β}
    (sub : S ⊆ T) (ok : ReducesAt S d k) : ReducesAt T d k := by
  obtain ⟨N,size,cov⟩ := ok
  exact ⟨N,size,fun V rel => cov _ fun r hr => rel r (sub hr)⟩

variable [Fintype α] [Fintype β] {t : ι → ℝ}

/-- The linear equations selected so far, keeping the original
equations in the row set. -/
structure Frame (α β : Type) [Fintype α] [Fintype β] (t : ι → ℝ) where
  rows : Rows α β
  a : Finset ι
  b : Finset ι
  left : ∀ i ∈ a, xrow (t i) ∈ rows
  right : ∀ i ∈ b, yrow (t i) ∈ rows

namespace Frame

variable (p : Frame α β t)

def free (i : ι) := i ∉ p.a ∧ i ∉ p.b

open Classical in
def spatialStep (i : ι) : Frame α β t where
  rows := insert (xrow (t i)) p.rows
  a := insert i p.a
  b := p.b
  left j hj := by
    rcases Finset.mem_insert.mp hj with rfl|m
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (p.left _ m)
  right j hj := mem_insert_of_mem _ (p.right _ hj)

open Classical in
def ratioStep (i : ι) : Frame α β t where
  rows := insert (yrow (t i)) p.rows
  a := p.a
  b := insert i p.b
  left j hj := mem_insert_of_mem _ (p.left _ hj)
  right j hj := by
    rcases Finset.mem_insert.mp hj with rfl|m
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (p.right _ m)

theorem fresh {i j : ι} (hj : p.free j) (ne : j ≠ i) :
    (p.spatialStep i).free j ∧ (p.ratioStep i).free j := by
  classical
  simp [free,spatialStep,ratioStep,ne,hj.1,hj.2]

theorem cards {i : ι} (hi : p.free i) :
    (p.spatialStep i).a.card = p.a.card+1 ∧
    (p.ratioStep i).b.card = p.b.card+1 := by
  classical
  exact ⟨Finset.card_insert_of_notMem hi.1,Finset.card_insert_of_notMem hi.2⟩

private theorem twice (i : ι)
    (first : ReducesAt (p.ratioStep i).rows (x,h+1) k)
    (second : ReducesAt (p.ratioStep i).rows (x,h) l) :
    ReducesAt (insert ((yrow (t i)).power 2) p.rows) (x,h+1) (k+l) := by
  rw [Row.power_succ,power_one]
  apply ReducesAt.split (d := (x,h+1)) (e := (x,h)) (a := yrow (t i)) (b := yrow (t i))
    (Prod.ext (Nat.zero_add x) (Nat.add_comm 1 h)) (mem_insert _ _)
  · exact enlarge (insert_subset_insert (subset_insert _ _)) first
  exact enlarge (insert_subset_insert (subset_insert _ _)) second

theorem reduce_binary [Fintype ι] (inj : Function.Injective t)
    (enough : Fintype.card α ≤ Fintype.card ι) (v : Finset ι) {w : ℕ}
    (sx : Fintype.card α = p.a.card + k)
    (sy : p.b.card + v.card = Fintype.card β + k)
    (lo : v.card ≤ x) (top : x + k ≤ v.card + w)
    (fresh : ∀ i ∈ v, p.free i)
    (rows : ∀ i ∈ v, model (t i) (1,2) ∈ p.rows) :
    ReducesAt p.rows (x,h) (binary w v.card k h) := by
  classical
  induction v using Finset.induction_on generalizing p x k h with
  | empty =>
    simp only [Finset.card_empty, Nat.add_zero] at *
    cases h with
    | zero =>
      rw [terminal]
      exact (spatial inj enough sx p.left).mono (Nat.choose_le_choose k top)
    | succ h =>
      cases k with
      | zero =>
        have one : 1 ≤ binary w 0 0 (h+1) := by
          simp [binary, Bidegree.Truncated.partialSum, Finset.sum_range_succ']
        exact (full inj sx p.left (.inr ⟨p.b,sy.symm,p.right⟩)).mono one
      | succ k =>
        exact (excess_y inj (by omega : Fintype.card β < p.b.card) p.right).mono
          (Nat.zero_le _)
  | @insert i v hi ih =>
    cases h with
    | zero =>
      rw [terminal]
      exact (spatial inj enough sx p.left).mono (Nat.choose_le_choose k top)
    | succ h =>
      rw [Finset.card_insert_of_notMem hi] at sy lo top ⊢
      have cs := p.cards (fresh i (Finset.mem_insert_self _ _))
      have rest (j) (hj : j ∈ v) :=
        p.fresh (i := i) (fresh j (Finset.mem_insert_of_mem hj)) (fun e => hi (e ▸ hj))
      have old (j) (hj : j ∈ v) := rows j (Finset.mem_insert_of_mem hj)
      have prod := rows i (Finset.mem_insert_self _ _)
      cases x with
      | zero => omega
      | succ x =>
        have Y (l : ℕ) :
            ReducesAt (p.ratioStep i).rows (x,l) (binary w v.card k l) :=
          ih (p.ratioStep i) sx (by omega) (by omega) (by omega)
            (fun j hj => (rest j hj).2) (fun j hj => mem_insert_of_mem _ (old _ hj))
        have YY := p.twice i (Y (h+1)) (Y h)
        cases k with
        | zero =>
          have over : Fintype.card α < (p.spatialStep i).a.card := by omega
          exact (mixed prod (excess_x inj over (p.spatialStep i).left) YY).mono
            (by rw [Nat.zero_add,binary_zero])
        | succ k =>
          have A : ReducesAt (p.spatialStep i).rows (x+1,h+1) (binary w v.card k (h+1)) :=
            ih (p.spatialStep i) (by omega)
              (by change p.b.card + _ = _; omega) (by omega) (by omega)
              (fun j hj => (rest j hj).1) (fun j hj => mem_insert_of_mem _ (old _ hj))
          exact (mixed prod A YY).mono (by rw [← add_assoc]; exact binary_step w _ _ _)

end Frame
end
end Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp
