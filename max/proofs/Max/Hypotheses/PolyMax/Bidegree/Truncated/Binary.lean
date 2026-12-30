import Max.Hypotheses.PolyMax.Bidegree.Model
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Leaves
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Pascal

/-! # Reducing the binary rows before exhausting the second block -/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated

open Set

set_option autoImplicit false
noncomputable section

variable {α β ι : Type} {S : Rows α β} {x k h : ℕ}

private theorem enlarge {d : Degree} {T : Rows α β}
    (sub : S ⊆ T) (ok : ReducesAt S d k) : ReducesAt T d k := by
  obtain ⟨N,size,cov⟩ := ok
  exact ⟨N,size,fun V rel => cov _ fun r hr => rel r (sub hr)⟩

theorem power_one (a : Row α β) : a.power 1 = a := by
  cases a
  simp [Row.power]

variable [Fintype α] [Fintype β]

theorem mixed {a : ℝ} {b l : ℕ} (prod : model a (1,b) ∈ S)
    (left : ReducesAt (insert (xrow a) S) (x+1,h) k)
    (right : ReducesAt (insert ((yrow a).power b) S) (x,h) l) :
    ReducesAt S (x+1,h) (k+l) := by
  unfold model at prod
  rw [power_one] at prod
  exact ReducesAt.split (d := (x+1,h)) (e := (x,h)) (a := xrow a)
    (Prod.ext (Nat.add_comm 1 x) (Nat.zero_add h)) prod left right

omit [Fintype α] in
private theorem twice {a : ℝ} {l : ℕ}
    (first : ReducesAt (insert (yrow a) S) (x,h+1) k)
    (second : ReducesAt (insert (yrow a) S) (x,h) l) :
    ReducesAt (insert ((yrow a).power 2) S) (x,h+1) (k+l) := by
  rw [Row.power_succ,power_one]
  apply ReducesAt.split (d := (x,h+1)) (e := (x,h)) (a := yrow a) (b := yrow a)
    (Prod.ext (Nat.zero_add x) (Nat.add_comm 1 h)) (mem_insert _ _)
  · exact enlarge (insert_subset_insert (subset_insert _ _)) first
  exact enlarge (insert_subset_insert (subset_insert _ _)) second

/-- A terminal spatial bound is needed only when the binary rows can
consume every remaining second degree. If there are fewer rows than
degrees left, the disjunction places no restriction on the x degree. -/
theorem binary_rows_slack {w : ℕ} [Fintype ι] {t : ι → ℝ} (inj : Function.Injective t)
    (enough : Fintype.card α ≤ Fintype.card ι)
    (s u v : Finset ι)
    (sx : Fintype.card α = s.card + k)
    (sy : u.card + v.card = Fintype.card β + k)
    (lo : v.card ≤ x) (top : x + k ≤ v.card + w ∨ v.card < h)
    (fresh : ∀ i ∈ v, i ∉ s ∧ i ∉ u)
    (hx : ∀ i ∈ s, xrow (t i) ∈ S) (hy : ∀ i ∈ u, yrow (t i) ∈ S)
    (rows : ∀ i ∈ v, model (t i) (1,2) ∈ S) :
    ReducesAt S (x,h) (binaryWith w v.card k h) := by
  classical
  induction v using Finset.induction_on generalizing s u S x k h with
  | empty =>
    simp only [Finset.card_empty, Nat.add_zero] at *
    cases h with
    | zero =>
      exact (spatial inj enough sx hx).mono
        ((Nat.choose_le_choose k (top.resolve_right (by omega))).trans (binaryWith_terminal w _ _ _))
    | succ h =>
      cases k with
      | zero =>
        have one : 1 ≤ binaryWith w 0 0 (h+1) := by
          simpa only [Nat.choose_zero_right] using binaryWith_terminal w 0 0 (h+1)
        exact (full inj sx hx (.inr ⟨u,sy.symm,hy⟩)).mono one
      | succ k =>
        exact (excess_y inj (by omega : Fintype.card β < u.card) hy).mono
          (Nat.zero_le _)
  | @insert i v hi ih =>
    cases h with
    | zero =>
      exact (spatial inj enough sx hx).mono
        ((Nat.choose_le_choose k (top.resolve_right (by omega))).trans (binaryWith_terminal w _ _ _))
    | succ h =>
      rw [Finset.card_insert_of_notMem hi] at sy lo top ⊢
      obtain ⟨a,b⟩ := fresh i (Finset.mem_insert_self _ _)
      have rest (j) (hj : j ∈ v) := fresh j (Finset.mem_insert_of_mem hj)
      have eq (j) (hj : j ∈ v) : j ≠ i := fun e => hi (e ▸ hj)
      have old (j) (hj : j ∈ v) := rows j (Finset.mem_insert_of_mem hj)
      have prod := rows i (Finset.mem_insert_self _ _)
      cases x with
      | zero => omega
      | succ x =>
        have Y (l : ℕ) (hl : h ≤ l) :
            ReducesAt (insert (yrow (t i)) S) (x,l) (binaryWith w v.card k l) := by
          refine ih s (insert i u) sx (by rw [Finset.card_insert_of_notMem b]; omega)
            (by omega) (by omega) (fun j hj => ⟨(rest j hj).1,?_⟩)
            (fun j hj => mem_insert_of_mem _ (hx _ hj)) ?_
            (fun j hj => mem_insert_of_mem _ (old _ hj))
          · simp [eq j hj,(rest j hj).2]
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl|m
          · exact mem_insert _ _
          exact mem_insert_of_mem _ (hy _ m)
        have YY := twice (Y (h+1) (by omega)) (Y h le_rfl)
        have X (j) (hj : j ∈ insert i s) : xrow (t j) ∈ insert (xrow (t i)) S := by
          rcases Finset.mem_insert.mp hj with rfl|m
          · exact mem_insert _ _
          exact mem_insert_of_mem _ (hx _ m)
        cases k with
        | zero =>
          have over : Fintype.card α < (insert i s).card := by
            rw [Finset.card_insert_of_notMem a]; omega
          exact (mixed prod (excess_x inj over X) YY).mono (by rw [Nat.zero_add,binaryWith_zero])
        | succ k =>
          have A : ReducesAt (insert (xrow (t i)) S) (x+1,h+1) (binaryWith w v.card k (h+1)) := by
            refine ih (insert i s) u (by rw [Finset.card_insert_of_notMem a]; omega)
              (by omega) (by omega) (by omega)
              (fun j hj => ⟨by simp [eq j hj,(rest j hj).1],(rest j hj).2⟩)
              X (fun j hj => mem_insert_of_mem _ (hy _ hj))
              (fun j hj => mem_insert_of_mem _ (old _ hj))
          exact (mixed prod A YY).mono (by rw [← add_assoc]; exact binaryWith_step w _ _ _)

/-- With r binary rows and k spatial slots remaining, stop as soon as
the second degree reaches zero. The spatial degree still available,
plus k, never exceeds r+7. -/
theorem binary_rows [Fintype ι] {t : ι → ℝ} (inj : Function.Injective t)
    (enough : Fintype.card α ≤ Fintype.card ι)
    (s u v : Finset ι)
    (sx : Fintype.card α = s.card + k)
    (sy : u.card + v.card = Fintype.card β + k)
    (lo : v.card ≤ x) (top : x + k ≤ v.card + 7)
    (fresh : ∀ i ∈ v, i ∉ s ∧ i ∉ u)
    (hx : ∀ i ∈ s, xrow (t i) ∈ S) (hy : ∀ i ∈ u, yrow (t i) ∈ S)
    (rows : ∀ i ∈ v, model (t i) (1,2) ∈ S) :
    ReducesAt S (x,h) (binary v.card k h) :=
  binary_rows_slack inj enough s u v sx sy lo (.inl top) fresh hx hy rows

end
end Max.Hypotheses.PolyMax.Bidegree.Truncated
