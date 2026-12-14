import Max.Heat.FragmentPlan
import Max.Heat.HarmonicLiftHalving

/-!
# Physical first probes for the fragmented one-lie game

The heavy candidates lie in a shell and an island on the zero path.
For each planned suffix we exhibit a prefix test on the original words
and a strategy within the remaining budget after either reply.
-/

namespace Max.HarmonicLiftFragment

open AdaptiveProbes FragmentPlan HarmonicLiftBatches HarmonicLiftHalving
open HarmonicLiftOneLie HarmonicLiftRolling TreeLies

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {m r s a e k : ℕ}
  {suffix : Word} {w : Word → ℕ}

def spine (m r : ℕ) : Word := List.replicate (m-r) false

def block (m r : ℕ) : Set Word := extensions (spine m r) r

/-- The shell excludes the whole height-a hole, then the island is restored. -/
def Heavy (m r s a : ℕ) : Set Word := (block m r \ block m a) ∪ block m s

theorem size (within : r ≤ m) : (spine m r).length + r = m := by
  simp [spine, within]

theorem child (within : r ≤ m) (pos : 0 < r) (bit : Bool) :
    (spine m r ++ [bit]).length + (r-1) = m := by
  simp [spine]
  omega

theorem nested (le : s ≤ r) (within : r ≤ m) : block m s ⊆ block m r := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨List.replicate (r-s) false ++ v, by simp [hv]; omega, ?_⟩
  simp only [spine, show m-s = m-r+(r-s) by omega, List.replicate_add, List.append_assoc]

theorem inside (valid : s < a) (shell : a < r) (within : r ≤ m) :
    Heavy m r s a ⊆ block m r := by
  rintro x (left | right)
  · exact left.1
  exact nested (by omega) within right

theorem split {x : Word} (within : r ≤ m) (pos : 0 < r) (mem : x ∈ block m r)
    (miss : x ∉ block m (r-1)) : x ∈ extensions (spine m r ++ [true]) (r-1) := by
  have eq : spine m (r-1) = spine m r ++ [false] := by
    rw [spine, spine, show m-(r-1) = m-r+1 by omega, List.replicate_succ']
  rw [block, eq] at miss
  apply sibling _ miss
  rwa [Nat.sub_add_cancel pos]

theorem last (within : r ≤ m) (eq : a+1 = r) :
    Heavy m r s a ⊆ extensions (spine m r ++ [true]) (r-1) ∪ block m s := by
  rintro x (left | right)
  · exact .inl (split within (by omega) left.1 (by rw [show r-1 = a by omega]; exact left.2))
  exact .inr right

private theorem ancestor (sel : Selects ask m) (valid : s < a) (shell : a < r) (within : r ≤ m)
    (cap : ∀ x, w x ≤ 2) (live : ∀ x : Word, 0 < w x → x.length = m)
    (heavy : ∀ x, 1 < w x → x ∈ Heavy m r s a)
    (next : ∀ v ≤ w, (∀ x, 0 < v x → x ∈ block m r) → Wins ask m 0 v) :
    First ask m m w (spine m r) := by
  apply query sel (size within) cap live
  · intro v sub remain _
    apply next v sub
    intro x hx
    rcases remain x hx with hit | old
    · exact hit
    exact inside valid shell within (heavy x old)
  intro v sub miss
  apply clean sel (p := []) (by simp)
  · intro x
    by_contra! high
    exact miss x high (inside valid shell within (heavy x (high.trans_le (sub x))))
  rw [extensions_nil]
  exact fun x hx => live x (hx.trans_le (sub x))

private theorem whole (sel : Selects ask m) (valid : s < a) (shell : a < r) (within : r ≤ m)
    (room : r ≤ capacity e) (cost : max (r+1) (r-1+e) ≤ k)
    (cap : ∀ x, w x ≤ 2) (live : ∀ x : Word, 0 < w x → x.length = m)
    (heavy : ∀ x, 1 < w x → x ∈ Heavy m r s a)
    (next : ∀ v ≤ w, (∀ x, 1 < v x → x ∈ Heavy m (r-1) s a) → Wins ask k 0 v) :
    First ask m k w (spine m r ++ [true]) := by
  apply query sel (child within (by omega) true) cap live
  · intro v sub remain high
    have fits : 2*r ≤ e*(e-1) := by rw [← twice_capacity]; omega
    refine (mixed_budget sel (size within) (child within (by omega) true) (by omega) fits
      ⟨fun x => (sub x).trans (cap x), ?_, high⟩).pad cost
    intro x hx
    rcases remain x hx with hit | old
    · obtain ⟨v, hv, rfl⟩ := hit
      exact ⟨true :: v, by simp [hv]; omega, by simp⟩
    exact inside valid shell within (heavy x old)
  intro v sub miss
  apply next v sub
  intro x hx
  rcases heavy x (hx.trans_le (sub x)) with left | right
  · refine .inl ⟨?_, left.2⟩
    by_contra outside
    exact miss x hx (split within (by omega) left.1 outside)
  exact .inr right

/-- At the critical sibling, entering its parent decreases the overhead.
The localized game has exactly the slack needed for halving. -/
private theorem critical (sel : Selects ask m) (valid : s < a) (within : r ≤ m)
    (prev : capacity (e-1) < m) (large : 3 ≤ e)
    (low : r ≤ capacity (e-1)) (eq : a+1 = r) (tight : a+e = m+1)
    (slack : m+4 ≤ capacity (e-1)+e) (island : s+e ≤ capacity (e-1))
    (cap : ∀ x, w x ≤ 2) (live : ∀ x : Word, 0 < w x → x.length = m)
    (heavy : ∀ x, 1 < w x → x ∈ Heavy m r s a) :
    First ask m m w (spine m r) := by
  apply ancestor sel valid (by omega) within cap live heavy
  intro v sub remain
  have boundary : capacity (e-1) = capacity (e-1-1) + (e-1-1) := by
    conv => lhs; rw [show e-1 = e-1-1+1 by omega, capacity]
  rw [show m = r-1+(e-1) by omega]
  refine HarmonicLiftHalving.sufficient sel (size within) (child within (by omega) true)
    (size (show s ≤ m by omega)) low rfl (by omega) (by omega) (by omega) (by omega)
    (fun x => (sub x).trans (cap x)) remain ?_
  exact fun x hx => last within eq (heavy x (hx.trans_le (sub x)))

/-- Every rejection removes one sibling. At the last sibling either the
island alone fits the mixed budget, or the critical ancestor test applies. -/
private theorem peel (sel : Selects ask m) (valid : s < a) (shell : a < r) (within : r ≤ m)
    (prev : capacity (e-1) < m) (room : m ≤ capacity e) (large : 3 ≤ e)
    (low : r ≤ capacity (e-1))
    (good : m+2 ≤ a+e ∨
      (a+1 < r ∧ a+e = m+1 ∧ m+4 ≤ capacity (e-1)+e ∧ s+e ≤ capacity (e-1)))
    (cap : ∀ x, w x ≤ 2) (live : ∀ x : Word, 0 < w x → x.length = m)
    (heavy : ∀ x, 1 < w x → x ∈ Heavy m r s a) :
    First ask m (r-1+e-1) w (spine m r ++ [true]) := by
  induction r generalizing w with
  | zero => omega
  | succ r ih =>
    apply whole sel valid shell within low (by omega) cap live heavy
    intro v sub remain
    have cap' (x) := (sub x).trans (cap x)
    have live' (x) (hx : 0 < v x) := live x (hx.trans_le (sub x))
    by_cases terminal : r = a
    · have fits : 2*m ≤ e*(e-1) := by rw [← twice_capacity]; omega
      refine (mixed_budget sel (r := []) (by simp) (size (show s ≤ m by omega))
        (by omega) fits ⟨cap', ?_, ?_⟩).pad (by omega)
      · rw [extensions_nil]
        exact live'
      intro x hx
      rcases remain x hx with left | right
      · rw [Nat.add_sub_cancel, terminal] at left
        exact (left.2 left.1).elim
      exact right
    by_cases special : a+1 = r ∧ a+e = m+1
    · rw [show r+1-1+e-1 = m+1 by omega]
      exact (critical sel valid (by omega : r ≤ m) prev large (by omega)
        special.1 special.2 (by omega) (by omega) cap' live' remain).wins
    rw [show r+1-1+e-1 = (r-1+e-1)+1 by omega]
    exact (ih (by omega) (by omega) (by omega) (by omega) cap' live' remain).wins

/-- The suffix specifies the actual first query. Both replies win within
the remaining budget, even if some leaves are absent or have lower weight. -/
theorem first (sel : Selects ask m) (valid : s < a) (shell : a < r) (within : r ≤ m)
    (prev : capacity (e-1) < m) (room : m ≤ capacity e) (plan : Plan m r s a e k suffix)
    (cap : ∀ x, w x ≤ 2) (live : ∀ x : Word, 0 < w x → x.length = m)
    (heavy : ∀ x, 1 < w x → x ∈ Heavy m r s a) :
    ∃ q, (∀ x : Word, x.length = m →
      (ask q x ↔ x.take (spine m r ++ suffix).length = spine m r ++ suffix)) ∧
      ∀ ans, Wins ask (k-1) 0 (update ask w q ans) := by
  change First ask m (k-1) w (spine m r ++ suffix)
  have fits : 2*m ≤ e*(e-1) := by rw [← twice_capacity]; omega
  have large : 3 ≤ e := by
    by_contra! small
    have := Nat.mul_le_mul (show e ≤ 2 by omega) (show e-1 ≤ 1 by omega)
    omega
  cases plan with
  | low cost =>
    rw [List.append_nil, Nat.add_sub_cancel]
    apply ancestor sel valid shell within cap live heavy
    intro v sub remain
    have eq : capacity e = capacity (e-1) + (e-1) := by
      conv => lhs; rw [show e = e-1+1 by omega, capacity]
    exact (decreasing sel (size within) (e := e-1) (by omega)
      (fun x => (sub x).trans (cap x)) remain).pad (by omega)
  | fill cost =>
    apply whole sel valid shell within (show r ≤ capacity e by omega) (by omega) cap live heavy
    intro v sub remain
    refine (mixed_budget sel (r := []) (by simp) (size (show r-1 ≤ m by omega))
      (by omega) fits ⟨fun x => (sub x).trans (cap x), ?_, ?_⟩).pad (by omega)
    · rw [extensions_nil]
      exact fun x hx => live x (hx.trans_le (sub x))
    intro x hx
    rcases remain x hx with left | right
    · exact left.1
    exact nested (by omega) (by omega) right
  | peel low good =>
    exact peel sel valid shell within prev room large low good cap live heavy
  | localize low eq tight slack island =>
    rw [List.append_nil, show r-1+e-1 = m by omega]
    exact critical sel valid within prev large low eq tight slack island cap live heavy
  | halve high eq slack island =>
    let t := spine m r ++ [true]
    have len : t.length + (r-1) = m := child within (by omega) true
    have half (bit : Bool) : (t ++ [bit]).length + (r-2) = m := by simp; omega
    rw [show spine m r ++ [true, false] = t ++ [false] by simp [t]]
    apply query sel (half false) cap live
    · intro v sub _ fresh
      refine (mixed_budget sel (r := []) (by simp) (half false) (by omega) fits
        ⟨fun x => (sub x).trans (cap x), ?_, fresh⟩).pad (by omega)
      rw [extensions_nil]
      exact fun x hx => live x (hx.trans_le (sub x))
    intro v sub miss
    rw [show r-1+e-1 = r-2+e by omega]
    refine HarmonicLiftHalving.sufficient sel (r := []) (by simp) (half true)
      (size (show s ≤ m by omega)) room rfl slack island (by omega) (by omega)
      (fun x => (sub x).trans (cap x)) ?_ ?_
    · rw [extensions_nil]
      exact fun x hx => live x (hx.trans_le (sub x))
    intro x hx
    rcases last within eq (heavy x (hx.trans_le (sub x))) with left | right
    · exact .inl (sibling (by rw [show r-2+1 = r-1 by omega]; exact left) (miss x hx))
    exact .inr right

/-- A plan suffices in the original adaptive game. -/
theorem sufficient (sel : Selects ask m) (valid : s < a) (shell : a < r) (within : r ≤ m)
    (prev : capacity (e-1) < m) (room : m ≤ capacity e) (plan : Plan m r s a e k suffix)
    (cap : ∀ x, w x ≤ 2) (live : ∀ x : Word, 0 < w x → x.length = m)
    (heavy : ∀ x, 1 < w x → x ∈ Heavy m r s a) :
    Wins ask k 0 w := by
  have pos : 0 < k := by cases plan <;> omega
  obtain ⟨q, _, next⟩ := first sel valid shell within prev room plan cap live heavy
  simpa only [Nat.sub_add_cancel pos] using step q next

end Max.HarmonicLiftFragment
