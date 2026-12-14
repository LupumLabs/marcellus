import Max.Heat.AdaptiveProbes
import Max.Heat.HarmonicLiftBatches

/-! # Exact histories of prefix questions

The height index fixes the physical length. An unsplit node stores one
weight for an entire block, including dead blocks. Only the queried path
needs refinement, even when a positive answer charges the whole exterior. -/

namespace Max.PrefixHistory

open HarmonicLiftBatches AdaptiveProbes

set_option autoImplicit false

inductive Trie : ℕ → Type
  | uniform {n : ℕ} (weight : ℕ) : Trie n
  | fork {n : ℕ} (left right : Trie n) : Trie (n+1)

namespace Trie

variable {n : ℕ}

def weight : {n : ℕ} → Trie n → Word → ℕ
  | n, .uniform v, x => if x.length = n then v else 0
  | _, .fork _ _, [] => 0
  | _, .fork l _, false :: x => weight l x
  | _, .fork _ r, true :: x => weight r x

theorem support (s : Trie n) (x : Word) (live : 0 < s.weight x) : x.length = n := by
  induction s generalizing x with
  | uniform v => simp only [weight] at live; split at live <;> omega
  | fork l r il ir =>
    cases x with
    | nil => simp [weight] at live
    | cons b x =>
      cases b
      · exact congrArg Nat.succ (il x live)
      · exact congrArg Nat.succ (ir x live)

def child (b : Bool) : Trie (n+1) → Trie n
  | .uniform v => .uniform v
  | .fork l r => if b then r else l

theorem weight_child (s : Trie (n+1)) (b : Bool) (x : Word) :
    (s.child b).weight x = s.weight (b :: x) := by
  cases s <;> cases b <;> simp [weight, child]

def join (l r : Trie n) : Trie (n+1) :=
  match l, r with
  | .uniform v, .uniform w => if v = w then .uniform v else .fork l r
  | _, _ => .fork l r

theorem weight_join (l r : Trie n) : (join l r).weight = (fork l r).weight := by
  cases l <;> cases r <;> simp only [join]
  split
  · next eq =>
    subst eq
    funext x
    cases x with
    | nil => simp [weight]
    | cons b x => cases b <;> simp [weight]
  rfl

def normalize : {n : ℕ} → Trie n → Trie n
  | _, .uniform v => .uniform v
  | _, .fork l r => join l.normalize r.normalize

theorem normalize_split (s : Trie (n+1)) :
    s.normalize = join (s.child false).normalize (s.child true).normalize := by
  cases s <;> simp [child, normalize, join]

/-- A canonical cache key. Forks keep their physical orientation. -/
theorem normalize_congr {s t : Trie n} (eq : s.weight = t.weight) :
    s.normalize = t.normalize := by
  induction n with
  | zero =>
    cases s; cases t
    have := congrFun eq []
    simp [weight] at this
    simp [normalize, this]
  | succ n ih =>
    have below (b : Bool) : (s.child b).normalize = (t.child b).normalize := by
      apply ih
      funext x
      rw [weight_child, weight_child, eq]
    rw [s.normalize_split, t.normalize_split, below, below]

theorem weight_normalize (s : Trie n) : s.normalize.weight = s.weight := by
  induction s with
  | uniform => rfl
  | fork l r il ir =>
    rw [normalize, weight_join]
    funext x
    cases x with
    | nil => rfl
    | cons b x => cases b <;> simp [weight, il, ir]

theorem normalize_iff (s t : Trie n) : s.normalize = t.normalize ↔ s.weight = t.weight :=
  ⟨fun h => by rw [← weight_normalize s, ← weight_normalize t, h], normalize_congr⟩

/-- Charge one disagreement throughout a block, clipping at zero. -/
def charge : {n : ℕ} → Trie n → Trie n
  | _, .uniform v => .uniform (v-1)
  | _, .fork l r => join l.charge r.charge

theorem weight_charge (s : Trie n) (x : Word) : s.charge.weight x = s.weight x - 1 := by
  induction s generalizing x with
  | uniform => simp only [charge, weight]; split <;> rfl
  | fork l r il ir =>
    rw [charge, weight_join]
    cases x with
    | nil => rfl
    | cons b x => cases b <;> simp [weight, il, ir]

/-- Longer-than-word tests are silent. Physical certificates check the
length separately, before updating either child. -/
def reply : {n : ℕ} → Trie n → Word → Bool → Trie n
  | _, s, [], b => if b then s else s.charge
  | 0, s, _ :: _, b => if b then s.charge else s
  | _+1, s, false :: p, b =>
    join ((s.child false).reply p b) (if b then (s.child true).charge else s.child true)
  | _+1, s, true :: p, b =>
    join (if b then (s.child false).charge else s.child false) ((s.child true).reply p b)

theorem weight_reply (s : Trie n) (p : Word) (b : Bool) (x : Word) :
    (s.reply p b).weight x = if decide (p <+: x) = b then s.weight x else s.weight x - 1 := by
  induction p generalizing n s x with
  | nil => cases b <;> simp [reply, weight_charge]
  | cons c p ih =>
    cases n with
    | zero =>
      cases s
      cases x <;> cases b <;> simp [reply, weight_charge, weight]
    | succ n =>
      cases x with
      | nil =>
        have nil (t : Trie (n+1)) : t.weight [] = 0 := by cases t <;> simp [weight]
        simp [nil]
      | cons d x =>
        cases c <;> cases d <;> cases b <;>
          simp [reply, weight_join, weight, ih, weight_child, weight_charge]

/-- Tests need only agree on the physical words. -/
theorem physical {Q : Type*} {ask : Q → Word → Prop} {q : Q} {p : Word}
    (s : Trie n) (test : ∀ x : Word, x.length = n → (ask q x ↔ p <+: x)) (b : Bool) :
    update ask s.weight q (b = true) = (s.reply p b).weight := by
  funext x
  rw [weight_reply, update]
  by_cases live : 0 < s.weight x
  · rw [propext (test x (s.support x live))]
    cases b <;> by_cases hit : p <+: x <;> simp [hit]
  simp [Nat.eq_zero_of_not_pos live]

def nodes : {n : ℕ} → Trie n → ℕ
  | _, .uniform _ => 1
  | _, .fork l r => 1 + l.nodes + r.nodes

private theorem nodes_join (l r : Trie n) :
    (join l r).nodes ≤ 1 + l.nodes + r.nodes := by
  cases l <;> cases r <;> simp only [join, nodes, le_refl]
  split <;> simp [nodes]

private theorem nodes_charge (s : Trie n) : s.charge.nodes ≤ s.nodes := by
  induction s with
  | uniform => exact le_rfl
  | fork l r il ir =>
    rw [charge, nodes]
    exact (nodes_join _ _).trans (by omega)

private theorem nodes_children (s : Trie (n+1)) :
    1 + (s.child false).nodes + (s.child true).nodes ≤ s.nodes + 2 := by
  cases s <;> simp [child, nodes]

theorem nodes_reply (s : Trie n) (p : Word) (b : Bool) :
    (s.reply p b).nodes ≤ s.nodes + 2 * p.length := by
  induction p generalizing n s with
  | nil => cases b <;> simp [reply, nodes_charge]
  | cons c p ih =>
    cases n with
    | zero => cases b <;> simp [reply]; exact (nodes_charge _).trans (Nat.le_add_right ..)
    | succ n =>
      have left := ih (s.child false)
      have right := ih (s.child true)
      have := nodes_children s
      have := nodes_charge (s.child false)
      have := nodes_charge (s.child true)
      cases c <;> cases b <;> simp only [reply, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
        exact (nodes_join _ _).trans (by omega)

/-- A transcript carries the physical length bound, including for
repeated questions and the empty prefix. Erasures leave no record. -/
structure Reading (n : ℕ) where
  probe : Word
  legal : probe.length ≤ n
  answer : Bool

def replay (s : Trie n) (xs : List (Reading n)) : Trie n :=
  xs.foldl (fun t r => t.reply r.probe r.answer) s

def misses (x : Word) (xs : List (Reading n)) : ℕ :=
  (xs.filter fun r => decide (r.probe <+: x) != r.answer).length

theorem weight_replay (s : Trie n) (xs : List (Reading n)) (x : Word) :
    (s.replay xs).weight x = s.weight x - misses x xs := by
  induction xs generalizing s with
  | nil => simp [replay, misses]
  | cons r rs ih =>
    change ((s.reply r.probe r.answer).replay rs).weight x = _
    rw [ih, weight_reply]
    by_cases eq : decide (r.probe <+: x) = r.answer <;>
      simp [misses, eq]
    omega

/-- A surviving explanation uses one fixed word for the entire history. -/
theorem survives (n t : ℕ) (xs : List (Reading n)) (x : Word) :
    0 < ((uniform (t+1)).replay xs).weight x ↔ x.length = n ∧ misses x xs ≤ t := by
  rw [weight_replay, weight]
  split <;> omega

theorem replay_perm (s : Trie n) {xs ys : List (Reading n)} (perm : xs.Perm ys) :
    (s.replay xs).normalize = (s.replay ys).normalize := by
  apply normalize_congr
  funext x
  rw [weight_replay, weight_replay, misses, misses, (perm.filter _).length_eq]

theorem nodes_replay (s : Trie n) (xs : List (Reading n)) :
    (s.replay xs).nodes ≤ s.nodes + 2 * xs.length * n := by
  induction xs generalizing s with
  | nil => simp [replay]
  | cons r rs ih =>
    apply (ih (s.reply r.probe r.answer)).trans
    have := nodes_reply s r.probe r.answer
    have := r.legal
    rw [List.length_cons, Nat.mul_succ, Nat.add_mul]
    omega

end Trie
end Max.PrefixHistory
