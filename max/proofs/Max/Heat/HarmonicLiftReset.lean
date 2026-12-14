import Max.Heat.HarmonicLiftRootLower

/-! # Fixed-width prefix openings

Guess each digit by testing the current guess followed by one, then
check the full guess. The all-zero transcript realizes both worst
continuations. Other guesses can further reduce exterior weights. -/

namespace Max.HarmonicLiftReset

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit HarmonicLiftRoot
open scoped Classical

set_option autoImplicit false

variable {n r t k : ℕ} {p x : Word}

/-- Actual weights after the successive replies in p, before the check. -/
noncomputable def guesses (n t : ℕ) (p : Word) : Word → ℕ :=
  p.reverseRec (motive := fun _ => Word → ℕ) (initial {x | x.length = n} t)
    fun s b w => update cut w (s ++ [true]) (b = true)

/-- The continuation budget excludes the guesses and the final check. -/
def Opening (n r t k : ℕ) : Prop :=
  ∀ p : Word, p.length = r → ∀ b, Wins cut k 0 (update cut (guesses n t p) p b)

/-- A fresh block and an exterior that paid two disagreements. -/
noncomputable def accepted (n : ℕ) (p : Word) (t : ℕ) (x : Word) : ℕ :=
  if x.length = n then (if p <+: x then t+1 else t-1) else 0

def Accepted (n r t k : ℕ) : Prop :=
  Wins cut k 0 (accepted n (List.replicate r false) t)

private theorem child (room : p.length < x.length) :
    p ++ [false] <+: x ↔ p <+: x ∧ ¬ p ++ [true] <+: x := by
  by_cases h : p <+: x
  · obtain ⟨s, rfl⟩ := h
    cases s with
    | nil => simp at room
    | cons b s => cases b <;> simp [List.IsPrefix]
  exact iff_of_false (fun hit => h ((List.prefix_append ..).trans hit)) (fun hit => h hit.1)

/-- An upper bound just before the check. Every outsider has paid at least once. -/
private noncomputable def before (n : ℕ) (p : Word) (t : ℕ) (x : Word) : ℕ :=
  if x.length = n then (if p <+: x then t+1 else t) else 0

private theorem zero_step (room : p.length < n) :
    update cut (before n p t) (p ++ [true]) False = before n (p ++ [false]) t := by
  funext x
  by_cases hx : x.length = n
  · have below : p ++ [true] <+: x → p <+: x := (List.prefix_append ..).trans
    by_cases hit : p ++ [true] <+: x
    · simp [update, cut, before, hx, child (room.trans_eq hx.symm), hit, below hit]
    simp [update, cut, before, hx, child (room.trans_eq hx.symm), hit]
  simp [update, before, hx]

private theorem update_mono {v w : Word → ℕ} (le : v ≤ w) (q : Word) (b : Prop) :
    update cut v q b ≤ update cut w q b := by
  intro x
  unfold update
  split
  · exact le x
  exact Nat.sub_le_sub_right (le x) _

private theorem guesses_le (fit : p.length ≤ n) :
    guesses n t p ≤ before n p t := by
  induction p using List.reverseRecOn with
  | nil => intro x; by_cases hx : x.length = n <;> simp [guesses, initial, before, hx]
  | append_singleton s b ih =>
    have room : s.length < n := by simpa using fit
    rw [guesses, List.reverseRec_concat]
    apply (update_mono (ih room.le) _ _).trans
    cases b
    · simp only [Bool.false_eq_true, zero_step room, le_refl]
    intro x
    by_cases hx : x.length = n
    · by_cases hit : s ++ [true] <+: x
      · have parent := (List.prefix_append ..).trans hit
        simp [before, update, cut, hx, hit, parent]
      simp [before, update, cut, hx, hit]
      split <;> omega
    simp [before, update, hx]

private theorem guesses_zero (fit : r ≤ n) :
    guesses n t (List.replicate r false) = before n (List.replicate r false) t := by
  induction r with
  | zero => funext x; simp [guesses, initial, before]
  | succ r ih =>
    have room : (List.replicate r false).length < n := by simpa
    rw [List.replicate_succ', ← zero_step room, ← ih (by omega)]
    simp [guesses]

private theorem reject (pos : 0 < t) :
    update cut (before n p t) p False = initial {x | x.length = n} (t-1) := by
  funext x
  by_cases hx : x.length = n <;> by_cases hit : p <+: x <;>
    simp [update, cut, initial, before, hx, hit, Nat.sub_add_cancel pos]

private theorem accept :
    update cut (before n p t) p True = accepted n p t := by
  funext x
  by_cases hx : x.length = n <;> by_cases hit : p <+: x <;>
    simp [update, cut, accepted, before, hx, hit]

/-- Transport a continuation by a symmetry of the whole prefix tree. -/
theorem Accepted.move (win : Accepted n r t k) (len : p.length = r) :
    Wins cut k 0 (accepted n p t) := by
  obtain ⟨f, inv, size, pref, _, move⟩ := swap (p := p) (q := List.replicate r false)
    List.nil_prefix List.nil_prefix (by simp [len])
  apply (wins_swap inv pref ?_).mp win
  intro x
  have eq : List.replicate r false <+: f x ↔ p <+: x := by
    rw [← move]
    exact ⟨fun h => by simpa only [inv p, inv x] using pref _ _ h, pref _ _⟩
  simp only [accepted, size, eq]

/-- No transcript costs more than the all-zero one, on either reply. -/
theorem opening_iff (fit : r ≤ n) (pos : 0 < t) :
    Opening n r t k ↔ Game n (t-1) k ∧ Accepted n r t k := by
  constructor
  · intro all
    have worst := all (List.replicate r false) (by simp)
    rw [guesses_zero fit] at worst
    constructor
    · simpa only [Game, Sequential, reject pos] using worst False
    simpa only [Accepted, accept] using worst True
  rintro ⟨no, yes⟩ p len b
  have enough : Wins cut k 0 (update cut (before n p t) p b) := by
    by_cases h : b
    · rw [propext (iff_true_intro h), accept]
      exact yes.move len
    rw [propext (iff_false_intro h), reject pos]
    exact no
  exact enough.weaken (update_mono (guesses_le (len.le.trans fit)) _ _)

/-- Attach all the continuations to the actual adaptive guess tree. -/
theorem Opening.game (win : Opening n r t k) : Game n t (r+1+k) := by
  have play (d : ℕ) (s : Word) (len : s.length + d = r) :
      Wins cut (k+1+d) 0 (guesses n t s) := by
    induction d generalizing s with
    | zero => exact step s (win s len)
    | succ d ih =>
      apply step (s ++ [true])
      intro b
      simpa [guesses] using ih (s ++ [decide b]) (by simp; omega)
  simpa [Game, Sequential, guesses, show r+1+k = k+1+r by omega] using play r [] (by simp)

/-- Every accepted continuation must at least solve its fresh subtree. -/
theorem Accepted.inside (fit : r ≤ n) (win : Accepted n r t k) : Game (n-r) t k := by
  refine game_of_tree (tree (List.replicate r false) (n-r) (prefix_represented _)) ?_ win
  rintro _ ⟨y, hy, rfl⟩
  simp [accepted, hy, Nat.add_sub_of_le fit]

theorem Accepted.pad {j : ℕ} (win : Accepted n r t k) (le : k ≤ j) : Accepted n r t j :=
  Wins.pad win le

/-- Restricting to the zero half removes the same digit from the
ambient tree and the fresh block. The opposite half tests negative. -/
theorem Accepted.drop (win : Accepted (n+1) (r+1) t k) : Accepted n r t k := by
  refine simulate (fun x => false :: x) (fun _ _ _ _ eq => (List.cons.inj eq).2)
    ?_ ?_ win
  · intro x
    simp [accepted, List.replicate_succ, List.cons_prefix_cons]
  rintro (_ | ⟨b, q⟩)
  · exact ⟨[], fun _ => True, fun _ _ => propext (iff_true_intro List.nil_prefix)⟩
  exact ⟨q, fun a => b = false ∧ a, fun _ _ => propext List.cons_prefix_cons⟩

private theorem twice_no (room : p.length < n) :
    let w := accepted n p t
    let q := p ++ [true]
    update cut (update cut w q False) q False = accepted n (p ++ [false]) t := by
  funext x
  by_cases hx : x.length = n
  · by_cases hit : p ++ [true] <+: x
    · have parent := (List.prefix_append ..).trans hit
      simp [update, cut, accepted, hx, child (room.trans_eq hx.symm), hit, parent]
    simp [update, cut, accepted, hx, child (room.trans_eq hx.symm), hit]
  simp [update, accepted, hx]

private theorem twice_yes :
    let w := accepted n p t
    let q := p ++ [true]
    update cut (update cut w q True) q True ≤ accepted n q t := by
  dsimp only
  intro x
  by_cases hx : x.length = n
  · by_cases hit : p ++ [true] <+: x
    · have parent := (List.prefix_append ..).trans hit
      simp [update, cut, accepted, hx, hit, parent]
    simp [update, cut, accepted, hx, hit]
    split <;> omega
  simp [update, accepted, hx]

private theorem mixed (pos : 0 < t) (q : Word) (b c : Prop) (ne : b ≠ c) :
    update cut (update cut (accepted n p t) q b) q c = accepted n p (t-1) := by
  funext x
  have paid : update cut (update cut (accepted n p t) q b) q c x = accepted n p t x - 1 := by
    by_cases hb : b <;> by_cases hc : c <;> by_cases hit : cut q x <;>
      simp_all [update]
  rw [paid]
  unfold accepted
  split_ifs <;> omega

/-- Test the one-child twice. Two negative replies move the fresh
block to the zero-child. Two positives can only thin the exterior
further. Mixed replies lower every live weight once. -/
theorem Accepted.double (room : r < n) (pos : 0 < t)
    (deep : Accepted n (r+1) t k) (low : Accepted n r (t-1) k) :
    Accepted n r t (k+2) := by
  let p := List.replicate r false
  let q := p ++ [true]
  apply step q
  intro b
  apply step q
  intro c
  by_cases eq : b = c
  · subst c
    by_cases hb : b
    · rw [propext (iff_true_intro hb)]
      exact (deep.move (p := q) (by simp [q, p])).weaken twice_yes
    rw [propext (iff_false_intro hb), twice_no (by simp; exact room)]
    exact deep.move (by simp)
  rw [mixed pos _ _ _ eq]
  exact low

end Max.HarmonicLiftReset
