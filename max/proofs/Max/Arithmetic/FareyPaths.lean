import Max.Arithmetic.FareyAncestry

/-! Compressed Farey paths. Each Euclidean quotient contributes the lines of
both children of the moving interval, including the terminal split. -/

namespace Max.Arithmetic.Farey

set_option autoImplicit false

private def sweep (n : Node) (goLeft : Bool) : Line :=
  ⟨n, if goLeft then ⟨0, 0, n.a, n.b⟩ else ⟨n.d, n.e, 0, 0⟩⟩

private def Line.left (l : Line) : Line := ⟨l.base.left, l.step.left⟩

private def Line.right (l : Line) : Line := ⟨l.base.right, l.step.right⟩

/-- The moving endpoint has distance x and the fixed endpoint distance y.
A zero remainder ends the path at the child with a root on its boundary. -/
private def runs : ℕ → Node → Bool → ℤ → ℤ → List Line
  | 0, _, _, _, _ => []
  | fuel + 1, n, goLeft, x, y =>
    if y ≤ 0 then [] else
    let l := sweep n goLeft
    l.left :: l.right :: runs fuel (l.eval (x / y)) (!goLeft) y (x % y)

private def traceRoot (fuel : ℕ) (p q : ℤ) : List Line :=
  let h := p % q
  let j := q - h
  let n := Node.strip (p / q)
  if h ≤ j then runs fuel n true j h else runs fuel n false h j

/-- Follow the root -s/r. Integral roots and constant rows emit no lines. -/
def paths (r s : ℤ) : List Line :=
  traceRoot (2 * r.natAbs.log2) (if r < 0 then s else -s) r.natAbs

private lemma runs_length (fuel : ℕ) (n : Node) (goLeft : Bool) (x y : ℤ) :
    (runs fuel n goLeft x y).length ≤ 2 * fuel := by
  induction fuel generalizing n goLeft x y with
  | zero => simp [runs]
  | succ fuel ih =>
    rw [runs]
    split
    · simp
    · simp only [List.length_cons, Nat.mul_succ]
      exact Nat.add_le_add_right (ih ..) 2

theorem paths_length_log2 (r s : ℤ) : (paths r s).length ≤ 4 * r.natAbs.log2 := by
  unfold paths traceRoot
  dsimp only
  rw [show 4 = 2 * 2 by rfl, mul_assoc]
  split_ifs <;> exact runs_length ..

theorem paths_length (r s : ℤ) : (paths r s).length ≤ 4 * (r.natAbs.log2 + 1) := by
  have := paths_length_log2 r s
  omega

private lemma Line.eval_left (l : Line) (i : ℤ) : l.left.eval i = (l.eval i).left := by
  simp [Line.left, Node.left, Line.eval]
  constructor <;> ring

private lemma Line.eval_right (l : Line) (i : ℤ) : l.right.eval i = (l.eval i).right := by
  simp [Line.right, Node.right, Line.eval]
  constructor <;> ring

/-- A line of children along a run. Exactly one parent column moves,
and its step is the other column. -/
def Line.RunChild (l : Line) : Prop :=
  ∃ n : Node, n.Adj ∧ ∃ d : Node,
    (d = ⟨0, 0, n.a, n.b⟩ ∨ d = ⟨n.d, n.e, 0, 0⟩) ∧
    (l = ⟨n.left, d.left⟩ ∨ l = ⟨n.right, d.right⟩)

private lemma sweep_adj {n : Node} (hn : n.Adj) (goLeft : Bool) {k : ℤ} (hk : 0 ≤ k) :
    ((sweep n goLeft).eval k).Adj := by
  obtain ⟨hb, he, det⟩ := hn
  have kb := mul_nonneg hk hb.le
  have ke := mul_nonneg hk he.le
  cases goLeft <;> simp [Node.Adj, sweep, Line.eval, hb, he] <;>
    refine ⟨by omega, ?_⟩ <;> rw [← det] <;> ring

private lemma runs_child {fuel : ℕ} {n : Node} {goLeft : Bool} {x y : ℤ} {l : Line}
    (hn : n.Adj) (hxy : y ≤ x) (hl : l ∈ runs fuel n goLeft x y) : l.RunChild := by
  induction fuel generalizing n goLeft x y with
  | zero => simp [runs] at hl
  | succ fuel ih =>
    rw [runs] at hl
    split at hl
    · simp at hl
    rename_i hy
    have pos := lt_of_not_ge hy
    simp only [List.mem_cons] at hl
    rcases hl with hl | hl | hl
    · exact ⟨n, hn, (sweep n goLeft).step, by cases goLeft <;> simp [sweep], .inl hl⟩
    · exact ⟨n, hn, (sweep n goLeft).step, by cases goLeft <;> simp [sweep], .inr hl⟩
    · have hk := Int.ediv_nonneg (pos.trans_le hxy).le pos.le
      exact ih (sweep_adj hn goLeft hk) (Int.emod_lt_of_pos x pos).le hl

theorem paths_child {r s : ℤ} {l : Line} (hl : l ∈ paths r s) : l.RunChild := by
  unfold paths traceRoot at hl
  dsimp only at hl
  split_ifs at hl <;> apply runs_child _ _ hl <;> first | omega | simp [Node.Adj, Node.strip]

theorem paths_unimodular {r s : ℤ} {l : Line} (hl : l ∈ paths r s) : l.Unimodular := by
  obtain ⟨n, hn, d, hd, he⟩ := paths_child hl
  intro k
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;>
    simp [Line.eval, Node.left, Node.right] <;> rw [← hn.2.2] <;> ring

/-- The signed distances h and j are positive exactly at strict crossings.
A branch records both children, even when only one continues the path. -/
private inductive Covered (ls : List Line) : Node → ℤ → ℤ → Prop
  | stop {n h j} (out : h ≤ 0 ∨ j ≤ 0) : Covered ls n h j
  | branch {n h j} (left : Represents ls n.left) (right : Represents ls n.right)
      (l : Covered ls n.left h (j - h)) (r : Covered ls n.right (h - j) j) :
      Covered ls n h j

private def oriented (ls : List Line) (n : Node) (goLeft : Bool) (x y : ℤ) : Prop :=
  if goLeft then Covered ls n y x else Covered ls n x y

private lemma sweep_advance (n : Node) (goLeft : Bool) (i : ℤ) :
    let l := sweep n goLeft
    l.eval i = if goLeft then (l.eval (i - 1)).left else (l.eval (i - 1)).right := by
  cases goLeft <;> simp [sweep, Line.eval, Node.left, Node.right] <;> constructor <;> ring

/-- Unroll a single quotient in the proof. The opposite child at each step
has at least one nonpositive distance. -/
private lemma run_back {ls : List Line} {n : Node} {goLeft : Bool} {x y : ℤ}
    (hy : 0 < y) (hxy : y ≤ x)
    (hl : (sweep n goLeft).left ∈ ls) (hr : (sweep n goLeft).right ∈ ls)
    (rest : oriented ls ((sweep n goLeft).eval (x / y)) (!goLeft) y (x % y)) :
    oriented ls n goLeft x y := by
  let l := sweep n goLeft
  have all (i : ℤ) (hi : i ≤ x / y) : oriented ls (l.eval i) goLeft (x - i * y) y := by
    induction i, hi using Int.leInductionDown with
    | base =>
      rw [show x - x / y * y = x % y by have := Int.ediv_mul_add_emod x y; omega]
      cases goLeft <;> exact rest
    | pred i hi ih =>
      have sign := (Int.le_ediv_iff_mul_le hy).mp hi
      have sub : x - (i - 1) * y - y = x - i * y := by ring
      have out : y - (x - (i - 1) * y) ≤ 0 := by omega
      have left : Represents ls (l.eval (i - 1)).left := ⟨_, hl, _, l.eval_left (i - 1)⟩
      have right : Represents ls (l.eval (i - 1)).right := ⟨_, hr, _, l.eval_right (i - 1)⟩
      rw [show l.eval i = _ from sweep_advance n goLeft i] at ih
      cases goLeft
      · refine Covered.branch left right (.stop (.inr out)) ?_
        rw [sub]
        exact ih
      · refine Covered.branch left right ?_ (.stop (.inl out))
        rw [sub]
        exact ih
  have zero : l.eval 0 = n := by simp [Line.eval, l, sweep]
  simpa only [zero, zero_mul, sub_zero] using all 0 (Int.ediv_nonneg (hy.trans_le hxy).le hy.le)

/-- The product halves each time, including when consecutive quotients
are both one. -/
private lemma run_budget {fuel : ℕ} {x y : ℤ} (hy : 0 < y) (hxy : y ≤ x)
    (bound : x * y < 2 ^ (fuel + 1)) : y * (x % y) < 2 ^ fuel := by
  have one : 1 ≤ x / y := (Int.le_ediv_iff_mul_le hy).mpr (by simpa using hxy)
  have le : y ≤ x / y * y := by simpa using mul_le_mul_of_nonneg_right one hy.le
  have half : 2 * (x % y) ≤ x := by
    have := Int.ediv_mul_add_emod x y
    have := Int.emod_lt_of_pos x hy
    omega
  have prod : 2 * (y * (x % y)) ≤ x * y := by
    rw [show 2 * (y * (x % y)) = 2 * (x % y) * y by ring]
    exact mul_le_mul_of_nonneg_right half hy.le
  rw [pow_succ] at bound
  omega

private lemma runs_cover {fuel : ℕ} {n : Node} {goLeft : Bool} {x y : ℤ}
    {ls : List Line} (hxy : y ≤ x) (bound : x * y < 2 ^ fuel)
    (sub : runs fuel n goLeft x y ⊆ ls) : oriented ls n goLeft x y := by
  induction fuel generalizing n goLeft x y with
  | zero =>
    by_cases hy : y ≤ 0
    · cases goLeft
      · exact Covered.stop (.inr hy)
      · exact Covered.stop (.inl hy)
    have := mul_pos (show 0 < x by omega) (show 0 < y by omega)
    rw [pow_zero] at bound
    omega
  | succ fuel ih =>
    by_cases hy : y ≤ 0
    · cases goLeft
      · exact Covered.stop (.inr hy)
      · exact Covered.stop (.inl hy)
    have pos := lt_of_not_ge hy
    rw [runs, if_neg hy] at sub
    simp only [List.cons_subset] at sub
    exact run_back pos hxy sub.1 sub.2.1
      (ih (Int.emod_lt_of_pos x pos).le (run_budget pos hxy bound) sub.2.2)

private def hDist (n : Node) (p q : ℤ) : ℤ := n.b * p - n.a * q

private def jDist (n : Node) (p q : ℤ) : ℤ := n.d * q - n.e * p

private lemma strip_cover {fuel : ℕ} {p q : ℤ} (bound : q * q < 4 * 2 ^ fuel) (k : ℤ) :
    Covered (traceRoot fuel p q) (Node.strip k)
      (hDist (Node.strip k) p q) (jDist (Node.strip k) p q) := by
  simp only [Node.strip, hDist, jDist, one_mul]
  by_cases out : p - k * q ≤ 0 ∨ (k + 1) * q - p ≤ 0
  · exact .stop out
  have pos : 0 < q := by rw [add_mul, one_mul] at out; omega
  have hk : k = p / q := by
    have lo : k ≤ p / q := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
    have hi : p / q < k + 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
    omega
  subst k
  have div := Int.ediv_mul_add_emod p q
  rw [add_mul, one_mul] at out ⊢
  rw [show p - p / q * q = p % q by omega,
      show p / q * q + q - p = q - p % q by omega]
  have prod : p % q * (q - p % q) < 2 ^ fuel := by
    have sq : 0 ≤ q * q - 4 * (p % q * (q - p % q)) := by
      rw [show q * q - 4 * (p % q * (q - p % q)) = (q - 2 * (p % q)) ^ 2 by ring]
      exact sq_nonneg _
    omega
  unfold traceRoot
  dsimp only
  split
  · rename_i h
    rw [mul_comm] at prod
    exact runs_cover (goLeft := true) h prod (List.Subset.refl _)
  · rename_i h
    exact runs_cover (goLeft := false) (le_of_not_ge h) prod (List.Subset.refl _)

private lemma traceRoot_cover {fuel : ℕ} {p q : ℤ} {n : Node}
    (bound : q * q < 4 * 2 ^ fuel) (hn : n.Adj) :
    Covered (traceRoot fuel p q) n (hDist n p q) (jDist n p q) := by
  refine hn.inductionOn (P := fun m =>
    Covered (traceRoot fuel p q) m (hDist m p q) (jDist m p q)) (strip_cover bound) ?_ ?_
  · intro m _ ih
    rw [show jDist m.left p q = jDist m p q - hDist m p q by
      dsimp [jDist, hDist, Node.left]; ring]
    change Covered _ _ (hDist m p q) _
    cases ih with
    | stop out => exact .stop (by omega)
    | branch _ _ l _ => exact l
  · intro m _ ih
    rw [show hDist m.right p q = hDist m p q - jDist m p q by
      dsimp [jDist, hDist, Node.right]; ring]
    change Covered _ _ _ (jDist m p q)
    cases ih with
    | stop out => exact .stop (by omega)
    | branch _ _ _ r => exact r

private lemma weighted_distances {n : Node} (hn : n.Adj) (p q : ℤ) :
    n.e * hDist n p q + n.b * jDist n p q = q := by
  calc
    _ = (n.b * n.d - n.a * n.e) * q := by dsimp [hDist, jDist]; ring
    _ = q := by rw [hn.2.2, one_mul]

private lemma positive_distances {n : Node} {r s : ℤ} (hn : n.Adj) (hc : n.crosses r s) :
    let p := if r < 0 then s else -s
    let q : ℤ := r.natAbs
    0 < hDist n p q ∧ 0 < jDist n p q := by
  intro p q
  have prod : 0 < hDist n p q * jDist n p q := by
    rw [show hDist n p q * jDist n p q =
        -((n.a * r + n.b * s) * (n.d * r + n.e * s)) by
      dsimp [hDist, jDist, p, q]
      split
      · rw [show (r.natAbs : ℤ) = -r by omega]
        ring
      · rw [show (r.natAbs : ℤ) = r by omega]
        ring]
    exact neg_pos.mpr hc
  rcases mul_pos_iff.mp prod with pos | neg
  · exact pos
  have bad := add_neg (mul_neg_of_pos_of_neg hn.2.1 neg.1)
    (mul_neg_of_pos_of_neg hn.1 neg.2)
  rw [weighted_distances hn] at bad
  exact absurd bad (Int.natCast_nonneg _).not_gt

/-- The mediant denominator at a strict crossing bounds both child
denominators and is itself bounded by the row coefficient. -/
theorem Node.sum_le {r s : ℤ} {n : Node} (hn : n.Adj) (hc : n.crosses r s) :
    n.b + n.e ≤ (r.natAbs : ℤ) := by
  let p := if r < 0 then s else -s
  have pos := positive_distances hn hc
  calc
    _ = n.e * 1 + n.b * 1 := by ring
    _ ≤ n.e * hDist n p r.natAbs + n.b * jDist n p r.natAbs :=
      add_le_add (mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt pos.1) hn.2.1.le)
        (mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt pos.2) hn.1.le)
    _ = _ := weighted_distances hn _ _

theorem paths_cover {r s : ℤ} {n : Node} (hn : n.Adj) (hc : n.crosses r s) :
    Represents (paths r s) n.left ∧ Represents (paths r s) n.right := by
  have pos := positive_distances hn hc
  have bound : (r.natAbs : ℤ) * r.natAbs < 4 * 2 ^ (2 * r.natAbs.log2) := by
    have lt : (r.natAbs : ℤ) < 2 ^ (r.natAbs.log2 + 1) := by exact_mod_cast Nat.lt_log2_self
    refine (mul_self_lt_mul_self (Int.natCast_nonneg _) lt).trans_eq ?_
    rw [two_mul, pow_add, pow_succ]
    ring
  cases traceRoot_cover (p := if r < 0 then s else -s) bound hn with
  | stop out => exact False.elim (out.elim pos.1.not_ge pos.2.not_ge)
  | branch left right _ _ => exact ⟨left, right⟩

end Max.Arithmetic.Farey
