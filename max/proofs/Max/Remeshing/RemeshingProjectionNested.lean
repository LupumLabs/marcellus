import Max.Remeshing.RemeshingProjectionReturnControls

/-! # Nested two-letter families and storage certificates

Fix two projections `p` and `q` of a real inner product space. A word over `p`, `q` and the
identity is a list of projections each of which is `p`, `q`, or fixes every vector.
`alternation p q n` is the word `p, q, p, …` of `n` letters. By `alternation_normal_form`, every
word over `p`, `q` and the identity has the same word map as `alternation p q n` or
`alternation q p n` for some `n`, and therefore the same loss at every input.

`firm_of_fixed`: if `s y = y`, every alternation `alternation t s n` satisfies
`‖W y‖ ^ 2 ≤ ⟪y, W y⟫_ℝ` at `y`, where `W` is its word map. By `alternation_odd_firm` the odd
alternations satisfy `‖W x‖ ^ 2 ≤ ⟪x, W x⟫_ℝ` at every `x`, so `read_le_of_firm` gives
`|⟪g, W x - x⟫_ℝ| ≤ ‖g‖ * √(2 * loss w x)` for every read `g` (`alternation_odd_read`).

`nested_read_sq_le_two`: for every word `w` over `p`, `q` and the identity, every input `x` and
every read `g`, `⟪g, W x - x⟫_ℝ ^ 2 ≤ 2 * ‖g‖ ^ 2 * (2 * loss w x)`, where `x` ranges over the
whole space. If `W x - x` lies in a subspace
`K` with an orthogonal projection, `nested_read_sq_le_two_of_mem` replaces `‖g‖` by the norm of the
projection of `g` onto `K`; by `displacement_orthogonal`, `W x - x` is orthogonal to every vector
that every letter fixes.

A storage certificate (`StorageCertificate`) for letters `letter : L → Projection H`, a read `g`
and a constant `c` consists of a relation `edge` between nodes labelled by letters, a start node,
accepting nodes, a predicate `reach` of reachable states per node and storages
`storage n x lam`. It requires that edges preserve reachability, that along every edge
`storage n' (P x) lam - storage n x lam ≤ ‖x - P x‖ ^ 2 - 2 * lam * ⟪g, x - P x⟫_ℝ` at reachable
`x`, where `P` is the projection of the letter, that `storage start x lam ≤ c * lam ^ 2` at
reachable `x`, and that the storage is nonnegative at reachable states of accepting nodes. By
`StorageCertificate.read_sq_le`, every word `w` that some path from the start node reads into an
accepting node satisfies `⟪g, W x - x⟫_ℝ ^ 2 ≤ c * (2 * loss w x)` at every reachable `x` of the
start node. The proof sums the supply `supply g lam w x`, which equals
`2 * loss w x + 2 * lam * ⟪g, W x - x⟫_ℝ` (`supply_eq`); for `0 ≤ c`, `supply_iff` says that
`-(c * lam ^ 2) ≤ supply g lam w x` for every `lam` if and only if the bound holds.

`per_letter_storage_impossible`: storages `Sp` on vectors fixed by `p` and `Sq` on vectors fixed by
`q` that are of the form `A y + lam * B y + s * lam ^ 2` with a constant `s`, lie between `0` and
`c * lam ^ 2`, and satisfy the two step inequalities from `p` to `q` and from `q` to `p` cannot
exist when some `y` fixed by `p` has `⟪g, y - q y⟫_ℝ ≠ 0`. By
`StorageCertificate.per_letter_impossible`, these conditions follow for a storage certificate with
accepting nodes `np`, `nq` entered from the start node by the two letters and joined by edges in
both directions, when every state is reachable at the start node: the edge from the start node at
an input fixed by the letter gives the upper bound and acceptance the lower bound.
-/

namespace Max.RemeshingProjectionNested

open Function RemeshingProjectionCycle RemeshingProjectionReturnControls
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Alternation

/-- The word `p, q, p, …` of `n` letters, in chronological order. -/
def alternation (p q : Projection H) : ℕ → List (Projection H)
  | 0 => []
  | n + 1 => p :: alternation q p n

/-- One letter of an alternation. -/
theorem alternation_succ (p q : Projection H) (n : ℕ) :
    alternation p q (n + 1) = p :: alternation q p n := rfl

private theorem normal_cons (s t r : Projection H) (n : ℕ) (w : List (Projection H))
    (h : ∀ x, wordMap w x = wordMap (alternation s t n) x) (hr : r = s ∨ r = t) :
    ∃ m, (∀ x, wordMap (r :: w) x = wordMap (alternation s t m) x) ∨
      ∀ x, wordMap (r :: w) x = wordMap (alternation t s m) x := by
  cases n with
  | zero =>
    refine ⟨1, ?_⟩
    rcases hr with rfl | rfl
    · exact Or.inl fun x => by simp [h, alternation]
    · exact Or.inr fun x => by simp [h, alternation]
  | succ k =>
    rcases hr with rfl | rfl
    · exact ⟨k + 1, Or.inl fun x => by simp only [wordMap_cons, h, alternation_succ, r.idempotent]⟩
    · exact ⟨k + 2, Or.inr fun x => by simp only [wordMap_cons, h, alternation_succ]⟩

private theorem loss_eq_of_map {w u : List (Projection H)} {x : H}
    (h : wordMap w x = wordMap u x) : loss w x = loss u x := by
  have a := word_loss w x
  have b := word_loss u x
  rw [h] at a
  linarith

/-- Every word over `p`, `q` and the identity has the word map, hence the loss at every input, of
`alternation p q n` or `alternation q p n` for some `n`. -/
theorem alternation_normal_form (p q : Projection H) (w : List (Projection H))
    (members : ∀ r ∈ w, r = p ∨ r = q ∨ ∀ y, r y = y) :
    ∃ n, ∃ u, (u = alternation p q n ∨ u = alternation q p n) ∧
      ∀ x, wordMap w x = wordMap u x ∧ loss w x = loss u x := by
  have maps : ∃ n, (∀ x, wordMap w x = wordMap (alternation p q n) x) ∨
      ∀ x, wordMap w x = wordMap (alternation q p n) x := by
    induction w with
    | nil => exact ⟨0, Or.inl fun _ => rfl⟩
    | cons r w ih =>
      obtain ⟨n, h⟩ := ih fun s hs => members s (List.mem_cons_of_mem _ hs)
      rcases members r (List.mem_cons_self ..) with hp | hq | hid
      · rcases h with h | h
        · exact normal_cons p q r n w h (Or.inl hp)
        · obtain ⟨m, hm⟩ := normal_cons q p r n w h (Or.inr hp)
          exact ⟨m, hm.symm⟩
      · rcases h with h | h
        · exact normal_cons p q r n w h (Or.inr hq)
        · obtain ⟨m, hm⟩ := normal_cons q p r n w h (Or.inl hq)
          exact ⟨m, hm.symm⟩
      · refine ⟨n, ?_⟩
        rcases h with h | h
        · exact Or.inl fun x => by rw [wordMap_cons, hid, h]
        · exact Or.inr fun x => by rw [wordMap_cons, hid, h]
  obtain ⟨n, h | h⟩ := maps
  · exact ⟨n, _, Or.inl rfl, fun x => ⟨h x, loss_eq_of_map (h x)⟩⟩
  · exact ⟨n, _, Or.inr rfl, fun x => ⟨h x, loss_eq_of_map (h x)⟩⟩

/-- The even alternations iterate `z ↦ t (s z)`. -/
theorem alternation_even (s t : Projection H) (k : ℕ) (x : H) :
    wordMap (alternation s t (2 * k)) x = (fun z => t (s z))^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, alternation_succ, alternation_succ,
      wordMap_cons, wordMap_cons, ih, iterate_succ_apply]

/-- The odd alternations: `s`, then `k` times `z ↦ s (t z)`. -/
theorem alternation_odd (s t : Projection H) (k : ℕ) (x : H) :
    wordMap (alternation s t (2 * k + 1)) x = (fun z => s (t z))^[k] (s x) := by
  rw [alternation_succ, wordMap_cons, alternation_even]

end Alternation

section Firm

private theorem iterate_symm (A : H → H) (symm : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (a : ℕ)
    (u v : H) : ⟪A^[a] u, v⟫_ℝ = ⟪u, A^[a] v⟫_ℝ := by
  induction a generalizing u v with
  | zero => rfl
  | succ a ih =>
    calc ⟪A^[a + 1] u, v⟫_ℝ = ⟪A^[a] (A u), v⟫_ℝ := by rw [iterate_succ_apply]
      _ = ⟪A u, A^[a] v⟫_ℝ := ih _ _
      _ = ⟪u, A (A^[a] v)⟫_ℝ := symm _ _
      _ = ⟪u, A^[a + 1] v⟫_ℝ := by rw [iterate_succ_apply']

private theorem inner_iterate_add (A : H → H) (symm : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (y : H)
    (a b : ℕ) : ⟪y, A^[a + b] y⟫_ℝ = ⟪A^[a] y, A^[b] y⟫_ℝ := by
  rw [iterate_add_apply, iterate_symm A symm]

/-- For a symmetric `A` with `‖A v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ`, `j ↦ ⟪y, A^[j] y⟫_ℝ` is antitone. -/
private theorem firm_antitone (A : H → H) (symm : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (firm : ∀ v, ‖A v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (y : H) : Antitone fun j => ⟪y, A^[j] y⟫_ℝ := by
  refine antitone_nat_of_succ_le fun j => ?_
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · have e1 : ⟪y, A^[2 * i + 1] y⟫_ℝ = ⟪A^[i] y, A (A^[i] y)⟫_ℝ := by
      rw [show 2 * i + 1 = i + (i + 1) by ring, inner_iterate_add A symm, iterate_succ_apply']
    have e0 : ⟪y, A^[2 * i] y⟫_ℝ = ‖A^[i] y‖ ^ 2 := by
      rw [two_mul, inner_iterate_add A symm, real_inner_self_eq_norm_sq]
    change ⟪y, A^[2 * i + 1] y⟫_ℝ ≤ ⟪y, A^[2 * i] y⟫_ℝ
    rw [e1, e0]
    set v := A^[i] y
    have c1 := real_inner_le_norm v (A v)
    have f1 := firm v
    have shrink : ‖A v‖ ≤ ‖v‖ := by nlinarith [norm_nonneg (A v), norm_nonneg v]
    nlinarith [mul_le_mul_of_nonneg_left shrink (norm_nonneg v)]
  · have e2 : ⟪y, A^[2 * i + 1 + 1] y⟫_ℝ = ‖A (A^[i] y)‖ ^ 2 := by
      rw [show 2 * i + 1 + 1 = (i + 1) + (i + 1) by ring, inner_iterate_add A symm,
        iterate_succ_apply', real_inner_self_eq_norm_sq]
    have e1 : ⟪y, A^[2 * i + 1] y⟫_ℝ = ⟪A^[i] y, A (A^[i] y)⟫_ℝ := by
      rw [show 2 * i + 1 = i + (i + 1) by ring, inner_iterate_add A symm, iterate_succ_apply']
    change ⟪y, A^[2 * i + 1 + 1] y⟫_ℝ ≤ ⟪y, A^[2 * i + 1] y⟫_ℝ
    rw [e2, e1]
    exact firm _

private theorem proj_norm_sq (t : Projection H) (z : H) : ‖t z‖ ^ 2 = ⟪z, t z⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, t.symmetric, t.idempotent]

/-- If `s y = y`, the word map `W` of `alternation t s n` has `‖W y‖ ^ 2 ≤ ⟪y, W y⟫_ℝ`. -/
theorem firm_of_fixed (s t : Projection H) (y : H) (fixed : s y = y) (n : ℕ) :
    ‖wordMap (alternation t s n) y‖ ^ 2 ≤ ⟪y, wordMap (alternation t s n) y⟫_ℝ := by
  set A : H → H := fun z => s (t (s z)) with hA
  have symm : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := fun u v => by
    simp only [hA]
    rw [s.symmetric, t.symmetric, s.symmetric]
  have firm : ∀ v, ‖A v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ := fun v => by
    have h1 := s.sq_contraction (t (s v))
    have h2 : ‖t (s v)‖ ^ 2 = ⟪v, A v⟫_ℝ := by
      rw [proj_norm_sq, ← s.symmetric]
    simp only [hA] at h2 ⊢
    linarith
  have mono := firm_antitone A symm firm y
  have reduce : ∀ k, (fun z => s (t z))^[k] y = A^[k] y := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      cases k with
      | zero => simp only [iterate_zero, id_eq, hA, fixed]
      | succ k => simp only [hA, iterate_succ_apply', s.idempotent]
  have fixedIter : ∀ k, s (A^[k] y) = A^[k] y := by
    intro k
    cases k with
    | zero => exact fixed
    | succ k => simp only [iterate_succ_apply', hA, s.idempotent]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [alternation_even, reduce, ← real_inner_self_eq_norm_sq, ← inner_iterate_add A symm]
    exact mono (show k ≤ k + k by omega)
  · rw [alternation_odd]
    have semi : Semiconj (fun z => t z) (fun z => s (t z)) (fun z => t (s z)) := fun _ => rfl
    rw [← semi.iterate_right k y, reduce]
    set z := A^[k] y with hz
    have sz : s z = z := fixedIter k
    have left : ‖t z‖ ^ 2 = ⟪y, A^[k + (k + 1)] y⟫_ℝ := by
      rw [inner_iterate_add A symm, iterate_succ_apply', ← hz, proj_norm_sq]
      conv_lhs => rw [← sz]
      rw [← s.symmetric, sz]
    have right : ⟪y, t z⟫_ℝ = ⟪y, A^[k + 1] y⟫_ℝ := by
      rw [iterate_succ_apply', ← hz]
      conv_lhs => rw [← fixed, ← sz]
      rw [s.symmetric]
    rw [left, right]
    exact mono (show k + 1 ≤ k + (k + 1) by omega)

/-- The odd alternations are firmly nonexpansive at every input. -/
theorem alternation_odd_firm (p q : Projection H) (m : ℕ) (x : H) :
    ‖wordMap (alternation p q (2 * m + 1)) x‖ ^ 2 ≤
      ⟪x, wordMap (alternation p q (2 * m + 1)) x⟫_ℝ := by
  rw [alternation_succ, wordMap_cons]
  have firm := firm_of_fixed p q (p x) (p.idempotent x) (2 * m)
  have back : p (wordMap (alternation q p (2 * m)) (p x)) =
      wordMap (alternation q p (2 * m)) (p x) := by
    rw [alternation_even]
    cases m with
    | zero => simp only [iterate_zero, id_eq, p.idempotent]
    | succ m => rw [iterate_succ_apply', p.idempotent]
  calc _ ≤ ⟪p x, wordMap (alternation q p (2 * m)) (p x)⟫_ℝ := firm
    _ = ⟪x, wordMap (alternation q p (2 * m)) (p x)⟫_ℝ := by rw [p.symmetric, back]

/-- Every read obeys the constant-one bound for the odd alternations. -/
theorem alternation_odd_read (p q : Projection H) (m : ℕ) (g x : H) :
    |⟪g, wordMap (alternation p q (2 * m + 1)) x - x⟫_ℝ| ≤
      ‖g‖ * Real.sqrt (2 * loss (alternation p q (2 * m + 1)) x) :=
  read_le_of_firm _ g x (alternation_odd_firm p q m x)

end Firm

section Nested

/-- `‖W x - x‖ ^ 2 ≤ 2 * (2 * loss w x)` for every alternation. -/
theorem alternation_displacement (s t : Projection H) (n : ℕ) (x : H) :
    ‖wordMap (alternation s t n) x - x‖ ^ 2 ≤ 2 * (2 * loss (alternation s t n) x) := by
  cases n with
  | zero => simp [alternation, loss]
  | succ k =>
    rw [word_loss, alternation_succ, wordMap_cons]
    have firm := firm_of_fixed s t (s x) (s.idempotent x) k
    set y := s x
    set z := wordMap (alternation t s k) y
    have pyth : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖x - y‖ ^ 2 := s.pythagoras x
    have tri := norm_sub_le_norm_sub_add_norm_sub z y x
    have d1 : ‖z - y‖ ^ 2 ≤ ‖y‖ ^ 2 - ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
      linarith
    have d2 : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    nlinarith [norm_nonneg (z - y), norm_nonneg (y - x), norm_nonneg (z - x),
      sq_nonneg (‖z - y‖ - ‖y - x‖)]

/-- For every word over `p`, `q` and the identity, every read `g` and every input `x`,
`⟪g, W x - x⟫_ℝ ^ 2 ≤ 2 * ‖g‖ ^ 2 * (2 * loss w x)`. -/
theorem nested_read_sq_le_two (p q : Projection H) (w : List (Projection H))
    (members : ∀ r ∈ w, r = p ∨ r = q ∨ ∀ y, r y = y) (g x : H) :
    ⟪g, wordMap w x - x⟫_ℝ ^ 2 ≤ 2 * ‖g‖ ^ 2 * (2 * loss w x) := by
  obtain ⟨n, u, hu, h⟩ := alternation_normal_form p q w members
  rw [(h x).1, (h x).2]
  have disp : ‖wordMap u x - x‖ ^ 2 ≤ 2 * (2 * loss u x) := by
    rcases hu with rfl | rfl
    · exact alternation_displacement p q n x
    · exact alternation_displacement q p n x
  have cs := real_inner_mul_inner_self_le g (wordMap u x - x)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at cs
  nlinarith [mul_le_mul_of_nonneg_left disp (sq_nonneg ‖g‖)]

/-- If `W x - x` lies in `K`, the read may be replaced by its projection onto `K`. -/
theorem nested_read_sq_le_two_of_mem (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (p q : Projection H) (w : List (Projection H))
    (members : ∀ r ∈ w, r = p ∨ r = q ∨ ∀ y, r y = y) (g x : H) (mem : wordMap w x - x ∈ K) :
    ⟪g, wordMap w x - x⟫_ℝ ^ 2 ≤ 2 * ‖K.starProjection g‖ ^ 2 * (2 * loss w x) := by
  have e : ⟪g, wordMap w x - x⟫_ℝ = ⟪K.starProjection g, wordMap w x - x⟫_ℝ := by
    have h0 := K.starProjection_inner_eq_zero g _ mem
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0
  rw [e]
  exact nested_read_sq_le_two p q w members _ x

/-- The displacement of any word is orthogonal to every vector that each of its letters fixes. -/
theorem displacement_orthogonal (w : List (Projection H)) (x z : H)
    (fixed : ∀ r ∈ w, r z = z) : ⟪wordMap w x - x, z⟫_ℝ = 0 := by
  rw [inner_sub_left, wordMap_reverse_inner,
    wordMap_fixes w.reverse z fun r hr => fixed r (List.mem_reverse.mp hr), sub_self]

end Nested

section Supply

/-- The supply of a word for the multiplier `lam`: the sum over its steps of
`‖x - P x‖ ^ 2 - 2 * lam * ⟪g, x - P x⟫_ℝ`. -/
noncomputable def supply (g : H) (lam : ℝ) : List (Projection H) → H → ℝ
  | [], _ => 0
  | p :: w, x => ‖x - p x‖ ^ 2 - 2 * lam * ⟪g, x - p x⟫_ℝ + supply g lam w (p x)

theorem supply_eq (g : H) (lam : ℝ) (w : List (Projection H)) (x : H) :
    supply g lam w x = 2 * loss w x + 2 * lam * ⟪g, wordMap w x - x⟫_ℝ := by
  induction w generalizing x with
  | nil => simp [supply, loss]
  | cons p w ih =>
    simp only [supply, loss, wordMap_cons, ih, inner_sub_right]
    ring

/-- If `-(c * lam ^ 2) ≤ supply g lam w x` for every `lam`, then
`⟪g, W x - x⟫_ℝ ^ 2 ≤ c * (2 * loss w x)`. -/
theorem read_sq_le_of_supply (g : H) (w : List (Projection H)) (x : H) (c : ℝ)
    (lower : ∀ lam, -(c * lam ^ 2) ≤ supply g lam w x) :
    ⟪g, wordMap w x - x⟫_ℝ ^ 2 ≤ c * (2 * loss w x) := by
  set d := ⟪g, wordMap w x - x⟫_ℝ
  set δ := 2 * loss w x
  have hδ : 0 ≤ δ := by have := loss_nonnegative w x; simp only [δ]; linarith
  have key : ∀ lam, 0 ≤ c * lam ^ 2 + 2 * lam * d + δ := fun lam => by
    have := lower lam
    rw [supply_eq] at this
    linarith
  have zeroRead : c ≤ 0 → d = 0 := fun hc => by
    by_contra hd
    have h := key (-(δ + 1) / (2 * d))
    have e : 2 * (-(δ + 1) / (2 * d)) * d = -(δ + 1) := by field_simp
    have hc2 : c * (-(δ + 1) / (2 * d)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)
    linarith
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exfalso
    have d0 := zeroRead hc.le
    set M := (δ + 1) / (-c) + 1 with hM
    have hM1 : 1 ≤ M := by
      have : 0 ≤ (δ + 1) / (-c) := div_nonneg (by linarith) (by linarith)
      linarith
    have hc0 : c ≠ 0 := hc.ne
    have hcM : c * M = -(δ + 1) + c := by
      rw [hM]
      field_simp
    have h := key M
    rw [d0] at h
    nlinarith
  · rw [zeroRead hc.le, hc]
    simp
  · have h := key (-d / c)
    have e : c * (-d / c) ^ 2 + 2 * (-d / c) * d + δ = (c * δ - d ^ 2) / c := by
      field_simp
      ring
    rw [e, le_div_iff₀ hc, zero_mul] at h
    linarith

/-- For `0 ≤ c`: `-(c * lam ^ 2) ≤ supply g lam w x` for every `lam` if and only if
`⟪g, W x - x⟫_ℝ ^ 2 ≤ c * (2 * loss w x)`. -/
theorem supply_iff (g : H) (w : List (Projection H)) (x : H) (c : ℝ) (hc : 0 ≤ c) :
    (∀ lam, -(c * lam ^ 2) ≤ supply g lam w x) ↔
      ⟪g, wordMap w x - x⟫_ℝ ^ 2 ≤ c * (2 * loss w x) := by
  refine ⟨read_sq_le_of_supply g w x c, fun bound lam => ?_⟩
  rw [supply_eq]
  set d := ⟪g, wordMap w x - x⟫_ℝ
  have hδ := loss_nonnegative w x
  rcases hc.lt_or_eq with hc | hc
  · have h : 0 ≤ c * (c * lam ^ 2 + 2 * lam * d + 2 * loss w x) := by
      nlinarith [sq_nonneg (c * lam + d)]
    have hX : 0 ≤ c * lam ^ 2 + 2 * lam * d + 2 * loss w x := by
      by_contra hneg
      have := mul_neg_of_pos_of_neg hc (not_le.mp hneg)
      linarith
    linarith
  · subst hc
    have d0 : d = 0 := by nlinarith [sq_nonneg d]
    rw [d0]
    nlinarith

end Supply

section Storage

variable {N L : Type*}

/-- Some path of edges from `n` reads `w` and ends at an accepting node. -/
def Accepts (edge : N → L → N → Prop) (accept : N → Prop) : N → List L → Prop
  | n, [] => accept n
  | n, l :: w => ∃ n', edge n l n' ∧ Accepts edge accept n' w

/-- A storage certificate for the letters `letter`, the read `g` and the constant `c`. -/
structure StorageCertificate (N L : Type*) (letter : L → Projection H) (g : H) (c : ℝ) where
  /-- The labelled edges. -/
  edge : N → L → N → Prop
  /-- The start node. -/
  start : N
  /-- The accepting nodes. -/
  accept : N → Prop
  /-- The reachable states of each node. -/
  reach : N → H → Prop
  /-- The storage of each node, a function of the state and the multiplier. -/
  storage : N → H → ℝ → ℝ
  reach_edge : ∀ n l n' x, edge n l n' → reach n x → reach n' (letter l x)
  step : ∀ n l n' x lam, edge n l n' → reach n x →
    storage n' (letter l x) lam - storage n x lam ≤
      ‖x - letter l x‖ ^ 2 - 2 * lam * ⟪g, x - letter l x⟫_ℝ
  start_le : ∀ x lam, reach start x → storage start x lam ≤ c * lam ^ 2
  accept_nonneg : ∀ n x lam, accept n → reach n x → 0 ≤ storage n x lam

variable {letter : L → Projection H} {g : H} {c : ℝ}

/-- Along a path to an accepting node, minus the storage at `x` is at most the supply. -/
theorem StorageCertificate.tail (C : StorageCertificate N L letter g c) (lam : ℝ) (w : List L) :
    ∀ (n : N) (x : H), C.reach n x → Accepts C.edge C.accept n w →
      -C.storage n x lam ≤ supply g lam (w.map letter) x := by
  induction w with
  | nil =>
    intro n x hx acc
    have := C.accept_nonneg n x lam acc hx
    simp only [List.map_nil, supply]
    linarith
  | cons l w ih =>
    rintro n x hx ⟨n', he, acc⟩
    have tail := ih n' (letter l x) (C.reach_edge n l n' x he hx) acc
    have st := C.step n l n' x lam he hx
    simp only [List.map_cons, supply]
    linarith

/-- Every word that a path from the start node reads into an accepting node satisfies
`⟪g, W x - x⟫_ℝ ^ 2 ≤ c * (2 * loss w x)` at every reachable state `x` of the start node. -/
theorem StorageCertificate.read_sq_le (C : StorageCertificate N L letter g c) (w : List L)
    (x : H) (hx : C.reach C.start x) (acc : Accepts C.edge C.accept C.start w) :
    ⟪g, wordMap (w.map letter) x - x⟫_ℝ ^ 2 ≤ c * (2 * loss (w.map letter) x) :=
  read_sq_le_of_supply g _ x c fun lam => by
    have h1 := C.tail lam w C.start x hx acc
    have h2 := C.start_le x lam hx
    linarith

end Storage

section PerLetter

private theorem squeeze {A B s c : ℝ} (lower : ∀ lam : ℝ, 0 ≤ A + lam * B + s * lam ^ 2)
    (upper : ∀ lam : ℝ, A + lam * B + s * lam ^ 2 ≤ c * lam ^ 2) : A = 0 ∧ B = 0 := by
  have hA : A = 0 := by
    have h1 := lower 0
    have h2 := upper 0
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at h1 h2
    linarith
  refine ⟨hA, ?_⟩
  set m := |s| + 1 with hm
  have mpos : 0 < m := by positivity
  have h := lower (-B / (2 * m))
  rw [hA] at h
  have e : 0 + -B / (2 * m) * B + s * (-B / (2 * m)) ^ 2 = B ^ 2 * (s - 2 * m) / (4 * m ^ 2) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity), zero_mul] at h
  have hs : s - 2 * m < 0 := by
    have := le_abs_self s
    rw [hm]
    linarith [abs_nonneg s]
  have hB2 : B ^ 2 ≤ 0 := by
    by_contra hpos
    have := mul_neg_of_pos_of_neg (not_le.mp hpos) hs
    linarith
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hB2 (sq_nonneg B))

/-- Storages of the shape `A y + lam * B y + s * lam ^ 2` (constant `s`) on the vectors fixed by
`p` and by `q`, between `0` and `c * lam ^ 2`, cannot satisfy both step inequalities when some `y`
fixed by `p` has `⟪g, y - q y⟫_ℝ ≠ 0`. -/
theorem per_letter_storage_impossible (p q : Projection H) (g : H) (c : ℝ) (Sp Sq : H → ℝ → ℝ)
    (shapeP : ∃ (A B : H → ℝ) (s : ℝ), ∀ y, p y = y → ∀ lam,
      Sp y lam = A y + lam * B y + s * lam ^ 2)
    (shapeQ : ∃ (A B : H → ℝ) (s : ℝ), ∀ y, q y = y → ∀ lam,
      Sq y lam = A y + lam * B y + s * lam ^ 2)
    (upperP : ∀ y, p y = y → ∀ lam, Sp y lam ≤ c * lam ^ 2)
    (upperQ : ∀ y, q y = y → ∀ lam, Sq y lam ≤ c * lam ^ 2)
    (lowerP : ∀ y, p y = y → ∀ lam, 0 ≤ Sp y lam)
    (lowerQ : ∀ y, q y = y → ∀ lam, 0 ≤ Sq y lam)
    (stepPQ : ∀ y, p y = y → ∀ lam,
      Sq (q y) lam - Sp y lam ≤ ‖y - q y‖ ^ 2 - 2 * lam * ⟪g, y - q y⟫_ℝ)
    (stepQP : ∀ z, q z = z → ∀ lam,
      Sp (p z) lam - Sq z lam ≤ ‖z - p z‖ ^ 2 - 2 * lam * ⟪g, z - p z⟫_ℝ)
    (visible : ∃ y, p y = y ∧ ⟪g, y - q y⟫_ℝ ≠ 0) : False := by
  obtain ⟨Ap, Bp, sp, hp⟩ := shapeP
  obtain ⟨Aq, Bq, sq, hq⟩ := shapeQ
  have constP : ∀ y, p y = y → ∀ lam, Sp y lam = sp * lam ^ 2 := fun y hy lam => by
    obtain ⟨hA, hB⟩ := squeeze (fun l => (hp y hy l) ▸ lowerP y hy l)
      (fun l => (hp y hy l) ▸ upperP y hy l)
    rw [hp y hy lam, hA, hB]
    ring
  have constQ : ∀ y, q y = y → ∀ lam, Sq y lam = sq * lam ^ 2 := fun y hy lam => by
    obtain ⟨hA, hB⟩ := squeeze (fun l => (hq y hy l) ▸ lowerQ y hy l)
      (fun l => (hq y hy l) ▸ upperQ y hy l)
    rw [hq y hy lam, hA, hB]
    ring
  have order : sp ≤ sq := by
    have h := stepQP 0 (map_zero q.toLinearMap) 1
    rw [map_zero, constP 0 (map_zero p.toLinearMap), constQ 0 (map_zero q.toLinearMap)] at h
    simpa using h
  obtain ⟨y, hy, hv⟩ := visible
  set r := y - q y with hr
  have rpos : 0 < ‖r‖ ^ 2 := by
    have : r ≠ 0 := fun h0 => hv (by rw [h0, inner_zero_right])
    positivity
  set a := ‖r‖ ^ 2
  set b := ⟪g, r⟫_ℝ
  set u := b / a
  have fix : p (u • y) = u • y := by rw [map_smul, hy]
  have h := stepPQ (u • y) fix 1
  rw [constP _ fix, constQ _ (q.idempotent _), map_smul,
    show u • y - u • q y = u • r by rw [hr, smul_sub], norm_smul, inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs] at h
  have e : u ^ 2 * a - 2 * 1 * (u * b) = -(b ^ 2 / a) := by
    simp only [u]
    field_simp
    ring
  have hb : 0 < b ^ 2 / a := div_pos (by positivity) rpos
  nlinarith

variable {N L : Type*} {letter : L → Projection H} {g : H} {c : ℝ}

/-- No storage certificate has two accepting nodes `np`, `nq` reached from the start node by
letters `lp`, `lq`, with edges `np` to `nq` by `lq` and `nq` to `np` by `lp`, every state reachable
at the start node, and storages at `np`, `nq` of the shape of `per_letter_storage_impossible`,
when some `y` fixed by `letter lp` has `⟪g, y - letter lq y⟫_ℝ ≠ 0`. -/
theorem StorageCertificate.per_letter_impossible (C : StorageCertificate N L letter g c)
    (lp lq : L) (np nq : N) (hstart : ∀ x, C.reach C.start x) (e1 : C.edge C.start lp np)
    (e2 : C.edge C.start lq nq) (e3 : C.edge np lq nq) (e4 : C.edge nq lp np) (a1 : C.accept np)
    (a2 : C.accept nq)
    (shapeP : ∃ (A B : H → ℝ) (s : ℝ), ∀ y, letter lp y = y → ∀ lam,
      C.storage np y lam = A y + lam * B y + s * lam ^ 2)
    (shapeQ : ∃ (A B : H → ℝ) (s : ℝ), ∀ y, letter lq y = y → ∀ lam,
      C.storage nq y lam = A y + lam * B y + s * lam ^ 2)
    (visible : ∃ y, letter lp y = y ∧ ⟪g, y - letter lq y⟫_ℝ ≠ 0) : False := by
  have reachP : ∀ y, letter lp y = y → C.reach np y := fun y hy => by
    simpa [hy] using C.reach_edge C.start lp np y e1 (hstart y)
  have reachQ : ∀ y, letter lq y = y → C.reach nq y := fun y hy => by
    simpa [hy] using C.reach_edge C.start lq nq y e2 (hstart y)
  have upper : ∀ (l : L) (n : N), C.edge C.start l n → ∀ y, letter l y = y → ∀ lam,
      C.storage n y lam ≤ c * lam ^ 2 := fun l n e y hy lam => by
    have st := C.step C.start l n y lam e (hstart y)
    have le := C.start_le y lam (hstart y)
    rw [hy, sub_self, norm_zero, inner_zero_right] at st
    linarith
  refine per_letter_storage_impossible (letter lp) (letter lq) g c (C.storage np) (C.storage nq)
    shapeP shapeQ (upper lp np e1) (upper lq nq e2)
    (fun y hy lam => C.accept_nonneg np y lam a1 (reachP y hy))
    (fun y hy lam => C.accept_nonneg nq y lam a2 (reachQ y hy))
    (fun y hy lam => C.step np lq nq y lam e3 (reachP y hy))
    (fun z hz lam => C.step nq lp np z lam e4 (reachQ z hz)) visible

end PerLetter

end Max.RemeshingProjectionNested

/-- info: 'Max.RemeshingProjectionNested.alternation_normal_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionNested.alternation_normal_form

/-- info: 'Max.RemeshingProjectionNested.nested_read_sq_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionNested.nested_read_sq_le_two

/-- info: 'Max.RemeshingProjectionNested.StorageCertificate.read_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionNested.StorageCertificate.read_sq_le

/-- info: 'Max.RemeshingProjectionNested.per_letter_storage_impossible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionNested.per_letter_storage_impossible

/-- info: 'Max.RemeshingProjectionNested.StorageCertificate.per_letter_impossible' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionNested.StorageCertificate.per_letter_impossible
