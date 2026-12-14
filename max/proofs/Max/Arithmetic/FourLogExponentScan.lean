import Max.Arithmetic.FourLogProducer

/-!. Bounded signed exponent search with a single incumbent. -/

namespace Max.Arithmetic.FourLogExponentScan

open FourLogProducer

set_option autoImplicit false

def Eligible (E : ℕ) (x y : ℤ) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ max x.natAbs y.natAbs ≤ E ∧ Int.gcd x y = 1

-- The indices below 2E encode exactly the nonzero integers in [-E,E].
private def signed (E i : ℕ) : ℤ :=
  if i < E then (i : ℤ) - E else (i : ℤ) - E + 1

private def insert (h : Fin 4 → ℕ) (t : Terms) : Option Terms → Option Terms
  | none => some t
  | some b => if t.product h < b.product h then some t else some b

private def visit (h : Fin 4 → ℕ) (build : ℤ → ℤ → Option Terms) (x y : ℤ)
    (best : Option Terms) : Option Terms :=
  if Int.gcd x y = 1 then
    match build x y with
    | none => best
    | some t => insert h t best
  else best

private def loop (f : ℕ → Option Terms → Option Terms) : ℕ → Option Terms → Option Terms
  | 0, best => best
  | n + 1, best => loop f n (f n best)

/-- Two tail-recursive loops visit 4E² nonzero pairs. Only coprime pairs
reach the builder. Ties keep the lexicographically largest pair. -/
def scanSome (h : Fin 4 → ℕ) (build : ℤ → ℤ → Option Terms) (E : ℕ) : Option Terms :=
  loop (fun i => loop (fun j => visit h build (signed E i) (signed E j)) (2 * E)) (2 * E) none

def scan (h : Fin 4 → ℕ) (build : ℤ → ℤ → Terms) (E : ℕ) : Option Terms :=
  scanSome h (fun x y => some (build x y)) E

-- A scan returns an actual candidate and beats every candidate, including
-- the incoming incumbent if present. The same invariant works for a row.
private structure Search (h : Fin 4 → ℕ) (f : Option Terms → Option Terms)
    (P : Terms → Prop) : Prop where
  source : ∀ {b t}, f b = some t → b = some t ∨ P t
  minimum : ∀ {b t}, b = some t ∨ P t → ∃ w, f b = some w ∧ w.product h ≤ t.product h

private lemma insert_spec (h : Fin 4 → ℕ) (t : Terms) :
    Search h (insert h t) (fun w => w = t) := by
  constructor
  · intro b w hw
    cases b with
    | none => exact .inr (Option.some.inj hw).symm
    | some b =>
      simp only [insert] at hw
      split at hw
      · exact .inr (Option.some.inj hw).symm
      · exact .inl hw
  · intro b w hw
    rcases hw with rfl | rfl
    · simp only [insert]
      split
      · exact ⟨_, rfl, le_of_lt (by assumption)⟩
      · exact ⟨_, rfl, le_rfl⟩
    · cases b with
      | none => exact ⟨_, rfl, le_rfl⟩
      | some b =>
        simp only [insert]
        split
        · exact ⟨_, rfl, le_rfl⟩
        · exact ⟨_, rfl, le_of_not_gt (by assumption)⟩

private lemma visit_spec (h : Fin 4 → ℕ) (build : ℤ → ℤ → Option Terms) (x y : ℤ) :
    Search h (visit h build x y) (fun t => Int.gcd x y = 1 ∧ build x y = some t) := by
  by_cases accept : Int.gcd x y = 1 ∧ (build x y).isSome
  · obtain ⟨hg, hs⟩ := accept
    obtain ⟨t, he⟩ := Option.isSome_iff_exists.mp hs
    rw [show visit h build x y = insert h t by funext b; simp [visit, hg, he]]
    simpa only [hg, he, Option.some.injEq, true_and, eq_comm] using insert_spec h t
  · have skip (b) : visit h build x y b = b := by
      unfold visit
      split
      · cases hb : build x y with
        | none => rfl
        | some t => exact absurd ⟨by assumption, by simp [hb]⟩ accept
      · rfl
    constructor
    · intro b t ht
      exact .inl ((skip b).symm.trans ht)
    · intro b t ht
      rcases ht with he | ⟨hg, he⟩
      · exact ⟨t, (skip b).trans he, le_rfl⟩
      · exact absurd ⟨hg, by simp [he]⟩ accept

private lemma loop_spec {h : Fin 4 → ℕ} {f : ℕ → Option Terms → Option Terms}
    {P : ℕ → Terms → Prop} (hf : ∀ i, Search h (f i) (P i)) (n : ℕ) :
    Search h (loop f n) (fun t => ∃ i < n, P i t) := by
  induction n with
  | zero =>
    constructor
    · exact fun he => .inl he
    · intro b t ht
      exact ⟨t, by simpa [loop] using ht, le_rfl⟩
  | succ n ih =>
    constructor
    · intro b t ht
      rcases ih.source (b := f n b) ht with his | ⟨i, hi, hp⟩
      · rcases (hf n).source his with hb | hp
        · exact .inl hb
        · exact .inr ⟨n, Nat.lt_succ_self n, hp⟩
      · exact .inr ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · intro b t ht
      have step (hit : b = some t ∨ P n t) :
          ∃ w, loop f (n + 1) b = some w ∧ w.product h ≤ t.product h := by
        obtain ⟨u, he, hu⟩ := (hf n).minimum hit
        obtain ⟨w, hw, hle⟩ := ih.minimum (.inl he)
        exact ⟨w, hw, hle.trans hu⟩
      rcases ht with hb | ⟨i, hi, hp⟩
      · exact step (.inl hb)
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hl
      · exact step (.inr hp)
      exact ih.minimum (b := f n b) (.inr ⟨i, hl, hp⟩)

private lemma signed_range {E i : ℕ} (hi : i < 2 * E) :
    signed E i ≠ 0 ∧ (signed E i).natAbs ≤ E := by
  unfold signed
  split <;> omega

private lemma signed_complete {E : ℕ} {x : ℤ} (hx : x ≠ 0) (hb : x.natAbs ≤ E) :
    ∃ i < 2 * E, signed E i = x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · refine ⟨E - x.natAbs, by omega, ?_⟩
    unfold signed
    split <;> omega
  · refine ⟨E + x.natAbs - 1, by omega, ?_⟩
    unfold signed
    split <;> omega

/-- Builders may exclude entire exponent pairs, for example if every
basis in the family overflows a checked operation. -/
theorem scanSome_spec (h : Fin 4 → ℕ) (build : ℤ → ℤ → Option Terms) (E : ℕ) :
    match scanSome h build E with
    | none => ∀ x y, Eligible E x y → build x y = none
    | some t => (∃ x y, Eligible E x y ∧ build x y = some t) ∧
        ∀ x y, Eligible E x y → ∀ u, build x y = some u → t.product h ≤ u.product h := by
  have hs := loop_spec (fun i => loop_spec
    (fun j => visit_spec h build (signed E i) (signed E j)) (2 * E)) (2 * E)
  have covers (x y : ℤ) (he : Eligible E x y) (t : Terms) (ht : build x y = some t) :
      ∃ w, scanSome h build E = some w ∧ w.product h ≤ t.product h := by
    obtain ⟨hx, hy, hb, hg⟩ := he
    obtain ⟨i, hi, hix⟩ := signed_complete hx (max_le_iff.mp hb).1
    obtain ⟨j, hj, hjy⟩ := signed_complete hy (max_le_iff.mp hb).2
    exact hs.minimum (b := none) (.inr ⟨i, hi, j, hj, by rw [hix, hjy]; exact hg,
      by rw [hix, hjy]; exact ht⟩)
  cases he : scanSome h build E with
  | none =>
    intro x y hxy
    cases hb : build x y with
    | none => rfl
    | some t =>
      obtain ⟨_, hw, _⟩ := covers x y hxy t hb
      rw [he] at hw
      contradiction
  | some t =>
    constructor
    · rcases hs.source (b := none) he with hnone | ⟨i, hi, j, hj, hg, ht⟩
      · contradiction
      obtain ⟨hx, hu⟩ := signed_range hi
      obtain ⟨hy, hv⟩ := signed_range hj
      exact ⟨_, _, ⟨hx, hy, max_le hu hv, hg⟩, ht⟩
    · intro x y hxy u hu
      obtain ⟨w, hw, hwle⟩ := covers x y hxy u hu
      rw [he] at hw
      rwa [Option.some.inj hw]

/-- The output minimizes product over precisely the eligible pairs.
The builder need not be injective or preserve its input coordinates. -/
theorem scan_spec (h : Fin 4 → ℕ) (build : ℤ → ℤ → Terms) (E : ℕ) :
    match scan h build E with
    | none => ∀ x y, ¬ Eligible E x y
    | some t => (∃ x y, Eligible E x y ∧ t = build x y) ∧
        ∀ x y, Eligible E x y → t.product h ≤ (build x y).product h := by
  have hs := scanSome_spec h (fun x y => some (build x y)) E
  unfold scan
  cases he : scanSome h (fun x y => some (build x y)) E with
  | none =>
    rw [he] at hs
    intro x y hxy
    have absurd := hs x y hxy
    contradiction
  | some t =>
    rw [he] at hs
    obtain ⟨⟨x, y, hxy, eq⟩, hmin⟩ := hs
    exact ⟨⟨x, y, hxy, (Option.some.inj eq).symm⟩, fun a b hab => hmin a b hab _ rfl⟩

theorem scan_eq_none_iff (h : Fin 4 → ℕ) (build : ℤ → ℤ → Terms) (E : ℕ) :
    scan h build E = none ↔ E = 0 := by
  constructor
  · intro he
    have hs := scan_spec h build E
    rw [he] at hs
    by_contra hn
    exact hs 1 1 ⟨one_ne_zero, one_ne_zero, by simp; omega, by decide⟩
  · rintro rfl
    rfl

-- Ineligible pairs would have product zero. The unique valid minimum
-- lies on the negative boundary, at the end of the outer loop.
#guard
  let build := fun (x y : ℤ) =>
    let a := if x = 0 ∨ y = 0 ∨ Int.gcd x y ≠ 1 then 0
      else ![x + 127, y - 126, 1, 0]
    (⟨a, ![0, 0, 0, 1], x, y⟩ : Terms)
  let h : Fin 4 → ℕ := fun _ => 1
  match scan h build 127 with
  | none => false
  | some t => t.x == -127 && t.y == 126 && t.product h == 1

-- Zero cap, unit cap and a tie with an inadmissible first pair.
#guard
  let build := fun x y => (⟨0, 0, x, y⟩ : Terms)
  let h : Fin 4 → ℕ := fun _ => 0
  (scan h build 0).isNone &&
    (scan h build 1).any (fun t => t.x == 1 && t.y == 1) &&
    (scan h build 8).any (fun t => t.x == 8 && t.y == 7)

-- An empty row must preserve a previous incumbent. All rows can be empty.
#guard
  let h : Fin 4 → ℕ := fun _ => 1
  let build := fun x y => if x = 2 ∧ y = -1 then some (⟨0, 0, x, y⟩ : Terms) else none
  (scanSome h build 1).isNone && (scanSome h build 3).any (fun t => t.x == 2 && t.y == -1)

end Max.Arithmetic.FourLogExponentScan
