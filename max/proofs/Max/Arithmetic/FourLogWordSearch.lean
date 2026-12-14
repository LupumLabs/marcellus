import Max.Arithmetic.FourLogInterior

/-! Minimum product under the exact signed and unsigned word bounds of
the six-minor verifier. Input relation and budget are already encoded. -/

namespace Max.Arithmetic.FourLogSeed

open FourLogProjection FourLogProducer FourLogReplay FourLogExponentScan

set_option autoImplicit false

def WordFits (p q c : Vector4) (h : Fin 4 → ℕ) (E : ℕ) (t : Terms) : Prop :=
  Fits p q c E t ∧ Ready h t

structure WordOptimum (p q c : Vector4) (h : Fin 4 → ℕ) (E : ℕ) (t : Terms) : Prop where
  fits : WordFits p q c h E t
  minimum : ∀ u, WordFits p q c h E u → t.product h ≤ u.product h

def WordFeasible (p q c : Vector4) (h : Fin 4 → ℕ) (E J : ℕ) : Prop :=
  ∃ t, WordFits p q c h E t ∧ t.product h ≤ J

variable {p q c : Vector4} (s : Seed p q c) (h : Fin 4 → ℕ)

open FourLogPinned FourLogWordCuts

/-- In the positive, word-sized regime every admissible shift is dominated
by one of the 17 coordinate candidates, even if the ready set has holes. -/
theorem Seed.short_covers {E : ℕ} {x y : ℤ} (he : Eligible E x y) (hh : ∀ i, 0 < h i) :
    let f := (s.family x y).orient
    ∀ k, Ready h (f.eval k) → (f.eval k).product h < 2 ^ 128 →
      ∃ j ∈ shifts f.a f.b f.u f.v, Ready h (f.eval j) ∧
        (f.eval j).product h ≤ (f.eval k).product h := by
  intro f k hk cap
  let P := fun j => (f.eval j).product h
  let R := fun j => Ready h (f.eval j)
  obtain ⟨a, ha, hmin⟩ := (measure P).wf.has_min {j | R j} ⟨k, hk⟩
  obtain ⟨m, ⟨hm, eq⟩, near⟩ := (measure Int.natAbs).wf.has_min
    {j | R j ∧ P j = P a} ⟨a, ha, rfl⟩
  have low (j) (hj : R j) : P m ≤ P j := eq.le.trans (le_of_not_gt (hmin j hj))
  have close (j) (hj : R j) (le : P j ≤ P m) : m.natAbs ≤ j.natAbs :=
    le_of_not_gt (near j ⟨hj, (le.antisymm (low j hj)).trans eq⟩)
  refine ⟨m, ?_, hm, low k hk⟩
  by_contra out
  have nz : m ≠ 0 := fun hz => out (hz ▸ List.mem_cons_self)
  rcases s.interior (k := m) he hh out hm ((low k hk).trans_lt cap) with
    ⟨hr, lt⟩ | ⟨hr, lt⟩ | ⟨hl, le, hr, ge⟩
  · exact lt.not_ge (low _ hr)
  · exact lt.not_ge (low _ hr)
  · have := close _ hl le
    have := close _ hr ge
    omega

/-- Compute the choice of pool once, before the exponent scan. -/
def Seed.budgetPair (J : ℕ) : ℤ → ℤ → Option Terms :=
  let short := decide (J < 2 ^ 128 ∧ ∀ i, 0 < h i)
  fun x y => (s.family x y).orient.bestOn h short

private theorem Seed.budgetPair_spec {E J : ℕ} {x y : ℤ} (he : Eligible E x y) :
    let f := (s.family x y).orient
    match s.budgetPair h J x y with
    | none => ∀ k, Ready h (f.eval k) → ¬ (f.eval k).product h ≤ J
    | some t => WordFits p q c h E t ∧
        ∀ k, Ready h (f.eval k) → (f.eval k).product h ≤ J → t.product h ≤ (f.eval k).product h := by
  intro f
  let short := decide (J < 2 ^ 128 ∧ ∀ i, 0 < h i)
  have fixed : Fixed f := Family.fixed_orient (family_fixed s x y)
  have spec := Family.bestOn_spec (h := h) (short := short) fixed
    (fun k => (f.eval k).product h ≤ J) (by
      intro k hr hj
      unfold Family.pool
      split
      · rename_i hs
        obtain ⟨bound, hh⟩ := of_decide_eq_true hs
        exact s.short_covers h he hh k hr (hj.trans_lt bound)
      · exact Family.covers fixed hr)
  cases hw : s.budgetPair h J x y with
  | none =>
    change f.bestOn h short = none at hw
    rw [hw] at spec
    exact spec
  | some t =>
    change f.bestOn h short = some t at hw
    rw [hw] at spec
    obtain ⟨⟨k, rfl, hr⟩, le⟩ := spec
    exact ⟨⟨Family.fits_orient (s.family_spec he k), hr⟩, le⟩

private theorem Seed.budgetPair_covers {E J : ℕ} {t : Terms}
    (ht : WordFits p q c h E t) (hj : t.product h ≤ J) :
    ∃ x y w, Eligible E x y ∧ s.budgetPair h J x y = some w ∧ w.product h ≤ t.product h := by
  obtain ⟨x, y, k, he, eq⟩ := s.realizes ht.1.1 ht.1.2
  obtain ⟨hs, hp⟩ := Family.orient_covers (family_fixed s x y) ht.2 eq
  have spec := s.budgetPair_spec h (J := J) he
  cases hw : s.budgetPair h J x y with
  | none => rw [hw] at spec; exact absurd (hp.le.trans hj) (spec k hs)
  | some w =>
    rw [hw] at spec
    exact ⟨x, y, w, he, hw, (spec.2 k hs (hp.le.trans hj)).trans_eq hp⟩

theorem Seed.wordScan_spec (E J : ℕ) :
    match scanSome h (s.budgetPair h J) E with
    | none => ¬ WordFeasible p q c h E J
    | some t => WordFits p q c h E t ∧
        ∀ u, WordFits p q c h E u → u.product h ≤ J → t.product h ≤ u.product h := by
  have spec := scanSome_spec h (s.budgetPair h J) E
  cases eq : scanSome h (s.budgetPair h J) E with
  | none =>
    rw [eq] at spec
    rintro ⟨t, ht, hj⟩
    obtain ⟨x, y, w, he, hw, _⟩ := s.budgetPair_covers h ht hj
    rw [spec x y he] at hw
    contradiction
  | some t =>
    rw [eq] at spec
    obtain ⟨⟨x, y, he, hw⟩, hmin⟩ := spec
    have ok := s.budgetPair_spec h (J := J) he
    rw [hw] at ok
    refine ⟨ok.1, ?_⟩
    intro u hu hj
    obtain ⟨a, b, w, hab, hbuild, hle⟩ := s.budgetPair_covers h hu hj
    exact (hmin a b hab w hbuild).trans hle

/-- Try the global minimum in a representable order first. A failed
word check only disqualifies that witness. -/
def Seed.preferred : Terms :=
  let t := s.minimum h
  if Ordered t then t else t.swap

private theorem Seed.preferred_spec :
    Candidate p q c (s.preferred h) ∧
    ∀ t, Candidate p q c t → (s.preferred h).product h ≤ t.product h := by
  obtain ⟨ht, hmin⟩ := s.minimum_spec h
  unfold preferred
  dsimp only
  split
  · exact ⟨ht, hmin⟩
  · have ok : Fits p q c (max (s.minimum h).x.natAbs (s.minimum h).y.natAbs)
        (s.minimum h) := ⟨ht, le_rfl⟩
    rw [swap_product]
    exact ⟨ok.swap.1, hmin⟩

/-- The scan budget counts signed pairs before removing noncoprime ones.
Each eligible pair needs at most 17 distinct shifts for positive weights
and a word-sized product cap, or at most 129 in general. -/
def Seed.searchWords (E J pairLimit : ℕ) : Outcome :=
  if E = 0 then .infeasible
  else
    let t := s.preferred h
    if J < t.product h then .infeasible
    else if max t.x.natAbs t.y.natAbs ≤ E ∧ Ready h t then .found t
    else if 4 * E ^ 2 ≤ pairLimit then
      match scanSome h (s.budgetPair h J) E with
      | none => .infeasible
      | some u => if u.product h ≤ J then .found u else .infeasible
    else .limit

theorem Seed.searchWords_spec (E J pairLimit : ℕ) :
    match s.searchWords h E J pairLimit with
    | .found t => WordOptimum p q c h E t ∧ t.product h ≤ J
    | .infeasible => ¬ WordFeasible p q c h E J
    | .limit => pairLimit < 4 * E ^ 2 ∧ ¬ WordFits p q c h E (s.preferred h) := by
  unfold searchWords
  by_cases hz : E = 0
  · rw [if_pos hz]
    rintro ⟨t, ⟨⟨ht, hb⟩, _⟩, _⟩
    have hx := ht.first
    omega
  rw [if_neg hz]
  dsimp only
  obtain ⟨ht, hmin⟩ := s.preferred_spec h
  by_cases over : J < (s.preferred h).product h
  · rw [if_pos over]
    rintro ⟨t, ⟨⟨hc, _⟩, _⟩, hj⟩
    exact over.not_ge ((hmin t hc).trans hj)
  rw [if_neg over]
  by_cases fast : max (s.preferred h).x.natAbs (s.preferred h).y.natAbs ≤ E ∧ Ready h (s.preferred h)
  · rw [if_pos fast]
    exact ⟨⟨⟨⟨ht, fast.1⟩, fast.2⟩, fun u hu => hmin u hu.1.1⟩, le_of_not_gt over⟩
  rw [if_neg fast]
  by_cases enough : 4 * E ^ 2 ≤ pairLimit
  · rw [if_pos enough]
    have spec := s.wordScan_spec h E J
    cases hs : scanSome h (s.budgetPair h J) E with
    | none =>
      rw [hs] at spec
      exact spec
    | some t =>
      rw [hs] at spec
      dsimp only
      by_cases budget : t.product h ≤ J
      · rw [if_pos budget]
        refine ⟨⟨spec.1, ?_⟩, budget⟩
        intro u hu
        rcases le_total (u.product h) J with hj | hj
        · exact spec.2 u hu hj
        · exact budget.trans hj
      · rw [if_neg budget]
        rintro ⟨u, hu, hj⟩
        exact budget ((spec.2 u hu hj).trans hj)
  · rw [if_neg enough]
    exact ⟨lt_of_not_ge enough, fun hw => fast ⟨hw.1.2, hw.2⟩⟩

theorem Seed.searchWords_iff {E J pairLimit : ℕ} (enough : 4 * E ^ 2 ≤ pairLimit) :
    (∃ t, s.searchWords h E J pairLimit = .found t) ↔ WordFeasible p q c h E J := by
  have spec := s.searchWords_spec h E J pairLimit
  cases eq : s.searchWords h E J pairLimit with
  | found t =>
    rw [eq] at spec
    exact iff_of_true ⟨t, rfl⟩ ⟨t, spec.1.fits, spec.2⟩
  | infeasible =>
    rw [eq] at spec
    exact iff_of_false (by simp) spec
  | limit =>
    rw [eq] at spec
    exact absurd enough spec.1.not_ge

-- The exponent cap can be enormous without forcing a scan.
#guard
  let n : ℕ := 10 ^ 31
  let p : Vector4 := ![2, 0, 0, 0]
  let q : Vector4 := ![1, 3, 0, 0]
  let h := fun _ : Fin 4 => 1
  match prepare p q ![1, n, 0, 0] with
  | .error _ => false
  | .ok seed =>
    match seed.searchWords h n 1 0, seed.searchWords h 1 n 3, seed.searchWords h 1 n 4 with
    | .found a, .limit, .found b => a.product h == 1 && b.product h == n
    | _, _, _ => false

end Max.Arithmetic.FourLogSeed
