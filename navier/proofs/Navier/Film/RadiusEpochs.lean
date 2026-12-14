import Navier.Film.CoalescenceOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Zify
import Mathlib.Order.Interval.Set.OrdConnectedComponent
import Mathlib.SetTheory.Cardinal.NatCard

/-!
Quadratic construction for the unbounded ordered graph scan. Controller
`q j` and chain vertex `c l` use zero-based indices.
The order of the pass is fixed for all radii. The abstract band
theorem gives the surviving anchors in each epoch. The planar realization proves
the global map, its real and integer component counts, and the absence of an
affine upper bound in the allowance.
-/

namespace Navier.Film.RadiusEpochs

open CoalescenceOrder

set_option autoImplicit false

inductive Site
  | p | q (j : Nat) | c (l : Nat) | d
  deriving DecidableEq, Repr

/-- Consecutive labels of one kind, in increasing order. -/
def block (label : Nat → Site) (start count : Nat) : List Site :=
  (List.range' start count).map label

def order (a m : Nat) : List Site := .p :: (block .q 0 a ++ block .c 0 m ++ [.d])

private theorem block_cons (label : Nat → Site) (start count : Nat) :
    block label start (count + 1) = label start :: block label (start + 1) count := by
  simp [block, List.range'_succ]

private theorem filter_block_all (label : Nat → Site) (start count : Nat) (keep : Site → Bool)
    (all : ∀ i, start ≤ i → i < start + count → keep (label i) = true) :
    (block label start count).filter keep = block label start count := by
  induction count generalizing start with
  | zero => simp [block]
  | succ count ih =>
    rw [block_cons, List.filter_cons_of_pos (all start (by omega) (by omega))]
    rw [ih (start + 1) (fun i hi h => all i (by omega) (by omega))]

private theorem filter_block_none (label : Nat → Site) (start count : Nat) (keep : Site → Bool)
    (none : ∀ i, start ≤ i → i < start + count → keep (label i) = false) :
    (block label start count).filter keep = [] := by
  induction count generalizing start with
  | zero => simp [block]
  | succ count ih =>
    rw [block_cons, List.filter_cons_of_neg (by simp [none start (by omega) (by omega)])]
    exact ih (start + 1) (fun i hi h => none i (by omega) (by omega))

private theorem filter_block_cut (label : Nat → Site) (count cut : Nat) (hc : cut ≤ count)
    (keep : Site → Bool) (eq : ∀ i, i < count → (keep (label i) = true ↔ cut ≤ i)) :
    (block label 0 count).filter keep = block label cut (count - cut) := by
  have split : block label 0 count = block label 0 cut ++ block label cut (count - cut) := by
    simpa [block, Nat.add_sub_of_le hc] using
      congrArg (List.map label) (List.range'_append (step := 1) (s := 0) (m := cut) (n := count - cut)).symm
  rw [split, List.filter_append, filter_block_none, filter_block_all, List.nil_append]
  · intro i lo hi
    exact (eq i (by omega)).2 lo
  · intro i lo hi
    exact Bool.eq_false_iff.mpr (fun h => by have := (eq i (by omega)).1 h; omega)

private abbrev remaining (near : Site → Site → Bool) (x : Site) := fun v => !(near x v)

private theorem anchors_cons (near : Site → Site → Bool) (x : Site) (xs : List Site) :
    anchors (scan near (x :: xs)) = x :: anchors (scan near (xs.filter (remaining near x))) := by
  rw [scan]
  rfl

private theorem anchors_nil (near : Site → Site → Bool) :
    anchors (scan near []) = [] := by rw [scan]; rfl

private theorem anchors_single (near : Site → Site → Bool) (x : Site) :
    anchors (scan near [x]) = [x] := by rw [anchors_cons, List.filter_nil, anchors_nil]

/-- These are the nondecisive forward contacts in the band. Only the fixed
order's forward edges are queried by the pass. -/
structure BandContacts (near : Site → Site → Bool) (a m : Nat) : Prop where
  pc : ∀ l < m, near .p (.c l) = false
  pd : near .p .d = false
  qq : ∀ i h, i < h → h < a → near (.q i) (.q h) = true
  qd : ∀ i < a, near (.q i) .d = false
  cc : ∀ i h, i < h → h < m → near (.c i) (.c h) = true
  cd : ∀ l < m, near (.c l) .d = decide (l % 2 = 0)

/-- Exact final anchors when `P` reaches the first `j` controllers and the
surviving controller reaches the first `u` chain vertices. -/
theorem epoch_anchors {near : Site → Site → Bool} {a m j u : Nat}
    (fixed : BandContacts near a m) (hj : j < a) (hu : u ≤ m)
    (pq : ∀ i < a, near .p (.q i) = decide (i < j))
    (qc : ∀ l < m, near (.q j) (.c l) = decide (l < u)) :
    anchors (scan near (order a m)) =
      .p :: .q j :: (if u < m then .c u :: (if u % 2 = 0 then [] else [.d]) else [.d]) := by
  have qp := filter_block_cut .q a j (by omega) (remaining near .p)
    (fun i hi => by simp [remaining, pq i hi])
  have cp := filter_block_all .c 0 m (remaining near .p)
    (fun i _ hi => by simpa [remaining] using fixed.pc i (by omega))
  have qq := filter_block_none .q (j + 1) (a - (j + 1)) (remaining near (.q j))
    (fun i lo hi => by simp [remaining, fixed.qq j i (by omega) (by omega)])
  have cq := filter_block_cut .c m u hu (remaining near (.q j))
    (fun i hi => by simp [remaining, qc i hi])
  have qsplit : block .q j (a - j) = .q j :: block .q (j + 1) (a - (j + 1)) := by
    convert block_cons .q j (a - (j + 1)) using 2
    omega
  rw [order, anchors_cons]
  simp only [List.filter_append, qp, cp, List.filter_cons, List.filter_nil,
    remaining, fixed.pd, Bool.not_false, ↓reduceIte, qsplit, List.cons_append]
  rw [anchors_cons]
  simp only [List.filter_append, qq, cq, List.nil_append, List.filter_cons, List.filter_nil,
    remaining, fixed.qd j hj, Bool.not_false, ↓reduceIte]
  by_cases last : u < m
  · have csplit : block .c u (m - u) = .c u :: block .c (u + 1) (m - (u + 1)) := by
      convert block_cons .c u (m - (u + 1)) using 2
      omega
    have cc := filter_block_none .c (u + 1) (m - (u + 1)) (remaining near (.c u))
      (fun i lo hi => by simp [remaining, fixed.cc u i (by omega) (by omega)])
    rw [if_pos last, csplit, List.cons_append, anchors_cons, List.filter_append, cc, List.nil_append]
    by_cases parity : u % 2 = 0 <;>
      simp [remaining, fixed.cd u last, parity, anchors_nil, anchors_single]
  · have eq : u = m := by omega
    simp [eq, block, anchors_single]

/-- Every input is either a completed merge or a final anchor. -/
theorem merges_add_anchors {V : Type*} (near : V → V → Bool) (xs : List V) :
    (scan near xs).merges + (anchors (scan near xs)).length = xs.length := by
  cases xs with
  | nil => simp [scan, anchors]
  | cons x xs =>
    have ih := merges_add_anchors near (xs.filter (fun v => !(near x v)))
    have sum := (List.filter_append_perm (near x) xs).length_eq
    rw [List.length_append] at sum
    rw [scan]
    simp only [anchors, List.map_cons, List.length_cons] at *
    omega
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem block_vertex {label : Nat → Site} {n : Nat} {x : Site} (hx : x ∈ block label 0 n) :
    ∃ i < n, x = label i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨h, hh, eq⟩ := List.mem_range'.mp hi
  exact ⟨h, hh, by simp_all⟩

private theorem anchors_append (near : Site → Site → Bool) (xs ys : List Site)
    (apart : ∀ x ∈ xs, ∀ y ∈ ys, near x y = false) :
    anchors (scan near (xs ++ ys)) = anchors (scan near xs) ++ anchors (scan near ys) := by
  cases xs with
  | nil => simp [anchors_nil]
  | cons x xs =>
    have keep : ys.filter (remaining near x) = ys :=
      List.filter_eq_self.mpr (fun y hy => by simp [remaining, apart x List.mem_cons_self y hy])
    rw [List.cons_append, anchors_cons, anchors_cons, List.filter_append, keep, List.cons_append]
    exact congrArg (List.cons x) (anchors_append near (xs.filter (remaining near x)) ys
      (fun z hz => apart z (List.mem_cons_of_mem _ (List.mem_filter.mp hz).1)))
termination_by xs.length
decreasing_by
  subst_vars
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem block_nonempty (near : Site → Site → Bool) (label : Nat → Site)
    {n : Nat} (hn : 0 < n) : 1 ≤ (anchors (scan near (block label 0 n))).length := by
  cases n with
  | zero => omega
  | succ n => simp [block_cons, anchors_cons]

private theorem clique_first (near : Site → Site → Bool) (label : Nat → Site)
    {n : Nat} (hn : 0 < n) (clique : ∀ i < n, near (label 0) (label i) = true) (tail : List Site) :
    anchors (scan near (block label 0 n ++ tail)) =
      label 0 :: anchors (scan near (tail.filter (remaining near (label 0)))) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [block_cons, List.cons_append, anchors_cons, List.filter_append, filter_block_none, List.nil_append]
    intro i _ hi
    simp [remaining, clique i (by omega)]

private theorem clique_tail_bound (near : Site → Site → Bool) (xs ys : List Site)
    (clique : ∀ x ∈ xs, ∀ y ∈ xs, near x y = true) :
    (anchors (scan near (xs ++ ys))).length ≤ 1 + ys.length := by
  cases xs with
  | nil =>
    simp only [List.nil_append]
    have := merges_add_anchors near ys
    omega
  | cons x xs =>
    have empty : xs.filter (remaining near x) = [] := List.filter_eq_nil_iff.mpr
      (fun y hy => by simp [remaining, clique x List.mem_cons_self y (List.mem_cons_of_mem _ hy)])
    rw [List.cons_append, anchors_cons, List.filter_append, empty, List.nil_append, List.length_cons]
    have := merges_add_anchors near (ys.filter (remaining near x))
    have := List.length_filter_le (remaining near x) ys
    omega

section Thresholds

variable {R : Type*} [LinearOrder R]

/-- `A j` starts epoch `j`. `B j l` deletes its chain vertex `c l`
at equality. All geometry assumptions concern input distances, before the scan. -/
structure ThresholdBand (a m : Nat) (A : Nat → R) (B : Nat → Nat → R)
    (near : R → Site → Site → Bool) : Prop where
  epochs : ∀ i j, i < j → j ≤ a → A i < A j
  chain : ∀ j < a, ∀ i l, i < l → l < m → B j i < B j l
  interior : ∀ j < a, ∀ l < m, A j < B j l ∧ B j l < A (j + 1)
  fixed : ∀ s, A 0 ≤ s → s < A a → BandContacts (near s) a m
  pq : ∀ s, A 0 ≤ s → s < A a → ∀ i < a, near s .p (.q i) = decide (A (i + 1) ≤ s)
  qc : ∀ s, A 0 ≤ s → s < A a → ∀ j < a, ∀ l < m, near s (.q j) (.c l) = decide (B j l ≤ s)

private theorem exists_cut (n : Nat) (f : Nat → R)
    (increasing : ∀ i j, i < j → j < n → f i < f j) (s : R) :
    ∃ u ≤ n, ∀ l < n, f l ≤ s ↔ l < u := by
  classical
  by_cases missing : ∃ l, l < n ∧ s < f l
  · let u := Nat.find missing
    have first : u < n ∧ s < f u := Nat.find_spec missing
    refine ⟨u, first.1.le, fun l hl => ⟨?_, ?_⟩⟩
    · intro hit
      by_contra! later
      rcases eq_or_lt_of_le later with rfl | beyond
      · exact (not_lt_of_ge hit) first.2
      · exact (not_lt_of_ge hit) (first.2.trans (increasing u l beyond hl))
    · intro earlier
      exact le_of_not_gt (fun h => Nat.find_min missing earlier ⟨hl, h⟩)
  · exact ⟨n, le_rfl, fun l hl => iff_of_true (le_of_not_gt (fun h => missing ⟨l, hl, h⟩)) hl⟩

private theorem mono_to {a : Nat} {A : Nat → R}
    (inc : ∀ i j, i < j → j ≤ a → A i < A j) {i j : Nat} (h : i ≤ j) (bound : j ≤ a) :
    A i ≤ A j := by
  rcases eq_or_lt_of_le h with rfl | h
  · rfl
  · exact (inc i j h bound).le

variable {a m : Nat} {A : Nat → R} {B : Nat → Nat → R} {near : R → Site → Site → Bool}

private theorem inside (band : ThresholdBand a m A B near) {s : R} {j : Nat}
    (hj : j < a) (lo : A j ≤ s) (hi : s < A (j + 1)) : A 0 ≤ s ∧ s < A a :=
  ⟨(mono_to band.epochs (Nat.zero_le _) (by omega)).trans lo,
    hi.trans_le (mono_to band.epochs (by omega) le_rfl)⟩

/-- Throughout an epoch, the first controller missed by `P` runs its row.
The first chain vertex it misses runs the only remaining chain row. -/
theorem anchors_at_cut (band : ThresholdBand a m A B near) {s : R} {j u : Nat}
    (hj : j < a) (lo : A j ≤ s) (hi : s < A (j + 1)) (hu : u ≤ m)
    (cut : ∀ l < m, B j l ≤ s ↔ l < u) :
    anchors (scan (near s) (order a m)) =
      .p :: .q j :: (if u < m then .c u :: (if u % 2 = 0 then [] else [.d]) else [.d]) := by
  obtain ⟨sl, sr⟩ := inside band hj lo hi
  apply epoch_anchors (band.fixed s sl sr) hj hu
  · intro i hia
    rw [band.pq s sl sr i hia, decide_eq_decide]
    constructor
    · intro hit
      by_contra! later
      exact (not_lt_of_ge hit) (hi.trans_le (mono_to band.epochs (by omega) (by omega)))
    · intro earlier
      exact (mono_to band.epochs (by omega) (by omega)).trans lo
  · intro l hl
    rw [band.qc s sl sr j hj l hl, decide_eq_decide]
    exact cut l hl

/-- The allowance is two less than the number of controllers and chain sites
combined. With the endpoints included, this requires four final anchors. -/
def Accepts (near : Site → Site → Bool) (a m : Nat) : Prop :=
  (scan near (order a m)).merges ≤ a + m - 2

private theorem order_length (a m : Nat) : (order a m).length = a + m + 2 := by
  simp [order, block]; omega

theorem accepts_at_cut (band : ThresholdBand a m A B near) {s : R} {j u : Nat}
    (hj : j < a) (hm : 2 ≤ m) (lo : A j ≤ s) (hi : s < A (j + 1)) (hu : u ≤ m)
    (cut : ∀ l < m, B j l ≤ s ↔ l < u) :
    Accepts (near s) a m ↔ u < m ∧ u % 2 = 1 := by
  have count := merges_add_anchors (near s) (order a m)
  rw [anchors_at_cut band hj lo hi hu cut, order_length] at count
  unfold Accepts
  split at count
  · split at count <;> simp only [List.length_cons, List.length_nil] at count <;> omega
  · simp only [List.length_cons, List.length_nil] at count
    omega

/-- Each accepted interval starts at the contact deleting an odd one-based
chain vertex and ends at the contact deleting the next even one. -/
theorem epoch_windows_iff (band : ThresholdBand a m A B near) {s : R} {j : Nat}
    (hj : j < a) (hm : 2 ≤ m) (lo : A j ≤ s) (hi : s < A (j + 1)) :
    Accepts (near s) a m ↔
      ∃ t < m / 2, B j (2 * t) ≤ s ∧ s < B j (2 * t + 1) := by
  obtain ⟨u, hu, cut⟩ := exists_cut m (B j) (band.chain j hj) s
  rw [accepts_at_cut band hj hm lo hi hu cut]
  constructor
  · rintro ⟨ult, odd⟩
    let t := u / 2
    have eq : u = 2 * t + 1 := by dsimp [t]; omega
    refine ⟨t, by omega, (cut _ (by omega)).2 (by omega), ?_⟩
    exact lt_of_not_ge (fun hit => by have := (cut _ (by omega)).1 hit; omega)
  · rintro ⟨t, ht, hit, miss⟩
    have lower := (cut (2 * t) (by omega)).1 hit
    have upper : ¬ 2 * t + 1 < u := fun h => (not_le_of_gt miss) ((cut _ (by omega)).2 h)
    omega

private theorem locate_epoch {s : R}
    (lo : A 0 ≤ s) (hi : s < A a) : ∃ j < a, A j ≤ s ∧ s < A (j + 1) := by
  classical
  have ha : 0 < a := by
    by_contra! h
    have eq : a = 0 := by omega
    exact (not_lt_of_ge lo) (eq ▸ hi)
  have existsEnd : ∃ j, j < a ∧ s < A (j + 1) := by
    refine ⟨a - 1, by omega, ?_⟩
    rwa [show a - 1 + 1 = a by omega]
  let j := Nat.find existsEnd
  obtain ⟨hj, upper⟩ : j < a ∧ s < A (j + 1) := Nat.find_spec existsEnd
  refine ⟨j, hj, ?_, upper⟩
  by_cases zero : j = 0
  · simpa [zero] using lo
  · have before := Nat.find_min existsEnd (m := j - 1) (by change j - 1 < j; omega)
    rw [show j - 1 + 1 = j by omega] at before
    exact le_of_not_gt (fun h => before ⟨by omega, h⟩)

/-- The complete Boolean map in the band is the union of the disjoint
half-open windows indexed by a controller and a pair of chain vertices. -/
theorem band_windows_iff (band : ThresholdBand a m A B near) {s : R}
    (hm : 2 ≤ m) (lo : A 0 ≤ s) (hi : s < A a) :
    Accepts (near s) a m ↔
      ∃ j < a, ∃ t < m / 2, B j (2 * t) ≤ s ∧ s < B j (2 * t + 1) := by
  constructor
  · intro accepted
    obtain ⟨j, hj, left, right⟩ := locate_epoch lo hi
    exact ⟨j, hj, (epoch_windows_iff band hj hm left right).1 accepted⟩
  · rintro ⟨j, hj, t, ht, left, right⟩
    apply (epoch_windows_iff band hj hm
      ((band.interior j hj (2 * t) (by omega)).1.le.trans left)
      (right.trans (band.interior j hj (2 * t + 1) (by omega)).2)).2
    exact ⟨t, ht, left, right⟩

/-- At the next controller threshold the first chain vertex returns, reaches
the final site, and starts the same alternation for the new controller. -/
theorem epoch_reset (band : ThresholdBand a m A B near) {j : Nat} (hj : j < a) (hm : 0 < m) :
    anchors (scan (near (A j)) (order a m)) = [.p, .q j, .c 0] := by
  have live := anchors_at_cut (j := j) (u := 0) band hj le_rfl
    (band.epochs j (j + 1) (by omega) (by omega)) (Nat.zero_le m)
    (fun l hl => iff_of_false (not_le_of_gt (band.interior j hj l hl).1) (Nat.not_lt_zero l))
  simpa [hm] using live

/-- Successive windows within a row and all windows of different rows have
a strict rejected separator. Equality at a right endpoint is already outside. -/
theorem window_order (band : ThresholdBand a m A B near) {j h t v : Nat} (hj : j < a)
    (hh : h < a) (ht : t < m / 2) (hv : v < m / 2) (before : j < h ∨ j = h ∧ t < v) :
    B j (2 * t + 1) < B h (2 * v) := by
  rcases before with jh | ⟨rfl, tv⟩
  · exact ((band.interior j hj _ (by omega)).2.trans_le
      (mono_to band.epochs (by omega) (by omega))).trans (band.interior h hh _ (by omega)).1
  · exact band.chain j hj _ _ (by omega) (by omega)

theorem window_nonempty (band : ThresholdBand a m A B near) {j t : Nat} (hj : j < a)
    (ht : t < m / 2) : B j (2 * t) < B j (2 * t + 1) :=
  band.chain j hj _ _ (by omega) (by omega)

/-- The left endpoint of a window accepts. Its right endpoint is a rejected
witness separating it from the next window, even at the last chain event. -/
theorem window_edges (band : ThresholdBand a m A B near) {j t : Nat} (hj : j < a) (ht : t < m / 2) :
    Accepts (near (B j (2 * t))) a m ∧ ¬ Accepts (near (B j (2 * t + 1))) a m := by
  have atLevel (l : Nat) (hl : l < m) : Accepts (near (B j l)) a m ↔ l + 1 < m ∧ (l + 1) % 2 = 1 := by
    obtain ⟨lo, hi⟩ := band.interior j hj l hl
    apply accepts_at_cut band hj (by omega) lo.le hi (by omega)
    intro i hia
    rcases lt_trichotomy i l with il | rfl | li
    · exact iff_of_true (band.chain j hj i l il hl).le (by omega)
    · exact iff_of_true le_rfl (by omega)
    · exact iff_of_false (not_le_of_gt (band.chain j hj l i li hia)) (by omega)
  rw [atLevel (2 * t) (by omega), atLevel (2 * t + 1) (by omega)]
  omega

/-- The number of indexed windows in the preceding complete and strictly
separated map. `m / 2` is exact for the even chain of the construction. -/
theorem window_count (a m : Nat) : Fintype.card (Fin a × Fin (m / 2)) = a * (m / 2) := by
  simp

end Thresholds


/-- The report's integer choice of controller and chain counts attains the
quadratic expression for every positive allowance. -/
theorem optimized_counts (k : Nat) (hk : 0 < k) :
    let n := k + 2
    let t := (n + 2) / 4
    let a := n - 2 * t
    0 < a ∧ 2 ≤ 2 * t ∧ a + 2 * t = n ∧ a * t = n ^ 2 / 8 := by
  dsimp only
  let n := k + 2
  let t := (n + 2) / 4
  let a := n - 2 * t
  change 0 < a ∧ 2 ≤ 2 * t ∧ a + 2 * t = n ∧ a * t = n ^ 2 / 8
  have sum : a + 2 * t = n := by dsimp [a, t, n]; omega
  refine ⟨by dsimp [a, t, n]; omega, by dsimp [t, n]; omega, sum, ?_⟩
  have close₁ : 2 * t ≤ a + 2 := by dsimp [a, t, n]; omega
  have close₂ : a ≤ 2 * t + 2 := by dsimp [a, t, n]; omega
  rw [← sum]
  symm
  apply Nat.div_eq_of_lt_le
  · zify
    nlinarith only [sq_nonneg ((a : ℤ) - 2 * t)]
  · zify at close₁ close₂ ⊢
    nlinarith only [mul_nonneg (by linarith : 0 ≤ (a : ℤ) - 2 * t + 2)
      (by linarith : 0 ≤ 2 - ((a : ℤ) - 2 * t))]

/-- The window counts exceed any affine function of the allowance. -/
theorem quadratic_exceeds_affine (slope offset : Nat) :
    ∃ k > 0, slope * k + offset < 1 + (k + 2) ^ 2 / 8 := by
  let t := 2 * slope + offset + 1
  let k := 4 * t - 2
  have eq : k + 2 = 4 * t := by dsimp [k, t]; omega
  have q : (4 * t) ^ 2 / 8 = 2 * t ^ 2 := by
    rw [show (4 * t) ^ 2 = 2 * t ^ 2 * 8 by ring, Nat.mul_div_cancel _ (by decide : 0 < 8)]
  refine ⟨k, by dsimp [k, t]; omega, ?_⟩
  rw [eq, q]
  have upper : slope * k ≤ slope * (4 * t) := Nat.mul_le_mul_left _ (by dsimp [k]; omega)
  apply lt_of_le_of_lt (Nat.add_le_add_right upper offset)
  dsimp [t]
  nlinarith only [Nat.zero_le slope, Nat.zero_le offset, Nat.zero_le (offset ^ 2),
    Nat.zero_le (slope * offset)]

namespace Planar

/-- Euclidean parameters before the translation and dilation in the construction. -/
structure Parameters where
  eta : ℝ
  x : ℝ
  h : ℝ
  delta : ℝ

/-- Here `x = 10 η² = 1000 (a+m)⁴` and `h = 100 η³ = 100000 (a+m)⁶`. -/
noncomputable def parameters (a m : Nat) : Parameters :=
  let e := 10 * ((a : ℝ) + m) ^ 2
  ⟨e, 10 * e ^ 2, 100 * e ^ 3, 40 * e * m⟩

private structure Bounds (p : Parameters) (a m : Nat) : Prop where
  ep : 0 < p.eta
  xp : 0 < p.x
  hp : 0 < p.h
  dp : 0 < p.delta
  width : (a : ℝ) * p.delta ≤ p.x / 10
  narrow : 11 * p.x / 10 < p.h / 2
  smallEta : p.eta < p.h / 10
  smallM : (m : ℝ) ≤ p.eta / 10
  error : (m : ℝ) ^ 2 + p.eta ^ 2 < p.h / 100
  tilt : p.x * p.eta = p.h / 10
  step : p.x * p.delta = 4 * p.h * m
  square : p.x ^ 2 = p.h * p.eta

private theorem bounds {a m : Nat} (ha : 0 < a) (hm : 0 < m) : Bounds (parameters a m) a m := by
  let n := (a : ℝ) + m
  let e := 10 * n ^ 2
  change Bounds ⟨e, 10 * e ^ 2, 100 * e ^ 3, 40 * e * m⟩ a m
  have ar : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have mr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have one : 1 ≤ n := by dsimp [n]; linarith
  have nle : n ≤ n ^ 2 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ n - 1) (by linarith : 0 ≤ n)]
  have ten : 10 ≤ e := by dsimp [e]; linarith
  have e2 : e ≤ e ^ 2 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ e - 1) (by linarith : 0 ≤ e)]
  have e3 : 10 * e ^ 2 ≤ e ^ 3 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ e - 10) (sq_nonneg e)]
  have me : (m : ℝ) ≤ e / 10 := by dsimp [e]; dsimp [n] at nle ⊢; linarith
  have msq : (m : ℝ) ^ 2 ≤ e ^ 2 := (sq_le_sq₀ (by positivity) (by linarith)).2 (by linarith)
  have span : 40 * (a : ℝ) * m ≤ e := by
    dsimp [e, n]
    nlinarith only [sq_nonneg ((a : ℝ) - m)]
  constructor <;> dsimp only
  · linarith
  · positivity
  · positivity
  · positivity
  · nlinarith only [mul_nonneg (sub_nonneg.mpr span) (by linarith : 0 ≤ e)]
  · linarith
  · linarith
  · exact me
  · linarith
  · ring
  · ring
  · ring

noncomputable def controllerX (p : Parameters) (i : Nat) : ℝ := p.x + i * p.delta

noncomputable def chainX (p : Parameters) (l : Nat) : ℝ :=
  if l % 2 = 0 then p.eta else -p.eta

/-- Temporary coordinates. Q indices start at horizontal offset one, and the
first C is at positive horizontal offset and height `2H+1`. -/
noncomputable def point (p : Parameters) (m : Nat) : Site → ℝ × ℝ
  | .p => (0, 0)
  | .q i => (controllerX p (i + 1), p.h + m)
  | .c l => (chainX p l, 2 * p.h + l + 1)
  | .d => (p.h + p.eta, 2 * p.h + m + 1)

noncomputable def squared (u v : ℝ × ℝ) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

noncomputable def contact (p : Parameters) (m : Nat) (s : ℝ) (u v : Site) : Bool :=
  decide (squared (point p m u) (point p m v) ≤ s)

noncomputable def A (p : Parameters) (m i : Nat) : ℝ :=
  controllerX p i ^ 2 + (p.h + m) ^ 2

noncomputable def B (p : Parameters) (m j l : Nat) : ℝ :=
  (controllerX p (j + 1) - chainX p l) ^ 2 + (p.h + ((l : ℝ) + 1) - m) ^ 2

private theorem controller_bounds {p : Parameters} {a m i : Nat} (v : Bounds p a m) (hi : i ≤ a) :
    p.x ≤ controllerX p i ∧ controllerX p i ≤ 11 * p.x / 10 := by
  have ir : (i : ℝ) ≤ a := by exact_mod_cast hi
  dsimp [controllerX]
  constructor
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) v.dp.le]
  · linarith only [mul_le_mul_of_nonneg_right ir v.dp.le, v.width]

private theorem horizontal_error {p : Parameters} {a m j : Nat} (v : Bounds p a m) (hj : j < a) :
    0 ≤ controllerX p (j + 1) * p.eta ∧ controllerX p (j + 1) * p.eta ≤ 11 * p.h / 100 := by
  obtain ⟨lo, hi⟩ := controller_bounds v (Nat.succ_le_of_lt hj)
  exact ⟨mul_nonneg (v.xp.le.trans lo) v.ep.le, by
    nlinarith only [mul_le_mul_of_nonneg_right hi v.ep.le, v.tilt]⟩

private theorem controller_gap {p : Parameters} {a m : Nat} (v : Bounds p a m) (j : Nat) :
    8 * p.h * m < A p m (j + 1) - A p m j := by
  simp only [A, controllerX, Nat.cast_add, Nat.cast_one]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg p.delta),
    sq_pos_of_pos v.dp, v.step]

private theorem interior_gap {p : Parameters} {a m j l : Nat} (v : Bounds p a m)
    (hj : j < a) (hl : l < m) :
    2 * p.h * m - p.h / 4 < A p m (j + 1) - B p m j l ∧
    A p m (j + 1) - B p m j l < 4 * p.h * m := by
  let L := (l : ℝ) + 1
  let z := controllerX p (j + 1)
  have L1 : 1 ≤ L := by dsimp [L]; linarith only [Nat.cast_nonneg (α := ℝ) l]
  have LM : L ≤ m := by dsimp [L]; exact_mod_cast hl
  have adjustLo : 0 ≤ 2 * (m : ℝ) * L - L ^ 2 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ L) (sub_nonneg.mpr LM), sq_nonneg L]
  have adjustHi : 2 * (m : ℝ) * L - L ^ 2 ≤ m ^ 2 := by nlinarith only [sq_nonneg ((m : ℝ) - L)]
  obtain ⟨zlo, zhi⟩ : 0 ≤ z * p.eta ∧ z * p.eta ≤ 11 * p.h / 100 := horizontal_error v hj
  have offset : -11 * p.h / 50 ≤ 2 * z * chainX p l ∧ 2 * z * chainX p l ≤ 11 * p.h / 50 := by
    unfold chainX
    split <;> constructor <;> linarith [v.hp]
  have gap : A p m (j + 1) - B p m j l =
      4 * p.h * m - 2 * p.h * L + (2 * m * L - L ^ 2) + 2 * z * chainX p l - p.eta ^ 2 := by
    dsimp [A, B, L, z, chainX]
    split <;> ring
  rw [gap]
  constructor
  · nlinarith only [adjustLo, offset.1, v.error, sq_nonneg (m : ℝ),
      mul_le_mul_of_nonneg_left LM v.hp.le, v.hp]
  · nlinarith only [adjustHi, offset.2, v.error, sq_nonneg p.eta,
      mul_le_mul_of_nonneg_left L1 v.hp.le, v.hp]

private theorem chain_gap {p : Parameters} {a m j : Nat} (v : Bounds p a m)
    (hj : j < a) (l : Nat) : 3 * p.h / 2 < B p m j (l + 1) - B p m j l := by
  obtain ⟨nonneg, bound⟩ := horizontal_error v hj
  simp only [B, chainX, Nat.cast_add, Nat.cast_one]
  split <;> split <;> nlinarith only [nonneg, bound, Nat.cast_nonneg (α := ℝ) l, v.smallM, v.smallEta]

/-- Quantitative gaps for the report's actual squared distances, prior to
dilation. All consecutive decisive thresholds inside a row are distinct. -/
theorem decisive_gaps {a m j l : Nat} (ha : 0 < a) (hm : 0 < m) (hj : j < a) (hl : l < m) :
    let p := parameters a m
    8 * p.h * m < A p m (j + 1) - A p m j ∧
    (2 * p.h * m - p.h / 4 < A p m (j + 1) - B p m j l ∧
      A p m (j + 1) - B p m j l < 4 * p.h * m) ∧
    3 * p.h / 2 < B p m j (l + 1) - B p m j l :=
  ⟨controller_gap (bounds ha hm) j, interior_gap (bounds ha hm) hj hl, chain_gap (bounds ha hm) hj l⟩


private theorem initial_bound {p : Parameters} {a m : Nat} (v : Bounds p a m) :
    p.h ^ 2 + (m : ℝ) ^ 2 < A p m 0 := by
  simp only [A, controllerX, Nat.cast_zero, zero_mul, add_zero]
  nlinarith only [mul_nonneg v.hp.le (Nat.cast_nonneg (α := ℝ) m), sq_pos_of_pos v.xp]

private theorem final_bound {p : Parameters} {a m : Nat} (v : Bounds p a m) :
    A p m a < (p.h + p.eta) ^ 2 := by
  obtain ⟨lo, hi⟩ := controller_bounds (i := a) v le_rfl
  have qsq := (sq_le_sq₀ (v.xp.le.trans lo) (by linarith [v.xp])).2 hi
  have msq := (sq_le_sq₀ (Nat.cast_nonneg (α := ℝ) m) v.ep.le).2 (by linarith [v.smallM, v.ep])
  unfold A
  nlinarith only [qsq, msq, v.square, mul_le_mul_of_nonneg_left v.smallM v.hp.le, mul_pos v.hp v.ep]

private theorem hits {p : Parameters} {m : Nat} {s : ℝ} {u v : Site}
    (h : squared (point p m u) (point p m v) ≤ s) : contact p m s u v = true :=
  decide_eq_true h

private theorem misses {p : Parameters} {m : Nat} {s : ℝ} {u v : Site}
    (h : s < squared (point p m u) (point p m v)) : contact p m s u v = false :=
  decide_eq_false (not_le_of_gt h)

private theorem high_y {p : Parameters} {a m : Nat} (v : Bounds p a m)
    {s x y : ℝ} (upper : s < (p.h + p.eta) ^ 2) (high : p.h + p.eta ≤ y) :
    s < x ^ 2 + y ^ 2 := by
  have hy := (sq_le_sq₀ (add_nonneg v.hp.le v.ep.le) ((add_nonneg v.hp.le v.ep.le).trans high)).2 high
  linarith only [upper, hy, sq_nonneg x]

private theorem far_pc {p : Parameters} {a m : Nat} (v : Bounds p a m)
    {s : ℝ} (upper : s < (p.h + p.eta) ^ 2) (l : Nat) : contact p m s .p (.c l) = false := by
  apply misses
  simpa only [squared, point, zero_sub, neg_sq] using high_y (x := chainX p l) (y := 2 * p.h + l + 1) v upper
    (by linarith [v.smallEta, v.hp, Nat.cast_nonneg (α := ℝ) l])

private theorem far_pd {p : Parameters} {a m : Nat} (v : Bounds p a m)
    {s : ℝ} (upper : s < (p.h + p.eta) ^ 2) : contact p m s .p .d = false := by
  apply misses
  simpa only [squared, point, zero_sub, neg_sq] using high_y (x := p.h + p.eta) (y := 2 * p.h + m + 1) v upper
    (by linarith [v.smallEta, v.hp, Nat.cast_nonneg (α := ℝ) m])

private theorem far_qd {p : Parameters} {a m i : Nat} (v : Bounds p a m) (hi : i < a)
    {s : ℝ} (upper : s < (p.h + p.eta) ^ 2) : contact p m s (.q i) .d = false := by
  obtain ⟨_, right⟩ := controller_bounds v (Nat.succ_le_of_lt hi)
  have xlo : p.h / 2 ≤ p.h + p.eta - controllerX p (i + 1) := by linarith [v.narrow, v.ep]
  have xsq := (sq_le_sq₀ (by linarith [v.hp] : 0 ≤ p.h / 2) (by linarith [v.hp])).2 xlo
  have cap := (sq_lt_sq₀ (add_nonneg v.hp.le v.ep.le)
    (by linarith [v.hp] : 0 ≤ 11 * p.h / 10)).2 (by linarith [v.smallEta])
  apply misses
  dsimp [squared, point]
  nlinarith only [upper, cap, xsq, sq_nonneg p.h, v.hp]

private theorem q_clique {p : Parameters} {a m : Nat} (v : Bounds p a m) {s : ℝ}
    (low : p.h ^ 2 ≤ s) {i j : Nat} (hi : i < a) (hj : j < a) : contact p m s (.q i) (.q j) = true := by
  obtain ⟨li, ri⟩ := controller_bounds v (Nat.succ_le_of_lt hi)
  obtain ⟨lj, rj⟩ := controller_bounds v (Nat.succ_le_of_lt hj)
  have close : (controllerX p (i + 1) - controllerX p (j + 1)) ^ 2 < p.h ^ 2 :=
    sq_lt_sq' (by linarith [v.narrow, v.xp, v.hp]) (by linarith [v.narrow, v.xp, v.hp])
  apply hits
  simpa [squared, point] using close.le.trans low

private theorem c_clique {p : Parameters} {a m : Nat} (v : Bounds p a m) (hm : 0 < m)
    {s : ℝ} (low : p.h ^ 2 ≤ s) {i j : Nat} (hi : i < m) (hj : j < m) :
    contact p m s (.c i) (.c j) = true := by
  have ir : (i : ℝ) ≤ m := by exact_mod_cast hi.le
  have jr : (j : ℝ) ≤ m := by exact_mod_cast hj.le
  have mr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have dy : ((i : ℝ) - j) ^ 2 ≤ (m : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have twoEta : (chainX p i - chainX p j) ^ 2 ≤ 4 * p.eta ^ 2 := by
    unfold chainX
    split <;> split <;> nlinarith only [sq_nonneg p.eta]
  have big : 1 ≤ p.h := by linarith [v.smallM, v.smallEta]
  apply hits
  dsimp only [squared, point]
  nlinarith only [twoEta, dy, v.error, sq_nonneg (m : ℝ), mul_le_mul_of_nonneg_right big v.hp.le, low]

private theorem cd_dist {p : Parameters} (m l : Nat) :
    squared (point p m (.c l)) (point p m .d) =
      (if l % 2 = 0 then p.h ^ 2 else (p.h + 2 * p.eta) ^ 2) + ((m : ℝ) - l) ^ 2 := by
  dsimp [squared, point, chainX]
  split <;> ring

private theorem alternating_end {p : Parameters} {a m : Nat} (v : Bounds p a m) {s : ℝ}
    (lo : A p m 0 ≤ s) (upper : s < (p.h + p.eta) ^ 2) {l : Nat} (hl : l < m) :
    contact p m s (.c l) .d = decide (l % 2 = 0) := by
  by_cases side : l % 2 = 0
  · simp only [side, decide_true]
    apply hits
    rw [cd_dist, if_pos side]
    have within : ((m : ℝ) - l) ^ 2 ≤ (m : ℝ) ^ 2 := by
      apply sq_le_sq' <;> linarith [show (l : ℝ) ≤ m by exact_mod_cast hl.le, Nat.cast_nonneg (α := ℝ) l]
    linarith [initial_bound v]
  · simp only [side, decide_false]
    apply misses
    rw [cd_dist, if_neg side]
    have far := (sq_lt_sq₀ (add_nonneg v.hp.le v.ep.le) (by linarith [v.hp, v.ep] : 0 ≤ p.h + 2 * p.eta)).2
      (by linarith [v.ep])
    linarith [sq_nonneg ((m : ℝ) - l)]

private theorem pq_contact (p : Parameters) (m i : Nat) (s : ℝ) :
    contact p m s .p (.q i) = decide (A p m (i + 1) ≤ s) := by
  simp only [contact, squared, point, A, zero_sub, neg_sq, decide_eq_decide, iff_self]

private theorem qc_contact (p : Parameters) (m j l : Nat) (s : ℝ) :
    contact p m s (.q j) (.c l) = decide (B p m j l ≤ s) := by
  have dist : squared (point p m (.q j)) (point p m (.c l)) = B p m j l := by
    dsimp [squared, point, B]
    ring
  simp [contact, dist]

/-- The explicit coordinates realize every forward contact premise and every
threshold ordering for every positive controller and chain count. -/
theorem threshold_band {a m : Nat} (ha : 0 < a) (hm : 0 < m) :
    let p := parameters a m
    ThresholdBand a m (A p m) (B p m) (contact p m) := by
  let p := parameters a m
  have v : Bounds p a m := bounds ha hm
  have mr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have positive : 0 < p.h * m := mul_pos v.hp (by exact_mod_cast hm)
  constructor
  · intro i j ij _
    apply strictMono_nat_of_lt_succ (f := A p m) _ ij
    intro t
    linarith only [controller_gap v t, positive]
  · intro j hj i l il _
    apply strictMono_nat_of_lt_succ (f := B p m j) _ il
    intro t
    linarith only [chain_gap v hj t, v.hp]
  · intro j hj l hl
    obtain ⟨lower, upper⟩ := interior_gap v hj hl
    constructor
    · linarith only [controller_gap v j, upper, positive]
    · nlinarith only [lower, mul_le_mul_of_nonneg_left mr v.hp.le, v.hp]
  · intro s lo hi
    have low : p.h ^ 2 ≤ s := by linarith [initial_bound v, sq_nonneg (m : ℝ)]
    have upper := hi.trans (final_bound v)
    exact ⟨fun l _ => far_pc v upper l, far_pd v upper, fun _ _ ij hj => q_clique v low (ij.trans hj) hj,
      fun _ hj => far_qd v hj upper, fun _ _ ij hj => c_clique v hm low (ij.trans hj) hj,
      fun _ hl => alternating_end v lo upper hl⟩
  · exact fun s _ _ i _ => pq_contact p m i s
  · exact fun s _ _ j _ l _ => qc_contact p m j l s

/-- The alternating windows for the Euclidean family, for arbitrary chain
length and controller count. -/
theorem planar_band_windows {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) {s : ℝ}
    (lo : A (parameters a m) m 0 ≤ s) (hi : s < A (parameters a m) m a) :
    Accepts (contact (parameters a m) m s) a m ↔
      ∃ j < a, ∃ t < m / 2, B (parameters a m) m j (2 * t) ≤ s ∧ s < B (parameters a m) m j (2 * t + 1) :=
  band_windows_iff (threshold_band ha (by omega)) hm lo hi

/-- Lexicographic order of the physical centers, with vertical coordinate primary. -/
def Before (u v : ℝ × ℝ) : Prop := u.2 < v.2 ∨ u.2 = v.2 ∧ u.1 < v.1

theorem geometrically_sorted {a m : Nat} (ha : 0 < a) (hm : 0 < m) :
    let p := parameters a m
    (order a m).Pairwise fun u v => Before (point p m u) (point p m v) := by
  let p := parameters a m
  have v : Bounds p a m := bounds ha hm
  let ordered (u w : Site) := Before (point p m u) (point p m w)
  change (order a m).Pairwise ordered
  have QQ : (block .q 0 a).Pairwise ordered := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range' (s := 0) (n := a) 1).imp
    intro i j hij
    refine Or.inr ⟨rfl, ?_⟩
    dsimp only [point, controllerX]
    have ij : (i : ℝ) < j := by exact_mod_cast hij
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith only [mul_lt_mul_of_pos_right ij v.dp]
  have CC : (block .c 0 m).Pairwise ordered := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range' (s := 0) (n := m) 1).imp
    intro i j hij
    left
    dsimp [point]
    linarith only [show (i : ℝ) < j by exact_mod_cast hij]
  have CD : ∀ u ∈ block .c 0 m, ordered u .d := by
    intro u hu
    obtain ⟨l, hl, rfl⟩ := block_vertex hu
    left
    dsimp [point]
    linarith only [show (l : ℝ) < m by exact_mod_cast hl]
  have QCD : ∀ u ∈ block .q 0 a, ∀ w ∈ block .c 0 m ++ [.d], ordered u w := by
    intro u hu w hw
    obtain ⟨j, _, rfl⟩ := block_vertex hu
    rcases List.mem_append.mp hw with hc | hd
    · obtain ⟨l, _, rfl⟩ := block_vertex hc
      left
      dsimp [point]
      linarith [v.smallM, v.smallEta, v.hp, Nat.cast_nonneg (α := ℝ) l]
    · obtain rfl := List.mem_singleton.mp hd
      left
      dsimp [point]
      linarith [v.hp]
  rw [order, List.append_assoc, List.pairwise_cons]
  constructor
  · intro u hu
    rcases List.mem_append.mp hu with hq | hcd
    · obtain ⟨j, _, rfl⟩ := block_vertex hq
      left
      dsimp [point]
      linarith [v.hp, Nat.cast_nonneg (α := ℝ) m]
    · rcases List.mem_append.mp hcd with hc | hd
      · obtain ⟨l, _, rfl⟩ := block_vertex hc
        left
        dsimp [point]
        linarith [v.hp, Nat.cast_nonneg (α := ℝ) l]
      · obtain rfl := List.mem_singleton.mp hd
        left
        dsimp [point]
        linarith [v.hp, Nat.cast_nonneg (α := ℝ) m]
  · exact List.pairwise_append.mpr ⟨QQ, List.pairwise_append.mpr
      ⟨CC, by simp, fun u hu w hw => (List.mem_singleton.mp hw) ▸ CD u hu⟩, QCD⟩

private theorem early_split {a m : Nat} (ha : 0 < a) (hm : 0 < m) {s : ℝ}
    (early : s < A (parameters a m) m 0) :
    let p := parameters a m
    let near := contact p m s
    anchors (scan near (order a m)) =
      .p :: (anchors (scan near (block .q 0 a)) ++ anchors (scan near (block .c 0 m ++ [.d]))) := by
  let p := parameters a m
  let near := contact p m s
  change anchors (scan near (order a m)) = _
  have v : Bounds p a m := bounds ha hm
  have band := threshold_band ha hm
  have upper := (early.trans (band.epochs 0 a ha le_rfl)).trans (final_bound v)
  have pq := filter_block_all .q 0 a (remaining near .p) (by
    intro i _ hi
    have fresh : s < A p m (i + 1) := early.trans (band.epochs 0 (i + 1) (by omega) (by omega))
    simpa [near, remaining, pq_contact] using fresh)
  have pc := filter_block_all .c 0 m (remaining near .p) (by
    intro l _ _
    simp [near, remaining, far_pc v upper l])
  rw [order, List.append_assoc, anchors_cons]
  simp only [List.filter_append, pq, pc, List.filter_cons, List.filter_nil, remaining, near, far_pd v upper,
    Bool.not_false, ↓reduceIte]
  congr 1
  apply anchors_append
  intro u hu w hw
  obtain ⟨j, hj, rfl⟩ := block_vertex hu
  rcases List.mem_append.mp hw with hc | hd
  · obtain ⟨l, hl, rfl⟩ := block_vertex hc
    have future := ((mono_to band.epochs (Nat.zero_le j) hj.le).trans_lt (band.interior j hj l hl).1)
    rw [qc_contact]
    exact decide_eq_false (not_le_of_gt (early.trans future))
  · obtain rfl := List.mem_singleton.mp hd
    exact far_qd v hj upper

private theorem early_iff {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) {s : ℝ}
    (early : s < A (parameters a m) m 0) :
    Accepts (contact (parameters a m) m s) a m ↔ s < (parameters a m).h ^ 2 + (m : ℝ) ^ 2 := by
  let p := parameters a m
  let near := contact p m s
  have mp : 0 < m := by omega
  have v : Bounds p a m := bounds ha mp
  have count := merges_add_anchors near (order a m)
  rw [early_split ha mp early, order_length] at count
  change (scan near (order a m)).merges + (Site.p ::
    (anchors (scan near (block .q 0 a)) ++ anchors (scan near (block .c 0 m ++ [.d])))).length =
      a + m + 2 at count
  change (scan near (order a m)).merges ≤ a + m - 2 ↔ s < p.h ^ 2 + (m : ℝ) ^ 2
  by_cases low : s < p.h ^ 2
  · have apart : ∀ u ∈ block .c 0 m, ∀ w ∈ [Site.d], near u w = false := by
      intro u hu w hw
      obtain ⟨l, _, rfl⟩ := block_vertex hu
      obtain rfl := List.mem_singleton.mp hw
      apply misses
      rw [cd_dist]
      split
      · linarith [sq_nonneg ((m : ℝ) - l)]
      · nlinarith only [low, mul_nonneg v.hp.le v.ep.le, sq_nonneg p.eta, sq_nonneg ((m : ℝ) - l)]
    rw [anchors_append near _ _ apart, anchors_single] at count
    simp only [List.length_cons, List.length_nil, List.length_append] at count
    exact iff_of_true (by have := block_nonempty near .q ha; have := block_nonempty near .c mp; omega)
      (by linarith [sq_nonneg (m : ℝ)])
  · have low' : p.h ^ 2 ≤ s := le_of_not_gt low
    have q := clique_first near .q ha (fun i hi => q_clique v low' ha hi) []
    have c := clique_first near .c mp (fun i hi => c_clique v mp low' mp hi) [.d]
    simp only [List.append_nil, List.filter_nil, anchors_nil] at q
    rw [q, c] at count
    have endTest : near (.c 0) .d = decide (p.h ^ 2 + (m : ℝ) ^ 2 ≤ s) := by
      simp [near, contact, cd_dist]
    by_cases endHit : p.h ^ 2 + (m : ℝ) ^ 2 ≤ s
    · simp [remaining, endTest, endHit, anchors_nil] at count
      exact iff_of_false (by omega) (not_lt_of_ge endHit)
    · simp [remaining, endTest, endHit, anchors_single] at count
      exact iff_of_true (by omega) (lt_of_not_ge endHit)

private theorem rejects_from_end {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) {s : ℝ}
    (late : A (parameters a m) m a ≤ s) : ¬ Accepts (contact (parameters a m) m s) a m := by
  let p := parameters a m
  let near := contact p m s
  have mp : 0 < m := by omega
  have v : Bounds p a m := bounds ha mp
  have band := threshold_band ha mp
  have low : p.h ^ 2 ≤ s := by
    have := (initial_bound v).trans (band.epochs 0 a ha le_rfl)
    linarith [sq_nonneg (m : ℝ)]
  have qgone := filter_block_none .q 0 a (remaining near .p) (by
    intro i _ hi
    have hit : A p m (i + 1) ≤ s := (mono_to band.epochs (by omega) le_rfl).trans late
    simp [near, remaining, pq_contact, hit])
  let cs := (block .c 0 m).filter (remaining near .p)
  let ds := [Site.d].filter (remaining near .p)
  have clique : ∀ x ∈ cs, ∀ y ∈ cs, near x y = true := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := block_vertex (List.mem_filter.mp hx).1
    obtain ⟨j, hj, rfl⟩ := block_vertex (List.mem_filter.mp hy).1
    exact c_clique v mp low hi hj
  have few := clique_tail_bound near cs ds clique
  have dmax : ds.length ≤ 1 := List.length_filter_le ..
  have count := merges_add_anchors near (order a m)
  have first : anchors (scan near (order a m)) = .p :: anchors (scan near (cs ++ ds)) := by
    rw [order, List.append_assoc, anchors_cons]
    simp only [List.filter_append, qgone, List.nil_append, cs, ds]
  rw [first, order_length, List.length_cons] at count
  change ¬ (scan near (order a m)).merges ≤ a + m - 2
  omega

/-- The global squared-radius acceptance map of the actual planar configuration.
The first component ends when the first chain site reaches the final site. -/
theorem family_windows_iff {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) (s : ℝ) :
    let p := parameters a m
    Accepts (contact p m s) a m ↔ s < p.h ^ 2 + (m : ℝ) ^ 2 ∨
      ∃ j < a, ∃ t < m / 2, B p m j (2 * t) ≤ s ∧ s < B p m j (2 * t + 1) := by
  let p := parameters a m
  have mp : 0 < m := by omega
  have v : Bounds p a m := bounds ha mp
  have band := threshold_band ha mp
  change Accepts (contact p m s) a m ↔ s < p.h ^ 2 + (m : ℝ) ^ 2 ∨
    ∃ j < a, ∃ t < m / 2, B p m j (2 * t) ≤ s ∧ s < B p m j (2 * t + 1)
  by_cases early : s < A p m 0
  · rw [early_iff ha hm early]
    refine ⟨Or.inl, ?_⟩
    rintro (first | ⟨j, hj, t, ht, left, _⟩)
    · exact first
    · have ordered := (mono_to band.epochs (Nat.zero_le j) hj.le).trans_lt (band.interior j hj (2*t) (by omega)).1
      exact (not_le_of_gt (early.trans ordered) left).elim
  · have lo : A p m 0 ≤ s := le_of_not_gt early
    have after : ¬ s < p.h ^ 2 + (m : ℝ) ^ 2 := not_lt_of_ge ((initial_bound v).le.trans lo)
    rw [or_iff_right after]
    by_cases hi : s < A p m a
    · exact planar_band_windows ha hm lo hi
    · have late : A p m a ≤ s := le_of_not_gt hi
      refine iff_of_false (rejects_from_end ha hm late) ?_
      rintro ⟨j, hj, t, ht, _, right⟩
      have ordered := ((band.interior j hj (2*t+1) (by omega)).2.trans_le
        (mono_to band.epochs (by omega) le_rfl)).le.trans late
      exact (not_lt_of_ge ordered) right

/-- Nonnegative integer coordinates after translating horizontally by η and
dilating by two. All arithmetic uses unbounded naturals. -/
def lattice (a m : Nat) (v : Site) : Nat × Nat :=
  let e := 10 * (a + m) ^ 2
  let x := 10 * e ^ 2
  let h := 100 * e ^ 3
  let d := 40 * e * m
  match v with
  | .p => (2 * e, 0)
  | .q j => (2 * (x + (j + 1) * d + e), 2 * (h + m))
  | .c l => (if l % 2 = 0 then 4 * e else 0, 2 * (2 * h + l + 1))
  | .d => (2 * (h + 2 * e), 2 * (2 * h + m + 1))

def asReal (z : Nat × Nat) : ℝ × ℝ := (z.1, z.2)

theorem lattice_coordinates (a m : Nat) (u : Site) :
    let p := parameters a m
    asReal (lattice a m u) = (2 * ((point p m u).1 + p.eta), 2 * (point p m u).2) := by
  cases u with
  | c l =>
    by_cases side : l % 2 = 0 <;> ext <;>
      simp [lattice, asReal, point, parameters, chainX, side]
    ring
  | p | q _ | d =>
    ext <;> simp [lattice, asReal, point, parameters, controllerX] <;> ring

/-- Translation and dilation preserve the required strict geometric order
also at the equal-height controller sites. -/
theorem lattice_sorted {a m : Nat} (ha : 0 < a) (hm : 0 < m) :
    (order a m).Pairwise fun u v => Before (asReal (lattice a m u)) (asReal (lattice a m v)) := by
  apply (geometrically_sorted ha hm).imp
  intro u v h
  rw [lattice_coordinates, lattice_coordinates]
  rcases h with left | ⟨same, right⟩
  · exact Or.inl (by dsimp only; linarith only [left])
  · exact Or.inr ⟨by dsimp only; linarith only [same], by dsimp only; linarith only [right]⟩

/-- Each final coordinate has polynomial magnitude in the site count. -/
theorem lattice_bound {a m : Nat} (ha : 0 < a) (hm : 0 < m) {u : Site} (hu : u ∈ order a m) :
    (lattice a m u).1 ≤ 500000 * (a + m) ^ 6 ∧ (lattice a m u).2 ≤ 500000 * (a + m) ^ 6 := by
  let p := parameters a m
  have v : Bounds p a m := bounds ha hm
  have mr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have physical : 2 * ((point p m u).1 + p.eta) ≤ 5 * p.h ∧ 2 * (point p m u).2 ≤ 5 * p.h := by
    rcases List.mem_cons.mp hu with rfl | h
    · dsimp [point]
      constructor <;> linarith [v.smallEta, v.hp]
    · rcases List.mem_append.mp h with hqc | hd
      · rcases List.mem_append.mp hqc with hq | hc
        · obtain ⟨j, hj, rfl⟩ := block_vertex hq
          dsimp [point]
          have right := (controller_bounds v (Nat.succ_le_of_lt hj)).2
          constructor <;> linarith [v.narrow, v.smallEta, v.smallM, v.hp]
        · obtain ⟨l, hl, rfl⟩ := block_vertex hc
          have lr : (l : ℝ) + 1 ≤ m := by exact_mod_cast hl
          dsimp [point, chainX]
          split <;> constructor <;> linarith [v.smallEta, v.smallM, v.hp]
      · obtain rfl := List.mem_singleton.mp hd
        dsimp [point]
        constructor <;> linarith [v.smallEta, v.smallM, v.hp]
  have magnitude : 5 * p.h = 500000 * ((a : ℝ) + m) ^ 6 := by dsimp [p, parameters]; ring
  have pair := lattice_coordinates a m u
  have hx := congrArg Prod.fst pair
  have hy := congrArg Prod.snd pair
  change ((lattice a m u).1 : ℝ) = 2 * ((point p m u).1 + p.eta) at hx
  change ((lattice a m u).2 : ℝ) = 2 * (point p m u).2 at hy
  rw [← hx, ← hy, magnitude] at physical
  exact_mod_cast physical

theorem lattice_squared (a m : Nat) (u v : Site) :
    squared (asReal (lattice a m u)) (asReal (lattice a m v)) =
      4 * squared (point (parameters a m) m u) (point (parameters a m) m v) := by
  rw [lattice_coordinates, lattice_coordinates]
  dsimp only [squared]
  ring

noncomputable def latticeContact (a m : Nat) (s : ℝ) (u v : Site) : Bool :=
  decide (squared (asReal (lattice a m u)) (asReal (lattice a m v)) ≤ s)

theorem lattice_contact (a m : Nat) (s : ℝ) :
    latticeContact a m s = contact (parameters a m) m (s / 4) := by
  funext u v
  rw [latticeContact, contact, lattice_squared, decide_eq_decide]
  constructor <;> intro h <;> linarith only [h]

/-- The global map on the final nonnegative integer input. For an integer
radius `r`, use `s = r²`. Both endpoint conventions survive the dilation. -/
theorem lattice_windows_iff {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) (s : ℝ) :
    let p := parameters a m
    Accepts (latticeContact a m s) a m ↔ s < 4 * (p.h ^ 2 + (m : ℝ) ^ 2) ∨
      ∃ j < a, ∃ t < m / 2, 4 * B p m j (2 * t) ≤ s ∧ s < 4 * B p m j (2 * t + 1) := by
  dsimp only
  rw [lattice_contact]
  have unscaled := family_windows_iff ha hm (s / 4)
  dsimp only at unscaled
  rw [unscaled]
  simp_rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4), le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  simp only [mul_comm (4 : ℝ)]

private theorem integer_in_gap {p : Parameters} {a m : Nat} (v : Bounds p a m) {L U : ℝ}
    (Lpos : 0 ≤ L) (ordered : L < U) (cap : U ≤ A p m a) (gap : 3 * p.h / 2 < U - L) :
    ∃ r : Nat, 4 * L ≤ (r : ℝ) ^ 2 ∧ (r : ℝ) ^ 2 < 4 * U := by
  let x := Real.sqrt L
  let y := Real.sqrt U
  have xp : 0 ≤ x := Real.sqrt_nonneg _
  have yp : 0 ≤ y := Real.sqrt_nonneg _
  have xs : x ^ 2 = L := Real.sq_sqrt Lpos
  have ys : y ^ 2 = U := Real.sq_sqrt (Lpos.trans ordered.le)
  have maxsq : (p.h + p.eta) ^ 2 < (3 * p.h / 2) ^ 2 :=
    (sq_lt_sq₀ (add_nonneg v.hp.le v.ep.le) (by linarith [v.hp])).2 (by linarith [v.smallEta, v.hp])
  have ymax : y < 3 * p.h / 2 := (Real.sqrt_lt' (by linarith [v.hp])).2
    ((cap.trans_lt (final_bound v)).trans maxsq)
  have xmax : x < 3 * p.h / 2 := (Real.sqrt_lt_sqrt Lpos ordered).trans ymax
  have width : 1 < 2 * (y - x) := by
    by_contra! short
    nlinarith only [mul_le_mul_of_nonneg_right short (add_nonneg yp xp), xs, ys, gap, xmax, ymax]
  let r := ⌈2 * x⌉₊
  have lower : 2 * x ≤ r := Nat.le_ceil _
  have upper : (r : ℝ) < 2 * y := by linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2 * x by positivity), width]
  refine ⟨r, ?_, ?_⟩
  · nlinarith only [(sq_le_sq₀ (by positivity : 0 ≤ 2 * x) (Nat.cast_nonneg (α := ℝ) r)).2 lower, xs]
  · nlinarith only [(sq_lt_sq₀ (Nat.cast_nonneg (α := ℝ) r) (by positivity : 0 ≤ 2 * y)).2 upper, ys]

/-- After dilation by two every interior chain interval contains an integer
radius. This includes both the accepted windows and their rejected separators. -/
theorem integer_chain_cell {a m j l : Nat} (ha : 0 < a) (hm : 0 < m) (hj : j < a) (hl : l + 1 < m) :
    let p := parameters a m
    ∃ r : Nat, 4 * B p m j l ≤ (r : ℝ) ^ 2 ∧ (r : ℝ) ^ 2 < 4 * B p m j (l + 1) := by
  let p := parameters a m
  have v : Bounds p a m := bounds ha hm
  have band := threshold_band ha hm
  apply integer_in_gap v (by dsimp [B]; positivity) (band.chain j hj _ _ (by omega) hl)
    ((band.interior j hj _ hl).2.le.trans (mono_to band.epochs (by omega) le_rfl))
    (chain_gap v hj l)

/-- The rejected gap before the first chain event of each controller also
has an integer witness. This separates adjacent epochs and the initial run. -/
theorem integer_before_chain {a m j : Nat} (ha : 0 < a) (hm : 0 < m) (hj : j < a) :
    let p := parameters a m
    ∃ r : Nat, 4 * A p m j ≤ (r : ℝ) ^ 2 ∧ (r : ℝ) ^ 2 < 4 * B p m j 0 := by
  let p := parameters a m
  have v : Bounds p a m := bounds ha hm
  have band := threshold_band ha hm
  apply integer_in_gap v (by dsimp [A]; positivity) (band.interior j hj 0 hm).1
    ((band.interior j hj 0 hm).2.le.trans (mono_to band.epochs (by omega) le_rfl))
  have mr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith only [controller_gap v j, (interior_gap v hj (l := 0) hm).2,
    mul_le_mul_of_nonneg_left mr v.hp.le, v.hp]

/-- The nonempty maximal intervals of an accepted set, in the order of its
domain. On naturals these are consecutive runs. On reals these are the
connected components. -/
def runs {D : Type*} [LinearOrder D] (accepted : Set D) : Set (Set D) :=
  Set.ordConnectedComponent accepted '' accepted

private abbrev WindowId (a m : Nat) := Option (Fin a × Fin (m / 2))

private def earlier {a m : Nat} : WindowId a m → WindowId a m → Prop
  | none, some _ => True
  | some (j, t), some (h, u) => j < h ∨ j = h ∧ t < u
  | _, _ => False

private theorem window_trichotomy {a m : Nat} (i j : WindowId a m) :
    earlier i j ∨ i = j ∨ earlier j i := by
  cases i with
  | none => cases j <;> simp [earlier]
  | some i =>
    cases j with
    | none => simp [earlier]
    | some j =>
      obtain ⟨k, t⟩ := i
      obtain ⟨h, u⟩ := j
      rcases lt_trichotomy k h with kh | rfl | hk
      · exact Or.inl (Or.inl kh)
      · rcases lt_trichotomy t u with tu | rfl | ut
        · exact Or.inl (Or.inr ⟨rfl, tu⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, ut⟩))
      · exact Or.inr (Or.inr (Or.inl hk))

private noncomputable def leftEnd {a m : Nat} (p : Parameters) : WindowId a m → ℝ
  | none => 0
  | some (j, t) => B p m j (2 * t)

private noncomputable def rightEnd {a m : Nat} (p : Parameters) : WindowId a m → ℝ
  | none => p.h ^ 2 + (m : ℝ) ^ 2
  | some (j, t) => B p m j (2 * t + 1)

private noncomputable def priorGap {a m : Nat} (p : Parameters) : WindowId a m → ℝ
  | none => 0
  | some (j, t) => if t.val = 0 then A p m j else B p m j (2 * t - 1)

private theorem valid_window {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) (i : WindowId a m) :
    let p := parameters a m
    0 ≤ leftEnd p i ∧ leftEnd p i < rightEnd p i := by
  have v := bounds ha (by omega : 0 < m)
  cases i with
  | none =>
    exact ⟨le_rfl, by dsimp [leftEnd, rightEnd]; nlinarith only [sq_pos_of_pos v.hp, sq_nonneg (m : ℝ)]⟩
  | some i =>
    obtain ⟨j, t⟩ := i
    exact ⟨by dsimp [leftEnd, B]; positivity, window_nonempty (threshold_band ha (by omega)) j.isLt t.isLt⟩

private theorem gap_bounds {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m)
    (j : Fin a) (t : Fin (m / 2)) :
    let p := parameters a m
    A p m j ≤ priorGap p (some (j,t)) ∧ priorGap p (some (j,t)) < leftEnd p (some (j,t)) := by
  have band := threshold_band ha (by omega : 0 < m)
  dsimp [priorGap, leftEnd]
  split
  · exact ⟨le_rfl, (band.interior j j.isLt _ (by have := t.isLt; omega)).1⟩
  · exact ⟨(band.interior j j.isLt _ (by have := t.isLt; omega)).1.le,
      band.chain j j.isLt _ _ (by omega) (by have := t.isLt; omega)⟩

private theorem right_before_gap {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) {i j : WindowId a m}
    (ij : earlier i j) : rightEnd (parameters a m) i ≤ priorGap (parameters a m) j := by
  have v := bounds ha (by omega : 0 < m)
  have band := threshold_band ha (by omega : 0 < m)
  cases j with
  | none => cases i <;> contradiction
  | some j =>
    obtain ⟨j, u⟩ := j
    have beforeJ := (gap_bounds ha hm j u).1
    cases i with
    | none =>
      exact ((initial_bound v).le.trans (mono_to band.epochs (Nat.zero_le _) j.isLt.le)).trans beforeJ
    | some i =>
      obtain ⟨h, t⟩ := i
      rcases ij with hj | ⟨rfl, tu⟩
      · have last := (band.interior h h.isLt (2*t+1) (by have := t.isLt; omega)).2
        exact (last.le.trans (mono_to band.epochs (Nat.succ_le_of_lt hj) j.isLt.le)).trans beforeJ
      · have un : u.val ≠ 0 := by change t.val < u.val at tu; omega
        simp only [priorGap, rightEnd, if_neg un]
        have le : 2 * t.val + 1 ≤ 2 * u.val - 1 := by change t.val < u.val at tu; omega
        rcases eq_or_lt_of_le le with eq | lt
        · rw [eq]
        · exact (band.chain h h.isLt _ _ lt (by have := u.isLt; omega)).le

private theorem description {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) (s : ℝ) :
    let p := parameters a m
    (0 ≤ s ∧ Accepts (contact p m s) a m) ↔
      ∃ i : WindowId a m, s ∈ Set.Ico (leftEnd p i) (rightEnd p i) := by
  have global := family_windows_iff ha hm s
  dsimp only at global ⊢
  rw [global]
  constructor
  · rintro ⟨nonneg, first | ⟨j, hj, t, ht, lo, hi⟩⟩
    · exact ⟨none, nonneg, first⟩
    · exact ⟨some (⟨j,hj⟩, ⟨t,ht⟩), lo, hi⟩
  · rintro ⟨i, lo, hi⟩
    refine ⟨(valid_window ha hm i).1.trans lo, ?_⟩
    cases i with
    | none => exact Or.inl hi
    | some i => exact Or.inr ⟨_, i.1.isLt, _, i.2.isLt, lo, hi⟩

private theorem sampled_count {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) {D : Type*} [LinearOrder D]
    (f : D → ℝ) (mono : StrictMono f) (S : Set D)
    (cover : ∀ x, x ∈ S ↔ ∃ i : WindowId a m,
      f x ∈ Set.Ico (leftEnd (parameters a m) i) (rightEnd (parameters a m) i))
    (sample : ∀ i : WindowId a m, ∃ x, f x ∈ Set.Ico (leftEnd (parameters a m) i) (rightEnd (parameters a m) i))
    (gapSample : ∀ j : Fin a, ∀ t : Fin (m / 2), ∃ z,
      priorGap (parameters a m) (some (j,t)) ≤ f z ∧ f z < leftEnd (parameters a m) (some (j,t))) :
    Nat.card (runs S) = 1 + a * (m / 2) := by
  let p := parameters a m
  let cell (i : WindowId a m) := f ⁻¹' Set.Ico (leftEnd p i) (rightEnd p i)
  have gap_le (i : WindowId a m) : priorGap p i ≤ leftEnd p i := by
    cases i with
    | none => exact le_rfl
    | some i => exact (gap_bounds ha hm i.1 i.2).2.le
  have separator {i j : WindowId a m} (ij : earlier i j) {x y : D} (hx : x ∈ cell i) (hy : y ∈ cell j) :
      ∃ z ∈ Set.uIcc x y, z ∉ S := by
    cases j with
    | none => cases i <;> contradiction
    | some jt =>
      obtain ⟨j,t⟩ := jt
      obtain ⟨z, before, after⟩ := gapSample j t
      refine ⟨z, Set.mem_uIcc_of_le (mono.le_iff_le.mp (hx.2.le.trans ((right_before_gap ha hm ij).trans before)))
        (mono.le_iff_le.mp (after.le.trans hy.1)), ?_⟩
      intro accepted
      obtain ⟨k, left, right⟩ := (cover z).1 accepted
      rcases window_trichotomy k (some (j,t)) with prior | rfl | later
      · exact (not_lt_of_ge ((right_before_gap ha hm prior).trans before)) right
      · exact (not_lt_of_ge left) after
      · exact (not_le_of_gt (after.trans ((valid_window ha hm _).2.trans_le
          ((right_before_gap ha hm later).trans (gap_le k))))) left
  have component {i : WindowId a m} {x : D} (hx : x ∈ cell i) : Set.ordConnectedComponent S x = cell i := by
    haveI : (cell i).OrdConnected := Set.ordConnected_Ico.preimage_mono mono.monotone
    refine Set.Subset.antisymm ?_ (Set.subset_ordConnectedComponent hx (fun y hy => (cover y).2 ⟨i,hy⟩))
    intro y hy
    obtain ⟨j, hj⟩ := (cover y).1 (Set.ordConnectedComponent_subset hy)
    rcases window_trichotomy i j with ij | rfl | ji
    · obtain ⟨z, between, absent⟩ := separator ij hx hj
      exact (absent (Set.mem_ordConnectedComponent.mp hy between)).elim
    · exact hj
    · obtain ⟨z, between, absent⟩ := separator ji hj hx
      exact (absent (Set.mem_ordConnectedComponent.mp (Set.mem_ordConnectedComponent_comm.mp hy) between)).elim
  have injective : Function.Injective cell := by
    intro i j eq
    obtain ⟨x, hx⟩ := sample i
    have hi : x ∈ cell i := hx
    have hj : x ∈ cell j := eq ▸ hi
    obtain ij | rfl | ji := window_trichotomy i j
    · obtain ⟨z, h, hz⟩ := separator ij hi hj
      have zx : z = x := by simpa only [Set.uIcc_self, Set.mem_singleton_iff] using h
      subst z
      exact (hz ((cover _).2 ⟨i,hi⟩)).elim
    · rfl
    · obtain ⟨z, h, hz⟩ := separator ji hj hi
      have zx : z = x := by simpa only [Set.uIcc_self, Set.mem_singleton_iff] using h
      subst z
      exact (hz ((cover _).2 ⟨i,hi⟩)).elim
  have eq : runs S = Set.range cell := by
    ext U
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := (cover x).1 hx
      exact ⟨i, (component hi).symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := sample i
      exact ⟨x, (cover x).2 ⟨i,hx⟩, component hx⟩
  rw [eq, ← Nat.card_congr (Equiv.ofInjective cell injective)]
  simp [WindowId, Nat.add_comm]

/-- Exact number of connected components in nonnegative real squared-radius
space, including the component that starts at zero. -/
theorem real_component_count {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) :
    Nat.card (runs {s : ℝ | 0 ≤ s ∧ Accepts (contact (parameters a m) m s) a m}) = 1 + a * (m / 2) := by
  apply sampled_count ha hm id strictMono_id _ (description ha hm)
  · intro i
    exact ⟨_, le_rfl, (valid_window ha hm i).2⟩
  · intro j t
    exact ⟨_, le_rfl, (gap_bounds ha hm j t).2⟩

/-- Exact number of complete integer-radius runs on the unbounded nonnegative
lattice input after the construction's fixed dilation by two. -/
theorem integer_run_count {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) :
    Nat.card (runs {r : Nat | Accepts (latticeContact a m ((r : ℝ) ^ 2)) a m}) = 1 + a * (m / 2) := by
  let f (r : Nat) := (r : ℝ) ^ 2 / 4
  have positive (r : Nat) : 0 ≤ f r := by dsimp [f]; positivity
  have increasing : StrictMono f := by
    intro r u ru
    have h := (sq_lt_sq₀ (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) u)).2
      (show (r : ℝ) < u by exact_mod_cast ru)
    dsimp [f]
    linarith
  apply sampled_count ha hm f increasing
  · intro r
    have desc := description ha hm (f r)
    dsimp only at desc
    rw [and_iff_right (positive r)] at desc
    simpa only [Set.mem_setOf_eq, lattice_contact, f] using desc
  · intro i
    cases i with
    | none =>
      refine ⟨0, positive _, ?_⟩
      have width := (valid_window ha hm (none : WindowId a m)).2
      simpa [f, leftEnd] using width
    | some i =>
      obtain ⟨j,t⟩ := i
      obtain ⟨r, lo, hi⟩ := integer_chain_cell ha (by omega : 0 < m) j.isLt (l := 2 * t) (by have := t.isLt; omega)
      exact ⟨r, by dsimp [f, leftEnd]; linarith, by dsimp [f, rightEnd]; linarith⟩
  · intro j t
    by_cases zero : t.val = 0
    · obtain ⟨r, lo, hi⟩ := integer_before_chain ha (by omega : 0 < m) j.isLt
      refine ⟨r, ?_, ?_⟩ <;> simp only [f, priorGap, leftEnd, zero, if_pos, mul_zero] <;> linarith
    · let l := 2 * t.val - 1
      have eq : l + 1 = 2 * t.val := by dsimp [l]; omega
      obtain ⟨r, lo, hi⟩ := integer_chain_cell ha (by omega : 0 < m) j.isLt
        (l := l) (by have := t.isLt; omega)
      rw [eq] at hi
      exact ⟨r, by simp only [f, priorGap, if_neg zero]; dsimp [l] at lo; linarith,
        by dsimp [f, leftEnd]; linarith⟩

private theorem topological_runs {D : Type*} [ConditionallyCompleteLinearOrder D] [DenselyOrdered D]
    [TopologicalSpace D] [OrderTopology D] (S : Set D) : connectedComponentIn S '' S = runs S := by
  apply Set.image_congr
  intro x hx
  haveI : (connectedComponentIn S x).OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  exact Set.Subset.antisymm (Set.subset_ordConnectedComponent (mem_connectedComponentIn hx)
    (connectedComponentIn_subset S x)) (Set.OrdConnected.isPreconnected (s := Set.ordConnectedComponent S x)
    inferInstance |>.subset_connectedComponentIn (Set.self_mem_ordConnectedComponent.2 hx) Set.ordConnectedComponent_subset)

/-- On real squared radii these runs are the nonempty topological connected
components of the accepted set. -/
theorem real_components {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) :
    let S := {s : ℝ | 0 ≤ s ∧ Accepts (contact (parameters a m) m s) a m}
    Nat.card (connectedComponentIn S '' S) = 1 + a * (m / 2) := by
  dsimp only
  rw [topological_runs]
  exact real_component_count ha hm

open scoped NNReal

/-- In physical radius units, the final lattice input has exactly the same
number of topological connected components on the nonnegative real axis. -/
theorem real_radius_components {a m : Nat} (ha : 0 < a) (hm : 2 ≤ m) :
    let S := {r : ℝ≥0 | Accepts (latticeContact a m ((r : ℝ) ^ 2)) a m}
    Nat.card (connectedComponentIn S '' S) = 1 + a * (m / 2) := by
  let f (r : ℝ≥0) := (r : ℝ) ^ 2 / 4
  have increasing : StrictMono f := by
    intro r u ru
    exact div_lt_div_of_pos_right ((sq_lt_sq₀ r.2 u.2).2 (show (r : ℝ) < u from ru)) (by norm_num)
  have sample (y : ℝ) (hy : 0 ≤ y) : ∃ r, f r = y := by
    refine ⟨⟨2 * Real.sqrt y, by positivity⟩, ?_⟩
    change (2 * Real.sqrt y) ^ 2 / 4 = y
    rw [mul_pow, Real.sq_sqrt hy]
    ring
  dsimp only
  rw [topological_runs]
  apply sampled_count ha hm f increasing
  · intro r
    have desc := description ha hm (f r)
    dsimp only at desc
    rw [and_iff_right (show 0 ≤ f r by dsimp [f]; positivity)] at desc
    simpa only [Set.mem_setOf_eq, lattice_contact, f] using desc
  · intro i
    obtain ⟨x, eq⟩ := sample _ (valid_window ha hm i).1
    exact ⟨x, eq.ge, eq.trans_lt (valid_window ha hm i).2⟩
  · intro j t
    obtain ⟨lo, hi⟩ := gap_bounds ha hm j t
    have nonneg : 0 ≤ A (parameters a m) m j := by dsimp [A]; positivity
    obtain ⟨x, eq⟩ := sample _ (nonneg.trans lo)
    exact ⟨x, eq.ge, eq.trans_lt hi⟩

/-- For each positive allowance the explicit family realizes the same
quadratic count on the nonnegative real radius axis and on the integer radius grid. -/
theorem optimized_family_counts (k : Nat) (hk : 0 < k) :
    let n := k + 2
    let t := (n + 2) / 4
    let a := n - 2 * t
    let m := 2 * t
    let realSet := {r : ℝ≥0 | Accepts (latticeContact a m ((r : ℝ) ^ 2)) a m}
    let integerSet := {r : Nat | Accepts (latticeContact a m ((r : ℝ) ^ 2)) a m}
    a + m - 2 = k ∧ Nat.card (connectedComponentIn realSet '' realSet) = 1 + n ^ 2 / 8 ∧
      Nat.card (runs integerSet) = 1 + n ^ 2 / 8 := by
  let n := k + 2
  let t := (n + 2) / 4
  let a := n - 2 * t
  have ⟨ha, hm, sum, product⟩ := optimized_counts k hk
  change 0 < a at ha
  change 2 ≤ 2 * t at hm
  change a + 2 * t = k + 2 at sum
  change a * t = n ^ 2 / 8 at product
  have real := real_radius_components ha hm
  have integer := integer_run_count ha hm
  have divide : (2 * t) / 2 = t := by omega
  dsimp only at real ⊢
  rw [divide, product] at real integer
  exact ⟨by change a + 2 * t - 2 = k; omega, real, integer⟩

/-- No affine function of the allowance bounds the number of accepted
integer-radius runs of the sorted planar families. -/
theorem no_affine_run_bound (slope offset : Nat) :
    ∃ k a m : Nat, 0 < k ∧ a + m - 2 = k ∧
      slope * k + offset < Nat.card (runs {r : Nat | Accepts (latticeContact a m ((r : ℝ) ^ 2)) a m}) := by
  obtain ⟨k, hk, large⟩ := quadratic_exceeds_affine slope offset
  obtain ⟨allowance, _, integer⟩ := optimized_family_counts k hk
  exact ⟨k, _, _, hk, allowance, integer ▸ large⟩

end Planar

end Navier.Film.RadiusEpochs

/-- info: 'Navier.Film.RadiusEpochs.epoch_anchors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Film.RadiusEpochs.epoch_anchors

/-- info: 'Navier.Film.RadiusEpochs.Planar.lattice_windows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Film.RadiusEpochs.Planar.lattice_windows_iff

/-- info: 'Navier.Film.RadiusEpochs.Planar.optimized_family_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Film.RadiusEpochs.Planar.optimized_family_counts

/-- info: 'Navier.Film.RadiusEpochs.Planar.no_affine_run_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Film.RadiusEpochs.Planar.no_affine_run_bound
