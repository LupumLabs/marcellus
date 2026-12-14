import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Sign.Defs
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Complete root coverage for the compliance line

The inputs are reconstructed rational polynomials and verified counts of their
distinct real roots. Each ordered open isolator has one seed root. Local and
total counts prove coverage, and a gcd count identifies coincident roots. The
resulting sign table uses rational evaluations on both sides of every section
and gives exact answers for predicates on the reconstructed column signs.
-/

namespace Max.BranchHeatRootCover

open Polynomial Set
open scoped BigOperators

set_option autoImplicit false

abbrev Columns (k : ℕ) := Fin k → ℚ[X]
abbrev Cell (n : ℕ) := Fin n ⊕ Fin (n + 1)

noncomputable def realEval (p : ℚ[X]) (x : ℝ) : ℝ := (p.map (Rat.castHom ℝ)).eval x

@[simp] theorem realEval_rat (p : ℚ[X]) (x : ℚ) :
    realEval p x = ((p.eval x : ℚ) : ℝ) := by
  simpa only [realEval, Rat.coe_castHom] using
    (Polynomial.eval_map_apply (p := p) (Rat.castHom ℝ) x)

/-- The all-real zero polynomial is represented by its constant zero sign. -/
theorem identically_zero_iff (p : ℚ[X]) : (∀ x, realEval p x = 0) ↔ p = 0 := by
  constructor
  · intro h
    have mapped : p.map (Rat.castHom ℝ) = 0 :=
      Polynomial.zero_of_eval_zero _ h
    exact (Polynomial.map_eq_zero_iff (Rat.cast_injective (α := ℝ))).mp mapped
  · rintro rfl x
    simp [realEval]

/-- The finite set of distinct roots used for nonzero columns. -/
noncomputable def realRoots (p : ℚ[X]) : Finset ℝ := by
  classical
  exact (p.map (Rat.castHom ℝ)).roots.toFinset

theorem mem_realRoots {p : ℚ[X]} {x : ℝ} (hp : p ≠ 0) :
    x ∈ realRoots p ↔ realEval p x = 0 := by
  classical
  have hmap : p.map (Rat.castHom ℝ) ≠ 0 := Polynomial.map_ne_zero hp
  simp only [realRoots, Multiset.mem_toFinset, Polynomial.mem_roots hmap, IsRoot, realEval]

structure Isolator (k : ℕ) where
  seed : Fin k
  lo : ℚ
  hi : ℚ
  proper : lo < hi

def Isolator.interval {k : ℕ} (record : Isolator k) : Set ℝ :=
  Ioo (record.lo : ℝ) (record.hi : ℝ)

def Isolator.midpoint {k : ℕ} (record : Isolator k) : ℚ := (record.lo + record.hi) / 2

theorem Isolator.midpoint_mem {k : ℕ} (record : Isolator k) :
    (record.midpoint : ℝ) ∈ record.interval := by
  change (record.lo : ℝ) < (record.midpoint : ℝ) ∧ (record.midpoint : ℝ) < (record.hi : ℝ)
  constructor <;> exact_mod_cast (by unfold Isolator.midpoint; linarith [record.proper])

noncomputable def intervalRoots {k : ℕ} (p : ℚ[X]) (record : Isolator k) : Finset ℝ := by
  classical
  exact (realRoots p).filter (· ∈ record.interval)

theorem mem_intervalRoots {k : ℕ} {record : Isolator k} {p : ℚ[X]} {x : ℝ} (hp : p ≠ 0) :
    x ∈ intervalRoots p record ↔ realEval p x = 0 ∧ x ∈ record.interval := by
  classical
  simp only [intervalRoots, Finset.mem_filter, mem_realRoots hp]

private theorem realEval_gcd_iff {f g : ℚ[X]} {x : ℝ} :
    realEval (EuclideanDomain.gcd f g) x = 0 ↔ realEval f x = 0 ∧ realEval g x = 0 := by
  simpa only [realEval, ← Polynomial.eval₂_eq_eval_map] using
    (Polynomial.root_gcd_iff_root_left_right (ϕ := Rat.castHom ℝ) (f := f) (g := g) (α := x))

private theorem realEval_sign_rational (p : ℚ[X]) (x : ℚ) :
    SignType.sign (realEval p x) = SignType.sign (p.eval x) := by
  simp only [realEval_rat, sign_apply, Rat.cast_pos, Rat.cast_lt_zero]

noncomputable def signsAt {k : ℕ} (p : Columns k) (x : ℝ) : Fin k → SignType :=
  fun j => SignType.sign (realEval (p j) x)

private theorem sign_constant_of_no_zero {p : ℚ[X]} {s : Set ℝ} (interval : s.OrdConnected)
    (noZero : ∀ ⦃x⦄, x ∈ s → realEval p x ≠ 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    SignType.sign (realEval p x) = SignType.sign (realEval p y) := by
  have continuous : Continuous (realEval p) := (p.map (Rat.castHom ℝ)).continuous
  have noCross : (0 : ℝ) ∉ uIcc (realEval p x) (realEval p y) := by
    intro hz
    obtain ⟨z, hxy, hzero⟩ := intermediate_value_uIcc continuous.continuousOn hz
    exact noZero (interval.uIcc_subset hx hy hxy) hzero
  rcases lt_or_gt_of_ne (noZero hx) with hneg | hpos <;>
    rcases lt_or_gt_of_ne (noZero hy) with hneg' | hpos'
  · rw [sign_neg hneg, sign_neg hneg']
  · exact False.elim (noCross (Icc_subset_uIcc ⟨hneg.le, hpos'.le⟩))
  · rw [uIcc_comm] at noCross
    exact False.elim (noCross (Icc_subset_uIcc ⟨hneg'.le, hpos.le⟩))
  · rw [sign_pos hpos, sign_pos hpos']

/-- Adjacent interval checks suffice for the pairwise order used by the proof. -/
theorem ordered_of_adjacent {k n : ℕ} (records : Fin n → Isolator k)
    (adjacent : ∀ i j, i.val + 1 = j.val → (records i).hi ≤ (records j).lo) :
    ∀ ⦃i j⦄, i < j → (records i).hi ≤ (records j).lo := by
  intro i j hij
  induction h : j.val using Nat.strong_induction_on generalizing j with
  | h m ih =>
    by_cases step : i.val + 1 = j.val
    · exact adjacent i j step
    · let prev : Fin n := ⟨j.val - 1, by omega⟩
      have before : prev.val < m := by dsimp [prev]; omega
      have after : i < prev := by change i.val < j.val - 1; omega
      have step' : prev.val + 1 = j.val := by dsimp [prev]; omega
      exact (ih prev.val before (j := prev) after rfl).trans
        ((records prev).proper.le.trans (adjacent prev j step'))

/-- Values recomputed by the root counter and their exact semantic checks.
The gcd is taken over the reconstructed rational columns. -/
structure VerifiedCover {k : ℕ} (p : Columns k) (n : ℕ) where
  records : Fin n → Isolator k
  nonzero : ∀ j, p j ≠ 0
  ordered : ∀ ⦃i j⦄, i < j → (records i).hi ≤ (records j).lo
  endpoints : ∀ i j, (p j).eval (records i).lo ≠ 0 ∧ (p j).eval (records i).hi ≠ 0
  total : Fin k → ℕ
  localCount : Fin n → Fin k → ℕ
  gcdCount : Fin n → Fin k → ℕ
  total_correct : ∀ j, total j = (realRoots (p j)).card
  local_correct : ∀ i j, localCount i j = (intervalRoots (p j) (records i)).card
  gcd_correct : ∀ i j, localCount i j = 1 → gcdCount i j =
    (intervalRoots (EuclideanDomain.gcd (p j) (p (records i).seed)) (records i)).card
  seed_count : ∀ i, localCount i (records i).seed = 1
  local_le_one : ∀ i j, localCount i j ≤ 1
  gcd_count : ∀ i j, localCount i j = 1 → gcdCount i j = 1
  count_sum : ∀ j, (∑ i, localCount i j) = total j

namespace VerifiedCover

variable {k n : ℕ} {p : Columns k} (cover : VerifiedCover p n)

theorem endpoints_nonroot (i : Fin n) (j : Fin k) :
    realEval (p j) (cover.records i).lo ≠ 0 ∧ realEval (p j) (cover.records i).hi ≠ 0 := by
  simpa only [realEval_rat, Rat.cast_ne_zero] using cover.endpoints i j

theorem seed_unique (i : Fin n) :
    ∃! x, realEval (p (cover.records i).seed) x = 0 ∧ x ∈ (cover.records i).interval := by
  have one := (cover.local_correct i (cover.records i).seed).symm.trans (cover.seed_count i)
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp one
  have mem (y : ℝ) : y ∈ intervalRoots (p (cover.records i).seed) (cover.records i) ↔ y = x := by
    rw [hx, Finset.mem_singleton]
  simp_rw [← mem_intervalRoots (cover.nonzero (cover.records i).seed)]
  exact ⟨x, (mem x).mpr rfl, fun y hy => (mem y).mp hy⟩

noncomputable def root (i : Fin n) : ℝ := Classical.choose (cover.seed_unique i).exists

theorem root_spec (i : Fin n) :
    realEval (p (cover.records i).seed) (cover.root i) = 0 ∧
      cover.root i ∈ (cover.records i).interval := Classical.choose_spec (cover.seed_unique i).exists

theorem eq_root_of_seed {i : Fin n} {x : ℝ}
    (hx : realEval (p (cover.records i).seed) x = 0) (hi : x ∈ (cover.records i).interval) :
    x = cover.root i := (cover.seed_unique i).unique ⟨hx, hi⟩ (cover.root_spec i)

theorem root_strictMono : StrictMono cover.root := by
  intro i j hij
  have bound : ((cover.records i).hi : ℝ) ≤ ((cover.records j).lo : ℝ) := by
    exact_mod_cast cover.ordered hij
  exact (cover.root_spec i).2.2.trans (bound.trans_lt (cover.root_spec j).2.1)

private theorem intervals_disjoint {i j : Fin n} (hij : i ≠ j) :
    Disjoint (cover.records i).interval (cover.records j).interval := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have order : ((cover.records i).hi : ℝ) ≤ ((cover.records j).lo : ℝ) := by
      exact_mod_cast cover.ordered h
    exact hi.2.not_ge (order.trans hj.1.le)
  · have order : ((cover.records j).hi : ℝ) ≤ ((cover.records i).lo : ℝ) := by
      exact_mod_cast cover.ordered h
    exact hj.2.not_ge (order.trans hi.1.le)

/-- The checked sum of disjoint local counts accounts for every real root. -/
theorem all_roots_covered (j : Fin k) :
    (Finset.univ.biUnion fun i => intervalRoots (p j) (cover.records i)) = realRoots (p j) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1
  · rw [Finset.card_biUnion]
    · simp_rw [← cover.local_correct]
      rw [cover.count_sum, cover.total_correct]
    · intro i _ j' _ hij
      change Disjoint (intervalRoots (p j) (cover.records i)) (intervalRoots (p j) (cover.records j'))
      rw [Finset.disjoint_left]
      intro x hi hj
      exact Set.disjoint_left.mp (cover.intervals_disjoint hij)
        (mem_intervalRoots (cover.nonzero j) |>.mp hi |>.2)
        (mem_intervalRoots (cover.nonzero j) |>.mp hj |>.2)

/-- A nonzero local count has certified coincidence with the unique seed. -/
theorem root_zero_of_count {i : Fin n} {j : Fin k} (h : cover.localCount i j = 1) :
    realEval (p j) (cover.root i) = 0 := by
  let g := EuclideanDomain.gcd (p j) (p (cover.records i).seed)
  have count : (intervalRoots g (cover.records i)).card = 1 :=
    (cover.gcd_correct i j h).symm.trans (cover.gcd_count i j h)
  have nonzero : g ≠ 0 := fun hzero =>
    cover.nonzero j (EuclideanDomain.gcd_eq_zero_iff.mp hzero).1
  have someRoot := Finset.card_pos.mp (by rw [count]; exact Nat.one_pos)
  obtain ⟨x, hx⟩ := someRoot
  obtain ⟨hz, hi⟩ := (mem_intervalRoots nonzero).mp hx
  have common := realEval_gcd_iff.mp hz
  exact (cover.eq_root_of_seed common.2 hi) ▸ common.1

theorem no_root_in_interval {i : Fin n} {j : Fin k} (h : cover.localCount i j = 0) :
    ∀ ⦃x⦄, x ∈ (cover.records i).interval → realEval (p j) x ≠ 0 := by
  intro x hi hx
  have mem := (mem_intervalRoots (cover.nonzero j)).mpr ⟨hx, hi⟩
  have pos := Finset.card_pos.mpr ⟨x, mem⟩
  rw [← cover.local_correct i j, h] at pos
  exact (Nat.lt_irrefl 0) pos

theorem root_zero_iff_count (i : Fin n) (j : Fin k) :
    realEval (p j) (cover.root i) = 0 ↔ cover.localCount i j = 1 := by
  refine ⟨fun hx => ?_, cover.root_zero_of_count⟩
  have notzero : cover.localCount i j ≠ 0 := fun h =>
    cover.no_root_in_interval h (cover.root_spec i).2 hx
  exact Nat.le_antisymm (cover.local_le_one i j) (Nat.one_le_iff_ne_zero.mpr notzero)

/-- Every column root is one of the isolated sections. -/
theorem root_of_zero {x : ℝ} {j : Fin k} (hx : realEval (p j) x = 0) :
    ∃ i, x = cover.root i := by
  classical
  have mem := (mem_realRoots (cover.nonzero j)).mpr hx
  rw [← cover.all_roots_covered j] at mem
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp mem
  have pos := Finset.card_pos.mpr ⟨x, hi⟩
  rw [← cover.local_correct] at pos
  have one : cover.localCount i j = 1 := Nat.le_antisymm (cover.local_le_one i j) pos
  have rootMem := (mem_intervalRoots (cover.nonzero j)).mpr
    ⟨cover.root_zero_of_count one, (cover.root_spec i).2⟩
  obtain ⟨a, eq⟩ := Finset.card_eq_one.mp ((cover.local_correct i j).symm.trans one)
  rw [eq, Finset.mem_singleton] at hi rootMem
  exact ⟨i, hi.trans rootMem.symm⟩

/-- With the physical guard columns present, both compliance endpoints have sections. -/
theorem guard_sections {zeroColumn oneColumn : Fin k}
    (hz : p zeroColumn = X) (ho : p oneColumn = X - 1) :
    (∃ i, (0 : ℝ) = cover.root i) ∧ (∃ i, (1 : ℝ) = cover.root i) := by
  exact ⟨cover.root_of_zero (j := zeroColumn) (by simp [realEval, hz]),
    cover.root_of_zero (j := oneColumn) (by simp [realEval, ho])⟩

/-- The `s`-th sector has exactly the roots with index below `s` on its left. -/
def sector (s : Fin (n + 1)) : Set ℝ :=
  {x | (∀ i : Fin n, i.val < s.val → cover.root i < x) ∧
       (∀ i : Fin n, s.val ≤ i.val → x < cover.root i)}

/-- A rational sample from the two neighbouring isolator endpoints or the relevant tail. -/
def sectorSample (s : Fin (n + 1)) : ℚ :=
  if head : s.val = 0 then
    if nonempty : 0 < n then (cover.records ⟨0, nonempty⟩).lo - 1 else 0
  else
    let prev := cover.records ⟨s.val - 1, by have := s.isLt; omega⟩
    if next : s.val < n then (prev.hi + (cover.records ⟨s.val, next⟩).lo) / 2 else prev.hi + 1

@[simp] theorem sectorSample_empty {emptyCover : VerifiedCover p 0} (s : Fin 1) :
    emptyCover.sectorSample s = 0 := by
  simp [sectorSample]

private theorem lo_mono : Monotone fun i => (cover.records i).lo := by
  intro i j h
  rcases h.lt_or_eq with h | rfl
  · exact (cover.records i).proper.le.trans (cover.ordered h)
  · exact le_rfl

private theorem hi_mono : Monotone fun i => (cover.records i).hi := by
  intro i j h
  rcases h.lt_or_eq with h | rfl
  · exact (cover.ordered h).trans (cover.records j).proper.le
  · exact le_rfl

private theorem sample_bounds (s : Fin (n + 1)) :
    (∀ i : Fin n, i.val < s.val → (cover.records i).hi ≤ cover.sectorSample s) ∧
    (∀ i : Fin n, s.val ≤ i.val → cover.sectorSample s ≤ (cover.records i).lo) := by
  by_cases head : s.val = 0
  · refine ⟨fun i hi => False.elim (by omega), fun i _ => ?_⟩
    have positive : 0 < n := Nat.zero_lt_of_lt i.isLt
    simp only [sectorSample, dif_pos head, dif_pos positive]
    exact (sub_le_self _ (by norm_num)).trans <| cover.lo_mono (show (⟨0, positive⟩ : Fin n) ≤ i
      from Nat.zero_le _)
  · let prev : Fin n := ⟨s.val - 1, by have := s.isLt; omega⟩
    have before (i : Fin n) (hi : i.val < s.val) : i ≤ prev := by
      change i.val ≤ s.val - 1
      omega
    by_cases next : s.val < n
    · let following : Fin n := ⟨s.val, next⟩
      have h : prev < following := by change s.val - 1 < s.val; omega
      have gap := cover.ordered h
      rw [show cover.sectorSample s = ((cover.records prev).hi + (cover.records following).lo) / 2 by
        simp [sectorSample, head, next, prev, following]]
      exact ⟨fun i hi => (cover.hi_mono (before i hi)).trans (by linarith),
        fun i hi => (show ((cover.records prev).hi + (cover.records following).lo) / 2 ≤
          (cover.records following).lo by linarith).trans (cover.lo_mono (show following ≤ i from hi))⟩
    · rw [show cover.sectorSample s = (cover.records prev).hi + 1 by simp [sectorSample, head, next, prev]]
      exact ⟨fun i hi => (cover.hi_mono (before i hi)).trans (by linarith),
        fun i hi => False.elim (next (hi.trans_lt i.isLt))⟩

theorem sample_mem_sector (s : Fin (n + 1)) : (cover.sectorSample s : ℝ) ∈ cover.sector s := by
  have bounds := cover.sample_bounds s
  refine ⟨fun i hi => (cover.root_spec i).2.2.trans_le ?_,
    fun i hi => lt_of_le_of_lt ?_ (cover.root_spec i).2.1⟩
  · exact_mod_cast bounds.1 i hi
  · exact_mod_cast bounds.2 i hi

theorem sector_no_root {s : Fin (n + 1)} {x : ℝ} (hx : x ∈ cover.sector s) (j : Fin k) :
    realEval (p j) x ≠ 0 := by
  intro hz
  obtain ⟨i, rfl⟩ := cover.root_of_zero hz
  rcases lt_or_ge i.val s.val with h | h
  · exact (lt_irrefl _) (hx.1 i h)
  · exact (lt_irrefl _) (hx.2 i h)

theorem sectorSample_nonroot (s : Fin (n + 1)) (j : Fin k) : (p j).eval (cover.sectorSample s) ≠ 0 := by
  have none := cover.sector_no_root (cover.sample_mem_sector s) j
  rwa [realEval_rat, Rat.cast_ne_zero] at none

theorem sector_ordConnected (s : Fin (n + 1)) : (cover.sector s).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  exact ⟨fun i hi => (hx.1 i hi).trans_le hz.1, fun i hi => hz.2.trans_lt (hy.2 i hi)⟩

noncomputable def cell (i : Cell n) : Set ℝ :=
  i.elim (fun j => {cover.root j}) cover.sector

private theorem sector_of_not_root {x : ℝ} (noRoot : ∀ i, x ≠ cover.root i) :
    ∃ s, x ∈ cover.sector s := by
  classical
  let left := Finset.univ.filter fun i => cover.root i < x
  have mem_left (i : Fin n) : i ∈ left ↔ cover.root i < x := by simp [left]
  have left_or_right (i : Fin n) : cover.root i < x ∨ x < cover.root i :=
    lt_or_gt_of_ne (noRoot i).symm
  by_cases nonempty : left.Nonempty
  · let last := left.max' nonempty
    have last_lt : cover.root last < x := (mem_left last).mp (left.max'_mem nonempty)
    refine ⟨⟨last.val + 1, Nat.succ_lt_succ last.isLt⟩, ?_, ?_⟩
    · intro i hi
      have leLast : i ≤ last := by change i.val ≤ last.val; change i.val < last.val + 1 at hi; omega
      exact (cover.root_strictMono.monotone leLast).trans_lt last_lt
    · intro i hi
      refine (left_or_right i).resolve_left fun lt => ?_
      have leLast : i.val ≤ last.val := left.le_max' i ((mem_left i).mpr lt)
      change last.val + 1 ≤ i.val at hi
      omega
  · refine ⟨0, fun i hi => False.elim (by change i.val < 0 at hi; omega), fun i _ => ?_⟩
    exact (left_or_right i).resolve_left fun h => nonempty ⟨i, (mem_left i).mpr h⟩

private theorem eq_of_mem_sectors {s t : Fin (n + 1)} {x : ℝ}
    (hs : x ∈ cover.sector s) (ht : x ∈ cover.sector t) : s = t := by
  by_contra ne
  have incompatible {a b : Fin (n + 1)} (ab : a < b) (ha : x ∈ cover.sector a)
      (hb : x ∈ cover.sector b) : False := by
    let i : Fin n := ⟨a.val, by have := b.isLt; omega⟩
    exact (ha.2 i le_rfl).not_ge (hb.1 i ab).le
  rcases lt_or_gt_of_ne ne with st | ts
  · exact incompatible st hs ht
  · exact incompatible ts ht hs

/-- The singleton sections and open sectors partition the whole real line. -/
theorem cell_partition (x : ℝ) : ∃! i, x ∈ cover.cell i := by
  classical
  have unique {i j : Cell n} (hi : x ∈ cover.cell i) (hj : x ∈ cover.cell j) : i = j := by
    cases i with
    | inl a =>
      change x = cover.root a at hi
      cases j with
      | inl b =>
        change x = cover.root b at hj
        exact congrArg Sum.inl (cover.root_strictMono.injective (hi.symm.trans hj))
      | inr s =>
        exact False.elim (cover.sector_no_root hj _ (hi.symm ▸ (cover.root_spec a).1))
    | inr s =>
      cases j with
      | inl a =>
        change x = cover.root a at hj
        exact False.elim (cover.sector_no_root hi _ (hj.symm ▸ (cover.root_spec a).1))
      | inr t => exact congrArg Sum.inr (cover.eq_of_mem_sectors hi hj)
  by_cases hr : ∃ i, x = cover.root i
  · obtain ⟨i, hi⟩ := hr
    exact ⟨.inl i, hi, fun j hj => unique hj hi⟩
  · obtain ⟨s, hs⟩ := cover.sector_of_not_root (fun i eq => hr ⟨i, eq⟩)
    exact ⟨.inr s, hs, fun j hj => unique hj hs⟩

/-- The sign at a seed root uses the local coincidence check or one rational evaluation. -/
def sectionSigns (i : Fin n) (j : Fin k) : SignType :=
  if cover.localCount i j = 1 then 0 else SignType.sign ((p j).eval (cover.records i).midpoint)

def sectorSigns (s : Fin (n + 1)) (j : Fin k) : SignType :=
  SignType.sign ((p j).eval (cover.sectorSample s))

def cellSigns (i : Cell n) : Fin k → SignType := i.elim cover.sectionSigns cover.sectorSigns

theorem sectionSigns_correct (i : Fin n) : cover.sectionSigns i = signsAt p (cover.root i) := by
  funext j
  by_cases h : cover.localCount i j = 1
  · simp only [sectionSigns, if_pos h, signsAt, cover.root_zero_of_count h, sign_zero]
  · have nroot : cover.localCount i j = 0 := by have := cover.local_le_one i j; omega
    have sign := sign_constant_of_no_zero ordConnected_Ioo (cover.no_root_in_interval nroot)
      (cover.records i).midpoint_mem (cover.root_spec i).2
    simpa only [sectionSigns, if_neg h, signsAt, realEval_sign_rational] using sign

theorem sectorSigns_correct {s : Fin (n + 1)} {x : ℝ} (hx : x ∈ cover.sector s) :
    cover.sectorSigns s = signsAt p x := by
  funext j
  have sign := sign_constant_of_no_zero (cover.sector_ordConnected s) (fun _ h => cover.sector_no_root h j)
    (cover.sample_mem_sector s) hx
  simpa only [sectorSigns, signsAt, realEval_sign_rational] using sign

theorem cellSigns_correct {i : Cell n} {x : ℝ} (hx : x ∈ cover.cell i) :
    cover.cellSigns i = signsAt p x := by
  cases i with
  | inl i =>
    change x = cover.root i at hx
    subst x
    exact cover.sectionSigns_correct i
  | inr s => exact cover.sectorSigns_correct hx

theorem cell_nonempty (i : Cell n) : (cover.cell i).Nonempty := by
  cases i with
  | inl i => exact ⟨cover.root i, rfl⟩
  | inr s => exact ⟨cover.sectorSample s, cover.sample_mem_sector s⟩

/-- A tested sign vector is realizable and every real point has a tested sign vector. -/
theorem exists_iff (accept : (Fin k → SignType) → Prop) :
    (∃ x : ℝ, accept (signsAt p x)) ↔ ∃ i : Cell n, accept (cover.cellSigns i) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi, _⟩ := cover.cell_partition x
    exact ⟨i, cover.cellSigns_correct hi ▸ hx⟩
  · rintro ⟨i, hi⟩
    obtain ⟨x, hx⟩ := cover.cell_nonempty i
    exact ⟨x, cover.cellSigns_correct hx ▸ hi⟩

theorem forall_iff (accept : (Fin k → SignType) → Prop) :
    (∀ x : ℝ, accept (signsAt p x)) ↔ ∀ i : Cell n, accept (cover.cellSigns i) := by
  constructor
  · intro h i
    obtain ⟨x, hx⟩ := cover.cell_nonempty i
    rw [cover.cellSigns_correct hx]
    exact h x
  · intro h x
    obtain ⟨i, hi, _⟩ := cover.cell_partition x
    rw [← cover.cellSigns_correct hi]
    exact h i

def anyCell (accept : (Fin k → SignType) → Bool) : Bool :=
  decide (∃ i : Cell n, accept (cover.cellSigns i) = true)

/-- The finite Boolean decision has the exact existential semantics on the real line. -/
theorem anyCell_correct (accept : (Fin k → SignType) → Bool) :
    cover.anyCell accept = true ↔ ∃ x : ℝ, accept (signsAt p x) = true := by
  simp only [anyCell, decide_eq_true_eq]
  exact (cover.exists_iff fun signs => accept signs = true).symm

end VerifiedCover

private theorem rational_cut {n : ℕ} {roots : Fin n → ℝ} (order : StrictMono roots) (s : Fin (n + 1)) :
    ∃ q : ℚ, (∀ i : Fin n, i.val < s.val → roots i < (q : ℝ)) ∧
      (∀ i : Fin n, s.val ≤ i.val → (q : ℝ) < roots i) := by
  by_cases head : s.val = 0
  · by_cases positive : 0 < n
    · let first : Fin n := ⟨0, positive⟩
      obtain ⟨q, hq⟩ := exists_rat_lt (roots first)
      exact ⟨q, fun i hi => False.elim (by omega),
        fun i _ => hq.trans_le (order.monotone (show first ≤ i from Nat.zero_le _))⟩
    · have empty (i : Fin n) : False := positive (Nat.zero_lt_of_lt i.isLt)
      exact ⟨0, fun i _ => (empty i).elim, fun i _ => (empty i).elim⟩
  · let prev : Fin n := ⟨s.val - 1, by have := s.isLt; omega⟩
    have left (i : Fin n) (hi : i.val < s.val) : roots i ≤ roots prev := by
      apply order.monotone
      change i.val ≤ s.val - 1
      omega
    by_cases next : s.val < n
    · let following : Fin n := ⟨s.val, next⟩
      have h : prev < following := by change s.val - 1 < s.val; omega
      obtain ⟨q, hleft, hright⟩ := exists_rat_btwn (order h)
      exact ⟨q, fun i hi => (left i hi).trans_lt hleft,
        fun i hi => hright.trans_le (order.monotone (show following ≤ i from hi))⟩
    · obtain ⟨q, hq⟩ := exists_rat_gt (roots prev)
      exact ⟨q, fun i hi => (left i hi).trans_lt hq,
        fun i hi => False.elim (next (hi.trans_lt i.isLt))⟩

/-- Rational cuts between consecutive distinct real roots give a valid finite cover. -/
theorem exists_verifiedCover {k : ℕ} (p : Columns k) (nonzero : ∀ j, p j ≠ 0) :
    ∃ n, Nonempty (VerifiedCover p n) := by
  classical
  let all : Finset ℝ := Finset.univ.biUnion fun j => realRoots (p j)
  let roots : Fin all.card ↪o ℝ := all.orderEmbOfFin rfl
  have mem_all {x : ℝ} : x ∈ all ↔ ∃ j, realEval (p j) x = 0 := by
    simp only [all, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact exists_congr fun j => mem_realRoots (nonzero j)
  have root_index {x : ℝ} (hx : x ∈ all) : ∃ i, roots i = x := by
    change x ∈ Set.range roots
    rw [Finset.range_orderEmbOfFin]
    exact hx
  have seed_exists (i : Fin all.card) : ∃ j, realEval (p j) (roots i) = 0 :=
    mem_all.mp (Finset.orderEmbOfFin_mem all rfl i)
  choose seed seed_root using seed_exists
  choose cut between using rational_cut roots.strictMono
  have cut_order : StrictMono cut := by
    intro s t hst
    let i : Fin all.card := ⟨s.val, by have := t.isLt; omega⟩
    exact_mod_cast ((between s).2 i le_rfl).trans ((between t).1 i hst)
  let records (i : Fin all.card) : Isolator k :=
    ⟨seed i, cut i.castSucc, cut i.succ, cut_order (Fin.castSucc_lt_succ_iff.mpr le_rfl)⟩
  have in_record (i : Fin all.card) : roots i ∈ (records i).interval :=
    ⟨(between i.castSucc).2 i le_rfl, (between i.succ).1 i (Nat.lt_succ_self _)⟩
  have cut_nonroot (s : Fin (all.card + 1)) (j : Fin k) : (p j).eval (cut s) ≠ 0 := by
    intro hz
    have rz : realEval (p j) (cut s) = 0 := by rw [realEval_rat, hz, Rat.cast_zero]
    obtain ⟨i, hi⟩ := root_index (mem_all.mpr ⟨j, rz⟩)
    rcases lt_or_ge i.val s.val with h | h
    · exact ((between s).1 i h).ne hi
    · exact ((between s).2 i h).ne hi.symm
  have only_root (i : Fin all.card) {x : ℝ} (hx : x ∈ all) (hi : x ∈ (records i).interval) :
      x = roots i := by
    obtain ⟨j, rfl⟩ := root_index hx
    rcases lt_trichotomy j i with h | rfl | h
    · exact False.elim (hi.1.not_ge ((between i.castSucc).1 j h).le)
    · rfl
    · exact False.elim (hi.2.not_ge ((between i.succ).2 j (Nat.succ_le_of_lt h)).le)
  have col_in_record (i : Fin all.card) (j : Fin k) {x : ℝ}
      (h : x ∈ intervalRoots (p j) (records i)) : x = roots i := by
    obtain ⟨hz, hi⟩ := (mem_intervalRoots (nonzero j)).mp h
    exact only_root i (mem_all.mpr ⟨j, hz⟩) hi
  have local_le_one (i : Fin all.card) (j : Fin k) : (intervalRoots (p j) (records i)).card ≤ 1 :=
    Finset.card_le_one_iff.mpr fun hx hy => (col_in_record i j hx).trans (col_in_record i j hy).symm
  have seed_count (i : Fin all.card) : (intervalRoots (p (seed i)) (records i)).card = 1 := by
    apply Nat.le_antisymm (local_le_one i (seed i))
    exact Finset.card_pos.mpr ⟨roots i, (mem_intervalRoots (nonzero _)).mpr ⟨seed_root i, in_record i⟩⟩
  have common_count (i : Fin all.card) (j : Fin k) (h : (intervalRoots (p j) (records i)).card = 1) :
      (intervalRoots (EuclideanDomain.gcd (p j) (p (seed i))) (records i)).card = 1 := by
    have hp := Finset.card_pos.mp (show 0 < (intervalRoots (p j) (records i)).card by rw [h]; decide)
    obtain ⟨x, hx⟩ := hp
    have hz := ((mem_intervalRoots (nonzero j)).mp hx).1
    rw [col_in_record i j hx] at hz
    have gcd_nonzero : EuclideanDomain.gcd (p j) (p (seed i)) ≠ 0 :=
      fun hg => nonzero j (EuclideanDomain.gcd_eq_zero_iff.mp hg).1
    apply Finset.card_eq_one.mpr
    refine ⟨roots i, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact (mem_intervalRoots gcd_nonzero).mpr ⟨realEval_gcd_iff.mpr ⟨hz, seed_root i⟩, in_record i⟩
    · intro y hy
      obtain ⟨hg, hr⟩ := (mem_intervalRoots gcd_nonzero).mp hy
      exact only_root i (mem_all.mpr ⟨j, (realEval_gcd_iff.mp hg).1⟩) hr
  have count_sum (j : Fin k) : (∑ i : Fin all.card, (intervalRoots (p j) (records i)).card) =
      (realRoots (p j)).card := by
    have union : (Finset.univ.biUnion fun i => intervalRoots (p j) (records i)) = realRoots (p j) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_filter.mp hi).1
      · intro hx
        have hz := (mem_realRoots (nonzero j)).mp hx
        obtain ⟨i, rfl⟩ := root_index (mem_all.mpr ⟨j, hz⟩)
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          (mem_intervalRoots (nonzero j)).mpr ⟨hz, in_record i⟩⟩
    rw [← Finset.card_biUnion, union]
    intro i _ l _ ne
    change Disjoint (intervalRoots (p j) (records i)) (intervalRoots (p j) (records l))
    rw [Finset.disjoint_left]
    intro x hi hl
    exact ne (roots.injective ((col_in_record i j hi).symm.trans (col_in_record l j hl)))
  refine ⟨all.card, ⟨{
    records := records
    nonzero := nonzero
    ordered := fun {i j} h => cut_order.monotone (Fin.succ_le_castSucc_iff.mpr (show i < j from h))
    endpoints := fun i j => ⟨cut_nonroot i.castSucc j, cut_nonroot i.succ j⟩
    total := fun j => (realRoots (p j)).card
    localCount := fun i j => (intervalRoots (p j) (records i)).card
    gcdCount := fun i j => (intervalRoots (EuclideanDomain.gcd (p j) (p (seed i))) (records i)).card
    total_correct := fun _ => rfl
    local_correct := fun _ _ => rfl
    gcd_correct := fun _ _ _ => rfl
    seed_count := seed_count
    local_le_one := local_le_one
    gcd_count := common_count
    count_sum := count_sum }⟩⟩

namespace RepeatedRootContact

def columns : Columns 1 := fun _ => ⟨{
  support := {2}
  toFun := fun i => if i = 2 then 1 else 0
  mem_support_toFun := fun i => by by_cases h : i = 2 <;> simp [h] }⟩

private theorem columns_eq (j : Fin 1) : columns j = X ^ 2 := by
  rw [X_pow_eq_monomial]
  ext i
  by_cases h : i = 2 <;> simp [columns, coeff_monomial, h, eq_comm]

private def record : Isolator 1 := ⟨0, -1, 1, by norm_num⟩

private theorem roots : realRoots (X ^ 2 : ℚ[X]) = {0} := by
  classical
  ext x
  rw [mem_realRoots (pow_ne_zero _ X_ne_zero)]
  simp [realEval]

private theorem inside_roots : intervalRoots (X ^ 2 : ℚ[X]) record = {0} := by
  classical
  ext x
  simp only [intervalRoots, roots, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨And.left, fun h => ⟨h, h ▸ (by norm_num [record, Isolator.interval])⟩⟩

def cover : VerifiedCover columns 1 where
  records := fun _ => record
  nonzero := fun j => by rw [columns_eq]; exact pow_ne_zero _ X_ne_zero
  ordered := fun {i j} hij => False.elim (hij.ne (Subsingleton.elim i j))
  endpoints := fun _ _ => by norm_num [columns_eq, record]
  total := fun _ => 1
  localCount := fun _ _ => 1
  gcdCount := fun _ _ => 1
  total_correct := fun _ => by simp [columns_eq, roots]
  local_correct := fun _ _ => by simp [columns_eq, inside_roots]
  gcd_correct := fun _ _ _ => by simp [columns_eq, EuclideanDomain.gcd_self, inside_roots]
  seed_count := fun _ => rfl
  local_le_one := fun _ _ => le_rfl
  gcd_count := fun _ _ _ => rfl
  count_sum := fun _ => by simp

def acceptsZero (signs : Fin 1 → SignType) : Bool := decide (signs 0 = 0)

/-- The two open sectors both reject equality at a repeated root. The section accepts it. -/
theorem skipping_sections_misses_contact :
    (∃ x : ℝ, acceptsZero (signsAt columns x) = true) ∧
    acceptsZero (cover.sectionSigns 0) = true ∧
    (∀ s : Fin 2, acceptsZero (cover.sectorSigns s) = false) := by
  have yes : acceptsZero (cover.sectionSigns 0) = true := by
    simp [acceptsZero, cover, VerifiedCover.sectionSigns]
  have fit : ∃ x : ℝ, acceptsZero (signsAt columns x) = true :=
    (cover.exists_iff fun signs => acceptsZero signs = true).mpr ⟨.inl 0, yes⟩
  refine ⟨fit, yes, fun s => ?_⟩
  have no := cover.sectorSample_nonroot s 0
  simpa only [acceptsZero, VerifiedCover.sectorSigns, decide_eq_false_iff_not, sign_ne_zero] using no

end RepeatedRootContact

end Max.BranchHeatRootCover
