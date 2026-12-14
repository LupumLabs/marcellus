import Max.Heat.BranchHeatRootCover

/-! Sparse root incidence is exhaustive after global distinct-root accounting. -/

namespace Max.BranchHeatSparseCover

open BranchHeatRootCover
open Polynomial
open scoped BigOperators

set_option autoImplicit false

/-- The semantic obligations of a sparse replay. A native list decoder must
check uniqueness and preserve the order of the isolating intervals. -/
structure SparseEvidence {k : ℕ} (p : Columns k) (n : ℕ) where
  records : Fin n → Isolator k
  nonzero : ∀ j, p j ≠ 0
  adjacent : ∀ i j, i.val + 1 = j.val → (records i).hi ≤ (records j).lo
  members : Fin k → Finset (Fin n)
  seed_count : ∀ i, (intervalRoots (p (records i).seed) (records i)).card = 1
  seed_listed : ∀ i, i ∈ members (records i).seed
  distinct_total : ∀ j, (members j).card = (realRoots (p j)).card
  coincidence : ∀ i j, i ∈ members j → j ≠ (records i).seed →
    (intervalRoots (EuclideanDomain.gcd (p j) (p (records i).seed)) (records i)).card = 1

namespace SparseEvidence

variable {k n : ℕ} {p : Columns k} (e : SparseEvidence p n)

private theorem less_of_ordered {i j : Fin n} (before : i < j) {x y : ℝ}
    (atI : x ∈ (e.records i).interval) (atJ : y ∈ (e.records j).interval) : x < y := by
  have order : ((e.records i).hi : ℝ) ≤ (e.records j).lo := by
    exact_mod_cast ordered_of_adjacent e.records e.adjacent before
  exact atI.2.trans (order.trans_lt atJ.1)

private theorem seed_exists (i : Fin n) :
    ∃ x, intervalRoots (p (e.records i).seed) (e.records i) = {x} :=
  Finset.card_eq_one.mp (e.seed_count i)

private noncomputable def seedPoint (i : Fin n) : ℝ := Classical.choose (e.seed_exists i)

private theorem seed_point_spec (i : Fin n) :
    intervalRoots (p (e.records i).seed) (e.records i) = {e.seedPoint i} :=
  Classical.choose_spec (e.seed_exists i)

private theorem seed_root (i : Fin n) :
    realEval (p (e.records i).seed) (e.seedPoint i) = 0 ∧
      e.seedPoint i ∈ (e.records i).interval := by
  apply (mem_intervalRoots (e.nonzero _)).mp
  rw [e.seed_point_spec]
  exact Finset.mem_singleton_self _

private theorem seed_injective : Function.Injective e.seedPoint := by
  have ordered : StrictMono e.seedPoint := by
    intro i j before
    exact e.less_of_ordered before (e.seed_root i).2 (e.seed_root j).2
  exact ordered.injective

private theorem gcd_root {f g : ℚ[X]} {x : ℝ} :
    realEval (EuclideanDomain.gcd f g) x = 0 ↔ realEval f x = 0 ∧ realEval g x = 0 := by
  simpa only [realEval, ← Polynomial.eval₂_eq_eval_map] using
    (Polynomial.root_gcd_iff_root_left_right (ϕ := Rat.castHom ℝ) (f := f) (g := g) (α := x))

private theorem gcd_nonzero (i : Fin n) (j : Fin k) :
    EuclideanDomain.gcd (p j) (p (e.records i).seed) ≠ 0 :=
  fun invalid => e.nonzero j (EuclideanDomain.gcd_eq_zero_iff.mp invalid).1

private theorem gcd_count (i : Fin n) (j : Fin k) (member : i ∈ e.members j) :
    (intervalRoots (EuclideanDomain.gcd (p j) (p (e.records i).seed)) (e.records i)).card = 1 := by
  by_cases equal : j = (e.records i).seed
  · subst j
    let seed := (e.records i).seed
    have same : intervalRoots (EuclideanDomain.gcd (p seed) (p seed)) (e.records i) =
        intervalRoots (p seed) (e.records i) := by
      ext x
      rw [mem_intervalRoots (e.gcd_nonzero i seed), mem_intervalRoots (e.nonzero seed),
        gcd_root, and_self]
    rw [same]
    exact e.seed_count i
  · exact e.coincidence i j member equal

private theorem listed_root (i : Fin n) (j : Fin k) (member : i ∈ e.members j) :
    realEval (p j) (e.seedPoint i) = 0 := by
  let poly := EuclideanDomain.gcd (p j) (p (e.records i).seed)
  have card : (intervalRoots poly (e.records i)).card = 1 := e.gcd_count i j member
  obtain ⟨x, h⟩ := Finset.card_pos.mp (card.symm ▸ Nat.one_pos)
  have ⟨both, inside⟩ := (mem_intervalRoots (e.gcd_nonzero i j)).mp h
  obtain ⟨root, seed⟩ := gcd_root.mp both
  have hx := (mem_intervalRoots (e.nonzero (e.records i).seed)).mpr ⟨seed, inside⟩
  rw [e.seed_point_spec, Finset.mem_singleton] at hx
  exact hx ▸ root

private theorem all_roots_listed (j : Fin k) :
    (e.members j).image e.seedPoint = realRoots (p j) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_realRoots (e.nonzero j)).mpr (e.listed_root i j hi)
  · rw [Finset.card_image_of_injective _ e.seed_injective, e.distinct_total]

/-- Verified totals eliminate every unlisted column and interval combination.
The unique root in a listed interval is the seed, including at repeated roots. -/
private theorem local_membership (i : Fin n) (j : Fin k) (x : ℝ) :
    x ∈ intervalRoots (p j) (e.records i) ↔ x = e.seedPoint i ∧ i ∈ e.members j := by
  classical
  rw [mem_intervalRoots (e.nonzero j), ← mem_realRoots (e.nonzero j), ← e.all_roots_listed j]
  constructor
  · rintro ⟨member, inside⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp member
    have eq : i = l := by
      rcases lt_trichotomy i l with before | equal | after
      · exact (lt_irrefl _ (e.less_of_ordered before inside (e.seed_root _).2)).elim
      · exact equal
      · exact (lt_irrefl _ (e.less_of_ordered after (e.seed_root _).2 inside)).elim
    subst l
    exact ⟨rfl, hl⟩
  · rintro ⟨rfl, member⟩
    exact ⟨Finset.mem_image.mpr ⟨i, member, rfl⟩, (e.seed_root i).2⟩

private theorem at_ne_endpoints (i l : Fin n) :
    e.seedPoint i ≠ (e.records l).lo ∧ e.seedPoint i ≠ (e.records l).hi := by
  have inside := (e.seed_root i).2
  have proper : ((e.records l).lo : ℝ) < (e.records l).hi := by
    exact_mod_cast (e.records l).proper
  rcases lt_trichotomy i l with before | rfl | after
  · have order : ((e.records i).hi : ℝ) ≤ (e.records l).lo := by
      exact_mod_cast ordered_of_adjacent e.records e.adjacent before
    have below := inside.2.trans_le order
    exact ⟨below.ne, (below.trans proper).ne⟩
  · exact ⟨inside.1.ne', inside.2.ne⟩
  · have order : ((e.records l).hi : ℝ) ≤ (e.records i).lo := by
      exact_mod_cast ordered_of_adjacent e.records e.adjacent after
    have above := order.trans_lt inside.1
    exact ⟨(proper.trans above).ne', above.ne'⟩

private theorem endpoints (i : Fin n) (j : Fin k) :
    (p j).eval (e.records i).lo ≠ 0 ∧ (p j).eval (e.records i).hi ≠ 0 := by
  classical
  have lift (q : ℚ) (h : (p j).eval q = 0) : ∃ l, e.seedPoint l = (q : ℝ) := by
    have root : (q : ℝ) ∈ realRoots (p j) := by
      rw [mem_realRoots (e.nonzero j), realEval_rat, h, Rat.cast_zero]
    rw [← e.all_roots_listed j] at root
    obtain ⟨l, _, equal⟩ := Finset.mem_image.mp root
    exact ⟨l, equal⟩
  exact ⟨fun h => let ⟨l, eq⟩ := lift _ h; (e.at_ne_endpoints l i).1 eq,
    fun h => let ⟨l, eq⟩ := lift _ h; (e.at_ne_endpoints l i).2 eq⟩

/-- Sparse checks furnish the existing exact cover without arithmetic queries
for unlisted incidences or unrelated endpoints. -/
def toVerifiedCover : VerifiedCover p n where
  records := e.records
  nonzero := e.nonzero
  ordered := ordered_of_adjacent e.records e.adjacent
  endpoints := e.endpoints
  total j := (e.members j).card
  localCount i j := if i ∈ e.members j then 1 else 0
  gcdCount i j := if i ∈ e.members j then 1 else 0
  total_correct := e.distinct_total
  local_correct i j := by
    classical
    by_cases h : i ∈ e.members j
    · have same : intervalRoots (p j) (e.records i) = {e.seedPoint i} := by
        ext x
        simp [e.local_membership, h]
      simp [h, same]
    · have empty : intervalRoots (p j) (e.records i) = ∅ := by
        ext x
        simp [e.local_membership, h]
      simp [h, empty]
  gcd_correct i j h := by
    obtain member : i ∈ e.members j := by
      by_contra outside
      simp [outside] at h
    exact h.trans (e.gcd_count i j member).symm
  seed_count i := if_pos (e.seed_listed i)
  local_le_one i j := by split <;> decide
  gcd_count _ _ h := h
  count_sum j := by
    classical
    rw [← Finset.sum_filter]
    simp

end SparseEvidence

end Max.BranchHeatSparseCover
