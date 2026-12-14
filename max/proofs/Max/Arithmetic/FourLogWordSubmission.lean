import Max.Arithmetic.FourLogSubmission
import Max.Arithmetic.FourLogReplayNecessity
import Max.Arithmetic.FourLogWordSearch

/-!. Construct a least-product certificate on the actual input words.
Completeness is for six-minor replay followed by the span verifier. -/

namespace Max.Arithmetic.FourLogSubmission

open Aeneas Aeneas.Std Result MaxArithClosureSource CertVerdict
open FourLogProjection FourLogDescent FourLogMinors FourLogProducer FourLogSeed
open FourLogReplay FourLogDescentRefinement FourLogSpanRefinement FourLogSaturation

set_option autoImplicit false

structure Certificate where
  terms : four_log.FourLogTerms
  i : Usize
  j : Usize

def Certificate.accepted (d : Certificate) (p q c : Array I128 4#usize)
    (budget : four_log.FourLogBudget) : Prop :=
  ∃ plane out, four_log.verify_four_log_plane c d.terms budget = ok (Accept plane) ∧
    four_log_span.verify_four_log_span plane p q d.i d.j = ok (Accept out)

inductive Decision
  | found (d : Certificate)
  | infeasible
  | limit

variable {p q c : Array I128 4#usize} {budget : four_log.FourLogBudget}
  {w : four_log.FourLogTerms}

private def pairs : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def index (i : Fin 4) := Usize.ofNat i.val (by have := i.isLt; scalar_tac)

private def pivot (p q : Array I128 4#usize) : Usize × Usize :=
  let ij := (pairs.find? fun ij => minor (vector p) (vector q) ij.1 ij.2 ≠ 0).getD (0, 1)
  (index ij.1, index ij.2)

private lemma pivot_spec (ind : Independent (vector p) (vector q)) :
    Pivot p q (pivot p q).1 (pivot p q).2 := by
  have val (i : Fin 4) : (index i).val = i.val := UScalar.ofNatCore_val_eq _
  have mem : ∀ i j, (i, j) ∈ pairs ↔ i < j := by decide
  unfold pivot
  cases eq : pairs.find? (fun ij => decide (minor (vector p) (vector q) ij.1 ij.2 ≠ 0)) with
  | some ij =>
    obtain ⟨i, j⟩ := ij
    have hn := List.find?_some eq
    simp only [Option.getD_some, Pivot, val]
    exact ⟨(mem _ _).mp (List.mem_of_find?_eq_some eq), i.isLt, j.isLt,
      of_decide_eq_true hn⟩
  | none =>
    obtain ⟨i, j, hlt, hi, hj, hne⟩ := exists_pivot_iff.mpr ind
    exact absurd (decide_eq_true hne)
      (List.find?_eq_none.mp eq (⟨i.val, hi⟩, ⟨j.val, hj⟩) ((mem _ _).mpr hlt))

private def certificate (p q : Array I128 4#usize) (t : Terms) (ht : Storable t) : Certificate :=
  let ij := pivot p q
  ⟨encodeStored t ht, ij.1, ij.2⟩

private lemma certificate_accepted (ind : Independent (vector p) (vector q)) {t : Terms}
    (ht : WordFits (vector p) (vector q) (vector c) (caps budget.base_heights)
      budget.max_exponent.val t) (hj : t.product (caps budget.base_heights) ≤
        budget.max_height_product.val) :
    (certificate p q t ht.2.store).accepted p q c budget := by
  let w := encodeStored t ht.2.store
  have hw : exactTerms w = t := exact_encodeStored _ _
  have wf : WordFits (vector p) (vector q) (vector c) (caps budget.base_heights)
    budget.max_exponent.val (exactTerms w) := hw.symm ▸ ht
  obtain ⟨⟨hc, he⟩, hr⟩ := wf
  obtain ⟨plane, hp⟩ := verify_four_log_plane_complete hc.relation.symm hc.first hc.second
    hc.coprime he hc.saturated (by rw [hw]; exact hj) hr.safe
  exact ⟨plane, ⟨plane, p, q⟩, hp, (verify_four_log_span_iff (verify_four_log_plane_sound hp)).mpr
    ⟨rfl, rfl, rfl, pivot_spec ind, hc.span⟩⟩

theorem Replays.wordFits (r : Replays p q c budget w) :
    WordFits (vector p) (vector q) (vector c) (caps budget.base_heights)
      budget.max_exponent.val (exactTerms w) ∧
      (exactTerms w).product (caps budget.base_heights) ≤ budget.max_height_product.val := by
  obtain ⟨_, _, _, _, hv, hs⟩ := r
  obtain ⟨ht, hj⟩ := fits_of_accept (verify_four_log_plane_sound hv) hs
  exact ⟨⟨ht, ⟨⟨w.x.hBounds, w.y.hBounds, fun i => (w.u.val[i.val]?.getD 0#i128).hBounds,
    fun i => (w.v.val[i.val]?.getD 0#i128).hBounds⟩, verify_four_log_plane_safe hv⟩⟩, hj⟩

theorem Replays.prepared (r : Replays p q c budget w) :
    ∃ s, prepare (vector p) (vector q) (vector c) = .ok s := by
  obtain ⟨_, i, j, _, hv, hs⟩ := r
  have hp := verify_four_log_plane_sound hv
  obtain ⟨_, _, _, _, pivot, _, member⟩ := verify_four_log_span_sound hp hs
  refine prepare_iff.mpr ⟨exists_pivot_iff.mp ⟨i, j, pivot⟩, member, ?_⟩
  rw [hp.reconstruct]
  obtain ⟨_, _, inv⟩ := hp.inverse
  exact fun _ hd => inv.primitive hp.primitive hd

/-- A successful certificate carries the actual pivot. Compare it to
every replay, including ones that use another pivot. -/
def Certificate.Optimal (d : Certificate) (p q c : Array I128 4#usize)
    (budget : four_log.FourLogBudget) : Prop :=
  d.accepted p q c budget ∧ ∀ w, Replays p q c budget w →
    (exactTerms d.terms).product (caps budget.base_heights) ≤
    (exactTerms w).product (caps budget.base_heights)

def Certificate.ofOptimum (p q c : Array I128 4#usize) (budget : four_log.FourLogBudget)
    (t : Terms) (ht : WordOptimum (vector p) (vector q) (vector c)
      (caps budget.base_heights) budget.max_exponent.val t) : Certificate :=
  certificate p q t ht.fits.2.store

theorem Certificate.optimal {t : Terms} (ind : Independent (vector p) (vector q))
    (ht : WordOptimum (vector p) (vector q) (vector c)
      (caps budget.base_heights) budget.max_exponent.val t)
    (hj : t.product (caps budget.base_heights) ≤ budget.max_height_product.val) :
    (ofOptimum p q c budget t ht).Optimal p q c budget := by
  refine ⟨certificate_accepted ind ht.fits hj, fun w hr => ?_⟩
  simp only [ofOptimum, certificate, exact_encodeStored]
  exact ht.minimum _ hr.wordFits.1

private def finish (s : Seed (vector p) (vector q) (vector c))
    (budget : four_log.FourLogBudget) (pairLimit : ℕ) (result : Outcome)
    (eq : s.searchWords (caps budget.base_heights) budget.max_exponent.val
      budget.max_height_product.val pairLimit = result) : Decision :=
  match result with
  | .found t => .found (Certificate.ofOptimum p q c budget t (by
      have spec := s.searchWords_spec (caps budget.base_heights) budget.max_exponent.val
        budget.max_height_product.val pairLimit
      rw [eq] at spec
      exact spec.1))
  | .infeasible => .infeasible
  | .limit => .limit

/-- Prepare the saturated plane, minimize under the machine contract and
encode a usable pivot. The limit counts exponent pairs in the fallback scan. -/
def construct (p q c : Array I128 4#usize) (budget : four_log.FourLogBudget) (pairLimit : ℕ) :
    Except InputError Decision :=
  match prepare (vector p) (vector q) (vector c) with
  | .error e => .error e
  | .ok s => .ok (finish s budget pairLimit _ rfl)

/-- Invalid raw input excludes every replay before any optimizer runs. -/
theorem invalid_excludes {e : InputError}
    (he : prepare (vector p) (vector q) (vector c) = .error e) :
    ∀ w, ¬ Replays p q c budget w := by
  intro w hr
  obtain ⟨s, hs⟩ := hr.prepared
  rw [he] at hs
  contradiction

/-- A resource limit is inconclusive. Invalid inputs and infeasibility both
exclude every accepted certificate on the given raw plane. -/
theorem construct_spec (p q c : Array I128 4#usize) (budget : four_log.FourLogBudget)
    (pairLimit : ℕ) :
    match construct p q c budget pairLimit with
    | .error e => prepare (vector p) (vector q) (vector c) = .error e ∧
        ∀ w, ¬ Replays p q c budget w
    | .ok .infeasible => ∀ w, ¬ Replays p q c budget w
    | .ok .limit => pairLimit < 4 * budget.max_exponent.val ^ 2
    | .ok (.found d) => d.accepted p q c budget ∧ ∀ w, Replays p q c budget w →
        (exactTerms d.terms).product (caps budget.base_heights) ≤
        (exactTerms w).product (caps budget.base_heights) := by
  unfold construct
  cases he : prepare (vector p) (vector q) (vector c) with
  | error e => exact ⟨rfl, invalid_excludes he⟩
  | ok s =>
    let h := caps budget.base_heights
    let E := budget.max_exponent.val
    let J := budget.max_height_product.val
    have spec := s.searchWords_spec h E J pairLimit
    generalize hx : s.searchWords h E J pairLimit = o at spec
    have eq : finish s budget pairLimit _ rfl = finish s budget pairLimit o hx := by
      subst o; rfl
    simp only [eq]
    cases o with
    | limit => exact spec.1
    | infeasible => exact fun w hr => spec ⟨exactTerms w, hr.wordFits⟩
    | found t =>
      exact Certificate.optimal s.rank spec.1 spec.2

/-- With sufficient pairs, construction succeeds exactly when some terms
and some ordered pivot pass both extracted verifiers. -/
theorem construct_iff (p q c : Array I128 4#usize) (budget : four_log.FourLogBudget)
    {pairLimit : ℕ} (enough : 4 * budget.max_exponent.val ^ 2 ≤ pairLimit) :
    (∃ d, construct p q c budget pairLimit = .ok (.found d)) ↔ ∃ w, Replays p q c budget w := by
  have spec := construct_spec p q c budget pairLimit
  cases eq : construct p q c budget pairLimit with
  | error e =>
    rw [eq] at spec
    exact iff_of_false (by simp) (not_exists.mpr spec.2)
  | ok result =>
    rw [eq] at spec
    cases result with
    | limit => exact absurd enough (not_le.mpr spec)
    | infeasible => exact iff_of_false (by simp) (not_exists.mpr spec)
    | found d =>
      obtain ⟨plane, out, hv, hs⟩ := spec.1
      exact iff_of_true ⟨d, rfl⟩ ⟨d.terms, plane, d.i, d.j, out, hv, hs⟩

-- A proper index-six sublattice with its only pivot in the final two rows.
#guard
  let p : Array I128 4#usize := ⟨[0#i128, 0#i128, 2#i128, 0#i128], rfl⟩
  let q : Array I128 4#usize := ⟨[0#i128, 0#i128, 1#i128, 3#i128], rfl⟩
  let c : Array I128 4#usize := ⟨[0#i128, 0#i128, 1#i128, 1#i128], rfl⟩
  let b := Orientation.budget
  match construct p q c b 0, construct p p c b 4, construct p q p b 4 with
  | .ok (.found d), .error .dependent, .error .imprimitive =>
    d.i.val == 2 && d.j.val == 3 && (exactTerms d.terms).product (caps b.base_heights) == 1
  | _, _, _ => false

-- The ordered minor at i128::MIN permits only one orientation.
#guard
  let w := Orientation.terms
  match construct w.u w.v Orientation.relation Orientation.budget 4 with
  | .ok (.found d) => minor (vector d.terms.u) (vector d.terms.v) 2 3 == -(2 ^ 127)
  | _ => false

open FourLogWidth

-- The exact optimum costs J. The first replayable witness costs J + 3.
#guard
  let p : Array I128 4#usize := ⟨[0#i128, 1#i128, (-2)#i128, 0#i128], rfl⟩
  let q : Array I128 4#usize := ⟨[1#i128, IScalar.ofInt (-(N : ℤ)), 0#i128, 0#i128], rfl⟩
  let c : Array I128 4#usize := ⟨[(-2)#i128, IScalar.ofInt (2 * N - 3 : ℤ), 6#i128, 0#i128], rfl⟩
  let b := fun j => { Orientation.budget with max_exponent := 3#u128, max_height_product := j }
  let run := fun j limit => construct p q c (b j) limit
  let cap := UScalar.ofNat (ty := .U128) (J + 3)
  match run cap 35, run (UScalar.ofNat (J + 2)) 36, run cap 36 with
  | .ok .limit, .ok .infeasible, .ok (.found d) => (exactTerms d.terms).product weights == J + 3
  | _, _, _ => false

end Max.Arithmetic.FourLogSubmission
