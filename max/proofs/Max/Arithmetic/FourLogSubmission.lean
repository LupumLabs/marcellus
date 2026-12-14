import Max.Arithmetic.FourLogConstructionBounds
import Max.Arithmetic.FourLogReplay
import Max.Arithmetic.FourLogSpanRefinement

/-!. Encode a constructed basis and replay both extracted checks. -/

namespace Max.Arithmetic.FourLogSubmission

open Aeneas Aeneas.Std Result MaxArithClosureSource CertVerdict
open FourLogProjection FourLogDescent FourLogMinors FourLogReduction FourLogProducer
open FourLogSeed FourLogCapacity FourLogWidth FourLogReplay
open FourLogDescentRefinement FourLogSpanRefinement

set_option autoImplicit false

private def column (z : Vector4) (hz : ∀ i, fits (z i)) : Array I128 4#usize :=
  ⟨[IScalar.ofIntCore (z 0) (hz 0), IScalar.ofIntCore (z 1) (hz 1),
    IScalar.ofIntCore (z 2) (hz 2), IScalar.ofIntCore (z 3) (hz 3)], rfl⟩

private theorem column_eq (z : Vector4) (hz : ∀ i, fits (z i)) : vector (column z hz) = z := by
  funext i
  fin_cases i <;> simp [column, vector, IScalar.ofInt_val_eq]

/-- No truncation. All four coordinates and both exponents are representable. -/
def encodeStored (t : Terms) (ht : Storable t) : four_log.FourLogTerms :=
  ⟨column t.u ht.u, column t.v ht.v, IScalar.ofIntCore t.x ht.x, IScalar.ofIntCore t.y ht.y⟩

theorem exact_encodeStored (t : Terms) (ht : Storable t) : exactTerms (encodeStored t ht) = t := by
  simp only [encodeStored, exactTerms, column_eq, IScalar.ofInt_val_eq]

def encode (t : Terms) (ht : Signed t) : four_log.FourLogTerms :=
  encodeStored t ⟨ht.exponents.1, ht.exponents.2, fun i => (ht.entries i).1,
    fun i => (ht.entries i).2⟩

theorem exact_encode (t : Terms) (ht : Signed t) : exactTerms (encode t ht) = t :=
  exact_encodeStored t _

variable {p q c : Array I128 4#usize} {budget : four_log.FourLogBudget}
  {w : four_log.FourLogTerms} {plane : four_log.VerifiedFourLogPlane}
  {i j : Usize} {out : four_log_span.VerifiedFourLogSpan}

/-- Use gcd-of-minors evidence for saturation and any nonzero source pivot
for the intended rational plane. -/
def Replays (p q c : Array I128 4#usize) (budget : four_log.FourLogBudget)
    (w : four_log.FourLogTerms) : Prop :=
  ∃ plane i j out, four_log.verify_four_log_plane c w budget = ok (Accept plane) ∧
    four_log_span.verify_four_log_span plane p q i j = ok (Accept out)

theorem replay_of_fits
    (hf : Fits (vector p) (vector q) (vector c) budget.max_exponent.val (exactTerms w))
    (hj : (exactTerms w).product (caps budget.base_heights) ≤ budget.max_height_product.val)
    (safe : Safe (caps budget.base_heights) (exactTerms w)) : Replays p q c budget w := by
  obtain ⟨ht, he⟩ := hf
  obtain ⟨plane, hp⟩ := verify_four_log_plane_complete ht.relation.symm ht.first ht.second
    ht.coprime he ht.saturated hj safe
  obtain ⟨i, j, out, hv⟩ :=
    (exists_accept_iff (p := p) (q := q) (verify_four_log_plane_sound hp)).mpr ht.span
  exact ⟨plane, i, j, out, hp, hv⟩

theorem fits_of_accept (hp : Plane c w budget plane)
    (hv : four_log_span.verify_four_log_span plane p q i j = ok (Accept out)) :
    Fits (vector p) (vector q) (vector c) budget.max_exponent.val (exactTerms w) ∧
    (exactTerms w).product (caps budget.base_heights) ≤ budget.max_height_product.val := by
  have hs := ((verify_four_log_span_iff hp).mp hv).2.2.2.2
  refine ⟨⟨⟨hs, content_eq_one_iff.mpr hp.inverse, hp.reconstruct.symm,
    Int.natAbs_pos.mp hp.x_pos, Int.natAbs_pos.mp hp.y_pos, hp.primitive⟩,
    max_le hp.x_le hp.y_le⟩, ?_⟩
  change cost _ (vector w.u) * cost _ (vector w.v) ≤ _
  rw [← hp.first, ← hp.second]
  exact hp.product

/-- Either saturation certificate, followed by a successful span check,
supplies a feasible competitor for the exact search. -/
theorem feasible_of_accept (hp : Plane c w budget plane)
    (hv : four_log_span.verify_four_log_span plane p q i j = ok (Accept out)) :
    Feasible (vector p) (vector q) (vector c) (caps budget.base_heights)
      budget.max_exponent.val budget.max_height_product.val :=
  ⟨exactTerms w, fits_of_accept hp hv⟩

variable (s : Seed (vector p) (vector q) (vector c))

/-- Infeasibility rules out every successful replay on the same plane.
A limit result does not imply this conclusion. -/
theorem infeasible_excludes {limit : ℕ}
    (hs : s.search (caps budget.base_heights) budget.max_exponent.val
      budget.max_height_product.val limit = .infeasible) (hp : Plane c w budget plane) :
    four_log_span.verify_four_log_span plane p q i j ≠ ok (Accept out) := by
  have spec := s.search_spec (caps budget.base_heights) budget.max_exponent.val
    budget.max_height_product.val limit
  rw [hs] at spec
  exact fun hv => spec (feasible_of_accept hp hv)

/-- Works for either search path when the returned terms meet the exact
machine bounds. -/
theorem found_replays {limit : ℕ}
    (hs : s.search (caps budget.base_heights) budget.max_exponent.val
      budget.max_height_product.val limit = .found (exactTerms w))
    (safe : Safe (caps budget.base_heights) (exactTerms w)) : Replays p q c budget w := by
  have spec := s.search_spec (caps budget.base_heights) budget.max_exponent.val
    budget.max_height_product.val limit
  rw [hs] at spec
  exact replay_of_fits spec.1.fits spec.2 safe

private lemma height_fits {z : Vector4} {h : Fin 4 → ℕ}
    (hz : ∀ i, (z i).natAbs ≤ 3174000) (hh : ∀ i, h i ≤ 16 * 10 ^ 15) :
    cost h z < 2 ^ 128 := by
  have term (i : Fin 4) := Nat.mul_le_mul (hz i) (hh i)
  exact (Nat.add_le_add (Nat.add_le_add (term 0) (term 1))
    (Nat.add_le_add (term 2) (term 3))).trans_lt (by decide)

/-- At either reported height scale, the signed and individual height
bounds follow from the geometry. The product cap is still required. -/
theorem minimum_replays (budget : four_log.FourLogBudget)
    (hh : ∀ i, 0 < caps budget.base_heights i)
    (scale : ∀ i, caps budget.base_heights i ≤ 16 * 10 ^ 15)
    (hb : supNorm (vector c) ≤ 10 ^ 31)
    (hd : MinorBound (vector p) (vector q) 3174000)
    (he : supNorm (vector c) ≤ budget.max_exponent.val)
    (hj : (s.minimum (caps budget.base_heights)).product (caps budget.base_heights) ≤
      budget.max_height_product.val) :
    ∃ w, s.search (caps budget.base_heights) budget.max_exponent.val
      budget.max_height_product.val 0 = .found (exactTerms w) ∧ Replays p q c budget w := by
  let t := s.minimum (caps budget.base_heights)
  have bounds := s.minimum_bounds hh hb hd
  have signed := bounds.signed le_rfl le_rfl
  have safe : Safe (caps budget.base_heights) t :=
    ⟨height_fits (fun i => (bounds.entries i).1) scale,
     height_fits (fun i => (bounds.entries i).2) scale,
     fun i => (signed.reconstruction i).1, fun i => (signed.reconstruction i).2,
     fun i j _ => signed.cross i j, fun i j _ => signed.minors i j⟩
  have hs := s.search_minimum _ 0 hh he hj
  change _ = Outcome.found t at hs
  rw [← exact_encode t signed] at hs safe
  exact ⟨encode t signed, hs, found_replays s hs safe⟩

/-- At scale 10^12 a uniform product budget suffices when the reduced
relation already uses both columns. This path visits no exponent pairs. -/
theorem standard_replays (budget : four_log.FourLogBudget)
    (hh : ∀ i, 0 < caps budget.base_heights i)
    (scale : ∀ i, caps budget.base_heights i ≤ 16 * 10 ^ 12)
    (hb : supNorm (vector c) ≤ 10 ^ 31)
    (hd : MinorBound (vector p) (vector q) 3174000)
    (he : supNorm (vector c) ≤ budget.max_exponent.val)
    (hj : standardBudget ≤ budget.max_height_product.val)
    (both : FourLogObjective.TwoLog (reduce (caps budget.base_heights) s.terms).terms) :
    ∃ w, s.search (caps budget.base_heights) budget.max_exponent.val
      budget.max_height_product.val 0 = .found (exactTerms w) ∧ Replays p q c budget w :=
  minimum_replays s budget hh (fun i => (scale i).trans (by decide)) hb hd he
    ((s.standard_product both hd scale).trans hj)

end Max.Arithmetic.FourLogSubmission
