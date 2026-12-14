import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact conditioning uses joint hit mass on the recorded report. Retaining
only a persistent submeasure gives an enclosure with separate support evidence. -/

namespace Navier.PersistentConditioning.Conditioning

open scoped BigOperators

/-- A hit mass restricted to the same report as its denominator. -/
@[ext] structure Masses where
  report : ℚ
  hit : ℚ
  hit_nonneg : 0 ≤ hit
  hit_le_report : hit ≤ report
  report_le_one : report ≤ 1

theorem Masses.report_nonneg (m : Masses) : 0 ≤ m.report := m.hit_nonneg.trans m.hit_le_report

theorem Masses.hit_eq_zero {m : Masses} (zero : m.report = 0) : m.hit = 0 :=
  le_antisymm (zero ▸ m.hit_le_report) m.hit_nonneg

/-- Positive support is a premise of an exact probability readout. -/
def Masses.probability (m : Masses) (_ : 0 < m.report) : ℚ := m.hit / m.report

theorem Masses.probability_nonneg (m : Masses) (positive : 0 < m.report) :
    0 ≤ m.probability positive := div_nonneg m.hit_nonneg positive.le

theorem Masses.probability_le_one (m : Masses) (positive : 0 < m.report) :
    m.probability positive ≤ 1 := by
  apply (div_le_iff₀ positive).mpr
  simpa only [one_mul] using m.hit_le_report

variable {ι : Type*} [Fintype ι]

/-- Weights for the convex hull of finitely many supplied priors. -/
structure Mixture (ι : Type*) [Fintype ι] where
  weight : ι → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  normalized : ∑ i, weight i = 1

def Mixture.masses (w : Mixture ι) (vertices : ι → Masses) : Masses where
  report := ∑ i, w.weight i * (vertices i).report
  hit := ∑ i, w.weight i * (vertices i).hit
  hit_nonneg := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (vertices i).hit_nonneg
  hit_le_report := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (vertices i).hit_le_report (w.nonneg i)
  report_le_one := calc
    _ ≤ ∑ i, w.weight i * 1 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (vertices i).report_le_one (w.nonneg i)
    _ = 1 := by simpa only [mul_one] using w.normalized

def Mixture.vertex [DecidableEq ι] (k : ι) : Mixture ι where
  weight i := if i = k then 1 else 0
  nonneg := by intro i; split <;> norm_num
  normalized := by simp

theorem Mixture.vertex_masses [DecidableEq ι] (vertices : ι → Masses) (k : ι) :
    (Mixture.vertex k).masses vertices = vertices k := by
  apply Masses.ext <;> simp [Mixture.masses, Mixture.vertex]

/-- An exact zero at every vertex certifies impossibility for the whole family. -/
theorem Mixture.report_eq_zero (vertices : ι → Masses) (w : Mixture ι)
    (zero : ∀ i, (vertices i).report = 0) : (w.masses vertices).report = 0 := by
  simp [Mixture.masses, zero]

theorem possible_iff_positive_vertex (vertices : ι → Masses) :
    (∃ w : Mixture ι, 0 < (w.masses vertices).report) ↔ ∃ i, 0 < (vertices i).report := by
  classical
  constructor
  · intro ⟨w, possible⟩
    by_contra! noVertex
    have zero (i : ι) := le_antisymm (noVertex i) (vertices i).report_nonneg
    rw [w.report_eq_zero vertices zero] at possible
    exact lt_irrefl _ possible
  · intro ⟨i, pos⟩
    exact ⟨Mixture.vertex i, by simpa only [Mixture.vertex_masses] using pos⟩

private theorem Mixture.respects_bounds (vertices : ι → Masses) (w : Mixture ι)
    (positive : 0 < (w.masses vertices).report) {lo hi : ℚ}
    (vertex_bound : ∀ i (p : 0 < (vertices i).report),
      lo ≤ (vertices i).probability p ∧ (vertices i).probability p ≤ hi) :
    lo ≤ (w.masses vertices).probability positive ∧
      (w.masses vertices).probability positive ≤ hi := by
  have ordered (i : ι) :
      lo * (vertices i).report ≤ (vertices i).hit ∧ (vertices i).hit ≤ hi * (vertices i).report := by
    rcases (vertices i).report_nonneg.eq_or_lt with zero | pos
    · simp [← zero, Masses.hit_eq_zero zero.symm]
    · exact ⟨(le_div_iff₀ pos).mp (vertex_bound i pos).1,
        (div_le_iff₀ pos).mp (vertex_bound i pos).2⟩
  have lower := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (ordered i).1 (w.nonneg i)
  have upper := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (ordered i).2 (w.nonneg i)
  constructor
  · refine (le_div_iff₀ positive).mpr ?_
    simpa [Mixture.masses, Finset.mul_sum, mul_left_comm lo] using lower
  · refine (div_le_iff₀ positive).mpr ?_
    simpa [Mixture.masses, Finset.mul_sum, mul_left_comm hi] using upper

/-- The sharp conditional endpoints occur at positive-report vertices.
Zero-report vertices also have zero joint hit mass, so no probability floor
over the convex hull is needed. `Mixture.vertex_masses` realizes the witnesses. -/
theorem attained_endpoints (vertices : ι → Masses) (possible : ∃ i, 0 < (vertices i).report) :
    ∃ (low high : ι) (pLow : 0 < (vertices low).report) (pHigh : 0 < (vertices high).report),
      ∀ (w : Mixture ι) (p : 0 < (w.masses vertices).report),
        (vertices low).probability pLow ≤ (w.masses vertices).probability p ∧
          (w.masses vertices).probability p ≤ (vertices high).probability pHigh := by
  classical
  let indices := Finset.univ.filter fun i => 0 < (vertices i).report
  let score i := (vertices i).hit / (vertices i).report
  have someIndex : indices.Nonempty := by
    obtain ⟨i, pos⟩ := possible
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos⟩⟩
  obtain ⟨low, hlow, minimal⟩ := Finset.exists_min_image indices score someIndex
  obtain ⟨high, hhigh, maximal⟩ := Finset.exists_max_image indices score someIndex
  have pLow := (Finset.mem_filter.mp hlow).2
  have pHigh := (Finset.mem_filter.mp hhigh).2
  refine ⟨low, high, pLow, pHigh, fun w p => w.respects_bounds vertices p ?_⟩
  intro i pos
  have mem : i ∈ indices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos⟩
  exact ⟨minimal i mem, maximal i mem⟩

/-! ## A retained persistent submeasure -/

/-- `unseen` bounds omitted mass compatible with the report. The caller
accounts for the omitted material once, at the persistent submeasure. -/
structure ReportBudget where
  retained : Masses
  unseen : ℚ
  unseen_nonneg : 0 ≤ unseen
  total_le_one : retained.report + unseen ≤ 1

/-- A completion assigns at most the omitted report budget to the observed
branch and assigns its hits within that same mass. -/
structure Completion (b : ReportBudget) where
  report : ℚ
  hit : ℚ
  hit_nonneg : 0 ≤ hit
  hit_le_report : hit ≤ report
  report_le_unseen : report ≤ b.unseen

def Completion.masses {b : ReportBudget} (c : Completion b) : Masses where
  report := b.retained.report + c.report
  hit := b.retained.hit + c.hit
  hit_nonneg := add_nonneg b.retained.hit_nonneg c.hit_nonneg
  hit_le_report := add_le_add b.retained.hit_le_report c.hit_le_report
  report_le_one := (add_le_add le_rfl c.report_le_unseen).trans b.total_le_one

structure Interval where
  lower : ℚ
  upper : ℚ
  lower_nonneg : 0 ≤ lower
  ordered : lower ≤ upper
  upper_le_one : upper ≤ 1

def ReportBudget.interval (b : ReportBudget) (seen : 0 < b.retained.report) : Interval where
  lower := b.retained.hit / (b.retained.report + b.unseen)
  upper := (b.retained.hit + b.unseen) / (b.retained.report + b.unseen)
  lower_nonneg := div_nonneg b.retained.hit_nonneg (add_nonneg seen.le b.unseen_nonneg)
  ordered := div_le_div_of_nonneg_right (le_add_of_nonneg_right b.unseen_nonneg)
    (add_nonneg seen.le b.unseen_nonneg)
  upper_le_one := by
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg seen b.unseen_nonneg)).mpr
    simpa only [one_mul] using add_le_add b.retained.hit_le_report (le_refl b.unseen)

/-- Witnessed support carries an interval. Unresolved support permits zero
or positive report mass and leaves the conditional interval at `[0,1]`. -/
inductive Assessment where
  | impossible
  | unresolvedSupport
  | witnessed (interval : Interval)

def ReportBudget.assess (b : ReportBudget) : Assessment :=
  if seen : 0 < b.retained.report then .witnessed (b.interval seen)
  else if 0 < b.unseen then .unresolvedSupport else .impossible

theorem ReportBudget.assess_impossible_iff (b : ReportBudget) :
    b.assess = .impossible ↔ ∀ c : Completion b, c.masses.report = 0 := by
  unfold ReportBudget.assess
  let unhit (amount : ℚ) (nonneg : 0 ≤ amount) (allowed : amount ≤ b.unseen) : Completion b :=
    ⟨amount, 0, le_rfl, nonneg, allowed⟩
  split_ifs with seen unseen
  · simp only [false_iff, not_forall]
    exact ⟨unhit 0 le_rfl b.unseen_nonneg, by simpa [unhit, Completion.masses] using seen.ne'⟩
  · simp only [false_iff, not_forall]
    exact ⟨unhit b.unseen b.unseen_nonneg le_rfl,
      (add_pos_of_nonneg_of_pos b.retained.report_nonneg unseen).ne'⟩
  · refine ⟨fun _ c => ?_, fun _ => rfl⟩
    change b.retained.report + c.report = 0
    linarith [b.retained.report_nonneg, b.unseen_nonneg, c.hit_nonneg, c.hit_le_report,
      c.report_le_unseen, le_of_not_gt seen, le_of_not_gt unseen]

theorem ReportBudget.assess_unresolved_iff (b : ReportBudget) :
    b.assess = .unresolvedSupport ↔
      (∃ c : Completion b, c.masses.report = 0) ∧ (∃ c : Completion b, 0 < c.masses.report) := by
  unfold ReportBudget.assess
  split_ifs with seen unseen
  · refine ⟨False.elim, fun h => ?_⟩
    obtain ⟨c, zero⟩ := h.1
    change b.retained.report + c.report = 0 at zero
    linarith [c.hit_nonneg, c.hit_le_report]
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    refine ⟨⟨⟨0, 0, le_rfl, le_rfl, b.unseen_nonneg⟩, ?_⟩,
      ⟨⟨b.unseen, 0, le_rfl, b.unseen_nonneg, le_rfl⟩, ?_⟩⟩
    · simpa [Completion.masses] using le_antisymm (le_of_not_gt seen) b.retained.report_nonneg
    · exact add_pos_of_nonneg_of_pos b.retained.report_nonneg unseen
  · refine ⟨False.elim, fun h => ?_⟩
    obtain ⟨c, positive⟩ := h.2
    change 0 < b.retained.report + c.report at positive
    linarith [c.report_le_unseen, le_of_not_gt seen, le_of_not_gt unseen]

/-- The omitted mass is charged once, at full magnitude in either endpoint. -/
theorem Completion.probability_mem {b : ReportBudget} (c : Completion b)
    (seen : 0 < b.retained.report) (positive : 0 < c.masses.report) :
    (b.interval seen).lower ≤ c.masses.probability positive ∧
      c.masses.probability positive ≤ (b.interval seen).upper := by
  have denPos : 0 < b.retained.report + c.report := positive
  have bandPos : 0 < b.retained.report + b.unseen := add_pos_of_pos_of_nonneg seen b.unseen_nonneg
  have denLe := add_le_add (le_refl b.retained.report) c.report_le_unseen
  have remaining := sub_nonneg.mpr b.retained.hit_le_report
  constructor
  · exact (div_le_div_of_nonneg_left b.retained.hit_nonneg denPos denLe).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right c.hit_nonneg) denPos.le)
  · calc
      c.masses.probability positive ≤ (b.retained.hit + c.report) / (b.retained.report + c.report) :=
        div_le_div_of_nonneg_right (add_le_add le_rfl c.hit_le_report) denPos.le
      _ = 1 - (b.retained.report - b.retained.hit) / (b.retained.report + c.report) := by
        field_simp [denPos.ne']
        ring
      _ ≤ 1 - (b.retained.report - b.retained.hit) / (b.retained.report + b.unseen) :=
        sub_le_sub_left (div_le_div_of_nonneg_left remaining denPos denLe) _
      _ = (b.interval seen).upper := by
        unfold ReportBudget.interval
        dsimp only
        field_simp [bandPos.ne']
        ring

/-- Both endpoints are realized when the omitted report mass may be used
entirely on either side of the hit event. Other support constraints can tighten them. -/
theorem ReportBudget.attained_interval (b : ReportBudget) (seen : 0 < b.retained.report) :
    ∃ (lo hi : Completion b) (pLo : 0 < lo.masses.report) (pHi : 0 < hi.masses.report),
      lo.masses.probability pLo = (b.interval seen).lower ∧
        hi.masses.probability pHi = (b.interval seen).upper := by
  let lo : Completion b := ⟨b.unseen, 0, le_rfl, b.unseen_nonneg, le_rfl⟩
  let hi : Completion b := ⟨b.unseen, b.unseen, b.unseen_nonneg, le_rfl, le_rfl⟩
  have positive : 0 < b.retained.report + b.unseen := add_pos_of_pos_of_nonneg seen b.unseen_nonneg
  exact ⟨lo, hi, positive, positive, by simp [lo, Completion.masses, Masses.probability,
    ReportBudget.interval], rfl⟩

/-- Even arbitrarily small positive report mass can carry the whole
conditional probability gap. Both completions agree away from that report. -/
theorem rare_report_full_gap (δ : ℚ) (positive : 0 < δ) (unit : δ ≤ 1) :
    ∃ (p q : Masses) (pp : 0 < p.report) (pq : 0 < q.report),
      p.report = δ ∧ q.report = δ ∧ p.hit - q.hit = δ ∧
        p.probability pp = 1 ∧ q.probability pq = 0 := by
  let p : Masses := ⟨δ, δ, positive.le, le_rfl, unit⟩
  let q : Masses := ⟨δ, 0, le_rfl, positive.le, unit⟩
  exact ⟨p, q, positive, positive, rfl, rfl, sub_zero _, div_self positive.ne', zero_div _⟩

end Navier.PersistentConditioning.Conditioning
