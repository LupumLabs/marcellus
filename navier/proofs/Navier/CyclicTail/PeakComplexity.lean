import Navier.Analysis.QuadraticCompactness
import Navier.Analysis.QuadraticSelection
import Navier.CyclicTail.PeakApproximation

/-!
# A fixed number of quadratic pieces has a positive cost gap

An indefinite form need never be selected in a finite representation of a
squared norm. After replacing such pieces by zero and symmetrizing the rest,
a uniform gauge bound controls the representing operators. Pointwise
compactness now suffices since every gauge constraint is closed.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Navier.Analysis
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

/-- Repeated pieces are allowed. -/
def quadraticCosts (ι : Type*) : Set ℝ :=
  {C | ∃ p, PeakGauge p C ∧ QuadraticMaximum p ι}

private theorem squared_midpoint {p : Lattice → ℝ} {C : ℝ} (h : PeakGauge p C)
    (x y : Lattice) : 2 * p x ^ 2 ≤ p (x + y) ^ 2 + p (x - y) ^ 2 := by
  have a := h.add (x + y) (x - y)
  rw [show x + y + (x - y) = (2 : ℝ) • x by module, h.smul, abs_of_pos (by norm_num)] at a
  have pos := (norm_nonneg _).trans (h.lower x)
  nlinarith only [pow_le_pow_left₀ (by positivity) a 2, sq_nonneg (p (x + y) - p (x - y))]

private abbrev Candidate (ι : Type*) := ℝ × (Lattice → ℝ) × (ι → Lattice → ℝ)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private def admissible (z : Candidate ι) : Prop :=
  PeakGauge z.2.1 z.1 ∧
    ∀ x, Finset.univ.sup' Finset.univ_nonempty (fun i => z.2.2 i x) = z.2.1 x ^ 2

private theorem admissible_closed : IsClosed {z : Candidate ι | admissible z} := by
  have ev (x : Lattice) : Continuous (fun z : Candidate ι => z.2.1 x) := by fun_prop
  have pieces (x : Lattice) :
      Continuous (fun z : Candidate ι => Finset.univ.sup' Finset.univ_nonempty
        (fun i => z.2.2 i x)) :=
    Continuous.finset_sup'_apply _ (f := fun i (z : Candidate ι) => z.2.2 i x)
      (fun _ _ => by fun_prop)
  have fields (p : Lattice → ℝ) (C : ℝ) : PeakGauge p C ↔
      (∀ x, ‖x‖ ≤ p x) ∧ (∀ x, p x ≤ C * ‖x‖) ∧
      (∀ x y, p (x + y) ≤ p x + p y) ∧ (∀ c : ℝ, ∀ x, p (c • x) = |c| * p x) ∧
      (∀ t a : ℝ, 0 ≤ t → |a| ≤ 20 → ∀ x, p (gainMap t a x) ≤ p x) :=
    ⟨fun h => ⟨h.lower, h.upper, h.add, h.smul, h.contract⟩,
      fun ⟨l, u, a, s, c⟩ => ⟨l, u, a, s, c⟩⟩
  simp only [admissible, fields, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ ?_)))) (isClosed_iInter fun x => isClosed_eq (pieces x) ((ev x).pow 2))
  · exact isClosed_iInter fun x => isClosed_le continuous_const (ev x)
  · exact isClosed_iInter fun x => isClosed_le (ev x) (continuous_fst.mul continuous_const)
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le (ev _) ((ev x).add (ev y))
  · exact isClosed_iInter fun _ => isClosed_iInter fun x =>
      isClosed_eq (ev _) (continuous_const.mul (ev x))
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_le (ev _) (ev x)

private def piecesAtMost (K : ℝ) : Set (Lattice → ℝ) :=
  {q | ∃ M : Op, ‖M‖ ≤ K ^ 2 ∧ ∀ x, q x = ⟪x, M x⟫_ℝ}

private def candidates (K : ℝ) (ι : Type*) : Set (Candidate ι) :=
  Set.Icc 0 K ×ˢ ({p | ∀ x : Lattice, p x ∈ Set.Icc 0 (K * ‖x‖)} ×ˢ
    {q | ∀ i : ι, q i ∈ piecesAtMost K})

private theorem candidate_cost {K : ℝ} {z : Candidate ι}
    (hz : z ∈ candidates K ι) (ha : admissible z) : z.1 ∈ quadraticCosts ι ∩ Set.Icc 0 K := by
  choose M _ eq using (show ∀ i, ∃ M : Op, ‖M‖ ≤ K ^ 2 ∧ ∀ x, z.2.2 i x = ⟪x, M x⟫_ℝ
    from hz.2.2)
  refine ⟨⟨_, ha.1, M, fun x => ?_⟩, hz.1⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => z.2.2 i x)
  refine ⟨⟨i, (eq i x).symm.trans (hi.symm.trans (ha.2 x))⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact (eq j x).symm.trans_le ((Finset.le_sup' (fun i => z.2.2 i x)
    (Finset.mem_univ j)).trans_eq (ha.2 x))

private theorem cost_candidate {C K : ℝ} (hc : C ∈ quadraticCosts ι ∩ Set.Icc 0 K) :
    ∃ z ∈ candidates K ι, admissible z ∧ z.1 = C := by
  classical
  obtain ⟨⟨p, h, M, active⟩, limits⟩ := hc
  have pos (x : Lattice) := (norm_nonneg _).trans (h.lower x)
  have cap (x : Lattice) : p x ≤ K * ‖x‖ :=
    (h.upper x).trans (mul_le_mul_of_nonneg_right limits.2 (norm_nonneg x))
  let valid (i : ι) := ∀ y, 0 ≤ ⟪y, M i y⟫_ℝ
  let q (i : ι) (x : Lattice) := if valid i then ⟪x, M i x⟫_ℝ else 0
  refine ⟨(C, p, q), ⟨limits, fun x => ⟨pos x, cap x⟩, ?_⟩, ⟨h, ?_⟩, rfl⟩
  · intro i
    change q i ∈ piecesAtMost K
    by_cases hi : valid i
    · have bound (x : Lattice) : ⟪x, M i x⟫_ℝ ≤ K ^ 2 * ‖x‖ ^ 2 := by
        rw [← mul_pow]
        exact ((active x).2 ⟨i, rfl⟩).trans (pow_le_pow_left₀ (pos x) (cap x) 2)
      obtain ⟨N, norm, eq⟩ := bounded_quadratic_rep (M i) (sq_nonneg K) hi bound
      exact ⟨N, norm, fun x => (if_pos hi).trans (eq x).symm⟩
    exact ⟨0, by simpa using sq_nonneg K, fun x => by simp [q, hi]⟩
  · intro x
    change Finset.univ.sup' Finset.univ_nonempty (fun i => q i x) = p x ^ 2
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      unfold q
      split
      · exact (active x).2 ⟨i, rfl⟩
      · exact sq_nonneg _
    · obtain ⟨i, hi, eq⟩ := positive_active (fun y => p y ^ 2) (squared_midpoint h) M active x
      have win : q i x = p x ^ 2 := (if_pos (show valid i from hi)).trans eq
      exact win.ge.trans (Finset.le_sup' (fun i => q i x) (Finset.mem_univ i))

/-- The operator family need not be compact in operator norm. -/
theorem quadraticCosts_compact (ι : Type*) [indices : Fintype ι] [nonempty : Nonempty ι] (K : ℝ) :
    IsCompact (quadraticCosts ι ∩ Set.Icc 0 K) := by
  have eq : quadraticCosts ι ∩ Set.Icc 0 K =
      Prod.fst '' (candidates K ι ∩ {z | admissible z}) := by
    ext C
    constructor
    · intro hc
      obtain ⟨z, hz, ha, eq⟩ := cost_candidate hc
      exact ⟨z, ⟨hz, ha⟩, eq⟩
    · rintro ⟨z, ⟨hz, ha⟩, rfl⟩
      exact candidate_cost hz ha
  rw [eq]
  have pieces : IsCompact (piecesAtMost K) := isCompact_quadratic_images _ (sq_nonneg K)
  have compact : IsCompact (candidates K ι) :=
    isCompact_Icc.prod ((isCompact_pi_infinite (fun _ => isCompact_Icc)).prod
      (isCompact_pi_infinite (fun _ => pieces)))
  exact (compact.inter_right admissible_closed).image continuous_fst

/-- When a fixed finite family size is feasible, it has an attained best
cost strictly above the unrestricted optimum. -/
theorem quadraticCosts_ray (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    (ι : Type*) [finite : Finite ι] (feasible : (quadraticCosts ι).Nonempty) :
    ∃ c : ℝ, peak < c ∧ quadraticCosts ι = Set.Ici c := by
  classical
  obtain ⟨K, hK⟩ := feasible
  obtain ⟨p, hp, repr⟩ := hK
  have pos : 0 ≤ peak := by
    obtain ⟨_, _, _, bound⟩ := peak_of_terminal terminal
    exact zero_le_one.trans (large_peak bound).le
  haveI : Nonempty ι := by
    obtain ⟨M, active⟩ := repr
    obtain ⟨i, _⟩ := (active 0).1
    exact ⟨i⟩
  letI := Fintype.ofFinite ι
  have mem : K ∈ quadraticCosts ι ∩ Set.Icc 0 K :=
    ⟨⟨p, hp, repr⟩, pos.trans hp.peak_le, le_rfl⟩
  obtain ⟨c, ⟨⟨q, hq, pieces⟩, interval⟩, least⟩ :=
    (quadraticCosts_compact ι K).exists_isMinOn ⟨K, mem⟩ continuousOn_id
  refine ⟨c, hq.strict_of_quadratic terminal pieces, Set.ext fun C => ⟨?_, ?_⟩⟩
  · rintro ⟨r, hr, forms⟩
    rcases le_total K C with ge | le
    · exact interval.2.trans ge
    exact least (show C ∈ quadraticCosts ι ∩ Set.Icc 0 K from
      ⟨⟨r, hr, forms⟩, pos.trans hr.peak_le, le⟩)
  · intro hc
    exact ⟨q, { hq with
      upper := fun x => (hq.upper x).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg x)) },
      pieces⟩

/-- No sequence approaching the sharp cost can keep a fixed finite budget
of pieces. Repetitions allow any smaller nonempty family to be padded. -/
theorem fixed_piece_gap (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    (ι : Type*) [finite : Finite ι] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C ∈ quadraticCosts ι, peak + δ ≤ C := by
  rcases Set.eq_empty_or_nonempty (quadraticCosts ι) with empty | feasible
  · exact ⟨1, one_pos, by simp [empty]⟩
  obtain ⟨c, gt, ray⟩ := quadraticCosts_ray terminal ι feasible
  refine ⟨c - peak, sub_pos.mpr gt, ?_⟩
  rw [ray, add_sub_cancel]
  exact fun _ h => h

private theorem pad_cost {ι : Type*} [Finite ι] {C : ℝ} (hc : C ∈ quadraticCosts ι)
    {m : ℕ} (size : Nat.card ι ≤ m) : C ∈ quadraticCosts (Fin m) := by
  classical
  obtain ⟨p, gauge, M, active⟩ := hc
  obtain ⟨i, _⟩ := (active 0).1
  letI : Nonempty ι := ⟨i⟩
  letI := Fintype.ofFinite ι
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin m) by simpa [Nat.card_eq_fintype_card] using size)
  let f := Function.invFun e
  have onto : Function.Surjective f := Function.invFun_surjective e.injective
  refine ⟨p, gauge, M ∘ f, fun x => ?_⟩
  obtain ⟨j, hj⟩ := (active x).1
  obtain ⟨k, rfl⟩ := onto j
  refine ⟨⟨k, hj⟩, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact (active x).2 ⟨f l, rfl⟩

open Filter Topology in
/-- Even with changing index types and indefinite forms, approaching the
peak forces the number of pieces to diverge. -/
theorem pieces_tendsto_atTop (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    (I : ℕ → Type*) [finite : ∀ n, Finite (I n)] {C : ℕ → ℝ}
    (cost : ∀ n, C n ∈ quadraticCosts (I n)) (lim : Tendsto C atTop (𝓝 peak)) :
    Tendsto (fun n => Nat.card (I n)) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  obtain ⟨δ, pos, gap⟩ := fixed_piece_gap terminal (Fin m)
  filter_upwards [lim.eventually_lt_const (lt_add_of_pos_right peak pos)] with n near
  exact le_of_not_gt fun small => near.not_ge (gap _ (pad_cost (cost n) small.le))

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_compact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_compact

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_ray' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_ray

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.fixed_piece_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.fixed_piece_gap

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.pieces_tendsto_atTop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.pieces_tendsto_atTop
