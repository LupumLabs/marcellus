import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Perspective

/-! # Weak duality for time-only costates with charged jumps

A costate `P` on a piece `[a, b]` is coordinatewise absolutely continuous; an envelope `Q` is
interval integrable with `Q(t) ≥ P'(t)·x + P(t)·v - L(x, v)` for almost every `t`, every state
`x ∈ K` and every rate `v ∈ R`. For `R` the forward cone, `L` a perspective integrand and `G`
positive definite on `K` this says `Q ≥ P'·x + H₊(x, P)` for every `x ∈ K`
(`envelope_iff_hplus`). Integrating `(P·r)' = P'·r + P·r'` gives
`P(b)·r(b) - P(a)·r(a) - ∫ Q ≤ ∫ L(r, r')` for every absolutely continuous `r` with states in `K`
and rates in `R` almost everywhere and integrable action. On a finite partition the endpoint terms
telescope up to the jumps `(P_j - P_{j-1})(t_j)·r(t_j)`, each at most a charge `c_j` that
dominates the jump on a set `C_j` holding `r(t_j)`: a support function. Nothing relates the costate
to an optimal path.

Each piece has its own state and rate sets. A landed `Verified` slab is such a piece
(`verified_envelope`), and `verified_chain` chains finitely many of them with a seam charge at
every cut; `PotentialLower.twoSlab_lower` is its two-piece case (`twoSlab_of_chain`).

The envelope rule is the landed per-cell rule for perspective terms with positive semidefinite
forms: if `w = P - 2∑ Sᵢzᵢ ≤ 0` for test vectors `zᵢ`, the affine majorant
`P'·x + ∑ mᵢ(x) zᵢᵀSᵢzᵢ` bounds the inner maximum at every state with positive masses, and any
bound of an affine function on the generators of a convex hull bounds it on the hull; the
generators must have positive masses. A segment or a point is allowed. Anchors give the test
vectors `v̂/mᵢ(x̂)`; the anchor may lie anywhere its masses are nonzero.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc

open PotentialLower (Coord dot rate AC Potential)

noncomputable section

/-! ## One piece -/

theorem costate_chain {P r : ℝ → Coord} {a b : ℝ} (hab : a ≤ b) (hP : AC P a b) (hr : AC r a b) :
    AbsolutelyContinuousOnInterval (fun t => dot (P t) (r t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b),
        deriv (fun u => dot (P u) (r u)) t = dot (rate P t) (r t) + dot (P t) (rate r t) := by
  let pot : Potential := ⟨fun _ => 0, fun t => (P t).1, fun t => (P t).2⟩
  have reg : pot.RegularOn a b :=
    ⟨(LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval, hP.first,
      hP.second⟩
  obtain ⟨ac, d⟩ := Potential.chain reg hr hab
  have e : (fun u => pot.eval u (r u)) = fun u => dot (P u) (r u) := by
    funext u
    simp [pot, Potential.eval, Potential.slope]
  rw [e] at ac d
  refine ⟨ac, d.mono fun t ht => ?_⟩
  rw [ht]
  simp [pot, Potential.timePart, Potential.slope, rate, dot]

/-- One piece of the time-only dual: for `a ≤ b`, an absolutely continuous costate, an interval
integrable envelope dominating `P'·x + P·v - L(x, v)` for almost every `t`, every `x ∈ K` and
`v ∈ R`, and `r` absolutely continuous with states in `K` and rates in `R` almost everywhere and
integrable action. -/
theorem piece_bound {L : Coord → Coord → ℝ} {K R : Set Coord} {P : ℝ → Coord} {Q : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hP : AC P a b) (hQ : IntervalIntegrable Q volume a b)
    (envelope : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ x ∈ K, ∀ v ∈ R,
      dot (rate P t) x + dot (P t) v - L x v ≤ Q t)
    {r : ℝ → Coord} (hr : AC r a b) (states : ∀ᵐ t ∂volume.restrict (Ioc a b), r t ∈ K)
    (rates : ∀ᵐ t ∂volume.restrict (Ioc a b), rate r t ∈ R)
    (finite : IntegrableOn (fun t => L (r t) (rate r t)) (Ioc a b)) :
    dot (P b) (r b) - dot (P a) (r a) - ∫ t in a..b, Q t ≤ ∫ t in a..b, L (r t) (rate r t) := by
  obtain ⟨ac, d⟩ := costate_chain hab hP hr
  have hL : IntervalIntegrable (fun t => L (r t) (rate r t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 finite
  have mono : ∫ t in a..b, deriv (fun u => dot (P u) (r u)) t ≤
      ∫ t in a..b, (L (r t) (rate r t) + Q t) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine integral_mono_ae ac.intervalIntegrable_deriv.1 (hL.add hQ).1 ?_
    filter_upwards [d, envelope, states, rates] with t hd he hs hv
    rw [hd]
    have := he _ hs _ hv
    linarith
  rw [ac.integral_deriv_eq_sub, intervalIntegral.integral_add hL hQ] at mono
  linarith

/-! ## A partition with charged jumps -/

theorem chain_le {t : ℕ → ℝ} {N : ℕ} (mono : ∀ j < N, t j ≤ t (j + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ N) : t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (mono j (by omega))

theorem ac_mono {r : ℝ → Coord} {a b c d : ℝ} (h : AC r a b) (hcd : uIcc c d ⊆ uIcc a b) :
    AC r c d :=
  ⟨h.first.mono hcd, h.second.mono hcd⟩

/-- Weak duality on a finite partition `t 0 ≤ … ≤ t N`, `N ≥ 1`, pieces possibly of zero length.
Piece `j` carries a costate `P j` absolutely continuous on it, an envelope `Q j` interval integrable
on it, a state set `K j` and a rate set `R j`, with the envelope inequality for almost every time
of the piece; the cut `t j`, `1 ≤ j < N`, carries a set `C j` holding `r (t j)` and a charge `c j`
dominating the costate jump on `C j`. The path has states in `K j` and rates in `R j` almost
everywhere on piece `j` and integrable action. -/
theorem chain_bound {L : Coord → Coord → ℝ} {N : ℕ} (hN : 0 < N) {t : ℕ → ℝ}
    {P : ℕ → ℝ → Coord} {Q : ℕ → ℝ → ℝ} {K R C : ℕ → Set Coord} {c : ℕ → ℝ}
    (mono : ∀ j < N, t j ≤ t (j + 1))
    (costate : ∀ j < N, AC (P j) (t j) (t (j + 1)))
    (integrable : ∀ j < N, IntervalIntegrable (Q j) volume (t j) (t (j + 1)))
    (envelope : ∀ j < N, ∀ᵐ s ∂volume.restrict (Ioc (t j) (t (j + 1))), ∀ x ∈ K j, ∀ v ∈ R j,
      dot (rate (P j) s) x + dot (P j s) v - L x v ≤ Q j s)
    (charge : ∀ j ∈ Finset.Ico 1 N, ∀ x ∈ C j, dot (P j (t j) - P (j - 1) (t j)) x ≤ c j)
    {r : ℝ → Coord} (hr : AC r (t 0) (t N))
    (states : ∀ j < N, ∀ᵐ s ∂volume.restrict (Ioc (t j) (t (j + 1))), r s ∈ K j)
    (cuts : ∀ j ∈ Finset.Ico 1 N, r (t j) ∈ C j)
    (rates : ∀ j < N, ∀ᵐ s ∂volume.restrict (Ioc (t j) (t (j + 1))), rate r s ∈ R j)
    (finite : IntegrableOn (fun s => L (r s) (rate r s)) (Ioc (t 0) (t N))) :
    dot (P (N - 1) (t N)) (r (t N)) - dot (P 0 (t 0)) (r (t 0)) -
        (∑ j ∈ Finset.range N, ∫ s in t j..t (j + 1), Q j s) - ∑ j ∈ Finset.Ico 1 N, c j ≤
      ∫ s in t 0..t N, L (r s) (rate r s) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
      sub_zero, Nat.sub_self, zero_add]
    exact piece_bound (mono 0 one_pos) (costate 0 one_pos) (integrable 0 one_pos)
      (envelope 0 one_pos) hr (states 0 one_pos) (rates 0 one_pos) finite
  | succ N hN ih =>
    have h0N : t 0 ≤ t N := chain_le (N := N + 1) mono (Nat.zero_le N) (by omega)
    have hNN : t N ≤ t (N + 1) := mono N (by omega)
    have sub₁ : uIcc (t 0) (t N) ⊆ uIcc (t 0) (t (N + 1)) := by
      rw [uIcc_of_le h0N, uIcc_of_le (h0N.trans hNN)]
      exact Icc_subset_Icc le_rfl hNN
    have sub₂ : uIcc (t N) (t (N + 1)) ⊆ uIcc (t 0) (t (N + 1)) := by
      rw [uIcc_of_le hNN, uIcc_of_le (h0N.trans hNN)]
      exact Icc_subset_Icc h0N le_rfl
    have ioc₁ : Ioc (t 0) (t N) ⊆ Ioc (t 0) (t (N + 1)) := Ioc_subset_Ioc le_rfl hNN
    have ioc₂ : Ioc (t N) (t (N + 1)) ⊆ Ioc (t 0) (t (N + 1)) := Ioc_subset_Ioc h0N le_rfl
    have first := ih (fun j hj => mono j (by omega)) (fun j hj => costate j (by omega))
      (fun j hj => integrable j (by omega)) (fun j hj => envelope j (by omega))
      (fun j hj => charge j (by simp only [Finset.mem_Ico] at hj ⊢; omega)) (ac_mono hr sub₁)
      (fun j hj => states j (by omega))
      (fun j hj => cuts j (by simp only [Finset.mem_Ico] at hj ⊢; omega))
      (fun j hj => rates j (by omega)) (finite.mono_set ioc₁)
    have last := piece_bound hNN (costate N (by omega)) (integrable N (by omega))
      (envelope N (by omega)) (ac_mono hr sub₂) (states N (by omega))
      (rates N (by omega)) (finite.mono_set ioc₂)
    have jump := charge N (by simp only [Finset.mem_Ico]; omega) _
      (cuts N (by simp only [Finset.mem_Ico]; omega))
    rw [sub_dot] at jump
    have i₁ : IntervalIntegrable (fun s => L (r s) (rate r s)) volume (t 0) (t N) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h0N).2 (finite.mono_set ioc₁)
    have i₂ : IntervalIntegrable (fun s => L (r s) (rate r s)) volume (t N) (t (N + 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hNN).2 (finite.mono_set ioc₂)
    rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, Finset.sum_range_succ,
      Finset.sum_Ico_succ_top hN, Nat.add_sub_cancel]
    linarith

/-- Weak duality with one timed contact, `0 < k < N`, monotone times (zero-length pieces allowed),
absolutely continuous costates and interval integrable envelopes. Pieces before `k` use `K₁` and
`R₁` in the envelope inequality on their open intervals, the others `K₂` and `R₂`; cuts before `k`
are charged on `K₁`, the cut `t k` on `Z`, later cuts on `K₂`. The path class: absolutely
continuous on `[t 0, t N]`, states in `K₁` on `[t 0, t k]` and in `K₂` on `[t k, t N]`,
`r (t k) ∈ Z`, rates in `R₁` before `t k` and in `R₂` after almost everywhere, integrable action;
the endpoint values are free. -/
theorem weak_duality {L : Coord → Coord → ℝ} {R₁ R₂ K₁ K₂ Z : Set Coord} {N k : ℕ} (hk : 0 < k)
    (hkN : k < N) {t : ℕ → ℝ} {P : ℕ → ℝ → Coord} {Q : ℕ → ℝ → ℝ} {c : ℕ → ℝ}
    (mono : ∀ j < N, t j ≤ t (j + 1))
    (costate : ∀ j < N, AC (P j) (t j) (t (j + 1)))
    (integrable : ∀ j < N, IntervalIntegrable (Q j) volume (t j) (t (j + 1)))
    (envelope₁ : ∀ j < k, ∀ s ∈ Ioo (t j) (t (j + 1)), ∀ x ∈ K₁, ∀ v ∈ R₁,
      dot (rate (P j) s) x + dot (P j s) v - L x v ≤ Q j s)
    (envelope₂ : ∀ j, k ≤ j → j < N → ∀ s ∈ Ioo (t j) (t (j + 1)), ∀ x ∈ K₂, ∀ v ∈ R₂,
      dot (rate (P j) s) x + dot (P j s) v - L x v ≤ Q j s)
    (charge₁ : ∀ j, 1 ≤ j → j < k → ∀ x ∈ K₁, dot (P j (t j) - P (j - 1) (t j)) x ≤ c j)
    (charge₂ : ∀ j, k < j → j < N → ∀ x ∈ K₂, dot (P j (t j) - P (j - 1) (t j)) x ≤ c j)
    (chargeZ : ∀ x ∈ Z, dot (P k (t k) - P (k - 1) (t k)) x ≤ c k)
    {r : ℝ → Coord} (hr : AC r (t 0) (t N)) (first : ∀ s ∈ Icc (t 0) (t k), r s ∈ K₁)
    (second : ∀ s ∈ Icc (t k) (t N), r s ∈ K₂) (contact : r (t k) ∈ Z)
    (rates₁ : ∀ᵐ s ∂volume.restrict (Ioc (t 0) (t k)), rate r s ∈ R₁)
    (rates₂ : ∀ᵐ s ∂volume.restrict (Ioc (t k) (t N)), rate r s ∈ R₂)
    (finite : IntegrableOn (fun s => L (r s) (rate r s)) (Ioc (t 0) (t N))) :
    dot (P (N - 1) (t N)) (r (t N)) - dot (P 0 (t 0)) (r (t 0)) -
        (∑ j ∈ Finset.range N, ∫ s in t j..t (j + 1), Q j s) - ∑ j ∈ Finset.Ico 1 N, c j ≤
      ∫ s in t 0..t N, L (r s) (rate r s) := by
  have le := fun {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) => chain_le mono hij hj
  let K : ℕ → Set Coord := fun j => if j < k then K₁ else K₂
  let R : ℕ → Set Coord := fun j => if j < k then R₁ else R₂
  let C : ℕ → Set Coord := fun j => if j < k then K₁ else if j = k then Z else K₂
  have ae_open {a b : ℝ} {p : ℝ → Prop} (h : ∀ s ∈ Ioo a b, p s) :
      ∀ᵐ s ∂volume.restrict (Ioc a b), p s := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne b] with s hb hs
    exact h s ⟨hs.1, lt_of_le_of_ne hs.2 hb⟩
  refine chain_bound (K := K) (R := R) (C := C) (by omega) mono costate integrable
    (fun j hj => ?_) (fun j hj => ?_) hr (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    finite
  · refine ae_open fun s hs => ?_
    by_cases h : j < k
    · simpa [K, R, h] using envelope₁ j h s hs
    · simpa [K, R, h] using envelope₂ j (by omega) hj s hs
  · simp only [Finset.mem_Ico] at hj
    by_cases h : j < k
    · simpa [C, h] using charge₁ j hj.1 h
    · by_cases h' : j = k
      · subst h'
        simpa [C] using chargeZ
      · simpa [C, h, h'] using charge₂ j (by omega) hj.2
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun s hs => ?_
    by_cases h : j < k
    · simp only [K, h, if_true]
      exact first s ⟨(le (Nat.zero_le j) (by omega)).trans hs.1.le,
        hs.2.trans (le (by omega) (by omega))⟩
    · simp only [K, h, if_false]
      exact second s ⟨(le (by omega) (by omega)).trans hs.1.le, hs.2.trans (le (by omega) le_rfl)⟩
  · simp only [Finset.mem_Ico] at hj
    by_cases h : j < k
    · simp only [C, h, if_true]
      exact first _ ⟨le (Nat.zero_le j) (by omega), le h.le (by omega)⟩
    · by_cases h' : j = k
      · subst h'
        simpa [C] using contact
      · simp only [C, h, h', if_false]
        exact second _ ⟨le (by omega) (by omega), le (by omega) le_rfl⟩
  · by_cases h : j < k
    · simp only [R, h, if_true]
      exact ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc (le (Nat.zero_le j) (by omega)) (le (by omega) (by omega))) rates₁
    · simp only [R, h, if_false]
      exact ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc (le (by omega) (by omega)) (le (by omega) le_rfl)) rates₂

/-! ## Landed pieces -/

/-- Telescoping piece bounds across seams on monotone times, for an integrand integrable on the
whole interval: the bookkeeping behind every chained price. -/
theorem telescope {N : ℕ} (hN : 0 < N) {t : ℕ → ℝ} (mono : ∀ j < N, t j ≤ t (j + 1))
    {F : ℕ → ℝ → ℝ} {seam : ℕ → ℝ} {I : ℝ → ℝ}
    (piece : ∀ j < N, F j (t (j + 1)) - F j (t j) ≤ ∫ s in t j..t (j + 1), I s)
    (seams : ∀ j ∈ Finset.Ico 1 N, seam j ≤ F (j - 1) (t j) - F j (t j))
    (integrable : IntegrableOn I (Ioc (t 0) (t N))) :
    F (N - 1) (t N) - F 0 (t 0) + ∑ j ∈ Finset.Ico 1 N, seam j ≤ ∫ s in t 0..t N, I s := by
  induction N, hN using Nat.le_induction with
  | base => simpa using piece 0 one_pos
  | succ N hN ih =>
    have h0N : t 0 ≤ t N := chain_le (N := N + 1) mono (Nat.zero_le N) (by omega)
    have hNN : t N ≤ t (N + 1) := mono N (by omega)
    have first := ih (fun j hj => mono j (by omega)) (fun j hj => piece j (by omega))
      (fun j hj => seams j (by simp only [Finset.mem_Ico] at hj ⊢; omega))
      (integrable.mono_set (Ioc_subset_Ioc le_rfl hNN))
    have last := piece N (by omega)
    have cut := seams N (by simp only [Finset.mem_Ico]; omega)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0N).2
        (integrable.mono_set (Ioc_subset_Ioc le_rfl hNN)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hNN).2
        (integrable.mono_set (Ioc_subset_Ioc h0N le_rfl))),
      Finset.sum_Ico_succ_top hN, Nat.add_sub_cancel]
    linarith

/-- The landed `Verified` slab generalized to finitely many pieces on monotone times, each with its
own potential, tests, state set and rate set, and a seam charge at every cut: `seam j` is at most
the prefix potential minus the suffix potential on the cut set `C j` (`PotentialLower.seam_on_hull`
checks this on vertices). The path is absolutely continuous, admitted almost everywhere on each
piece, in `C j` at each cut, with integrable action. -/
theorem verified_chain {ι : Type*} [Fintype ι] {cells : ι → PotentialLower.Cell} {N : ℕ}
    (hN : 0 < N) {t : ℕ → ℝ} {P : ℕ → Potential} {z : ℕ → ℝ → ι → Coord}
    {K R C : ℕ → Set Coord} {seam : ℕ → ℝ} (mono : ∀ j < N, t j ≤ t (j + 1))
    (V : ∀ j < N, PotentialLower.Verified cells (K j) (R j) (P j) (z j) (t j) (t (j + 1)))
    (seams : ∀ j ∈ Finset.Ico 1 N, ∀ x ∈ C j,
      seam j ≤ (P (j - 1)).eval (t j) x - (P j).eval (t j) x)
    {r : ℝ → Coord} (hr : AC r (t 0) (t N))
    (admitted : ∀ j < N, ∀ᵐ s ∂volume.restrict (Ioc (t j) (t (j + 1))),
      r s ∈ K j ∧ rate r s ∈ R j)
    (cuts : ∀ j ∈ Finset.Ico 1 N, r (t j) ∈ C j)
    (finite : IntegrableOn (fun s => PotentialLower.action cells (r s) (rate r s))
      (Ioc (t 0) (t N))) :
    (P (N - 1)).eval (t N) (r (t N)) - (P 0).eval (t 0) (r (t 0)) + ∑ j ∈ Finset.Ico 1 N, seam j ≤
      ∫ s in t 0..t N, PotentialLower.action cells (r s) (rate r s) := by
  refine telescope (F := fun j s => (P j).eval s (r s)) hN mono (fun j hj => ?_)
    (fun j hj => seams j hj _ (cuts j hj)) finite
  have le := fun {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) => chain_le mono hij hj
  have sub : uIcc (t j) (t (j + 1)) ⊆ uIcc (t 0) (t N) := by
    rw [uIcc_of_le (mono j hj), uIcc_of_le (le (Nat.zero_le N) le_rfl)]
    exact Icc_subset_Icc (le (Nat.zero_le j) hj.le) (le (by omega) le_rfl)
  exact (V j hj).lower (mono j hj) (ac_mono hr sub) (admitted j hj)
    (finite.mono_set (Ioc_subset_Ioc (le (Nat.zero_le j) hj.le) (le (by omega) le_rfl)))

/-- `PotentialLower.twoSlab_lower` is the two-piece case of `verified_chain`. -/
theorem twoSlab_of_chain {ι : Type*} [Fintype ι] {cells : ι → PotentialLower.Cell}
    {P Q : Potential} {z w : ℝ → ι → Coord} {pre post preRates postRates contact : Set Coord}
    {r : ℝ → Coord} {a τ b jump : ℝ}
    (V : PotentialLower.Verified cells pre preRates P z a τ)
    (W : PotentialLower.Verified cells post postRates Q w τ b)
    (ha : a ≤ τ) (hb : τ ≤ b) (hr : AC r a b)
    (hpre : ∀ᵐ t ∂volume.restrict (Ioc a τ), r t ∈ pre ∧ rate r t ∈ preRates)
    (hpost : ∀ᵐ t ∂volume.restrict (Ioc τ b), r t ∈ post ∧ rate r t ∈ postRates)
    (hc : r τ ∈ contact) (seam : ∀ x ∈ contact, jump ≤ P.eval τ x - Q.eval τ x)
    (finite : IntegrableOn (fun t => PotentialLower.action cells (r t) (rate r t)) (Ioc a b)) :
    Q.eval b (r b) - P.eval a (r a) + jump ≤
      ∫ t in a..b, PotentialLower.action cells (r t) (rate r t) := by
  let t : ℕ → ℝ := fun j => if j = 0 then a else if j = 1 then τ else b
  have h := verified_chain (N := 2) (t := t) (P := fun j => if j = 0 then P else Q)
    (z := fun j => if j = 0 then z else w) (K := fun j => if j = 0 then pre else post)
    (R := fun j => if j = 0 then preRates else postRates) (C := fun _ => contact)
    (seam := fun _ => jump) two_pos (fun j hj => by interval_cases j <;> simp [t, ha, hb])
    (fun j hj => by interval_cases j <;> simpa [t] using ‹_›) (fun j hj x hx => by
      simp only [Finset.mem_Ico] at hj
      obtain rfl : j = 1 := by omega
      simpa [t] using seam x hx)
    (by simpa [t] using hr) (fun j hj => by
      interval_cases j
      · simp only [t, zero_add, one_ne_zero, ↓reduceIte]
        exact hpre
      · simp only [t, Nat.reduceAdd, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
        exact hpost)
    (fun j hj => by
      simp only [Finset.mem_Ico] at hj
      obtain rfl : j = 1 := by omega
      simpa [t] using hc) (by simpa [t] using finite)
  simpa [t] using h

/-- A landed `Verified` slab on `[a, b]` is a time-only piece there: its slope is the costate and
minus the time derivative of its offset is the envelope, at every `s ∈ [a, b]`. -/
theorem verified_envelope {ι : Type*} [Fintype ι] {cells : ι → PotentialLower.Cell}
    {states rates : Set Coord} {P : Potential} {z : ℝ → ι → Coord} {a b : ℝ}
    (V : PotentialLower.Verified cells states rates P z a b) {s : ℝ} (hs : s ∈ Icc a b) :
    ∀ x ∈ states, ∀ v ∈ rates, dot (rate P.slope s) x + dot (P.slope s) v -
      PotentialLower.action cells x v ≤ -deriv P.offset s := by
  intro x hx v hv
  have h := V.pointwise hs hx hv
  simp only [Potential.timePart] at h
  have e : rate P.slope s = (deriv P.first s, deriv P.second s) := rfl
  rw [e]
  linarith

theorem verified_costate {ι : Type*} [Fintype ι] {cells : ι → PotentialLower.Cell}
    {states rates : Set Coord} {P : Potential} {z : ℝ → ι → Coord} {a b : ℝ}
    (V : PotentialLower.Verified cells states rates P z a b) : AC P.slope a b :=
  ⟨V.regular.first, V.regular.second⟩

/-! ## The envelope rule -/

/-- A function affine along segments and at most `q` on `V` is at most `q` on the convex hull of
`V`. -/
theorem hull_le {V : Set Coord} {φ : Coord → ℝ}
    (affine : ∀ x y : Coord, ∀ a b : ℝ, a + b = 1 → φ (a • x + b • y) = a * φ x + b * φ y)
    {q : ℝ} (h : ∀ w ∈ V, φ w ≤ q) : ∀ x ∈ convexHull ℝ V, φ x ≤ q := by
  refine fun x hx => convexHull_min (t := {y | φ y ≤ q}) h ?_ hx
  intro y hy z hz a b ha hb hab
  change φ (a • y + b • z) ≤ q
  rw [affine y z a b hab]
  have h₁ := mul_le_mul_of_nonneg_left (show φ y ≤ q from hy) ha
  have h₂ := mul_le_mul_of_nonneg_left (show φ z ≤ q from hz) hb
  have h₃ : a * q + b * q = q := by rw [← add_mul, hab, one_mul]
  linarith

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem hull_wet {terms : ι → Term} {V : Set Coord} (hV : ∀ w ∈ V, w ∈ wet terms) :
    convexHull ℝ V ⊆ wet terms :=
  convexHull_min hV (convex_wet terms)

/-- Envelope rule with per-term test vectors, for positive semidefinite forms: with a nonpositive
residual, vertex inequalities for the affine majorant at generators with positive masses give the
envelope on the hull, for all forward rates. -/
theorem envelope_of_tests {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef)
    {V : Set Coord} (hV : ∀ w ∈ V, w ∈ wet terms) {P P' : Coord} {z : ι → Coord}
    (hw : (testResidual terms P z).1 ≤ 0 ∧ (testResidual terms P z).2 ≤ 0) {q : ℝ}
    (vertex : ∀ w ∈ V, dot P' w + testValue terms z w ≤ q) :
    ∀ x ∈ convexHull ℝ V, ∀ v ∈ forward, dot P' x + dot P v - integrand terms x v ≤ q := by
  intro x hx v hv
  have hb := test_bound_forward hS (hull_wet hV hx) hw hv
  have ha := hull_le (φ := fun y => dot P' y + testValue terms z y) (fun y y' a b h => by
    simp only [dot_add, dot_smul, testValue_combo _ _ _ _ h]
    ring) vertex x hx
  linarith

/-- The same with zero residual, for every rate. -/
theorem envelope_of_tests_free {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef)
    {V : Set Coord} (hV : ∀ w ∈ V, w ∈ wet terms) {P P' : Coord} {z : ι → Coord}
    (hw : testResidual terms P z = 0) {q : ℝ}
    (vertex : ∀ w ∈ V, dot P' w + testValue terms z w ≤ q) :
    ∀ x ∈ convexHull ℝ V, ∀ v : Coord, dot P' x + dot P v - integrand terms x v ≤ q := by
  intro x hx v
  have hb := test_bound_free hS (hull_wet hV hx) hw v
  have ha := hull_le (φ := fun y => dot P' y + testValue terms z y) (fun y y' a b h => by
    simp only [dot_add, dot_smul, testValue_combo _ _ _ _ h]
    ring) vertex x hx
  linarith

/-- Envelope rule at an anchor, for positive semidefinite forms: if the residual `P - 2G(x̂)v̂` is
nonpositive and `Q` dominates `P'·w + G(x̂)(v̂) + g·(w - x̂)` at every generator `w`, the generators
having positive masses, then `Q` dominates the inner maximum on the hull. The anchor need not lie
in the hull; its masses need only be nonzero. -/
theorem envelope_of_vertices {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef)
    {V : Set Coord} (hV : ∀ w ∈ V, w ∈ wet terms) {xh : Coord}
    (hxh : ∀ i, (terms i).mass xh ≠ 0) {P P' vh : Coord}
    (hw : ((metric terms xh).residual P vh).1 ≤ 0 ∧ ((metric terms xh).residual P vh).2 ≤ 0)
    {q : ℝ}
    (vertex : ∀ w ∈ V,
      dot P' w + (metric terms xh).eval vh + dot (tangentSlope terms xh vh) (w - xh) ≤ q) :
    ∀ x ∈ convexHull ℝ V, ∀ v ∈ forward, dot P' x + dot P v - integrand terms x v ≤ q := by
  rw [← anchor_residual] at hw
  refine envelope_of_tests hS hV hw fun w hw' => ?_
  rw [anchor_value hxh]
  linarith [vertex w hw']

/-- For the perspective integrand, forward rates and `G` positive definite on `K`, the envelope
hypothesis is `Q ≥ P'·x + H₊(G(x), P)` for every `x ∈ K`. -/
theorem envelope_iff_hplus {terms : ι → Term} {K : Set Coord}
    (hpd : ∀ x ∈ K, (metric terms x).PosDef) (P P' : Coord) (q : ℝ) :
    (∀ x ∈ K, ∀ v ∈ forward, dot P' x + dot P v - integrand terms x v ≤ q) ↔
      ∀ x ∈ K, dot P' x + (metric terms x).hplus P ≤ q := by
  constructor
  · intro h x hx
    have : (metric terms x).hplus P ≤ q - dot P' x := by
      refine csSup_le (values_nonempty _ P) ?_
      rintro _ ⟨v, hv, rfl⟩
      change dot P v - (metric terms x).eval v ≤ _
      rw [metric_eval]
      linarith [h x hx v hv]
    linarith
  · intro h x hx v hv
    have := Form.fenchel (hpd x hx) P hv
    rw [metric_eval] at this
    linarith [h x hx]

/-- Weak duality for a perspective integrand, forward rates and the envelope stated with `H₊`:
`Q j s ≥ P'(s)·x + H₊(G(x), P(s))` for every `x` of the slab set, `G` positive definite there.
The path class is that of `weak_duality` with both rate sets the forward cone. -/
theorem weak_duality_hplus {terms : ι → Term} {K₁ K₂ Z : Set Coord}
    (hpd : ∀ x ∈ K₁ ∪ K₂, (metric terms x).PosDef) {N k : ℕ} (hk : 0 < k) (hkN : k < N)
    {t : ℕ → ℝ} {P : ℕ → ℝ → Coord} {Q : ℕ → ℝ → ℝ} {c : ℕ → ℝ}
    (mono : ∀ j < N, t j ≤ t (j + 1))
    (costate : ∀ j < N, AC (P j) (t j) (t (j + 1)))
    (integrable : ∀ j < N, IntervalIntegrable (Q j) volume (t j) (t (j + 1)))
    (envelope₁ : ∀ j < k, ∀ s ∈ Ioo (t j) (t (j + 1)), ∀ x ∈ K₁,
      dot (rate (P j) s) x + (metric terms x).hplus (P j s) ≤ Q j s)
    (envelope₂ : ∀ j, k ≤ j → j < N → ∀ s ∈ Ioo (t j) (t (j + 1)), ∀ x ∈ K₂,
      dot (rate (P j) s) x + (metric terms x).hplus (P j s) ≤ Q j s)
    (charge₁ : ∀ j, 1 ≤ j → j < k → ∀ x ∈ K₁, dot (P j (t j) - P (j - 1) (t j)) x ≤ c j)
    (charge₂ : ∀ j, k < j → j < N → ∀ x ∈ K₂, dot (P j (t j) - P (j - 1) (t j)) x ≤ c j)
    (chargeZ : ∀ x ∈ Z, dot (P k (t k) - P (k - 1) (t k)) x ≤ c k)
    {r : ℝ → Coord} (hr : AC r (t 0) (t N)) (first : ∀ s ∈ Icc (t 0) (t k), r s ∈ K₁)
    (second : ∀ s ∈ Icc (t k) (t N), r s ∈ K₂) (contact : r (t k) ∈ Z)
    (forwardRates : ∀ᵐ s ∂volume.restrict (Ioc (t 0) (t N)),
      0 ≤ (rate r s).1 ∧ 0 ≤ (rate r s).2)
    (finite : IntegrableOn (fun s => integrand terms (r s) (rate r s)) (Ioc (t 0) (t N))) :
    dot (P (N - 1) (t N)) (r (t N)) - dot (P 0 (t 0)) (r (t 0)) -
        (∑ j ∈ Finset.range N, ∫ s in t j..t (j + 1), Q j s) - ∑ j ∈ Finset.Ico 1 N, c j ≤
      ∫ s in t 0..t N, integrand terms (r s) (rate r s) :=
  weak_duality (R₁ := forward) (R₂ := forward) hk hkN mono costate integrable
    (fun j hj s hs => (envelope_iff_hplus (fun x hx => hpd x (Or.inl hx)) _ _ _).2
      (envelope₁ j hj s hs))
    (fun j hj hj' s hs => (envelope_iff_hplus (fun x hx => hpd x (Or.inr hx)) _ _ _).2
      (envelope₂ j hj hj' s hs))
    charge₁ charge₂ chargeZ hr first second contact
    (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc le_rfl (chain_le mono hkN.le le_rfl)) forwardRates)
    (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc (chain_le mono (Nat.zero_le k) hkN.le) le_rfl) forwardRates) finite

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc
