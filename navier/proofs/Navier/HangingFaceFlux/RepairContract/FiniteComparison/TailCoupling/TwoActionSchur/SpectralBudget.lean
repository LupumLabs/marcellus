import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Inertia
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-! A signed score comparison in physical mass bounds strict spectral counts.
Composing linear mass isometries and changing the threshold between segments
can expose a finite obstruction to a proposed parity budget. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur

namespace SpectralBudget

open ModeCount

set_option autoImplicit false

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A generalized spectral threshold can be checked in either exact mass frame. -/
theorem count_in_coordinates {W : Type*} [AddCommGroup W] [Module ℝ W]
    {original : QuadraticForm ℝ V} {normalized : QuadraticForm ℝ W}
    (score : QuadraticForm ℝ V) (frame : original.IsometryEquiv normalized) (c : ℝ) :
    modeCount score original c =
      modeCount (score.comp frame.symm.toLinearEquiv.toLinearMap) normalized c := by
  unfold modeCount
  apply QuadraticMap.Equivalent.sigNeg_eq
  refine ⟨⟨frame.toLinearEquiv, fun x => ?_⟩⟩
  simp only [shifted_apply, QuadraticMap.comp_apply]
  change score (frame.symm (frame x)) - c * normalized (frame x) = score x - c * original x
  rw [frame.symm_apply_apply, frame.map_app]

/-- The frame acts on subspaces, including those witnessing strict spectral counts. -/
structure Step (mass earlier later : QuadraticForm ℝ V) (loss : ℝ) where
  alignment : mass.IsometryEquiv mass
  score_le : ∀ x, earlier x - loss * mass x ≤ later (alignment x)

namespace Step

def ofCoordinates {W : Type*} [AddCommGroup W] [Module ℝ W]
    {massOld massNew earlier later : QuadraticForm ℝ V} {mass : QuadraticForm ℝ W} {loss : ℝ}
    (old : massOld.IsometryEquiv mass) (new : massNew.IsometryEquiv mass)
    (transport : massOld.IsometryEquiv massNew)
    (comparison : ∀ x, earlier x - loss * massOld x ≤ later (transport x)) :
    Step mass (earlier.comp old.symm.toLinearEquiv.toLinearMap)
      (later.comp new.symm.toLinearEquiv.toLinearMap) loss where
  alignment := old.symm.trans (transport.trans new)
  score_le x := by
    change earlier (old.symm x) - loss * mass x ≤ later (new.symm (new (transport (old.symm x))))
    have h := comparison (old.symm x)
    rw [old.symm.map_app] at h
    simpa only [new.symm_apply_apply] using h

variable {mass earlier middle later : QuadraticForm ℝ V} {first second loss : ℝ}

def refl (mass score : QuadraticForm ℝ V) : Step mass score score 0 where
  alignment := QuadraticMap.IsometryEquiv.refl _
  score_le x := by
    change score x - 0 * mass x ≤ score x
    simp

def trans (a : Step mass earlier middle first) (b : Step mass middle later second) :
    Step mass earlier later (first + second) where
  alignment := a.alignment.trans b.alignment
  score_le x := by
    change _ ≤ later (b.alignment (a.alignment x))
    have handoff := b.score_le (a.alignment x)
    rw [a.alignment.map_app] at handoff
    linarith only [a.score_le x, handoff]

variable [FiniteDimensional ℝ V]

theorem count_le (step : Step mass earlier later loss) (nonneg : ∀ x, 0 ≤ mass x)
    {lo hi : ℝ} (allowance : loss ≤ lo - hi) :
    modeCount later mass hi ≤ modeCount earlier mass lo := by
  let shifted := later - hi • mass
  let pullback := shifted.comp step.alignment.toLinearEquiv.toLinearMap
  have frame : QuadraticMap.Equivalent pullback shifted :=
    ⟨⟨step.alignment.toLinearEquiv, fun _ => rfl⟩⟩
  have compare (x : V) : (earlier - lo • mass) x ≤ pullback x := by
    change (earlier - lo • mass) x ≤ (later - hi • mass) (step.alignment x)
    rw [shifted_apply, shifted_apply, step.alignment.map_app]
    have budget := mul_le_mul_of_nonneg_right allowance (nonneg x)
    linarith only [step.score_le x, budget]
  have counts := modeCount_antitone_base (QR := (0 : QuadraticForm ℝ V)) (c := 0) compare
  rw [modeCount, modeCount, zero_smul, sub_zero, sub_zero, frame.sigNeg_eq] at counts
  exact counts

/-- Oppositely directed enclosures supply the necessary strict loss. -/
theorem forced_loss (step : Step mass earlier later loss) (nonneg : ∀ x, 0 ≤ mass x)
    {lower upper : QuadraticForm ℝ V} (below : ∀ x, lower x ≤ earlier x)
    (above : ∀ x, later x ≤ upper x) {lo hi : ℝ} {k : ℕ}
    (few : modeCount lower mass lo ≤ k) (many : k < modeCount upper mass hi) :
    lo - hi < loss := by
  by_contra! within
  have old := modeCount_antitone_base (QR := mass) (c := lo) below
  have new := modeCount_antitone_base (QR := mass) (c := hi) above
  exact (not_lt_of_ge ((new.trans (step.count_le nonneg within)).trans (old.trans few))) many

end Step

/-- A mass-normalized diagonalization with eigenvalues in increasing order. -/
structure OrderedSpectrum (mass score : QuadraticForm ℝ V) (n : ℕ) where
  coordinates : V ≃ₗ[ℝ] (Fin n → ℝ)
  values : Fin n → ℝ
  ordered : Monotone values
  mass_eq : ∀ x, mass x = ∑ i, coordinates x i ^ 2
  score_eq : ∀ x, score x = ∑ i, values i * coordinates x i ^ 2

namespace OrderedSpectrum

variable {mass earlier later : QuadraticForm ℝ V} {n : ℕ}

private theorem mass_nonneg (a : OrderedSpectrum mass earlier n) (x : V) : 0 ≤ mass x := by
  rw [a.mass_eq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (a.coordinates x i)

variable [FiniteDimensional ℝ V]

private theorem count_eq (a : OrderedSpectrum mass earlier n) (c : ℝ) :
    modeCount earlier mass c = (Finset.univ.filter fun i => a.values i < c).card := by
  classical
  rw [modeCount_eq_ncard a.coordinates _ a.score_eq a.mass_eq c]
  simp [Set.ncard_eq_toFinset_card', Set.toFinset_setOf]

private theorem count_at_le (a : OrderedSpectrum mass earlier n) (i : Fin n) :
    modeCount earlier mass (a.values i) ≤ i.val := by
  classical
  rw [a.count_eq, ← Fin.card_Iio i]
  refine Finset.card_le_card fun j hj => Finset.mem_Iio.mpr ?_
  exact lt_of_not_ge fun h => (not_lt_of_ge (a.ordered h)) (Finset.mem_filter.mp hj).2

private theorem count_after_ge (a : OrderedSpectrum mass earlier n) (i : Fin n)
    {c : ℝ} (h : a.values i < c) : i.val + 1 ≤ modeCount earlier mass c := by
  classical
  rw [a.count_eq, ← Fin.card_Iic i]
  exact Finset.card_le_card fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (a.ordered (Finset.mem_Iic.mp hj)).trans_lt h⟩

/-- Corresponding sorted eigenvalue drops are exactly the constraints on a full frame. -/
theorem step_iff (a : OrderedSpectrum mass earlier n) (b : OrderedSpectrum mass later n)
    (loss : ℝ) : Nonempty (Step mass earlier later loss) ↔
      ∀ i, a.values i - b.values i ≤ loss := by
  constructor
  · rintro ⟨step⟩ i
    by_contra! shortage
    have cmp := step.count_le a.mass_nonneg
      (show loss ≤ a.values i - (a.values i - loss) by linarith)
    have many := b.count_after_ge i
      (show b.values i < a.values i - loss by linarith only [shortage])
    have few := a.count_at_le i
    omega
  · intro drops
    let eqv := a.coordinates.trans b.coordinates.symm
    have same (x : V) : b.coordinates (eqv x) = a.coordinates x := by simp [eqv]
    have mass_eq (x : V) : mass (eqv x) = mass x := by
      rw [b.mass_eq, a.mass_eq, same]
    refine ⟨⟨⟨eqv, mass_eq⟩, fun x => ?_⟩⟩
    change earlier x - loss * mass x ≤ later (eqv x)
    rw [a.score_eq, a.mass_eq, b.score_eq, same, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [drops i]) (sq_nonneg _)

end OrderedSpectrum

def spent (loss : ℕ → ℝ) (start n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, loss (start + 2 * i)

theorem spent_add (loss : ℕ → ℝ) (start n m : ℕ) :
    spent loss start (n + m) = spent loss start n + spent loss (start + 2 * n) m := by
  unfold spent
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

@[simp]
theorem spent_one (loss : ℕ → ℝ) (start : ℕ) : spent loss start 1 = loss start := by
  simp [spent]

def prefixStep {mass : QuadraticForm ℝ V} {score : ℕ → QuadraticForm ℝ V} {loss : ℕ → ℝ}
    {anchor start : ℕ} (fromAnchor : anchor ≤ start)
    (step : ∀ p, anchor ≤ p → Step mass (score p) (score (p + 2)) (loss p))
    (n : ℕ) : Step mass (score start) (score (start + 2 * n)) (spent loss start n) := by
  induction n with
  | zero => simpa [spent] using Step.refl mass (score start)
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, spent_add, spent_one]
    exact ih.trans (step _ (fromAnchor.trans (Nat.le_add_right ..)))

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.SpectralBudget.Step.count_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.count_le

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.SpectralBudget.count_in_coordinates' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms count_in_coordinates

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.SpectralBudget.Step.forced_loss' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.forced_loss

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.SpectralBudget.OrderedSpectrum.step_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OrderedSpectrum.step_iff

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.SpectralBudget.spent_add' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spent_add

end SpectralBudget

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur
