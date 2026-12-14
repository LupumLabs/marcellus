import Max.Remeshing.MovingPlanarRootCount

/-! Exact root coincidence in an open rational isolator for degree at most two. -/

namespace Max.MovingPlanar

open Polynomial BranchHeatRootCover

set_option autoImplicit false

/-- Evaluate the first three coefficients of a rational polynomial. -/
def evalDegreeTwo (p : ℚ[X]) (x : ℚ) : ℚ :=
  p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2

theorem evalDegreeTwo_eq_eval {p : ℚ[X]} (hd : p.natDegree ≤ 2) (x : ℚ) :
    evalDegreeTwo p x = p.eval x := by
  apply Rat.cast_injective (α := ℝ)
  rw [← realEval_rat, QuadraticRootCount.realEval_eq_coeffs hd]
  simp [evalDegreeTwo]

namespace QuadraticRootCoincidence

private def eliminatedCoeff (p q : ℚ[X]) (i : ℕ) : ℚ :=
  q.coeff 2 * p.coeff i - p.coeff 2 * q.coeff i

private def checkAtAffineRoot (p : ℚ[X]) (b c lo hi : ℚ) : Bool :=
  let x := -c / b
  decide (lo < x ∧ x < hi ∧ evalDegreeTwo p x = 0)

/-- Test whether the unique root of `p` in `(lo, hi)` is also a root of `q`.
The caller checks that both polynomials are nonzero of degree at most two and
that the open interval contains exactly one root of `p`. -/
def check (p q : ℚ[X]) (lo hi : ℚ) : Bool :=
  if p.coeff 2 = 0 then
    if p.coeff 1 = 0 then false else checkAtAffineRoot q (p.coeff 1) (p.coeff 0) lo hi
  else
    let b := eliminatedCoeff p q 1
    let c := eliminatedCoeff p q 0
    if b = 0 then decide (c = 0) else checkAtAffineRoot p b c lo hi

private theorem realEval_eliminated {p q : ℚ[X]} (hp : p.natDegree ≤ 2)
    (hq : q.natDegree ≤ 2) (x : ℝ) :
    (q.coeff 2 : ℝ) * realEval p x - (p.coeff 2 : ℝ) * realEval q x =
      (eliminatedCoeff p q 0 : ℝ) + (eliminatedCoeff p q 1 : ℝ) * x := by
  rw [QuadraticRootCount.realEval_eq_coeffs hp, QuadraticRootCount.realEval_eq_coeffs hq]
  simp only [eliminatedCoeff, Rat.cast_sub, Rat.cast_mul]
  ring

private theorem checkAtAffineRoot_eq_true_iff {p : ℚ[X]} (hdegree : p.natDegree ≤ 2)
    {b c lo hi : ℚ} (hb : b ≠ 0) :
    checkAtAffineRoot p b c lo hi = true ↔
      ∃ x ∈ Set.Ioo (lo : ℝ) (hi : ℝ), realEval p x = 0 ∧ (c : ℝ) + (b : ℝ) * x = 0 := by
  let candidate := -c / b
  have hroot (x : ℝ) : (c : ℝ) + (b : ℝ) * x = 0 ↔ x = (candidate : ℝ) := by
    have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
    rw [show (candidate : ℝ) = -(c : ℝ) / (b : ℝ) by simp [candidate],
      eq_div_iff hbR, mul_comm x]
    constructor <;> intro h <;> linarith only [h]
  change decide (lo < candidate ∧ candidate < hi ∧ evalDegreeTwo p candidate = 0) = true ↔ _
  rw [decide_eq_true_eq, evalDegreeTwo_eq_eval hdegree]
  constructor
  · rintro ⟨hlo, hhi, hzero⟩
    exact ⟨candidate, ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩,
      by simpa only [realEval_rat, Rat.cast_eq_zero] using hzero, (hroot _).mpr rfl⟩
  · rintro ⟨x, ⟨hlo, hhi⟩, hzero, ha⟩
    rcases (hroot x).mp ha with rfl
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi,
      by simpa only [realEval_rat, Rat.cast_eq_zero] using hzero⟩

private theorem check_eq_true_iff_commonRoot {p q : ℚ[X]} {lo hi : ℚ} (hp : p ≠ 0)
    (hpDegree : p.natDegree ≤ 2) (hqDegree : q.natDegree ≤ 2)
    (hroot : ∃ x ∈ Set.Ioo (lo : ℝ) (hi : ℝ), realEval p x = 0) :
    check p q lo hi = true ↔
      ∃ x ∈ Set.Ioo (lo : ℝ) (hi : ℝ), realEval p x = 0 ∧ realEval q x = 0 := by
  unfold check
  split
  · rename_i ha
    have affine (x : ℝ) : realEval p x = (p.coeff 0 : ℝ) + (p.coeff 1 : ℝ) * x := by
      simpa [ha] using QuadraticRootCount.realEval_eq_coeffs hpDegree x
    by_cases hb : p.coeff 1 = 0
    · obtain ⟨x, _, hx⟩ := hroot
      have allRoots (y : ℝ) : realEval p y = 0 := by
        simpa only [affine, hb, Rat.cast_zero, zero_mul, add_zero] using hx
      exact (hp ((identically_zero_iff p).mp allRoots)).elim
    · rw [if_neg hb, checkAtAffineRoot_eq_true_iff hqDegree hb]
      simp only [affine, and_comm]
  · rename_i ha
    let b := eliminatedCoeff p q 1
    let c := eliminatedCoeff p q 0
    change (if b = 0 then decide (c = 0) else checkAtAffineRoot p b c lo hi) = true ↔ _
    have commonAt (x : ℝ) (hx : realEval p x = 0) :
        realEval q x = 0 ↔ (c : ℝ) + (b : ℝ) * x = 0 := by
      change realEval q x = 0 ↔
        (eliminatedCoeff p q 0 : ℝ) + (eliminatedCoeff p q 1 : ℝ) * x = 0
      rw [← realEval_eliminated hpDegree hqDegree x, hx, mul_zero, zero_sub, neg_eq_zero,
        mul_eq_zero, or_iff_right (Rat.cast_ne_zero.mpr ha)]
    have common : (∃ x ∈ Set.Ioo (lo : ℝ) (hi : ℝ), realEval p x = 0 ∧ realEval q x = 0) ↔
        ∃ x ∈ Set.Ioo (lo : ℝ) (hi : ℝ), realEval p x = 0 ∧ (c : ℝ) + (b : ℝ) * x = 0 := by
      constructor
      · rintro ⟨x, hx, hpx, hqx⟩
        exact ⟨x, hx, hpx, (commonAt x hpx).mp hqx⟩
      · rintro ⟨x, hx, hpx, hab⟩
        exact ⟨x, hx, hpx, (commonAt x hpx).mpr hab⟩
    rw [common]
    by_cases hb : b = 0
    · simp only [hb, if_pos, decide_eq_true_eq, Rat.cast_zero, zero_mul, add_zero,
        Rat.cast_eq_zero]
      constructor
      · intro hc
        obtain ⟨x, hx, hpx⟩ := hroot
        exact ⟨x, hx, hpx, hc⟩
      · rintro ⟨_, _, _, hc⟩
        exact hc
    · rw [if_neg hb, checkAtAffineRoot_eq_true_iff hpDegree hb]

/-- The test certifies the gcd count when the first column has one isolated root. -/
theorem check_eq_true_iff {k : ℕ} {p q : ℚ[X]} (r : Isolator k) (hp : p ≠ 0) (hq : q ≠ 0)
    (hpDegree : p.natDegree ≤ 2) (hqDegree : q.natDegree ≤ 2)
    (hpOne : (intervalRoots p r).card = 1) :
    check p q r.lo r.hi = true ↔ (intervalRoots (EuclideanDomain.gcd p q) r).card = 1 := by
  have root : ∃ x ∈ r.interval, realEval p x = 0 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hpOne.symm ▸ Nat.one_pos)
    obtain ⟨hzero, hmem⟩ := (mem_intervalRoots hp).mp hx
    exact ⟨x, hmem, hzero⟩
  rw [check_eq_true_iff_commonRoot hp hpDegree hqDegree root]
  let gcd := EuclideanDomain.gcd p q
  have hGcd : gcd ≠ 0 := fun h => hq (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  have memGcd (x : ℝ) : x ∈ intervalRoots gcd r ↔
      (realEval p x = 0 ∧ realEval q x = 0) ∧ x ∈ r.interval := by
    have hrootGcd : realEval gcd x = 0 ↔ realEval p x = 0 ∧ realEval q x = 0 := by
      simpa only [gcd, realEval, ← Polynomial.eval₂_eq_eval_map] using
        (Polynomial.root_gcd_iff_root_left_right (ϕ := Rat.castHom ℝ) (f := p) (g := q) (α := x))
    rw [mem_intervalRoots hGcd, hrootGcd]
  constructor
  · rintro ⟨x, hx, hpx, hqx⟩
    have subset : intervalRoots gcd r ⊆ intervalRoots p r := by
      intro y hy
      obtain ⟨⟨hpy, _⟩, hyi⟩ := (memGcd y).mp hy
      exact (mem_intervalRoots hp).mpr ⟨hpy, hyi⟩
    exact Nat.le_antisymm ((Finset.card_le_card subset).trans_eq hpOne)
      (Finset.card_pos.mpr ⟨x, (memGcd x).mpr ⟨⟨hpx, hqx⟩, hx⟩⟩)
  · intro hOne
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hOne.symm ▸ Nat.one_pos)
    obtain ⟨hz, hi⟩ := (memGcd x).mp hx
    exact ⟨x, hi, hz⟩

end QuadraticRootCoincidence

end Max.MovingPlanar
