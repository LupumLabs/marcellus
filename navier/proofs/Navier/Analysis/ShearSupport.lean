import Navier.Analysis.ShearEndpoint

/-!
#. From supporting directions to actual readings

P consists of calibrated complex readings before weighting. The admissible
set may be nonconvex and nonclosed. Only its weighted image needs a bound.
-/

namespace Navier.Shear.Nonlinear.Crossover.Support

open Real Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

def pairs (P : Set (ℂ × ℂ)) : Set (ℝ × ℝ) := (fun y => (‖y.1‖ ^ 2, ‖y.2‖ ^ 2)) '' P

def energy (w : ℝ) (y : ℂ × ℂ) : ℝ := ‖y.1‖ ^ 2 + w * ‖y.2‖ ^ 2

def peak (P : Set (ℂ × ℂ)) (w : ℝ) : ℝ := sSup (weighted (pairs P) w)

structure Bounds (P : Set (ℂ × ℂ)) (w : ℝ) : Prop where
  weight : 0 ≤ w
  nonempty : P.Nonempty
  bounded : BddAbove (weighted (pairs P) w)

def output (w : ℝ) (y : ℂ × ℂ) : ℂ × ℂ := (y.1, ↑(√w) * y.2)

def power (z : ℂ × ℂ) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

def dot (A D : ℂ) (z : ℂ × ℂ) : ℝ := (conj A * z.1 + conj D * z.2).re

def readout (w : ℝ) (A D : ℂ) (y : ℂ × ℂ) : ℝ := dot A D (output w y)

def value (P : Set (ℂ × ℂ)) (w : ℝ) (A D : ℂ) : ℝ := sSup (readout w A D '' P)

def ray (r : ℝ) (A D : ℂ) : ℂ × ℂ := (↑r * A, ↑r * D)

def normal (w : ℝ) (y : ℂ × ℂ) : ℂ × ℂ :=
  (y.1 / ↑(√(energy w y)), (output w y).2 / ↑(√(energy w y)))

variable {P : Set (ℂ × ℂ)} {w r : ℝ} {A D : ℂ} {y z : ℂ × ℂ}

theorem weighted_eq (P : Set (ℂ × ℂ)) (w : ℝ) : weighted (pairs P) w = energy w '' P := by
  rw [weighted, pairs, image_image]
  rfl

theorem power_output (hw : 0 ≤ w) (y : ℂ × ℂ) : power (output w y) = energy w y := by
  simp only [power, output, norm_mul, mul_pow, Complex.norm_of_nonneg (sqrt_nonneg _),
    Real.sq_sqrt hw, energy]

private theorem power_nonneg (z : ℂ × ℂ) : 0 ≤ power z := by unfold power; positivity

private theorem power_zero : power z = 0 ↔ z = 0 := by
  rw [power, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [Prod.ext_iff]

private theorem square (z a : ℂ) (r : ℝ) :
    ‖z - ↑r * a‖ ^ 2 = ‖z‖ ^ 2 + r ^ 2 * ‖a‖ ^ 2 - 2 * r * (conj a * z).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem alignment (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) (z : ℂ × ℂ) (r : ℝ) :
    power (z - ray r A D) = power z + r ^ 2 - 2 * r * dot A D z := by
  simp only [power, ray, Prod.fst_sub, Prod.snd_sub, square, dot, Complex.add_re]
  linear_combination r ^ 2 * unit

private theorem dot_le (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) (z : ℂ × ℂ) :
    dot A D z ≤ √(power z) := by
  have h := power_nonneg (z - ray (dot A D z) A D)
  rw [alignment unit] at h
  exact Real.le_sqrt_of_sq_le (by linarith only [h])

private theorem dot_ray (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) (r : ℝ) :
    dot A D (ray r A D) = r := by
  simp only [Complex.sq_norm, Complex.normSq_apply] at unit
  simp only [dot, ray, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.add_re]
  linear_combination r * unit

theorem normal_facts (hw : 0 ≤ w) (hy : 0 < energy w y) :
    let p := normal w y
    ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 ∧ ‖p.1‖ ^ 2 = ‖y.1‖ ^ 2 / energy w y ∧
      output w y = ray (√(energy w y)) p.1 p.2 ∧ readout w p.1 p.2 y = √(energy w y) := by
  have den : (↑(√(energy w y)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hy).ne'
  have fst : ‖(normal w y).1‖ ^ 2 = ‖y.1‖ ^ 2 / energy w y := by
    simp only [normal, norm_div, div_pow, Complex.norm_of_nonneg (sqrt_nonneg _), Real.sq_sqrt hy.le]
  have unit : ‖(normal w y).1‖ ^ 2 + ‖(normal w y).2‖ ^ 2 = 1 := by
    rw [fst]
    simp only [normal, norm_div, div_pow, Complex.norm_of_nonneg (sqrt_nonneg _), Real.sq_sqrt hy.le]
    rw [← add_div]
    exact (congrArg (· / energy w y) (power_output hw y)).trans (div_self hy.ne')
  have repr : output w y = ray (√(energy w y)) (normal w y).1 (normal w y).2 := by
    simp only [ray, normal, mul_div_cancel₀ _ den]
    rfl
  exact ⟨unit, fst, repr, by rw [readout, repr, dot_ray unit]⟩

namespace Bounds

variable (g : Bounds P w)
include g

theorem le_peak (hy : y ∈ P) : energy w y ≤ peak P w :=
  le_csSup g.bounded ⟨_, ⟨y, hy, rfl⟩, rfl⟩

theorem nonneg : 0 ≤ peak P w := by
  obtain ⟨y, hy⟩ := g.nonempty
  have cap := g.le_peak hy
  rw [← power_output g.weight y] at cap
  exact (power_nonneg _).trans cap

private theorem power_cap (hz : z ∈ closure (output w '' P)) : power z ≤ peak P w := by
  have closed : IsClosed {z | power z ≤ peak P w} :=
    isClosed_le (by unfold power; fun_prop) continuous_const
  refine closure_minimal ?_ closed hz
  rintro _ ⟨y, hy, rfl⟩
  exact (power_output g.weight y).le.trans (g.le_peak hy)

private theorem compact : IsCompact (closure (output w '' P)) := by
  apply (isCompact_closedBall (0 : ℂ × ℂ) (√(peak P w))).of_isClosed_subset isClosed_closure
  intro z hz
  have cap := g.power_cap hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  unfold power at cap
  exact max_le (Real.le_sqrt_of_sq_le (by linarith only [cap, sq_nonneg ‖z.2‖]))
    (Real.le_sqrt_of_sq_le (by linarith only [cap, sq_nonneg ‖z.1‖]))

private theorem pointwise (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) (hy : y ∈ P) :
    readout w A D y ≤ √(peak P w) := by
  have cap := g.le_peak hy
  rw [← power_output g.weight y] at cap
  exact (dot_le unit _).trans (Real.sqrt_le_sqrt cap)

theorem le_value (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) (hy : y ∈ P) :
    readout w A D y ≤ value P w A D := by
  refine le_csSup ⟨√(peak P w), ?_⟩ ⟨y, hy, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  exact g.pointwise unit hv

theorem value_le (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) : value P w A D ≤ √(peak P w) := by
  apply csSup_le (g.nonempty.image _)
  rintro _ ⟨y, hy, rfl⟩
  exact g.pointwise unit hy

/-- Near equality in a scalar reading controls the actual vector, including phase. -/
theorem alignment_bound (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) (hy : y ∈ P) :
    power (output w y - ray (√(peak P w)) A D) ≤
      2 * √(peak P w) * (√(peak P w) - readout w A D y) := by
  rw [alignment unit, readout, power_output g.weight, Real.sq_sqrt g.nonneg]
  linarith only [g.le_peak hy, Real.sq_sqrt g.nonneg]

private theorem exact_ray (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) (hz : z ∈ closure (output w '' P))
    (hit : √(peak P w) ≤ dot A D z) : z = ray (√(peak P w)) A D := by
  rw [← sub_eq_zero, ← power_zero]
  apply le_antisymm _ (power_nonneg _)
  rw [alignment unit]
  linarith only [g.power_cap hz, Real.sq_sqrt g.nonneg,
    mul_le_mul_of_nonneg_left hit (sqrt_nonneg (peak P w))]

/-- A maximizing direction gives a point of the closure, with no convexity hypothesis. -/
theorem maximal_iff (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) :
    value P w A D = √(peak P w) ↔ ray (√(peak P w)) A D ∈ closure (output w '' P) := by
  have cont : Continuous (dot A D) := by unfold dot; fun_prop
  constructor
  · intro eq
    obtain ⟨z, hz, top⟩ := g.compact.exists_isMaxOn (g.nonempty.image _).closure cont.continuousOn
    have hit : √(peak P w) ≤ dot A D z := by
      rw [← eq]
      apply csSup_le (g.nonempty.image _)
      rintro _ ⟨y, hy, rfl⟩
      exact top (subset_closure (mem_image_of_mem _ hy))
    exact g.exact_ray unit hz hit ▸ hz
  · intro hz
    have closed : IsClosed {z | dot A D z ≤ value P w A D} := isClosed_le cont continuous_const
    have cap : dot A D (ray (√(peak P w)) A D) ≤ value P w A D := by
      refine closure_minimal ?_ closed hz
      rintro _ ⟨y, hy, rfl⟩
      exact g.le_value unit hy
    rw [dot_ray unit] at cap
    exact le_antisymm (g.value_le unit) cap

/-- The supporting maximum exists even when there is no optimal trajectory. -/
theorem scalarization :
    IsGreatest {m | ∃ A D : ℂ, ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1 ∧ value P w A D = m}
      (√(peak P w)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, top⟩ := g.compact.exists_isMaxOn (g.nonempty.image _).closure
      (show Continuous power by unfold power; fun_prop).continuousOn
    have eq : power z = peak P w := by
      refine le_antisymm (g.power_cap hz) ?_
      rw [peak, weighted_eq]
      apply csSup_le (g.nonempty.image _)
      rintro _ ⟨y, hy, rfl⟩
      rw [← power_output g.weight]
      exact top (subset_closure (mem_image_of_mem _ hy))
    rcases g.nonneg.eq_or_lt with zero | pos
    · have h : ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by simp
      refine ⟨1, 0, h, (g.maximal_iff h).mpr ?_⟩
      have hz0 := power_zero.mp (eq.trans zero.symm)
      rw [hz0] at hz
      simp [ray, ← zero]
      exact hz
    · have e : energy 1 z = peak P w := by simpa [energy, power] using eq
      obtain ⟨unit, _, repr, _⟩ := normal_facts zero_le_one (pos.trans_eq e.symm)
      refine ⟨_, _, unit, (g.maximal_iff unit).mpr ?_⟩
      rw [e] at repr
      rw [← repr]
      simpa [output] using hz
  · rintro _ ⟨A, D, unit, rfl⟩
    exact g.value_le unit

theorem realization (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) (hy : y ∈ P) :
    readout w A D y = √(peak P w) ↔ output w y = ray (√(peak P w)) A D := by
  constructor
  · intro hit
    exact g.exact_ray unit (subset_closure (mem_image_of_mem _ hy)) hit.ge
  · intro eq
    rw [readout, eq, dot_ray unit]

end Bounds

/-- Clip negative support values before squaring. P need not contain zero. -/
def squared (P : Set (ℂ × ℂ)) (w : ℝ) (A D : ℂ) : ℝ := (max 0 (value P w A D)) ^ 2

def scores (P : Set (ℂ × ℂ)) (w : ℝ) : Set ℝ :=
  {v | ∃ A D : ℂ, ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1 ∧ squared P w A D = v}

theorem Bounds.squared_max (g : Bounds P w) : IsGreatest (scores P w) (peak P w) := by
  obtain ⟨A, D, unit, hit⟩ := g.scalarization.1
  refine ⟨⟨A, D, unit, ?_⟩, ?_⟩
  · rw [squared, hit, max_eq_right (sqrt_nonneg _), Real.sq_sqrt g.nonneg]
  · rintro _ ⟨a, b, h, rfl⟩
    exact (pow_le_pow_left₀ (le_max_left _ _)
      (max_le (sqrt_nonneg _) (g.value_le h)) 2).trans_eq (Real.sq_sqrt g.nonneg)

theorem Bounds.own_lower (g : Bounds P w) (hy : y ∈ P) (pos : 0 < energy w y) :
    energy w y ≤ squared P w (normal w y).1 (normal w y).2 := by
  obtain ⟨unit, _, _, hit⟩ := normal_facts g.weight pos
  have lower := (g.le_value unit hy).trans (le_max_right 0 _)
  rw [hit] at lower
  exact (Real.sq_sqrt pos.le).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) lower 2)

private theorem phase_scale {s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (A D : ℂ) :
    phaseLoss (↑r * A) (↑s * D) = r ^ 2 * s * phaseLoss A D := by
  rw [phaseLoss, phaseLoss, norm_mul, norm_mul, Complex.norm_of_nonneg hr,
    Complex.norm_of_nonneg hs, map_mul, Complex.conj_ofReal, mul_pow, mul_pow]
  rw [show (↑r : ℂ) ^ 2 * conj A ^ 2 * (↑s * D) = ↑(r ^ 2 * s) * (conj A ^ 2 * D) by
    push_cast; ring, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem measured_phase (hw : 0 ≤ w) (pos : 0 < energy w y) :
    phaseLoss (normal w y).1 (normal w y).2 =
      √w * phaseLoss y.1 y.2 / (√(energy w y)) ^ 3 := by
  obtain ⟨_, _, eq, _⟩ := normal_facts hw pos
  have h := congrArg (fun z => phaseLoss z.1 z.2) eq
  change phaseLoss y.1 (↑(√w) * y.2) = phaseLoss (↑(√(energy w y)) * _)
    (↑(√(energy w y)) * _) at h
  have out := phase_scale zero_le_one (sqrt_nonneg w) y.1 y.2
  simp only [Complex.ofReal_one, one_mul, one_pow] at out
  rw [out, phase_scale (sqrt_nonneg _) (sqrt_nonneg _)] at h
  rw [eq_div_iff (pow_pos (sqrt_pos.mpr pos) 3).ne', h]
  ring

/-- The same scalar reference must pay for the original state and its
half-turn. The state metric can measure initial data alone. -/
def TurnComparison {H : Type*} [MetricSpace H] (P : Set (ℂ × ℂ)) (w c : ℝ)
    (y : ℂ × ℂ) (u v q : H) : Prop :=
  let p := normal w y
  let M := value P w p.1 p.2
  c * dist u q ^ 2 + readout w p.1 p.2 y ≤ M ∧
  c * dist v q ^ 2 + readout w p.1 p.2 (-y.1, y.2) ≤ M

variable {H : Type*} [MetricSpace H] {u v q : H} {c : ℝ}

theorem Bounds.turn_bound (g : Bounds P w) (pos : 0 < energy w y) (hc : 0 < c)
    (test : TurnComparison P w c y u v q) :
    c * √(energy w y) * dist u v ^ 2 ≤ 2 * (peak P w - energy w y) + 4 * ‖y.1‖ ^ 2 := by
  obtain ⟨unit, _, repr, hit⟩ := normal_facts g.weight pos
  have fst : y.1 = ↑(√(energy w y)) * (normal w y).1 := congrArg Prod.fst repr
  have proj : √(energy w y) * (conj (normal w y).1 * y.1).re = ‖y.1‖ ^ 2 := by
    have eq := congrArg (starRingEnd ℂ) fst
    rw [map_mul, Complex.conj_ofReal] at eq
    rw [← Complex.re_ofReal_mul, ← mul_assoc, ← eq, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have delta : readout w (normal w y).1 (normal w y).2 y -
      readout w (normal w y).1 (normal w y).2 (-y.1, y.2) =
      2 * (conj (normal w y).1 * y.1).re := by
    simp only [readout, dot, output, mul_neg, Complex.add_re, Complex.neg_re]
    ring
  have tri : dist u v ^ 2 ≤ 2 * (dist u q ^ 2 + dist v q ^ 2) := by
    have le := dist_triangle_right u v q
    linarith only [pow_le_pow_left₀ (dist_nonneg) le 2, sq_nonneg (dist u q - dist v q)]
  have bound : c * dist u v ^ 2 ≤
      4 * (√(peak P w) - √(energy w y)) + 4 * (conj (normal w y).1 * y.1).re := by
    linarith only [mul_le_mul_of_nonneg_left tri hc.le, test.1, test.2, delta, hit, g.value_le unit]
  linarith only [mul_le_mul_of_nonneg_left bound (sqrt_nonneg (energy w y)), proj,
    sq_nonneg (√(peak P w) - √(energy w y)), Real.sq_sqrt g.nonneg, Real.sq_sqrt pos.le]

theorem Bounds.pure_fixed (g : Bounds P w) (pos : 0 < energy w y) (hc : 0 < c)
    (test : TurnComparison P w c y u v q) (win : energy w y = peak P w)
    (pure : y.1 = 0) : u = v := by
  have bound := g.turn_bound pos hc test
  rw [pure, norm_zero, ← win, sub_self] at bound
  by_contra ne
  have hd := dist_pos.mpr ne
  have strict : 0 < c * √(energy w y) * dist u v ^ 2 := by positivity
  linarith only [strict, bound]

/-- The half-turn can exchange two pure first-channel winners even with
a common positive scalar penalty. -/
theorem first_turn_obstruction :
    ∃ P : Set (ℂ × ℂ), Bounds P 1 ∧ (1, 0) ∈ P ∧ (-1, 0) ∈ P ∧
      peak P 1 = energy 1 (1, 0) ∧ 0 < energy 1 (1, 0) ∧
      TurnComparison P 1 (1/2) (1, 0) (1 : ℝ) (-1) 1 ∧ (1 : ℝ) ≠ -1 := by
  let P : Set (ℂ × ℂ) := {(1, 0), (-1, 0)}
  have mem : ((1, 0) : ℂ × ℂ) ∈ P := by simp [P]
  have cap : (1 : ℝ) ∈ upperBounds (weighted (pairs P) 1) := by
    rw [weighted_eq]
    rintro _ ⟨y, hy, rfl⟩
    simp only [P, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> norm_num [energy]
  have g : Bounds P 1 := ⟨zero_le_one, ⟨_, mem⟩, ⟨1, cap⟩⟩
  have top : peak P 1 ≤ 1 := csSup_le ((g.nonempty.image _).image _) cap
  refine ⟨P, g, mem, by simp [P], le_antisymm (by simpa [energy] using top) (g.le_peak mem),
    by norm_num [energy], ?_, by norm_num⟩
  have low := g.le_value (A := 1) (D := 0) (by simp) mem
  norm_num [TurnComparison, normal, energy, readout, dot, output, Real.dist_eq] at low ⊢
  exact low

variable {d k C X h x : ℝ}

/-- The upper comparison is indexed by the actual supporting normal.
A bound with an unrelated existential split cannot locate the readings. -/
structure Layer (P : Set (ℂ × ℂ)) (w d k C X h x : ℝ) : Prop extends Bounds P w where
  calibration : w = endpointWeight d h x
  drive : 0 < d
  error : 0 ≤ C
  small : h ∈ Ioc (0 : ℝ) 1
  layer : x ∈ Icc (0 : ℝ) X
  chart : x * h ≤ 1
  upper : ∀ A D : ℂ, ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1 →
    squared P w A D ≤ endpointModel d k h x A D + C * h ^ 8 * (‖A‖ ^ 2 + h ^ 2)
  trial : let A : ℂ := ↑(√(x * h))
          let D : ℂ := ↑(√(1 - x * h)) * Complex.I
          endpointModel d k h x A D - C * h ^ 8 * (x * h + h ^ 2) ≤ squared P w A D

namespace Layer

variable (p : Layer P w d k C X h x)
include p

theorem endpoint : Endpoint d k C X h x (scores P w) := by
  refine ⟨p.drive, p.error, p.small, p.layer, p.chart, ?_, ?_⟩
  · rintro _ ⟨A, D, unit, rfl⟩
    exact ⟨A, D, unit, p.upper A D unit⟩
  · refine ⟨_, ?_, p.trial⟩
    refine ⟨_, _, ?_, rfl⟩
    have pos := mul_nonneg p.layer.1 p.small.1.le
    rw [Complex.norm_of_nonneg (sqrt_nonneg _), norm_mul, Complex.norm_I,
      Complex.norm_of_nonneg (sqrt_nonneg _), mul_one, Real.sq_sqrt pos,
      Real.sq_sqrt (sub_nonneg.mpr p.chart)]
    ring

theorem estimate :
    |peak P w - h ^ 4 * max 1 w - h ^ 8 * (k + d * x ^ 2)| ≤ endpointError d C X * h ^ 9 := by
  have result := p.endpoint.sup_bound
  rwa [p.toBounds.squared_max.csSup_eq, ← p.calibration] at result

/-- Both fractions and the phase here are computed from measured readings. -/
theorem measured_near {δ : ℝ} (hy : y ∈ P) (pos : 0 < energy w y)
    (near : peak P w - δ * h ^ 9 ≤ energy w y) :
    d * ((‖y.1‖ ^ 2 / energy w y - x * h) ^ 2 / 2 +
      2 * (√w * phaseLoss y.1 y.2 / (√(energy w y)) ^ 3)) ≤
        (2 * endpointError d C X + δ) * h ^ 3 := by
  obtain ⟨unit, frac, _, _⟩ := normal_facts p.weight pos
  rw [← frac, ← measured_phase p.weight pos]
  apply p.endpoint.near_loss unit (p.upper _ _ unit)
  rw [p.toBounds.squared_max.csSup_eq]
  exact near.trans (p.toBounds.own_lower hy pos)

theorem measured_mixed {δ : ℝ} (hy : y ∈ P) (pos : 0 < energy w y)
    (near : peak P w - δ * h ^ 9 ≤ energy w y) (half : 2 * x * h ≤ 1)
    (margin : (2 * endpointError d C X + δ) * h < d * x ^ 2 / 2) :
    y.1 ≠ 0 ∧ y.2 ≠ 0 := by
  have hd := p.drive
  have hp := p.small.1
  have phase := phaseLoss_nonneg (normal w y).1 (normal w y).2
  rw [measured_phase p.weight pos] at phase
  have small : (‖y.1‖ ^ 2 / energy w y - x * h) ^ 2 < (x * h) ^ 2 := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    linarith only [p.measured_near hy pos near, mul_lt_mul_of_pos_left margin (pow_pos hp 2),
      mul_nonneg hd.le phase]
  have u := sq_lt_sq.mp small
  rw [abs_of_nonneg (mul_nonneg p.layer.1 hp.le), abs_lt] at u
  constructor
  · intro zero
    rw [zero, norm_zero, zero_pow (by decide), zero_div] at u
    linarith only [u.1]
  · intro zero
    have eq : energy w y = ‖y.1‖ ^ 2 := by simp [energy, zero]
    rw [← eq, div_self pos.ne'] at u
    linarith only [u.2, half]

/-- Testing the pure normal directly saves a factor of two in the leading
exclusion budget. No nonzero-reading hypothesis is needed. -/
theorem pure_deficit (hy : y ∈ P) (pure : y.1 = 0) :
    h ^ 8 * (d * x ^ 2 - endpointError d C X * h - C * h ^ 2) ≤ peak P w - energy w y := by
  have cap (D : ℂ) (unit : ‖(0 : ℂ)‖ ^ 2 + ‖D‖ ^ 2 = 1) :
      squared P w 0 D ≤ h ^ 4 * w + h ^ 8 * k + C * h ^ 10 := by
    have bound := p.upper 0 D unit
    have sq : ‖D‖ ^ 2 = 1 := by simpa using unit
    simp only [endpointModel, score, map_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_mul, Complex.zero_im, norm_zero, sq, mul_zero, add_zero, zero_add] at bound
    rw [p.calibration, endpointWeight] at bound ⊢
    linarith only [bound]
  have lower : energy w y ≤ h ^ 4 * w + h ^ 8 * k + C * h ^ 10 := by
    by_cases pos : 0 < energy w y
    · have unit := (normal_facts p.weight pos).1
      have own := p.toBounds.own_lower hy pos
      have zero : (normal w y).1 = 0 := by simp [normal, pure]
      rw [zero] at unit own
      exact own.trans (cap _ unit)
    · exact (le_of_not_gt pos).trans ((sq_nonneg _).trans (cap 1 (by simp)))
  have lo := (abs_le.mp p.estimate).1
  rw [max_eq_right (p.calibration.symm ▸ p.endpoint.weight : 1 ≤ w)] at lo
  linarith only [lo, lower]

end Layer

/-- A limiting pure normal need not be realized by a pure reading.
All attainable pairs here are mixed, even arbitrarily near the peak. -/
theorem unattained_pure :
    ∃ P : Set (ℂ × ℂ), Bounds P 1 ∧ peak P 1 = 1 ∧ value P 1 0 1 = 1 ∧
      (∀ y ∈ P, y.1 ≠ 0 ∧ y.2 ≠ 0 ∧ energy 1 y < 1) ∧
      (∀ A D : ℂ, ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1 → value P 1 A D = 1 → A = 0) := by
  let P := {y : ℂ × ℂ | y.1 ≠ 0 ∧ y.2 ≠ 0 ∧ power y + ‖y.1‖ ^ 2 ≤ 1}
  have trial (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) : (↑t, ↑(1 - t)) ∈ P := by
    have pos : 0 < 1 - t := by linarith [ht.2]
    refine ⟨Complex.ofReal_ne_zero.mpr ht.1.ne', Complex.ofReal_ne_zero.mpr pos.ne', ?_⟩
    simp only [power, Complex.norm_of_nonneg ht.1.le, Complex.norm_of_nonneg pos.le]
    nlinarith only [ht.1, mul_le_mul_of_nonneg_left ht.2 ht.1.le]
  have actual (y : ℂ × ℂ) (hy : y ∈ P) : y.1 ≠ 0 ∧ y.2 ≠ 0 ∧ energy 1 y < 1 := by
    refine ⟨hy.1, hy.2.1, ?_⟩
    have cap := hy.2.2
    unfold power at cap
    unfold energy
    linarith only [cap, sq_pos_of_pos (norm_pos_iff.mpr hy.1)]
  have cap : ∀ v ∈ weighted (pairs P) 1, v ≤ (1 : ℝ) := by
    rw [weighted_eq]
    rintro _ ⟨y, hy, rfl⟩
    exact (actual y hy).2.2.le
  have g : Bounds P 1 :=
    ⟨zero_le_one, ⟨_, trial (1 / 2) (by norm_num)⟩, ⟨1, cap⟩⟩
  have top : peak P 1 ≤ 1 := csSup_le ((g.nonempty.image _).image _) cap
  have unit : ‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1 := by simp
  have low : 1 ≤ value P 1 0 1 := by
    by_contra! lt
    let t := min (1 / 2) ((1 - value P 1 0 1) / 2)
    have ht : t ∈ Ioc (0 : ℝ) (1 / 2) :=
      ⟨lt_min (by norm_num) (by linarith), min_le_left _ _⟩
    have bound := g.le_value unit (trial t ht)
    simp [readout, dot, output] at bound
    linarith only [lt, bound, show t ≤ (1 - value P 1 0 1) / 2 from min_le_right _ _]
  have root := (low.trans (g.value_le unit)).antisymm
    (show √(peak P 1) ≤ 1 from (Real.sqrt_le_left zero_le_one).mpr (by simpa using top))
  have hit : peak P 1 = 1 := by
    rw [← Real.sq_sqrt g.nonneg, ← root, one_pow]
  refine ⟨P, g, hit, low.antisymm' ((g.value_le unit).trans_eq root.symm), actual, ?_⟩
  intro A D norm best
  have hz := (g.maximal_iff norm).mp (best.trans root)
  have closed : IsClosed {z : ℂ × ℂ | power z + ‖z.1‖ ^ 2 ≤ 1} :=
    isClosed_le (by unfold power; fun_prop) continuous_const
  have limit : power (ray (√(peak P 1)) A D) + ‖(ray (√(peak P 1)) A D).1‖ ^ 2 ≤ 1 := by
    refine closure_minimal ?_ closed hz
    rintro _ ⟨y, hy, rfl⟩
    change power (output 1 y) + ‖y.1‖ ^ 2 ≤ 1
    simpa [output] using hy.2.2
  simp [power, ray, ← root, norm] at limit
  exact limit

end
end Navier.Shear.Nonlinear.Crossover.Support

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.alignment_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.alignment_bound

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.maximal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.maximal_iff

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.scalarization' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.scalarization

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.realization' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.realization

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.turn_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.turn_bound

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.pure_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.pure_fixed

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Layer.estimate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Layer.estimate

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Layer.measured_near' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Layer.measured_near

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Layer.measured_mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Layer.measured_mixed

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Layer.pure_deficit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Layer.pure_deficit

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.unattained_pure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.unattained_pure

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.first_turn_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.first_turn_obstruction
