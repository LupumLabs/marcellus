import Navier.Analysis.ShearShell
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The two trips to the boundary in a shear gain

At a fixed final time, the retained error is a Duhamel integral fed by
the two first omitted blocks. Pairing before integration localizes the
other factor at the cut. The remaining exterior energy is a separate sum.
We work over the reals, as for the rational adjoint orbit.
-/

namespace Navier.Shear.Chain

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def tailRatio (N : ℕ) : ℝ := 40 / ((↑(N + 2) : ℝ)^2 + 2)

/-- Per product of seed norms. The terms pay for two cross terms, the
retained error product, and the omitted product on both half chains. -/
def spatial (N : ℕ) (t : ℝ) : ℝ :=
  4 * t * 20 * 35^3 * shell N * shell (N+1) +
  2 * 20^2 * 35^4 * t^2 * shell (N+1)^2 +
  2 * 35^2 * shell (N+1)^2 / (1 - tailRatio N ^ 2)

variable {N : ℕ} {t u a b : ℝ}

theorem spatial_mono (N : ℕ) (ht : 0 ≤ t) (htu : t ≤ u) : spatial N t ≤ spatial N u := by
  have := shell_pos N
  have := shell_pos (N+1)
  unfold spatial
  gcongr

private theorem ratio_lt (hn : 5 ≤ N) : tailRatio N ^ 2 < 1 := by
  have h : (7 : ℝ) ≤ ↑(N + 2) := by exact_mod_cast (show 7 ≤ N + 2 by omega)
  have p : 0 ≤ tailRatio N := by unfold tailRatio; positivity
  have r : tailRatio N < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  nlinarith

private theorem shell_geometric (hn : 5 ≤ N) (k : ℕ) :
    shell (N+1+k) ≤ shell (N+1) * tailRatio N ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, shell_succ (by omega), pow_succ (tailRatio N), ← mul_assoc]
    have := shell_pos (N+1)
    unfold tailRatio at *
    have hk : N + 2 ≤ N + 1 + k + 1 := by omega
    gcongr ?_ * (40 / ((↑?_ : ℝ)^2 + 2))
    exact_mod_cast hk

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Propagate a boundary source to the final time. The dual traces include
the two link adjoints. The operator cap must hold for arbitrary sources. -/
structure Ports (H E : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  push : ℝ → E → E → H
  left : ℝ → H → E
  right : ℝ → H → E
  pair : ∀ s z x y, ⟪z, push s x y⟫_ℝ = ⟪left s z, x⟫_ℝ + ⟪right s z, y⟫_ℝ
  cap : ∀ s ≥ 0, ∀ x y, ‖push s x y‖ ≤ 35 * 20 * √(‖x‖^2 + ‖y‖^2)

/-- Exterior index zero is the first omitted site on each side. -/
structure Row (H E : Type*) where
  retained : H
  neg : ℝ → ℕ → E
  pos : ℝ → ℕ → E

namespace Row

variable (P : Ports H E) (x y : Row H E)

def impulse (t s : ℝ) := P.push (t - s) (x.neg s 0) (x.pos s 0)

def correction (t : ℝ) := ∫ s in Ioc 0 t, x.impulse P t s

def exterior (t : ℝ) (k : ℕ) :=
  ⟪x.neg t k, y.neg t k⟫_ℝ + ⟪x.pos t k, y.pos t k⟫_ℝ

/-- Pairing after the retained Duhamel identity and orthogonal splitting. -/
def pairing (t : ℝ) :=
  ⟪x.retained + x.correction P t, y.retained + y.correction P t⟫_ℝ +
    ∑' k, x.exterior y t k

/-- Shell estimates for the true row and for the reverse retained trial. -/
structure Localized (N : ℕ) (t a : ℝ) : Prop where
  nonneg : 0 ≤ a
  integrable : IntegrableOn (x.impulse P t) (Ioc 0 t)
  outer : ∀ s ∈ Icc 0 t, ∀ k,
    ‖x.neg s k‖ ≤ 35 * a * shell (N+1+k) ∧ ‖x.pos s k‖ ≤ 35 * a * shell (N+1+k)
  reverse : ∀ s ∈ Icc 0 t,
    ‖P.left s x.retained‖ ≤ 20 * 35^2 * a * shell N ∧
    ‖P.right s x.retained‖ ≤ 20 * 35^2 * a * shell N

variable {P x y}

private theorem integral_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {C : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ C) :
    ‖∫ s in Ioc 0 t, f s‖ ≤ C * t := by
  simpa only [Real.volume_real_Ioc_of_le ht, sub_zero] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top h

theorem correction_le (ht : 0 ≤ t) (hx : x.Localized P N t a) :
    ‖x.correction P t‖ ≤ 35 * 20 * (√2 * (35 * a * shell (N+1))) * t := by
  apply integral_bound ht
  intro s hs
  obtain ⟨l, r⟩ := hx.outer s (Ioc_subset_Icc_self hs) 0
  refine (P.cap _ (sub_nonneg.mpr hs.2) _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have ha := hx.nonneg
  have := shell_pos (N+1)
  rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨by positivity, ?_⟩
  linarith only [pow_le_pow_left₀ (norm_nonneg _) l 2, pow_le_pow_left₀ (norm_nonneg _) r 2]

private theorem ports_le {u v w z : E} {c d : ℝ}
    (l : ‖u‖ ≤ c ∧ ‖v‖ ≤ c) (r : ‖w‖ ≤ d ∧ ‖z‖ ≤ d) :
    |⟪u,w⟫_ℝ + ⟪v,z⟫_ℝ| ≤ 2 * c * d := by
  rw [mul_assoc, two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul l.1 r.1 (norm_nonneg _) ((norm_nonneg _).trans l.1)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul l.2 r.2 (norm_nonneg _) ((norm_nonneg _).trans l.2))))

theorem cross_le [CompleteSpace H] (ht : 0 ≤ t) (hx : x.Localized P N t a) (hy : y.Localized P N t b) :
    |⟪x.retained, y.correction P t⟫_ℝ| ≤
      2 * (20 * 35^2 * a * shell N) * (35 * b * shell (N+1)) * t := by
  rw [correction, ← integral_inner hy.integrable, ← Real.norm_eq_abs]
  apply integral_bound ht
  intro s hs
  rw [Real.norm_eq_abs, impulse, P.pair]
  exact ports_le (hx.reverse _ ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1.le⟩)
    (hy.outer s (Ioc_subset_Icc_self hs) 0)

theorem exterior_le (hn : 5 ≤ N) (ht : 0 ≤ t)
    (hx : x.Localized P N t a) (hy : y.Localized P N t b) :
    |∑' k, x.exterior y t k| ≤ a * b * (2 * 35^2 * shell (N+1)^2 / (1 - tailRatio N ^ 2)) := by
  have series := (hasSum_geometric_of_lt_one (sq_nonneg _) (ratio_lt hn)).mul_left
    (a * b * (2 * 35^2 * shell (N+1)^2))
  rw [← Real.norm_eq_abs, div_eq_mul_inv, ← mul_assoc]
  apply tsum_of_norm_bounded series
  intro k
  rw [Real.norm_eq_abs]
  refine (ports_le (hx.outer t ⟨ht, le_rfl⟩ k) (hy.outer t ⟨ht, le_rfl⟩ k)).trans ?_
  have ha := hx.nonneg
  have hb := hy.nonneg
  have := shell_pos (N+1+k)
  calc
    _ ≤ 2 * (35 * a * (shell (N+1) * tailRatio N ^ k)) *
        (35 * b * (shell (N+1) * tailRatio N ^ k)) := by
          have hg := shell_geometric hn k
          have hp := this.trans_le hg
          gcongr
    _ = _ := by rw [← pow_mul, mul_comm 2 k, pow_mul]; ring

/-- The same bound applies to mixed seeds, so it also controls gain derivatives. -/
theorem return_le [CompleteSpace H] (hn : 5 ≤ N) (ht : 0 ≤ t)
    (hx : x.Localized P N t a) (hy : y.Localized P N t b) :
    |x.pairing P y t - ⟪x.retained, y.retained⟫_ℝ| ≤ a * b * spatial N t := by
  have prod := (abs_real_inner_le_norm _ _).trans (mul_le_mul (correction_le ht hx)
    (correction_le ht hy) (norm_nonneg _) ((norm_nonneg _).trans (correction_le ht hx)))
  rw [pairing, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm y.retained (x.correction P t)]
  have eq (p q r s v : ℝ) : p + q + (r + s) + v - p = q + r + s + v := by ring
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (cross_le ht hx hy) (cross_le ht hy hx))) prod))
    (exterior_le hn ht hx hy)).trans ?_)
  unfold spatial
  apply le_of_eq
  linear_combination (35 * 20 * (35 * a * shell (N+1)) * t *
    (35 * 20 * (35 * b * shell (N+1)) * t)) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

end Row
end
end Navier.Shear.Chain

/-- info: 'Navier.Shear.Chain.Row.return_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.Row.return_le
