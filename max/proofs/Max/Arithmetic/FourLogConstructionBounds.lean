import Max.Arithmetic.FourLogConstruction
import Max.Arithmetic.FourLogObjective
import Max.Arithmetic.FourLogCapacity

/-! Transfer raw minor bounds and the two-log comparison to the constructed basis. -/

namespace Max.Arithmetic.FourLogSeed

open FourLogProjection FourLogDescent FourLogMinors FourLogSaturation FourLogReduction
open FourLogProducer FourLogGeometry FourLogObjective

set_option autoImplicit false

variable {p q c u v : Vector4} {t w : Terms} {h : Fin 4 → ℕ} {D H : ℕ}

/-- A minor cap on the saturation, expressed entirely on the raw inputs. -/
def MinorBound (p q : Vector4) (D : ℕ) : Prop :=
  ∀ i j, (minor p q i j).natAbs ≤ content p q * D

theorem minor_bound (ind : Independent p q) (span : Spans p q u v)
    (basis : content u v = 1) (bound : MinorBound p q D) (i j : Fin 4) :
    (minor u v i j).natAbs ≤ D := by
  obtain ⟨a, b, hp⟩ := (span p).mp ⟨1, 1, 0, by decide, by simp [combine]⟩
  obtain ⟨d, e, hq⟩ := (span q).mp ⟨1, 0, 1, by decide, by simp [combine]⟩
  have scale (k l : Fin 4) : minor p q k l = (a * e - b * d) * minor u v k l := by
    rw [hp, hq]
    simp only [minor, combine]
    ring
  have det : a * e - b * d ≠ 0 := by
    obtain ⟨k, l, hne⟩ := ind
    exact fun hz => hne (by rw [scale, hz, zero_mul])
  have hb := bound i j
  rw [scale, Int.natAbs_mul, hp, hq, content_combine, basis, mul_one] at hb
  exact Nat.le_of_mul_le_mul_left hb (Int.natAbs_pos.mpr det)

/-- The search compares all bases of the intended lattice, even when
a competitor starts from a different presentation of that plane. -/
theorem Candidate.change (ht : Candidate p q c t) (hw : Candidate p q c w) :
    Change t w := by
  have hu := (hw.span w.u).mpr ⟨1, 0, by funext i; simp [combine]⟩
  have hv := (hw.span w.v).mpr ⟨0, 1, by funext i; simp [combine]⟩
  obtain ⟨a, b, ha⟩ := (ht.span _).mp hu
  obtain ⟨d, e, hd⟩ := (ht.span _).mp hv
  have det := hw.saturated
  rw [ha, hd, content_combine, ht.saturated, mul_one] at det
  exact ⟨hw.relation.trans ht.relation.symm, a, b, d, e, det, ha, hd⟩

variable (s : Seed p q c)

/-- When reduction already uses both logs, no diagonal repair is needed. -/
theorem Seed.minimum_reduced (both : TwoLog (reduce h s.terms).terms) :
    Reduced h (s.minimum h).u (s.minimum h).v := by
  rw [Seed.minimum, FourLogNonaxial.repair_fixed both.1 both.2]
  exact (reduce_spec h s.terms).2

theorem Seed.product_bound (red : Reduced h (s.minimum h).u (s.minimum h).v)
    (bound : MinorBound p q D) (hh : ∀ i, h i ≤ H) :
    (s.minimum h).product h ≤ 9 * (D * H * H) := by
  have ht := (s.minimum_spec h).1
  apply FourLogExtremal.product_le_nine_mul red
  intro i j
  rw [weightedMinor_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.mul_le_mul
    (minor_bound s.rank ht.span ht.saturated bound i j) (hh i)) (hh j)

/-- The claimed analytic comparison needs reduction and a floor condition.
A budget-optimal fallback may satisfy neither. -/
theorem Seed.objective_bound {F σ r A B : ℝ}
    (red : Reduced h (s.minimum h).u (s.minimum h).v) (ht : Candidate p q c t)
    (hF : 0 < F) (hσ : Real.log 3 ≤ σ) (hr : 4 ≤ r)
    (floor : σ ≤ cost h (s.minimum h).u / F)
    (ha : cap h F σ t.u ≤ A) (hb : cap h F σ t.v ≤ B) :
    weighted h F σ r (s.minimum h) ≤ 25 / 16 * objective σ r t A B := by
  have hm := (s.minimum_spec h).1
  exact weighted_le red (hm.change ht) ⟨hm.first, hm.second⟩ ⟨ht.first, ht.second⟩
    hF hσ hr floor ha hb

/-- Sufficient at scale 10^12 for all four reported κ when reduction
already uses both columns. Axial repair can exceed this budget. -/
def standardBudget : ℕ := 9 * (3174000 * (16 * 10 ^ 12) * (16 * 10 ^ 12))

theorem standardBudget_fits : standardBudget < 2 ^ 128 := by decide

theorem Seed.standard_product (both : TwoLog (reduce h s.terms).terms)
    (bound : MinorBound p q 3174000) (hh : ∀ i, h i ≤ 16 * 10 ^ 12) :
    (s.minimum h).product h ≤ standardBudget :=
  s.product_bound (s.minimum_reduced both) bound hh

/-- The report supplies a basis with 9 U W < 128 κ². Its six-minor cap
also works for an unsaturated presentation satisfying the same bound. -/
theorem standard_minor_bound {U W κ : ℕ} (ind : Independent p q)
    (hp : ∀ i, (p i).natAbs ≤ U) (hq : ∀ i, (q i).natAbs ≤ W)
    (small : 9 * U * W < 128 * κ ^ 2) (hk : κ ≤ 334) : MinorBound p q 3174000 := by
  have hc : 0 < content p q := by
    obtain ⟨i, j, hne⟩ := ind
    have eq := (saturate p q ⟨i, j, hne⟩).minor_eq i j
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_mul] at eq
    exact hne eq
  have hk2 := Nat.pow_le_pow_left hk 2
  rw [mul_assoc] at small
  have hsize : U * W + U * W ≤ 3174000 := by omega
  intro i j
  refine le_trans ?_ (Nat.le_mul_of_pos_left 3174000 hc)
  refine (Int.natAbs_sub_le _ _).trans (le_trans ?_ hsize)
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (hp i) (hq j)) (Nat.mul_le_mul (hp j) (hq i))

/-- Signed bounds still hold when an axial minimum needed repair. -/
theorem Seed.minimum_bounds {B : ℕ} (hh : ∀ i, 0 < h i)
    (hb : supNorm c ≤ B) (hd : MinorBound p q D) :
    FourLogCapacity.Bounds (s.minimum h) B D := by
  obtain ⟨r, red⟩ := reduce_spec h s.terms
  have hu : (reduce h s.terms).terms.u ≠ 0 := by
    obtain ⟨_, _, inv⟩ := content_eq_one_iff.mp (r.content_eq.trans s.basis)
    intro hz
    have eq := inv.au
    simp [hz, dot] at eq
  refine FourLogCapacity.repair_bounds red hh hu (fun i j _ => ?_) ?_ ?_
  · exact (r.minor_abs i j).trans_le (minor_bound s.rank s.span s.basis hd i j)
  · exact r.gcd.trans (by simp [terms])
  · rw [r.relation, s.relation]
    exact hb

/-- On the same saturated plane at κ = 334, the ordinary product fits
at scale 10^12. Requiring both exponents on the short axis, or raising
the scale to 10^15 off the axis, defeats every unsigned word budget. -/
theorem scale_limits {E : ℕ} (he : 0 < E) :
    let u : Vector4 := ![1, 0, 0, 0]
    let v : Vector4 := ![0, 1500000, 1, 0]
    let h : Fin 4 → ℕ := fun _ => 16 * 10 ^ 12
    let k : Fin 4 → ℕ := fun _ => 16 * 10 ^ 15
    let J : ℕ := 2 ^ 128 - 1
    9 * 1 * 1500000 < 128 * (334 : ℕ) ^ 2 ∧ content u v = 1 ∧
    FourLogNonaxial.Feasible h ⟨u, v, 1, 1⟩ E J ∧
    ¬ FourLogNonaxial.Feasible h ⟨u, v, 1, 0⟩ E J ∧
    ¬ FourLogNonaxial.Feasible k ⟨u, v, 1, 1⟩ E J := by
  intro u v h k J
  have rh : Reduced h u v := by constructor <;> decide
  have rk : Reduced k u v := by constructor <;> decide
  refine ⟨by decide, by decide, ?_⟩
  rw [FourLogNonaxial.feasible_iff (.refl ⟨u, v, 1, 1⟩) rh (by decide) (by exact he),
    FourLogNonaxial.feasible_iff (.refl ⟨u, v, 1, 0⟩) rh (by decide) (by exact he),
    FourLogNonaxial.feasible_iff (.refl ⟨u, v, 1, 1⟩) rk (by decide) (by exact he)]
  decide

end Max.Arithmetic.FourLogSeed
