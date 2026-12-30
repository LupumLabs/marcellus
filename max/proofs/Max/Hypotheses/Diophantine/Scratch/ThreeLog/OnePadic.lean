import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneSeries
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Power
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneGrid

/-! # Specialization of the one-variable determinant

The principal powers are the same integral powers as in the two-additive
variable estimate. The perturbations may vary arbitrarily by entry at the
stated depth. At full size the gain is exactly N K (L - 1) / 2.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OnePadic

open scoped PowerSeries Padic
open PowerSeries OneGrade OneZero
open Max.Arithmetic.PadicInterpolationDeterminant Max.Arithmetic.InterpolationBinomial

set_option autoImplicit false
noncomputable section

variable {p s K L V : ℕ} [hp : Fact p.Prime]

/-- Closed balls about zero have a cofinal basis of ideals. -/
private theorem linear : IsLinearTopology ℤ_[p] ℤ_[p] := by
  apply IsLinearTopology.mk_of_hasBasis ℤ_[p] (p := fun _ => True)
    (s := fun n : ℕ => Ideal.span {(p : ℤ_[p]) ^ n})
  refine Metric.nhds_basis_closedBall.to_hasBasis ?_ ?_
  · intro ε hε
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨n, trivial, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr hx).trans hn.le
  intro n _
  have pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨(p : ℝ) ^ (-(n : ℤ)), zpow_pos pos _, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp hx

attribute [local instance] linear

private theorem valid (hs : 0 < s) : HasEval ((p : ℤ_[p]) ^ s) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  exact (PadicInt.norm_lt_one_iff_dvd _).mpr (dvd_pow_self _ hs.ne')

def ev (p : ℕ) [Fact p.Prime] (hs : 0 < s) : ℤ_[p]⟦X⟧ →+* ℤ_[p] :=
  (aeval (R := ℤ_[p]) (valid (p := p) hs)).toRingHom

theorem ev_X (hs : 0 < s) : ev p hs X = (p : ℤ_[p]) ^ s := by
  change aeval (R := ℤ_[p]) (valid (p := p) hs) X = _
  rw [← Polynomial.coe_X, aeval_coe, Polynomial.aeval_X]

theorem ev_C (hs : 0 < s) (b : ℤ_[p]) : ev p hs (C b) = b := by
  change aeval (valid (p := p) hs) (C b) = _
  rw [← Polynomial.coe_C, aeval_coe, Polynomial.aeval_C, Algebra.algebraMap_self_apply]

theorem ev_binomial (hs : 0 < s) (b z : ℤ_[p]) :
    ev p hs (deformation b z) = principalPower hs b z := rfl

theorem minor {I : Type*} [Fintype I] [DecidableEq I] (hs : 0 < s) (b : ℤ_[p])
    (k l : I → ℕ) (x : I → ℤ_[p]) (E : Matrix I I ℤ_[p]) (hV : Fintype.card I - 1 ≤ V)
    (hE : ∀ i j, (p : ℤ_[p]) ^ (s * V) ∣ E i j) :
    (p : ℤ_[p]) ^ (s * (triangle (Fintype.card I) - ∑ i, k i)) ∣
      (Matrix.of fun i j => x j ^ k i * principalPower hs b (l i * x j) + E i j).det := by
  choose e he using hE
  have h := OneSeries.integral (PadicInt.Coe.ringHom (p := p)) Subtype.coe_injective
    b k l x (fun i j => C (e i j)) hV
  have g := map_dvd (ev p hs) h
  rw [map_pow, ev_X, ← pow_mul, RingHom.map_det] at g
  convert g using 2
  ext1 i j
  change _ = ev p hs (C (x j ^ k i) * deformation b (l i * x j) + X ^ V * C (e i j))
  rw [Matrix.of_apply, he, map_add, map_mul, ev_C, ev_binomial, map_mul, map_pow,
    ev_X, ev_C, pow_mul]

def gain (K L : ℕ) := triangle (K * L) - L * triangle K

theorem count (K L : ℕ) : Fintype.card (Row K L) = K * L := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

theorem row_sum (K L : ℕ) : (∑ r : Row K L, r.2.val) = L * triangle K := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, triangle]
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]

theorem twice_gain (K L : ℕ) : 2 * gain K L = K * L * K * (L - 1) := by
  rw [gain, Nat.mul_sub_left_distrib, twice, mul_left_comm 2 L, twice]
  cases K with
  | zero => simp
  | succ k =>
    cases L with
    | zero => simp
    | succ l =>
      rw [Nat.succ_sub_one, Nat.succ_sub_one,
        show (k + 1) * (l + 1) - 1 = k * l + k + l by
          rw [show (k + 1) * (l + 1) = (k * l + k + l) + 1 by ring, Nat.add_sub_cancel]]
      exact Nat.sub_eq_of_eq_add (by ring)

theorem full (hs : 0 < s) (b : ℤ_[p]) (x : Row K L → ℤ_[p])
    (E : Matrix (Row K L) (Row K L) ℤ_[p])
    (hE : ∀ i j, (p : ℤ_[p]) ^ (s * (K * L - 1)) ∣ E i j) :
    (p : ℤ_[p]) ^ (s * gain K L) ∣ (Matrix.of fun i j =>
      x j ^ i.2.val * principalPower hs b (i.1.val * x j) + E i j).det := by
  have h := minor hs b (fun i => i.2.val) (fun i => i.1.val) x E
    (V := K * L - 1) (by rw [count]) hE
  rw [count, row_sum] at h
  exact h

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OnePadic
