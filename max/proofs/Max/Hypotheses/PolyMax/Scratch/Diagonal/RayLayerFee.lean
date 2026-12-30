import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLayers
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayZoomArea

/-! # A summable angular price for each source scale

At k ≤ L the spatial grid needs 2^(3(L−k+29)) cells per shell.
At k > L, one spatial chart per shell suffices and gives a geometric
discount. Both estimates are for absolute multiplicity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLayerFee

open Electrostatics Resolution.SplitScale RayGrid RayLocate RayLayers
open RayAtlas RayApart Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n L k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {t : ℝ}

def fee (n L : ℕ) := Fintype.card (Pair n) * price n L

omit [NeZero n] in
theorem step (n L k : ℕ) : 2^k * fee n L ≤ fee n (L+k) := by
  unfold fee price
  have a : k + 3*(L+29) ≤ 3*(L+k+29) := by omega
  rw [mul_left_comm,← mul_assoc (2^k),← pow_add]
  gcongr
  · norm_num

omit [NeZero n] in
theorem comparison (n : ℕ) :
    (3*80*512)^2 * (9 * (4 * RayLines.cost n)) ≤ price n 0 := by
  unfold price
  simp only [← mul_assoc]
  apply Nat.mul_le_mul_right
  norm_num

theorem early (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (sub : S ⊆ Domain p q) (tp : 0 < t) (field_le : ∀ x ∈ S, t ≤ ‖field p q x‖)
    (A : Atlas (band p q S t L k)) (small : k ≤ L) :
    charge p q (band p q S t L k) ≤ (fee n (L-k) : ℝ≥0∞) := by
  have wt : weight t L k = (4:ℝ)^(L-k) * t := by
    rw [RayLayers.weight,div_eq_iff (by positivity),mul_right_comm,← pow_add,
      Nat.sub_add_cancel small]
  have ctrl (x) (h : x ∈ band p q S t L k) : Controlled p q t (L-k) x :=
    ⟨(controlled h).trans_eq wt,field_le x h.1⟩
  rw [fee,Nat.cast_mul]
  exact count hp hq mass (inter_subset_left.trans sub) A tp ctrl (anchor p)
    (radius p q (weight t L k/n)) fun _ h => covered (sub h.1).1.1 hq tp h

theorem late (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (sub : S ⊆ Domain p q) (tp : 0 < t) (field_le : ∀ x ∈ S, t ≤ ‖field p q x‖)
    (A : Atlas (band p q S t L (L+k))) :
    charge p q (band p q S t L (L+k)) ≤ (2:ℝ≥0∞)⁻¹ ^ k * fee n 0 := by
  have wt : weight t L (L+k) = ((4:ℝ)^k)⁻¹ * t := by
    rw [RayLayers.weight,pow_add]
    field_simp
  have low (x) (h : x ∈ band p q S t L (L+k)) :
      gap p x * Conditioned.slope p q x ≤ ((4:ℝ)^k)⁻¹ * ‖field p q x‖ :=
    ((controlled h).trans_eq wt).trans (mul_le_mul_of_nonneg_left (field_le _ h.1)
      (by positivity))
  apply (RayZoomArea.estimate hp hq mass (inter_subset_left.trans sub) A (by positivity) low
    (anchor p) (radius p q (weight t L (L+k)/n)) fun _ h =>
      covered (sub h.1).1.1 hq tp h).trans
  have compare : ENNReal.ofReal ((4^k:ℝ)⁻¹) ^ 2 ≤ (2:ℝ≥0∞)⁻¹ ^ k := by
    rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_pow,inv_pow,← pow_mul,mul_comm k,pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by norm_num) _)
  rw [fee,Nat.cast_mul,mul_left_comm ((2:ℝ≥0∞)⁻¹ ^ k),
    ← mul_assoc (↑(Fintype.card (Pair n)) : ℝ≥0∞) ((2:ℝ≥0∞)⁻¹ ^ k)]
  refine mul_le_mul' (mul_le_mul_right compare _) ?_
  have c := Nat.cast_le (α := ℝ≥0∞) |>.mpr (comparison n)
  norm_num at c ⊢
  exact c

theorem geometric (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (tp : 0 < t)
    (field_le : ∀ x ∈ S, t ≤ ‖field p q x‖) (A : Atlas (band p q S t L k)) :
    charge p q (band p q S t L k) ≤ (2:ℝ≥0∞)⁻¹ ^ k * fee n L := by
  rw [← ENNReal.inv_pow,mul_comm,← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),mul_comm]
  rcases le_total k L with small|large
  · apply (mul_le_mul_right (early hp hq mass sub tp field_le A small) _).trans
    have h := step n (L-k) k
    rw [Nat.sub_add_cancel small] at h
    exact_mod_cast h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  apply (mul_le_mul_right (late hp hq mass sub tp field_le A) _).trans
  rw [pow_add,mul_assoc,← ENNReal.inv_pow,
    ENNReal.mul_inv_cancel_left (by positivity) (by finiteness)]
  exact_mod_cast (show 2^L * fee n 0 ≤ fee n L by simpa only [zero_add] using step n 0 L)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLayerFee
