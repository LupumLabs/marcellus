import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLayerFee
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySpread

/-! # Absolute angular area above a fixed positive field level

At bias scale t pay all critical positions with field norm ≥ t and
gap times unsigned inverse-cube slope ≤ 4^L t. The sum runs over
source scales, with no cutoff depending on the aspect ratio or the
height of the data. For k ≤ L + ceil(log₄ n) there are at most
2n²·2^(3(L + ceil(log₄ n) − k + 29)) Taylor models. For larger k,
at most 2n² spatial charts suffice. Their prices sum geometrically.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShell

open Electrostatics Resolution.SplitScale RayLocate RayLayers RayLayerFee RayAtlas RayApart
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {x : Space} {t : ℝ}

def price (n L : ℕ) := 2 * fee n (L + Nat.clog 4 n)

theorem assign (off : ∀ i, x ≠ p i) (live : ∀ i, q i ≠ 0)
    (mem : x ∈ S) (h : gap p x * Conditioned.slope p q x ≤ 4^L * t) :
    ∃ k, x ∈ band p q S t (L + Nat.clog 4 n) k := by
  apply RayLayers.assign off live mem
  intro i
  have one : term p q x i ≤ gap p x * Conditioned.slope p q x := by
    apply mul_le_mul_of_nonneg_left _ (gap_pos off).le
    exact Finset.single_le_sum (f := fun i => |q i| / dist x (p i)^3)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have hn : (n:ℝ) ≤ 4^Nat.clog 4 n := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 4) n
  exact (mul_le_mul hn (one.trans h) (by unfold term; have := gap_pos off; positivity)
    (by positivity)).trans_eq (by rw [pow_add]; ring)

theorem count (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S) (tp : 0 < t)
    (good : ∀ x ∈ S, t ≤ ‖field p q x‖ ∧ gap p x * Conditioned.slope p q x ≤ 4^L * t) :
    charge p q S ≤ price n L := by
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  let T := band p q S t (L + Nat.clog 4 n)
  have cover (x) (h : x ∈ S) : ∃ k, x ∈ T k := assign (sub h).1.1 hq h (good x h).2
  have inc (k) : T k ⊆ S := inter_subset_left
  have mt (k) : MeasurableSet (T k) := RayLayers.measurable p q ms _ _ _
  apply (RaySpread.charge_le A sub inc mt cover).trans
  apply (ENNReal.tsum_le_tsum fun k => geometric hp hq mass sub tp
    (fun x h => (good x h).1) (RayIntegral.trim A (inc k) (mt k))).trans_eq
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,price,Nat.cast_mul,Nat.cast_ofNat]

/-- A whole common field threshold, without selecting a direction or a tangent. -/
def paid (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (L : ℕ) :=
  {x | t ≤ ‖field p q x‖ ∧ gap p x * Conditioned.slope p q x ≤ (4:ℝ)^L * t}

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (L : ℕ) :
    MeasurableSet (paid p q t L) := by
  have m : Measurable (Conditioned.slope p q) := by unfold Conditioned.slope; fun_prop
  exact (measurableSet_le measurable_const (RayReached.field_measurable p q).norm).inter
    (measurableSet_le ((gap_cont p).measurable.mul m) measurable_const)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShell
