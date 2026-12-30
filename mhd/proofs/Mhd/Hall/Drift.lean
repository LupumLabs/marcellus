import Mhd.Hall.DriftUpper
import Mhd.Hall.CoupledStep

/-! Conservation drift for finite prefixes of an inexact coupled solve. -/

namespace Mhd.Drift

open Aeneas.Std
open Mhd.NativeCt
open Mhd.HallAdjoint.Periodic (Wraps cartesian)
open Mhd.CoupledStep (Vec)
open Mhd.HallCtExactBalanceScalar (binary64Value)
open Mhd.Checkpoint (units)
open Finset

set_option autoImplicit false
noncomputable section

variable {S : Type} {n : ℕ} {w : Wraps S}

/-- The signed edge integral includes all three induction terms. -/
def Residual (w : Wraps S) (b c e : Vec S) (r : ℝ) : Prop :=
  let f := b + curl w e
  ∀ v, |c.x v - f.x v| ≤ r ∧ |c.y v - f.y v| ≤ r ∧ |c.z v - f.z v| ≤ r

theorem divergence_step {b c e : Vec S} {r : ℝ} (h : Residual w b c e r) (v : S) :
    |div w c v - div w b v| ≤ 6 * r := by
  rw [← Mhd.CoupledStep.divergence w b e]
  let f := b + curl w e
  change |div w c v - div w f v| ≤ _
  have h₁ := abs_le.mp (h (w.x v)).1
  have h₂ := abs_le.mp (h (w.y v)).2.1
  have h₃ := abs_le.mp (h (w.z v)).2.2
  have h₄ := abs_le.mp (h v).1
  have h₅ := abs_le.mp (h v).2.1
  have h₆ := abs_le.mp (h v).2.2
  simp only [div, Pi.add_apply, d]
  unfold f
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₃,h₄,h₅,h₆],
    by linarith only [h₁,h₂,h₃,h₄,h₅,h₆]⟩

private theorem telescope (v r : ℕ → ℝ) (step : ∀ i < n, |v (i+1) - v i| ≤ r i) :
    |v n - v 0| ≤ ∑ i ∈ range n, r i := by
  rw [← sum_range_sub v n]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => step i (mem_range.mp hi))

theorem divergence {b e : ℕ → Vec S} {r : ℕ → ℝ}
    (steps : ∀ i < n, Residual w (b i) (b (i+1)) (e i) (r i)) (v : S) :
    |div w (b n) v - div w (b 0) v| ≤ 6 * ∑ i ∈ range n, r i := by
  rw [mul_sum]
  exact telescope (fun i => div w (b i) v) (fun i => 6 * r i)
    (fun i hi => divergence_step (steps i hi) v)

def mean [Fintype S] (v : S → ℝ) := (∑ q, v q) / Fintype.card S

private theorem cut [Fintype S] [Nonempty S] (b c f : S → ℝ) (r : ℝ)
    (same : ∑ q, f q = ∑ q, b q) (err : ∀ q, |c q - f q| ≤ r) :
    |mean c - mean b| ≤ r := by
  have pos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  rw [mean, mean, ← same, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum fun i _ => err i).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm])

abbrev Grid (x y z : ℕ) := Fin x × Fin y × Fin z
variable {x y z : ℕ}

def Planes (b c : Vec (Grid x y z)) (r : ℝ) : Prop :=
  (∀ i, |mean (fun q => c.x (i,q)) - mean (fun q => b.x (i,q))| ≤ r) ∧
  (∀ j, |mean (fun q : Fin x × Fin z => c.y (q.1,j,q.2)) -
    mean (fun q : Fin x × Fin z => b.y (q.1,j,q.2))| ≤ r) ∧
  (∀ k, |mean (fun q : Fin x × Fin y => c.z (q.1,q.2,k)) -
    mean (fun q : Fin x × Fin y => b.z (q.1,q.2,k))| ≤ r)

variable [NeZero x] [NeZero y] [NeZero z]

theorem flux_step {b c e : Vec (Grid x y z)} {r : ℝ}
    (h : Residual (cartesian x y z) b c e r) : Planes b c r := by
  obtain ⟨hx, hy, hz⟩ := Mhd.CoupledStep.flux b e
  exact ⟨fun i => cut _ _ _ r (hx i) (fun q => (h (i,q)).1),
    fun j => cut _ _ _ r (hy j) (fun q => (h (q.1,j,q.2)).2.1),
    fun k => cut _ _ _ r (hz k) (fun q => (h (q.1,q.2,k)).2.2)⟩

theorem flux {b e : ℕ → Vec (Grid x y z)} {r : ℕ → ℝ}
    (steps : ∀ i < n, Residual (cartesian x y z) (b i) (b (i+1)) (e i) (r i)) :
    Planes (b 0) (b n) (∑ i ∈ range n, r i) := by
  have bound i hi := flux_step (steps i hi)
  exact ⟨fun j => telescope (fun i => mean (fun q => (b i).x (j,q))) r
      (fun i hi => (bound i hi).1 j),
    fun j => telescope (fun i => mean (fun q : Fin x × Fin z => (b i).y (q.1,j,q.2))) r
      (fun i hi => (bound i hi).2.1 j),
    fun j => telescope (fun i => mean (fun q : Fin x × Fin y => (b i).z (q.1,q.2,j))) r
      (fun i hi => (bound i hi).2.2 j)⟩

/-- Use the interpreted balance on unrounded changes and midpoint losses. -/
def EnergyStep (kin mag visc ohmic : ℕ → ℝ) (i : ℕ) (bound : ℝ) : Prop :=
  ∃ δ : ℝ, Mhd.Generated.CoupledArithmetic.balance Mhd.CoupledArithmetic.realOps
    (kin (i+1) - kin i) (mag (i+1) - mag i) (visc i) (ohmic i) = .ok δ ∧ |δ| ≤ bound

theorem energy {kin mag visc ohmic d : ℕ → ℝ}
    (steps : ∀ i < n, EnergyStep kin mag visc ohmic i (d i)) :
    |kin n - kin 0 + (mag n - mag 0) + ∑ i ∈ range n, (visc i + ohmic i)| ≤
      ∑ i ∈ range n, d i := by
  rw [← sum_range_sub kin n, ← sum_range_sub mag n, ← sum_add_distrib, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  obtain ⟨δ, run, bound⟩ := steps i (mem_range.mp hi)
  simp only [Mhd.Generated.CoupledArithmetic.balance, Mhd.CoupledArithmetic.realOps,
    Aeneas.Std.Result.ok.injEq] at run
  rw [← add_assoc, run]
  exact bound

def total (r : ℕ → U64) (n : ℕ) := ∑ i ∈ range n, units (r i).val

/-- Arguments to the captured encoder are split from the exact integer total. -/
def Published (a : ℕ) (w : U64) : Prop :=
  ∃ s h t, Parts a s h t ∧ Mhd.Generated.DriftUpper.encode s h t = .ok (some w)

theorem scaled_total {r : ℕ → U64} {k : ℕ} {v : U64}
    (finite : ∀ i < n, (r i).val < 2047 * 2^52)
    (word : Published (k * total r n) v) :
    (k : ℝ) * (∑ i ∈ range n, binary64Value (r i)) ≤ binary64Value v := by
  obtain ⟨_, _, _, parts, run⟩ := word
  apply le_of_eq_of_le _ (readout parts run).2.1
  rw [Nat.cast_mul, total, Nat.cast_sum, mul_assoc, sum_mul]
  exact congrArg ((k : ℝ) * ·) (sum_congr rfl fun i hi => positive_units _ (finite i (mem_range.mp hi)))

/-- The three reports cover one contiguous trajectory. The hypotheses are
    the native per-step enclosures, word provenance and exact accumulation. -/
theorem trajectory {b e : ℕ → Vec (Grid x y z)} {kin mag visc ohmic : ℕ → ℝ}
    {r d : ℕ → U64} {m g u : U64}
    (rf : ∀ i < n, (r i).val < 2047 * 2^52) (df : ∀ i < n, (d i).val < 2047 * 2^52)
    (magnetic : ∀ i < n, Residual (cartesian x y z) (b i) (b (i+1)) (e i) (binary64Value (r i)))
    (ledger : ∀ i < n, EnergyStep kin mag visc ohmic i (binary64Value (d i)))
    (means : Published (total r n) m) (cells : Published (6 * total r n) g)
    (balance : Published (total d n) u) :
    Planes (b 0) (b n) (binary64Value m) ∧
    (∀ v, |div (cartesian x y z) (b n) v - div (cartesian x y z) (b 0) v| ≤ binary64Value g) ∧
    |kin n - kin 0 + (mag n - mag 0) + ∑ i ∈ range n, (visc i + ohmic i)| ≤ binary64Value u := by
  have scalar {p : ℕ → U64} {a : U64} (fin : ∀ i < n, (p i).val < 2047 * 2^52)
      (word : Published (total p n) a) :
      (∑ i ∈ range n, binary64Value (p i)) ≤ binary64Value a := by
    simpa only [Nat.cast_one, one_mul] using
      scaled_total (k := 1) fin (v := a) (by rw [one_mul]; exact word)
  have cell := scaled_total rf cells
  rw [Nat.cast_ofNat] at cell
  have plane := scalar rf means
  obtain ⟨hx, hy, hz⟩ := flux (r := fun i => binary64Value (r i)) magnetic
  exact ⟨⟨fun i => (hx i).trans plane, fun j => (hy j).trans plane,
      fun k => (hz k).trans plane⟩,
    fun v => (divergence (r := fun i => binary64Value (r i)) magnetic v).trans cell,
    (energy (d := fun i => binary64Value (d i)) ledger).trans (scalar df balance)⟩

end
end Mhd.Drift
