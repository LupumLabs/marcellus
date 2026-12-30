import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReached

/-! # Count the unpaid angular charges on a star of legal merges

Choose one receiver at a largest charge magnitude. For each other
site count the distinct remaining positions reached by at least one
start lost under that particular merge. Sum over the different merges
with multiplicity and keep one field and one floor throughout.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStar

open Electrostatics Challenge Level SignSpread JointWeakDeleteTips
open JointWeakDeleteGeneric JointWeakDeleteMultiplicity JointWeakDeleteInventory
open JointWeakDeletePolynomialStep JointTailCensus JointTailNamed JointPolynomialCrowd
open JointMixedReached JointTailRoster JointPolynomialPrice JointWeakFloor RayReached
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i j : Fin n} {z : Fin (maxCount n) → Space} {τ : ℝ}

def Hub (q : Fin n → ℝ) (j : Fin n) := ∀ i, |q i| ≤ |q j|

def senders (j : Fin n) := Finset.univ.erase j

def bill (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :=
  ∑ i ∈ senders j, amount s τ i j

def fee (s : Sample p q 0 z) :=
  JointTailCrowd.cost n (linear n) (bits n) (light s (level n) (rooms n)).card

def change (n : ℕ) := maxCount n - maxCount (n-1)

omit [NeZero n] in
theorem count (j : Fin n) : (senders j).card = n - 1 := by
  rw [senders,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]

theorem choose (q : Fin n → ℝ) : ∃ j, Hub q j := by
  obtain ⟨j,_,best⟩ := Finset.exists_max_image Finset.univ (fun i => |q i|) Finset.univ_nonempty
  exact ⟨j,fun i => best i (Finset.mem_univ i)⟩

theorem edge (hn : 128 ≤ n) (r : Ready p q) (full : DeleteStart.Full p q) (dir : Directed q i j)
    (s : Sample p q 0 z) (h : Floor p q τ) :
    (linear n : ℝ≥0∞) * change n ≤ 32 * maxCount n + linear n * fee s +
      2 * linear n * amount s τ i j := by
  obtain ⟨w,a,old,on⟩ := JointMixedReached.restrict r full dir s
  have ht := (room hn).1
  have sub := JointMixedSample.balance (by omega) r.prepared.inj r.prepared.active
    h s a old (show 3 ≤ bits n by omega) (level n) (rooms n) (linear n)
  have low : (change n : ℝ≥0∞) ≤ (lost r dir).card := by
    exact_mod_cast JointMixedReached.price (by omega) r full dir
  apply (mul_le_mul_right low _).trans
  rw [amount,identify s a old on]
  simpa only [fee,remaining,linear,bits,Nat.cast_pow,Nat.cast_ofNat] using sub

theorem total (hn : 128 ≤ n) (r : Ready p q) (full : DeleteStart.Full p q) (big : Hub q j)
    (s : Sample p q 0 z) (h : Floor p q τ) :
    ↑(n-1 : ℕ) * ((linear n : ℝ≥0∞) * change n) ≤
      ↑(n-1 : ℕ) * (32 * maxCount n + (linear n : ℝ≥0∞) * fee s) +
        2 * linear n * bill s τ j := by
  have all (i) (hi : i ∈ senders j) :=
    edge hn r full (show Directed q i j from ⟨(Finset.mem_erase.mp hi).1,big i⟩) s h
  have high := Finset.sum_le_sum all
  rwa [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    count,← Finset.mul_sum] at high

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStar
