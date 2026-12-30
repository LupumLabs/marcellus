import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRoot
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialChain

/-! # A positive weight requires a crowded component at every coarser level

In particular a selected strip of at most n^51 labels may retain its
personal angular mass and still have zero weight in the final test.
The conclusion below uses the selected rows and does not assume they
are a maximizing inventory.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSupport

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open Resolution JointTailComponent
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ} {x : Space}

theorem crowded (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x) (hr : r ≤ JointPolynomialCrowd.level n) :
    n^51 < (roster z (cell p q r x)).card := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  have ex : (trace p q (remaining s τ) (z a)).Nonempty := by
    by_contra! empty
    apply pos.ne'
    simp [JointMixedRoot.weight,empty,RayApart.charge,number]
  obtain ⟨y,hy,arr⟩ := ex
  have main := (large hn hp hq h s hy).1
  have eq := JointTailComponent.terminal hp hq h (room hn).2.2 s
    (JointTailCrowd.subset s hy.1) (j := a) arr
  rw [← eq] at main
  exact main.trans_le (Finset.card_le_card (JointPolynomialChain.labels ⟨0,hq 0⟩ hr z))

theorem sparse (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (size : m ≤ n^51) (hx : x ∈ rows s) :
    JointMixedRoot.weight s τ x = 0 := by
  by_contra! ne
  have big := crowded hn hp hq h s hx (pos_of_ne_zero ne) le_rfl
  have cap := Finset.card_filter_le Finset.univ
    (fun a => z a ∈ cell p q (JointPolynomialCrowd.level n) x)
  rw [Finset.card_univ,Fintype.card_fin] at cap
  exact big.not_ge (cap.trans size)

theorem hidden (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x) (hr : r ≤ JointPolynomialCrowd.level n)
    {L W : ℕ} (fine : 2*L+4*W+94 ≤ 2^r) :
    ∀ u ∈ cell p q r x, ¬JointTailAxis.Visible p q u L W := by
  have high := crowded hn hp hq h s hx pos hr
  have nn : 2 ≤ n^51 := (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)
  exact fun _ hu vis => (nn.trans_lt high).not_ge
    (JointTailAxis.sub ⟨0,hq 0⟩ s fine hu vis)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSupport
