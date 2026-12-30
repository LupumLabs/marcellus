import Max.Hypotheses.PolyMax.Diagonal.JointPolynomialPrice
import Max.Hypotheses.PolyMax.Witness

/-! # A quarter of the angular mass at one polynomial depth would suffice

The witness is a regular array reaching the unrestricted maximum of
isolated roots. The sample has the full maximum as its cardinality.
The open input may select one such array, a certified floor and one
depth at each large size. All bearings use those same choices.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.JointPolynomialGate

open Electrostatics Level Challenge JointTailSlice JointPolynomialPrice JointWeakFloor
open Set Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n a c r : ℕ}

/-- All positive sizes omitted by an eventual upper bound fit one coefficient. -/
theorem extend (h : ∀ᶠ n : ℕ in atTop, maxCount n ≤ c*n^r) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^r) := by
  obtain ⟨N,large⟩ := eventually_atTop.1 h
  refine ⟨max c (maxCount N), (bound_iff_isolated _).mp ((bound_iff_maxCount _).mpr ?_)⟩
  intro n hn
  rcases le_total N n with le|le
  · exact (large n le).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  exact (maxCount_mono hn le).trans ((le_max_right ..).trans
    (Nat.le_mul_of_pos_right _ (by positivity)))

/-- Regular physical array with active labels at distinct positions. -/
structure Eligible (w : Path.P n) : Prop where
  inj : Function.Injective w.1
  active : ∀ i, w.2 i ≠ 0
  regular : ∀ x, Equilibrium w.1 w.2 x → Nondegenerate w.1 w.2 x

/-- All the data preceding the angular estimate exist at every positive size. -/
theorem available (n : ℕ) [NeZero n] :
    ∃ (w : Path.P n) (z : Fin (maxCount n) → Space), Eligible w ∧ (∑ i, w.2 i) ≠ 0 ∧
      ∃ (_s : Sample w.1 w.2 0 z) (τ : ℝ), Floor w.1 w.2 τ := by
  obtain ⟨C,pass,pos,_,net,_⟩ := maxCount_certified 0 (NeZero.pos n)
  obtain ⟨z,inj,roots⟩ := pass.roots
  obtain ⟨τ,good⟩ := exists_floor pos.injective pos.active net
  exact ⟨(sites C,charges C),z,⟨pos.injective,pos.active,pos.nondegenerate⟩,
    net,⟨inj,fun j => Level.zero_iff.mpr (roots j)⟩,τ,good⟩

/-- Open. It is sufficient to achieve the cap once per site count. -/
def Quarter (n d : ℕ) [NeZero n] : Prop :=
  ∃ (w : Path.P n) (z : Fin (maxCount n) → Space), Eligible w ∧ (∑ i, w.2 i) ≠ 0 ∧
    ∃ (s : Sample w.1 w.2 0 z) (τ : ℝ), Floor w.1 w.2 τ ∧
      4 * unpaid s τ d ≤ maxCount n

/-- Open at a fixed power. Even the choice of depth can depend on the array. -/
def Target (a : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ d ≤ n^a, Quarter n d

/-- Open at the largest dyadic depth below or equal to the site count. -/
def Linear : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Quarter n (linear n)

theorem eventually_bound (h : Target a) :
    ∀ᶠ n : ℕ in atTop, maxCount n ≤ 10*2^225 * n^(49+6*a) := by
  filter_upwards [h,eventually_ge_atTop 2] with n ok hn
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨d,hd,w,z,ready,_,s,τ,floor,cap⟩ := ok
  exact explicit hn ready.inj ready.active floor s hd cap

theorem sufficient (h : Target a) : PolynomialMaxwell := by
  obtain ⟨C,bound⟩ := extend (eventually_bound h)
  exact ⟨C,49+6*a,bound⟩

theorem reduce (h : Linear) : Target 1 := by
  filter_upwards [h] with n ok inst
  exact ⟨linear n,by simpa using (JointPolynomialPrice.range n).1,ok⟩

theorem isolated55 (h : Linear) : ∃ C : ℕ, IsolatedBound (fun n => C * n^55) :=
  extend (eventually_bound (reduce h))

theorem polynomial (h : Linear) : PolynomialMaxwell :=
  sufficient (reduce h)

end
end Max.Hypotheses.PolyMax.Diagonal.JointPolynomialGate
