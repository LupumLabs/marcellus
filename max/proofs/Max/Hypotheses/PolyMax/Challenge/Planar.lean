import Max.Hypotheses.PolyMax.Challenge.Planar.Transfer

/-! # The planar challenges R1.H1 and R1.H2

In the site plane one can count all regular points, without regularity
elsewhere. Off the plane one can count all isolated points. Each budget
can be tested at fixed sites with rational strengths that avoid bounded
integer relations. These conversions preserve the budget exactly.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Planar

open Electrostatics EuclideanGeometry AffineSubspace Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {H B : ℕ → ℕ}

inductive Region where
  | onPlane
  | offPlane

open Region

def locus (region : Region) (q : Fin n → ℝ) (p : Fin n → Space) : Set Space :=
  match region with
  | onPlane => equilibria q p ∩ plane p
  | offPlane => outside q p

def retained (region : Region) (q : Fin n → ℝ) (p : Fin n → Space) : Set Space :=
  match region with
  | onPlane => nondegenerateEquilibria q p ∩ plane p
  | offPlane => isolatedLocus p q \ plane p

/-- R1.H1 uses the first region and R1.H2 the second. -/
def Bound (region : Region) (B : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
    Function.Injective p → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) →
    ¬ Collinear ℝ (range p) → affineSpan ℝ (range p) ≠ ⊤ →
    (locus region q p).encard ≤ B n

def TestBound (region : Region) (H B : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
    Function.Injective p → Test (H n) p q →
    ¬ Collinear ℝ (range p) → affineSpan ℝ (range p) ≠ ⊤ →
    (locus region q p).encard ≤ B n

def LocalBound (region : Region) (B : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
    Function.Injective p → (∀ j, q j ≠ 0) →
    ¬ Collinear ℝ (range p) → affineSpan ℝ (range p) ≠ ⊤ →
    (retained region q p).encard ≤ B n

variable {region : Region}

theorem Bound.test (count : Bound region B) (H : ℕ → ℕ) : TestBound region H B := by
  intro n hn q p hp t
  exact count n hn q p hp (t.sums.active (Nat.succ_pos _)) t.regular

theorem TestBound.localBound (count : TestBound region H B) : LocalBound region B := by
  intro n hn q p hp hq nc low
  obtain ⟨r,test,_,inside,out⟩ := (transfer (H n) hn nc hp hq).exists
  apply le_trans _ (count n hn r p hp test nc low)
  cases region
  · exact inside
  exact out

theorem LocalBound.bound (count : LocalBound region B) : Bound region B := by
  intro n hn q p hp hq reg nc low
  refine le_trans (encard_mono ?_) (count n hn q p hp hq nc low)
  have sub : equilibria q p ⊆ nondegenerateEquilibria q p := fun x h => ⟨h,reg x h⟩
  cases region
  · exact inter_subset_inter_left _ sub
  exact fun _ hx => ⟨le_isolated _ sub hx.1,hx.2.1⟩

theorem bound_iff_test (region : Region) (H B : ℕ → ℕ) :
    Bound region B ↔ TestBound region H B :=
  ⟨fun h => h.test H,fun h => h.localBound.bound⟩

theorem bound_iff_local (region : Region) (B : ℕ → ℕ) :
    Bound region B ↔ LocalBound region B :=
  ⟨fun h => (h.test 0).localBound,LocalBound.bound⟩

def H1 : Prop := ∃ C d : ℕ, Bound onPlane (fun n => C*n^d)
def H2 : Prop := ∃ C d : ℕ, Bound offPlane (fun n => C*n^d)

end
end Max.Hypotheses.PolyMax.Challenge.Planar
