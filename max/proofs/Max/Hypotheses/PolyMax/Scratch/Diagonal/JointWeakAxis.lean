import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakEvery
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossAxis

/-! # No tolerance passes both eighths on the two-charge fixture

At precision at least 32, every positive tolerance either costs the
single row immediately or pays the entire unit square after the start.
At L = 0 the strict personal deletion rule can retain a row of area
exactly one. The eighth budget still fails and the square has no room.
At every positive L the retained set is empty.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakAxis

open Electrostatics RaySurface RayTrace RayAngle Resolution.SplitScale JointWeak JointWeakFloor
open JointWeakDebit JointWeakEntry JointAxial Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

abbrev sample : Finset Space := {0}

theorem gain : Gain (p 2) (q 2) 0 0 :=
  RayShiftCrossAxis.axial (o := 0) (b := ![1,-2])
    (fun i => by fin_cases i <;> simp [p,Axial.point]) JointAxial.unit
    (fun i => by fin_cases i <;> norm_num [q]) (root (by norm_num)).1

theorem costs {σ : ℝ} (sp : 0 < σ) {d : ℕ} (hd : 32 ≤ d) :
    exposed (p 2) (q 2) σ d 0 = RayBudget.square ∧
    ∀ L : ℕ, let W := starts (p 2) (q 2) σ d sample
      ((W = ∅ ∧ sample.card < 8 * (sample.card - W.card)) ∨
        (W = sample ∧ omitted (p 2) (q 2) σ d W = RayBudget.square ∧
          (∑ x ∈ W, volume (exposed (p 2) (q 2) σ d x)) = 1 ∧
          (sample.card : ℝ≥0∞) <
            8 * (2^L * ∑ x ∈ W, volume (exposed (p 2) (q 2) σ d x)))) ∧
      (0 < L → keep (p 2) (q 2) σ d L sample = ∅) := by
  obtain ⟨r,_,_,τ,floor,_⟩ := RayShiftCrossAxis.fixture
  have entire := JointWeakEvery.entire floor sp r gain hd
  refine ⟨entire,?_⟩
  intro L W
  constructor
  · by_cases bad : 0 ∈ weak (p 2) (q 2) σ d
    · left
      have empty : W = ∅ := by simp [W,starts,sample,bad]
      rw [empty]
      decide
    right
    have one : W = sample := by simp [W,starts,sample,bad]
    rw [one]
    refine ⟨rfl,by simp [omitted,sample,entire],by
      simp [sample,entire,JointWeakEvery.unit],?_⟩
    simp only [sample,Finset.card_singleton,Nat.cast_one,Finset.sum_singleton,entire,
      JointWeakEvery.unit,mul_one]
    exact one_lt_mul_of_lt_of_le (by norm_num) (one_le_pow₀ (by norm_num))
  · intro pos
    have miss := JointWeakEvery.removed floor sp r gain hd pos
    exact Finset.eq_empty_of_forall_notMem fun x hx => by
      have mem := Finset.mem_filter.mp hx
      have eq : x = 0 := Finset.mem_singleton.mp (Finset.mem_filter.mp mem.1).1
      exact miss (eq ▸ mem.2)

theorem active {σ : ℝ} (sp : 0 < σ) {d : ℕ} (hd : 32 ≤ d)
    (ok : 0 ∉ weak (p 2) (q 2) σ d) {a : Plane} (sq : a ∈ RayBudget.square) :
    ∃ c : Space, 0 < c 0 ∧ angle c = a ∧
      ∃ v y, 0 < v ∧ (v,y) ∈ route (p 2) (q 2) 0 c ∧ y ∈ weak (p 2) (q 2) σ d ∧
        Level.Regular (p 2) (q 2) (field (p 2) (q 2) y) y ∧ 0 < field (p 2) (q 2) y 0 ∧
        (∀ t < v, ∀ w, (t,w) ∈ route (p 2) (q 2) 0 c → w ∉ weak (p 2) (q 2) σ d) ∧
        ∀ f, Dim (p 2) (q 2) σ d f y → ∃ i,
          JointWallArea.Live (p 2) (q 2) (JointWeakWall.wall (p 2) (q 2) σ d f i) ∧
          JointWall.value (p 2) (q 2) (JointWeakWall.wall (p 2) (q 2) σ d f i) y = 0 :=
  JointWeakEvery.first ok (by rwa [(costs sp hd).1])

theorem too_small (e : ℕ) : sample.card ≤ 2^e := by
  rw [sample,Finset.card_singleton]
  exact Nat.one_le_two_pow

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakAxis
