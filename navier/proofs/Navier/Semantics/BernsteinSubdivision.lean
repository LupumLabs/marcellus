import Navier.Semantics.CasteljauSubdivision
import Navier.Semantics.PolynomialRestriction

/-! Typed child controls and tensor-box subdivision soundness. -/

namespace Navier.Semantics.BernsteinSubdivision

open Finset BernsteinEnclosure CasteljauSubdivision PascalConversion

noncomputable section

def first {n : ℕ} (values : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  triangle n k (padded values) 0

def second {n : ℕ} (values : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  triangle n (n - k) (padded values) k

theorem finite_curve {n : ℕ} (values : Fin (n + 1) → ℝ) (x : ℝ) :
    curve n (padded values) x = ∑ k, values k * weight n k x := by
  rw [curve, sum_range]
  apply sum_congr rfl
  intro k _
  simp [padded, k.isLt]

theorem first_value {n : ℕ} (values : Fin (n + 1) → ℝ) (x : ℝ) :
    (∑ k, first values k * weight n k x) = ∑ k, values k * weight n k (x / 2) := by
  rw [← finite_curve, ← finite_curve]
  calc
    _ = curve n (left (1 / 2) (padded values)) x := by
      apply curve_congr
      intro k hk
      simp only [padded, dif_pos (Nat.lt_succ_of_le hk), first, left]
      exact triangle_value n k 0 _ (by omega)
    _ = _ := by rw [left_curve]; congr 1; ring

theorem second_value {n : ℕ} (values : Fin (n + 1) → ℝ) (x : ℝ) :
    (∑ k, second values k * weight n k x) = ∑ k, values k * weight n k ((1 + x) / 2) := by
  rw [← finite_curve, ← finite_curve]
  calc
    _ = curve n (right (1 / 2) n (padded values)) x := by
      apply curve_congr
      intro k hk
      simp only [padded, dif_pos (Nat.lt_succ_of_le hk), second, right]
      exact triangle_value n (n - k) k _ (by omega)
    _ = _ := by rw [right_curve]; congr 1; ring

def timeFirst {n m : ℕ} (a : Grid n m) (i : Fin (n + 1)) (j : Fin (m + 1)) : ℝ :=
  first (fun k => a k j) i

def timeSecond {n m : ℕ} (a : Grid n m) (i : Fin (n + 1)) (j : Fin (m + 1)) : ℝ :=
  second (fun k => a k j) i

def spaceFirst {n m : ℕ} (a : Grid n m) (i : Fin (n + 1)) (j : Fin (m + 1)) : ℝ :=
  first (a i) j

def spaceSecond {n m : ℕ} (a : Grid n m) (i : Fin (n + 1)) (j : Fin (m + 1)) : ℝ :=
  second (a i) j

theorem tensor_columns {n m : ℕ} (a : Grid n m) (z eta : ℝ) :
    tensorValue a z eta = ∑ j, (∑ i, a i j * weight n i z) * weight m j eta := by
  simp only [tensorValue, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem timeFirst_value {n m : ℕ} (a : Grid n m) (z eta : ℝ) :
    tensorValue (timeFirst a) z eta = tensorValue a (z / 2) eta := by
  simp only [tensor_columns, timeFirst, first_value]

theorem timeSecond_value {n m : ℕ} (a : Grid n m) (z eta : ℝ) :
    tensorValue (timeSecond a) z eta = tensorValue a ((1 + z) / 2) eta := by
  simp only [tensor_columns, timeSecond, second_value]

theorem spaceFirst_value {n m : ℕ} (a : Grid n m) (z eta : ℝ) :
    tensorValue (spaceFirst a) z eta = tensorValue a z (eta / 2) := by
  simp only [tensorValue, spaceFirst, first_value]

theorem spaceSecond_value {n m : ℕ} (a : Grid n m) (z eta : ℝ) :
    tensorValue (spaceSecond a) z eta = tensorValue a z ((1 + eta) / 2) := by
  simp only [tensorValue, spaceSecond, second_value]

theorem half_coordinate (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∃ u ∈ Set.Icc (0 : ℝ) 1, x = u / 2) ∨
      (∃ u ∈ Set.Icc (0 : ℝ) 1, x = (1 + u) / 2) := by
  by_cases h : x ≤ 1 / 2
  · left
    refine ⟨2 * x, ⟨by linarith [hx.1], by linarith⟩, ?_⟩
    ring
  · right
    refine ⟨2 * x - 1, ⟨by linarith, by linarith [hx.2]⟩, ?_⟩
    ring

inductive Enclosure {n m : ℕ} (low high : ℝ) : Grid n m → Prop
  | leaf {a} (controls : ∀ i j, a i j ∈ Set.Icc low high) : Enclosure low high a
  | time {a} (first : Enclosure low high (timeFirst a))
      (second : Enclosure low high (timeSecond a)) : Enclosure low high a
  | space {a} (first : Enclosure low high (spaceFirst a))
      (second : Enclosure low high (spaceSecond a)) : Enclosure low high a

theorem Enclosure.sound {n m : ℕ} {a : Grid n m} {low high : ℝ}
    (certificate : Enclosure low high a) (z eta : ℝ)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (he : eta ∈ Set.Icc (0 : ℝ) 1) :
    tensorValue a z eta ∈ Set.Icc low high := by
  induction certificate generalizing z eta with
  | leaf h => exact tensor_hull _ low high z eta hz he h
  | time _ _ first second =>
    rcases half_coordinate z hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [← timeFirst_value]
      exact first u eta hu he
    · rw [← timeSecond_value]
      exact second u eta hu he
  | space _ _ first second =>
    rcases half_coordinate eta he with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [← spaceFirst_value]
      exact first z u hz hu
    · rw [← spaceSecond_value]
      exact second z u hz hu

theorem converted_enclosure {n m : ℕ} (a : Grid n m) (low high z eta : ℝ)
    (certificate : Enclosure low high (convertTensor a))
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (he : eta ∈ Set.Icc (0 : ℝ) 1) :
    powerValue a z eta ∈ Set.Icc low high := by
  rw [← convertTensor_value]
  exact certificate.sound z eta hz he

theorem restricted_enclosure {n m : ℕ} (a : Grid n m) (t0 t1 y0 y1 low high t y : ℝ)
    (certificate : Enclosure low high
      (convertTensor (restrictTensor a t0 (t1 - t0) y0 (y1 - y0))))
    (ht : t ∈ Set.Icc t0 t1) (hy : y ∈ Set.Icc y0 y1) :
    powerValue a t y ∈ Set.Icc low high := by
  obtain ⟨z, hz, rfl⟩ := affine_coordinate t0 t1 t ht
  obtain ⟨eta, he, rfl⟩ := affine_coordinate y0 y1 y hy
  rw [← restriction_value]
  exact converted_enclosure _ low high z eta certificate hz he

end
end Navier.Semantics.BernsteinSubdivision

/-- info: 'Navier.Semantics.BernsteinSubdivision.first_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BernsteinSubdivision.first_value

/-- info: 'Navier.Semantics.BernsteinSubdivision.second_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BernsteinSubdivision.second_value

/-- info: 'Navier.Semantics.BernsteinSubdivision.Enclosure.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BernsteinSubdivision.Enclosure.sound

/-- info: 'Navier.Semantics.BernsteinSubdivision.restricted_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BernsteinSubdivision.restricted_enclosure
