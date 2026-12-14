import Navier.Hall.SampleData

/-!
# Integer checks for the signed Hall rule

The support is the m = 600, d = 221 row finite support
certificates. Splitting it into groups bounds the memory used by each
kernel reduction. Each weight uses one division after the full products.
The sine endpoints are squared before rounding the weights.
-/

namespace Navier.Analysis.Hall.Lower

open Finset Grid

set_option autoImplicit false
set_option maxRecDepth 4096

private def group0 : List ℕ :=
  [1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18, 19, 20, 22, 23]
private def group1 : List ℕ :=
  [24, 26, 27, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 48]
private def group2 : List ℕ :=
  [49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 64, 65, 67, 68, 69, 71, 72]
private def group3 : List ℕ :=
  [73, 75, 76, 77, 79, 80, 81, 83, 84, 86, 87, 88, 90, 91, 92, 94, 95, 96]
private def group4 : List ℕ :=
  [98, 99, 100, 102, 103, 105, 106, 107, 109, 110, 111, 113, 114, 115, 117, 118, 119, 121]
private def group5 : List ℕ :=
  [122, 124, 125, 126, 128, 129, 130, 132, 133, 134, 136, 137, 138, 140, 141, 143, 144, 145]
private def group6 : List ℕ :=
  [147, 148, 149, 151, 152, 153, 155, 156, 157, 159, 160, 162, 163, 164, 166, 167, 168, 170]
private def group7 : List ℕ :=
  [171, 172, 174, 175, 176, 178, 179, 181, 182, 183, 185, 186, 187, 189, 190, 191, 193, 194]
private def group8 : List ℕ :=
  [195, 197, 198, 200, 201, 202, 204, 205, 206, 208, 209, 210, 212, 213, 214, 216, 217, 219]
private def group9 : List ℕ :=
  [220, 221, 223, 224, 225, 227, 228, 229, 231, 232, 233, 235, 236, 238, 239, 240, 242, 243]
private def group10 : List ℕ :=
  [244, 246, 247, 248, 250, 251, 252, 254, 255, 257, 258, 259, 261, 262, 263, 265, 266, 267]
private def group11 : List ℕ :=
  [269, 270, 271, 273, 274, 276, 277, 278, 280, 281, 282, 284, 285, 286, 288, 289, 290, 292]
private def group12 : List ℕ :=
  [293, 295, 296, 297, 299, 300]

private def nodes : List ℕ :=
  group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++
    group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12

/-- The support of the extrapolation rule for the lower bound. -/
def S : Finset ℕ := nodes.toFinset

set_option maxHeartbeats 2000000 in
private theorem distinct : nodes.Nodup := by decide +kernel

theorem sub : S ⊆ Icc 1 300 := by
  have a : nodes.all (fun j => 1 ≤ j && j ≤ 300) = true := by decide +kernel
  intro j hj
  have h := List.all_eq_true.mp a j (List.mem_toFinset.mp hj)
  simpa using h

theorem size : S.card = 222 := by
  rw [S, List.toFinset_card_of_nodup distinct]
  decide +kernel

theorem first : 1 ∈ S ∧ 2 ∈ S ∧ 3 ∈ S := by
  simp only [S, List.mem_toFinset]
  decide +kernel

def bottom (i : ℕ) := lo i ^ 2
def top (i : ℕ) := hi i ^ 2

/-- The smaller endpoint difference may saturate at zero. -/
def narrow (i j : ℕ) : ℕ :=
  if i < j then bottom j - top i else bottom i - top j

def wide (i j : ℕ) : ℕ :=
  if i < j then top j - bottom i else top i - bottom j

def product (i : ℕ) (f : ℕ → ℕ) :=
  (nodes.map fun j => if j = i then 1 else f j).prod

theorem product_eq {i : ℕ} (hi : i ∈ S) (f : ℕ → ℕ) :
    product i f = ∏ j ∈ S.erase i, f j := by
  rw [product, ← List.prod_toFinset _ distinct]
  change (∏ j ∈ S, if j = i then 1 else f j) = _
  rw [← prod_erase_mul _ _ hi, if_pos rfl, mul_one]
  exact prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1

/-- An unresolved denominator alone exceeds the entire variation budget. -/
def cost (i : ℕ) :=
  let d := product i (narrow i)
  if d = 0 then 10 ^ 13 else 10 ^ 12 * product i top / d + 1

set_option maxHeartbeats 2000000

private theorem check0 : (group0.map cost).sum = 5714636235158 := by decide +kernel
private theorem check1 : (group1.map cost).sum = 138464547356 := by decide +kernel
private theorem check2 : (group2.map cost).sum = 53189424596 := by decide +kernel
private theorem check3 : (group3.map cost).sum = 27088777768 := by decide +kernel
private theorem check4 : (group4.map cost).sum = 16309503346 := by decide +kernel
private theorem check5 : (group5.map cost).sum = 11569295803 := by decide +kernel
private theorem check6 : (group6.map cost).sum = 9243590298 := by decide +kernel
private theorem check7 : (group7.map cost).sum = 7513689959 := by decide +kernel
private theorem check8 : (group8.map cost).sum = 5807292195 := by decide +kernel
private theorem check9 : (group9.map cost).sum = 5619663315 := by decide +kernel
private theorem check10 : (group10.map cost).sum = 5041527410 := by decide +kernel
private theorem check11 : (group11.map cost).sum = 4429921358 := by decide +kernel
private theorem check12 : (group12.map cost).sum = 1224813546 := by decide +kernel

theorem cost_total : ∑ i ∈ S, cost i ≤ 6000138300000 := by
  rw [S, List.sum_toFinset _ distinct]
  simp only [nodes, List.map_append, List.sum_append, check0, check1, check2, check3, check4,
    check5, check6, check7, check8, check9, check10, check11, check12]
  decide

/-- Lower bound on the contribution to the positive moment at a positive weight. -/
def Paid (i m : ℕ) : Prop :=
  m * top i ^ 2 * product i (wide i) ≤ (2 ^ 80) ^ 4 * product i bottom

theorem paid : Paid 1 2465103000 ∧ Paid 3 15133000 := by
  unfold Paid
  decide +kernel

end Navier.Analysis.Hall.Lower

/-- info: 'Navier.Analysis.Hall.Lower.sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Lower.sub

/-- info: 'Navier.Analysis.Hall.Lower.size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Lower.size

/-- info: 'Navier.Analysis.Hall.Lower.first' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Lower.first

/-- info: 'Navier.Analysis.Hall.Lower.product_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Lower.product_eq

/-- info: 'Navier.Analysis.Hall.Lower.cost_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Lower.cost_total

/-- info: 'Navier.Analysis.Hall.Lower.paid' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Lower.paid
