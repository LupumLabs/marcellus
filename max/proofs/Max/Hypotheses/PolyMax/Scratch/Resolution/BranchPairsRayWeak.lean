import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTrap

/-! # A start test independent of the vanishing field

Compare the first n positive signed moments against the contribution
of any one source to gap times unsigned slope. All admissible heights
for the specified anchor are included. At a start the field itself
vanishes, so the comparison is genuinely different from a ratio to
the field. The intended witness is a whole neighborhood of a limiting
two-cluster configuration.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeak

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsRayMoment
open BranchPairsRaySigned BranchCircleInverse
open PolyMax.Resolution.SplitScale (gap nearest)
open Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {m d : ℕ} {H : ℝ}

/-- The row with positive exponent k+1, in coordinate l. -/
def row (z : Joint (N m)) (i : Fin (N m)) (H : ℝ) (k : ℕ) (l : Fin 3) :=
  ∑ j, z.1.2 j * (z.2-z.1.1 j) l / lengthAt z i H j ^ 3 * defect z i H j ^ (k+1)

/-- The single-label comparison includes every nearest label even at ties. -/
def price (z : Joint (N m)) (j : Fin (N m)) :=
  gap z.1.1 z.2 * (|z.1.2 j| / dist z.2 (z.1.1 j)^3)

def Weak (d : ℕ) (z : Joint (N m)) :=
  ∀ i H, Fit z i H → ∀ k < N m, ∀ l j, 2^d * |row z i H k l| < price z j

theorem unsigned {z : Joint (N m)} (h : Weak d z) (i) (fit : Fit z i H)
    (k : ℕ) (small : k < N m) (l : Fin 3) :
    2^d * |row z i H k l| <
      gap z.1.1 z.2 * Conditioned.slope z.1.1 z.1.2 z.2 := by
  have gp : 0 ≤ gap z.1.1 z.2 :=
    Finset.le_inf' _ _ fun _ _ => dist_nonneg
  exact (h i H fit k small l 0).trans_le (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => |z.1.2 j| / dist z.2 (z.1.1 j)^3)
      (fun _ _ => by positivity) (Finset.mem_univ 0)) gp)

theorem continuous (z : Joint (N m)) (i : Fin (N m)) (hp : 0 < H) (k : ℕ)
    (l : Fin 3) :
    ContinuousAt (fun t : Joint (N m) × ℝ => row t.1 i t.2 k l) (z,H) := by
  unfold row defect lengthAt
  fun_prop (disch := positivity)

/-- Both sign classes are supported on a single common antipodal pair. -/
def pole (m : ℕ) : Idx m → Space := fun _ => stereo 1

abbrev limit (m : ℕ) : Joint (N m) := (base (pole m),0)

theorem radius (i : Fin (N m)) :
    dist (limit m).2 ((limit m).1.1 i) = 1 := by
  obtain ⟨i,j,rfl⟩ := labels i
  change dist 0 (p (pole m) 0 (label i j)) = 1
  fin_cases j <;> simp [fst,snd,pole,initial,BranchPairsDirections.unit]

theorem cancel (mp : 0 < m) (i : Fin (N m)) (H : ℝ) (k : ℕ) (l : Fin 3) :
    row (limit m) i H k l = 0 := by
  let v := fun w : Space =>
    (0-w) l / (dist ((limit m).1.1 i) w + 3*H)^3 *
      (1-dist 0 w^2 / (dist ((limit m).1.1 i) w + 3*H)^2)^(k+1)
  have eq : row (limit m) i H k l =
      ∑ j : Fin (N m), q 0 0 j * v (p (pole m) 0 j) := by
    unfold row
    apply Finset.sum_congr rfl
    intro j _
    unfold v defect lengthAt
    change q 0 0 j * _ / _ * _ = _
    rw [mul_div_assoc,mul_assoc]
    rfl
  rw [eq,BranchPairsData.sum]
  simp only [fst,snd,charge,pole,initial,one_pow,one_mul,one_smul,zero_mul,
    Finset.sum_add_distrib,← Finset.sum_mul,BranchPairsSource.total mp,zero_mul,add_zero]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeak
