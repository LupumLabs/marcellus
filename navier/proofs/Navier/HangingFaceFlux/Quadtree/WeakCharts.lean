import Navier.HangingFaceFlux.Quadtree.Counterexamples

/-! H7 for weak charts. On the balanced tiling `diagonalMesh` an integer target satisfies the
mesh-level weak tie `Weak` but not `Strong`, has the data of the zero field, and is orthogonal in
`inner` to every weakly tied frozen competitor of the zero field in every chart, by
`weak_competitor_eq`. So zero is the frozen weak optimum of every chart, against global mismatch
`869/3` and `0` for the target. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side)
open Cell

/-- An integer weakly tied target on `diagonalMesh` with zero sources and zero boundary normals. -/
def weakTarget : Field := table
  [((⟨1, 0, 1⟩, .east), -22), ((⟨1, 0, 1⟩, .south), -22),
   ((⟨1, 1, 0⟩, .west), 22), ((⟨1, 1, 0⟩, .north), 22),
   ((⟨2, 0, 0⟩, .east), 8), ((⟨2, 0, 0⟩, .north), -8),
   ((⟨2, 0, 1⟩, .east), 2), ((⟨2, 0, 1⟩, .south), -8), ((⟨2, 0, 1⟩, .north), -10),
   ((⟨2, 1, 0⟩, .west), 8), ((⟨2, 1, 0⟩, .east), 10), ((⟨2, 1, 0⟩, .north), -2),
   ((⟨2, 1, 1⟩, .west), 2), ((⟨2, 1, 1⟩, .east), 34), ((⟨2, 1, 1⟩, .south), -2),
   ((⟨2, 1, 1⟩, .north), -34),
   ((⟨2, 2, 2⟩, .west), -34), ((⟨2, 2, 2⟩, .east), -2), ((⟨2, 2, 2⟩, .south), 34),
   ((⟨2, 2, 2⟩, .north), 2),
   ((⟨2, 2, 3⟩, .west), -10), ((⟨2, 2, 3⟩, .east), -8), ((⟨2, 2, 3⟩, .south), 2),
   ((⟨2, 3, 2⟩, .west), -2), ((⟨2, 3, 2⟩, .south), 10), ((⟨2, 3, 2⟩, .north), 8),
   ((⟨2, 3, 3⟩, .west), -8), ((⟨2, 3, 3⟩, .south), 8)]

theorem weakTarget_facts :
    Weak 2 diagonalMesh weakTarget ∧ ¬ Strong 2 diagonalMesh weakTarget ∧
      SameData 2 diagonalMesh zeroField weakTarget ∧
      energy diagonalMesh zeroField weakTarget = 869 / 3 ∧
      energy diagonalMesh weakTarget weakTarget = 0 ∧
      inner diagonalMesh weakTarget (circ ⟨1, 1, 1⟩) = 0 ∧
      inner diagonalMesh weakTarget (circ ⟨1, 0, 0⟩) = 0 ∧
      inner diagonalMesh weakTarget (split .east ⟨1, 1, 1⟩) = 0 ∧
      inner diagonalMesh weakTarget (split .north ⟨1, 1, 1⟩) = 0 ∧
      inner diagonalMesh weakTarget (split .south ⟨1, 0, 0⟩) = 0 ∧
      inner diagonalMesh weakTarget (split .west ⟨1, 0, 0⟩) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem zero_weakTied (K : Cell) (s : Side) (B : Cell) : WeakTied K s B zeroField :=
  ⟨by simp [zeroField], rfl, rfl, rfl, rfl⟩

/-- Every weakly tied frozen competitor of the zero field in a chart of `diagonalMesh` is
orthogonal to `weakTarget` in `inner`. -/
theorem weakTarget_orthogonal {p : Cell × Side} (hp : p ∈ charts diagonalMesh) {B : Cell}
    (hB : p.1.across p.2 = some B) {v : Field} (hc : Competitor p.1 p.2 B zeroField v)
    (hv : WeakTied p.1 p.2 B v) : inner diagonalMesh weakTarget v = 0 := by
  obtain ⟨t, r, rfl⟩ := weak_competitor_eq hB (zero_weakTied _ _ _) hc hv
  obtain ⟨-, -, -, -, -, i1, i2, i3, i4, i5, i6⟩ := weakTarget_facts
  have hz : zeroField = 0 := rfl
  have hr (f g g' : Field) : inner diagonalMesh f (g + g') =
      inner diagonalMesh f g + inner diagonalMesh f g' := by
    rw [inner_comm, inner_add_left, inner_comm _ g, inner_comm _ g']
  have hs (f g : Field) (c : ℚ) : inner diagonalMesh f (c • g) = c * inner diagonalMesh f g := by
    rw [inner_comm, inner_smul_left, inner_comm]
  rw [hz, zero_add, hr, hs, hs]
  rw [diagonal_facts.2.2.2.2.2.1] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    · simp only [Cell.across] at hB
      norm_num at hB
      subst hB
      simp only [i1, i2, i3, i4, i5, i6, mul_zero, add_zero]

/-- Orthogonal directions do not lower the mismatch. -/
theorem energy_le_add_of_orthogonal {L : List Cell} {u q φ ψ : Field}
    (h1 : inner L (u - q) φ = 0) (h2 : inner L (u - q) ψ = 0) (t r : ℚ) :
    energy L u q ≤ energy L (u + t • φ + r • ψ) q := by
  rw [energy_add_two, h1, h2]
  have hn := inner_self_nonneg L (t • φ + r • ψ)
  have e : inner L (t • φ + r • ψ) (t • φ + r • ψ) =
      t ^ 2 * inner L φ φ + 2 * t * r * inner L φ ψ + r ^ 2 * inner L ψ ψ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_comm L φ, inner_comm L ψ,
      inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_comm L φ ψ]
    ring
  linarith

/-- Kills: chartwise optimal implies globally optimal, for weak charts. On the balanced tiling
`diagonalMesh`, whose four charts cover every leaf, zero has least mismatch against `weakTarget`
among the weakly tied frozen competitors of zero in each chart; `weakTarget` satisfies `Weak` and
not `Strong`, has the sources and boundary normals of zero, and has mismatch `0` against
`869/3`. -/
theorem weak_chartwise_optimal_not_global :
    Tiles 2 diagonalMesh ∧ Balanced 2 diagonalMesh ∧
      (∀ A ∈ diagonalMesh, ∃ p ∈ charts diagonalMesh, A ∈ chartCells p.1 p.2) ∧
      (∀ p ∈ charts diagonalMesh, ∀ B, p.1.across p.2 = some B →
        ∀ v, Competitor p.1 p.2 B zeroField v → WeakTied p.1 p.2 B v →
          energy diagonalMesh zeroField weakTarget ≤ energy diagonalMesh v weakTarget) ∧
      Weak 2 diagonalMesh weakTarget ∧ ¬ Strong 2 diagonalMesh weakTarget ∧
      SameData 2 diagonalMesh zeroField weakTarget ∧
      energy diagonalMesh zeroField weakTarget = 869 / 3 ∧
      energy diagonalMesh weakTarget weakTarget = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := diagonal_facts
  obtain ⟨w1, w2, w3, e1, e2, -⟩ := weakTarget_facts
  refine ⟨h1, h2, h3, ?_, w1, w2, w3, e1, e2⟩
  intro p hp B hB v hc hv
  obtain ⟨t, r, rfl⟩ := weak_competitor_eq hB (zero_weakTied _ _ _) hc hv
  have hneg : zeroField - weakTarget = (-1 : ℚ) • weakTarget := by
    funext K s; simp [zeroField]
  have o1 : inner diagonalMesh (zeroField - weakTarget) (circ B) = 0 := by
    have := weakTarget_orthogonal hp hB (competitor_add zeroField 1 0)
      (tied_add hB (zero_weakTied _ _ _) 1 0)
    rw [hneg, inner_smul_left]
    have hz : zeroField = 0 := rfl
    rw [hz] at this
    simp only [zero_add, zero_smul, add_zero, one_smul] at this
    rw [this, mul_zero]
  have o2 : inner diagonalMesh (zeroField - weakTarget) (split p.2 B) = 0 := by
    have := weakTarget_orthogonal hp hB (competitor_add zeroField 0 1)
      (tied_add hB (zero_weakTied _ _ _) 0 1)
    rw [hneg, inner_smul_left]
    have hz : zeroField = 0 := rfl
    rw [hz] at this
    simp only [zero_add, zero_smul, add_zero, one_smul] at this
    rw [this, mul_zero]
  exact energy_le_add_of_orthogonal o1 o2 t r

end Navier.HangingFaceFlux.Quadtree
