import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBitLoss
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRational

/-! # Polynomial angular cost through arbitrary cancellation depth

At any number d of bits, a physical critical position is resolved if
2ᵈ times the field norm covers the nearest-site distance times the
unsigned slope. All resolved positions together cost at most
2¹⁶⁸ n³⁰ (d+1)⁶ in angular multiplicity. Only distinct active sites
are required. There is no neutrality, spatial clearance, genericity
or simplicity hypothesis. For an actual sample the residual integral
counts the unresolved reached positions with their multiplicity.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCoulomb

open Electrostatics RaySurface RayAtlas RayIntegral JointDepth RaySpatial
open Level Resolution.SplitScale Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {S : Set Space}

theorem models (p : Fin n → Space) (q : Fin n → ℝ) (active : ∃ i, q i ≠ 0) (d : ℕ) :
    Models p q d := RayRational.actual p q active d

theorem resolved (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sub : S ⊆ Domain p q) (A : Atlas S) (d : ℕ) :
    mass p q A (JointBitLoss.layer p q d) ≤ (budget n d : ℝ≥0∞) :=
  JointBitLoss.charge hp hq (models p q ⟨0,hq 0⟩ _) sub A

theorem remove (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sub : S ⊆ Domain p q) (A : Atlas S) (d : ℕ) :
    RayApart.charge p q S ≤ (budget n d : ℝ≥0∞) +
      RayApart.charge p q (RaySlopeResidual.severe p q (2^d) S) :=
  JointBitLoss.remove hp hq (models p q ⟨0,hq 0⟩ _) sub A

variable {m : ℕ} {z : Fin m → Space}

def rest (s : Sample p q 0 z) (d : ℕ) :=
  RayApart.charge p q (RaySlopeResidual.severe p q (2^d) (RayReached.ends s))

theorem actual (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (s : Sample p q 0 z) (d : ℕ) :
    rest s d ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 * ((budget n d : ℝ≥0∞) + rest s d) :=
  JointBitLoss.actual hp hq (models p q ⟨0,hq 0⟩ _) s

theorem demand (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (s : Sample p q 0 z)
    (high : 2*n + 4*budget n d < m) : (m : ℝ≥0∞) < 4 * rest s d := by
  have h := mul_le_mul_right (actual hp hq s d).2 2
  have hi : (2:ℝ≥0∞)*n + 4*budget n d < m := by exact_mod_cast high
  by_contra! low
  apply (lt_irrefl (2*(m:ℝ≥0∞)))
  calc
    _ ≤ _ := h
    _ = 2*(n:ℝ≥0∞) + 4*budget n d + 4*rest s d := by ring
    _ ≤ 2*(n:ℝ≥0∞) + 4*budget n d + m := add_le_add le_rfl low
    _ < ↑m + ↑m := by
      rw [add_comm _ (m:ℝ≥0∞)]
      exact ENNReal.add_lt_add_left (ENNReal.natCast_ne_top m) hi
    _ = _ := (two_mul _).symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCoulomb
