import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailLong
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionOffband

/-! # Remove the source-band hypothesis for visible first and second derivatives

If a point of an unpaid lift is far from every source scale, its
linear term is flat or its entire second derivative is tiny in gap
units. This includes singular limits. The exterior estimate uses the
original grade, with no lower bound on a source strength.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailBend

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution Resolution.SplitScale Resolution.BranchEigen Resolution.BranchCone
open Resolution.BranchCuspImplicit JointTailNamed JointTailPlane JointTailChord
open JointTailSlice JointTailTrace JointTailGrid JointWeakFloor RayShiftMixedRate
open RayClusterHessian RaySplit RayCrossover RayLengths Finset
open Conditioned (slope slope_pos)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m d b M L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x y : Space} {i l : Fin n} {j : Fin m} {τ C B : ℝ}

def bent (p : Fin n → Space) (q : Fin n → ℝ) (M : ℕ) (B : ℝ) (x : Space) :=
  B * slope p q x ≤ 2^(M+16) * (gap p x * ‖H p q x‖)

theorem small (act : ∃ i, q i ≠ 0) (cap : Cap B) (bp : 0 < B)
    (out : ¬ band p q M x) (near : gap p x = dist x (p i))
    (lay : Layout p x (p i) (group p i l))
    (dom : (2:ℝ)^(M+33)*(load q (group p i l)/dist x (p i)^2) ≤
      dist x (p i)*grade p q (p i) (group p i l)) : ¬bent p q M B x := by
  have rp := lay.pos
  have off (k) : x ≠ p k := dist_pos.mp (rp.trans_le (lay.least k))
  have sp := slope_pos act off
  have norm := RayClusterHessian.bound (q := q) cap bp.le lay
    (show 0 ≤ 1/(2:ℝ)^(M+33) by positivity)
    (fun k => (le_div_iff₀' (by positivity)).mpr
      (RayPruneSectionOffband.remote out near (k,0)))
  let P : ℝ := 2^(M+33)
  let A := load q (group p i l) / dist x (p i)^2
  let S := dist x (p i) * slope p q x
  have pp : 0 < P := by unfold P; positivity
  have lim : P * A ≤ 65536 * S := dom.trans (RaySplit.outer lay q).2
  have positive : 0 < B * S := mul_pos bp (mul_pos rp sp)
  have bound : P * (dist x (p i)^2 * ‖H p q x‖) ≤ B * (P * A + 2*S) := by
    apply (mul_le_mul_of_nonneg_left norm pp.le).trans_eq
    change P * (B * (A + 2*(1/P) * S)) = _
    field_simp
  have sum : P * (dist x (p i)^2 * ‖H p q x‖) < 131072 * (B*S) := by
    linarith only [bound,mul_le_mul_of_nonneg_left lim bp.le,positive]
  intro high
  rw [bent,near] at high
  have wide := mul_le_mul_of_nonneg_left high (show 0 ≤ 131072 * dist x (p i) by positivity)
  rw [show P = 131072 * 2^(M+16) by
    unfold P
    rw [show M+33 = M+16+17 by omega,pow_add (2:ℝ) (M+16)]
    ring] at sum
  unfold S at sum
  linarith only [wide,sum]

theorem locate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b) (cap : Cap B) (bp : 0 < B)
    (hd : 2*M+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ core s τ d)
    (arr : arrives s j y) (vis : x ∈ path p q (z j) (field p q y))
    (off : ∀ i, x ≠ p i) (strong : ¬BranchSpectrum.Flat p q x L) (le : L ≤ M)
    (high : bent p q M B x) : band p q M x := by
  by_contra out
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => dist x (p i))
  change gap p x = dist x (p i) at hi
  obtain ⟨l,lay⟩ := layout (off i) (fun k => hi ▸ nearest p x k)
  have hard : ¬ BranchSpectrum.Flat p q x M := by
    intro low
    exact strong ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le)
      (norm_nonneg _)).trans low)
  have dom := RayPruneSectionOffband.dominates hp hq h bounds fee hd s mem arr vis out hi lay hard
  exact small ⟨0,hq 0⟩ cap bp out hi lay dom high

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailBend
