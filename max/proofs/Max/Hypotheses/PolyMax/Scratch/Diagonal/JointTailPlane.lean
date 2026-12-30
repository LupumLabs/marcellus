import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailChord
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailTally

/-! # A pair of physical sections with a two-position cap

In a single ball take the two planes at signed height one quarter
of its radius. On the designated bearing each is hit at most once.
The entire field line is tested without excluding a small field,
a negative multiple or a point where the field vanishes.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailPlane

open Electrostatics RaySurface RayAngle Resolution Resolution.SplitScale
open Resolution.BranchCone Resolution.BranchEigen Conditioned
open JointTailChord JointTailSection JointTailTally Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L K A B : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c e y z : Space} {a : Plane}

structure Chart (p : Fin n → Space) (q : Fin n → ℝ)
    (c e : Space) (a : Plane) (L K : ℕ) : Prop where
  live : ∃ i, q i ≠ 0
  off : ∀ i, c ≠ p i
  trans : Transverse p q c e L
  weak : Weak p q c e (bits L K)
  sq : a ∈ RayBudget.square
  tilt : Tilt e a K

theorem mono (off : ∀ i, c ≠ p i) (le : A ≤ B) : reach p c B ≤ reach p c A := by
  unfold reach
  have := gap_pos off
  gcongr
  norm_num

theorem lower (h : Chart p q c e a L K)
    (hy : dist c y ≤ reach p c (bits L K)) (hz : dist c z ≤ reach p c (bits L K))
    {t : ℝ} (diff : field p q z - field p q y = t • dir a) :
    dist y z ≤ 2 * |⟪e,z-y⟫| := by
  have le : L+1 ≤ bits L K := by unfold bits; omega
  have weak : Weak p q c e (L+1) := by
    refine ⟨h.weak.1,lt_of_le_of_lt ?_ h.weak.2⟩
    gcongr
    norm_num
  have eq := small h.live h.off h.weak h.sq h.tilt hy hz diff
  have lim := mono h.off le
  have step := BranchShift.chord h.live h.off (hy.trans lim) (hz.trans lim) eq
  have narrow := aperture h.live h.off h.trans weak step
  have tri := norm_le_norm_sub_add (z-y) (⟪e,z-y⟫ • e)
  rw [norm_smul,Real.norm_eq_abs,h.weak.1,mul_one] at tri
  rw [dist_comm,dist_eq_norm]
  rw [pow_one,perp] at narrow
  linarith only [tri,narrow]

def panes (p : Fin n → Space) (c e : Space) (M : ℕ) :=
  {v | dist c v ≤ reach p c M ∧ |⟪e,v-c⟫| = reach p c M / 4}

theorem two (h : Chart p q c e a L K) :
    Capped p q (panes p c e (bits L K)) a 2 := by
  let f (v : Space) := decide (0 < ⟪e,v-c⟫)
  let U := fiber p q (panes p c e (bits L K)) a
  have inj : InjOn f U := by
    rintro y ⟨⟨hy,ly⟩,u,eu⟩ z ⟨⟨hz,lz⟩,v,ev⟩ eq
    dsimp only at eu ev
    have diff : field p q z - field p q y = (v-u) • dir a := by rw [sub_smul,eu,ev]
    have bound := lower h hy hz diff
    have levels : ⟪e,z-c⟫ = ⟪e,y-c⟫ := by
      simp only [f,decide_eq_decide] at eq
      rcases lt_or_ge 0 ⟪e,y-c⟫ with pos|neg
      · rw [abs_of_pos pos] at ly
        rw [abs_of_pos (eq.mp pos)] at lz
        exact lz.trans ly.symm
      rw [abs_of_nonpos neg] at ly
      rw [abs_of_nonpos (le_of_not_gt (mt eq.mpr neg.not_gt))] at lz
      exact neg_injective (lz.trans ly.symm)
    rw [show z-y = (z-c)-(y-c) by abel,inner_sub_right,levels,sub_self,abs_zero,
      mul_zero] at bound
    exact dist_le_zero.mp bound
  exact (encard_le_encard_of_injOn
    (show MapsTo f U univ from fun _ _ => mem_univ _) inj).trans_eq
    (by simp [encard_pair (by decide : false ≠ true)])

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailPlane
