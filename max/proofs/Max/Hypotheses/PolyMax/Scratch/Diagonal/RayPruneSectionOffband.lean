import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionMass

/-! # A nonflat visit outside the source bands is exterior dominated

The test applies at every point of the closure of every arriving
regular route. All nearest ties and all valid prefixes satisfy the
same alternative. The outer grade includes its original factor 8192.
No new directions or selected rows have to be removed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionOffband

open Electrostatics Level RaySurface RayIntegral RaySplit RayCrossover RayLengths
open Resolution.SplitScale JointWeakFloor RayShiftMixedRate
open JointTailTrace JointTailGrid JointTailSlice RayPruneSectionMass

set_option autoImplicit false
noncomputable section

variable {n m d b M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x y : Space} {i l : Fin n} {j : Fin m} {τ C : ℝ}

theorem remote (out : ¬ band p q M x) (near : gap p x = dist x (p i))
    (u : Index n) :
    2^(M+33) * tail (dist x (p i)) (lengths p q i u) ≤ 1 :=
  le_of_not_gt fun gt => out ⟨i,u,near,near.symm ▸ gt.le⟩

theorem either_side (out : ¬ band p q M x) (near : gap p x = dist x (p i))
    (lay : Layout p x (p i) (group p i l)) :
    let A := load q (group p i l) / dist x (p i)^2
    let B := dist x (p i) * grade p q (p i) (group p i l)
    2^(M+33) * B ≤ A ∨ 2^(M+33) * A ≤ B := by
  have small := cubic lay.pos (load_nonneg q (group p i l))
    (grade_nonneg p q (p i) (group p i l))
    ((le_div_iff₀' (by positivity)).mpr (remote out near (l,1)))
  dsimp
  rw [one_div,inv_mul_eq_div,le_div_iff₀' (by positivity)] at small
  rcases le_total (load q (group p i l) / dist x (p i)^2)
      (dist x (p i) * grade p q (p i) (group p i l)) with a|a
  · right
    rwa [min_eq_left a,max_eq_right a] at small
  left
  rwa [min_eq_right a,max_eq_left a] at small

theorem weak (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2*M+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ core s τ d)
    (arr : JointTailNamed.arrives s j y) (vis : x ∈ path p q (z j) (field p q y))
    (off : ∀ i, x ≠ p i) : ¬ Gain p q x (M+3) := by
  have bad := difficult (k := M+3+(M+3+1)) hp hq h bounds fee (by omega) s mem
  intro good
  let D := fderiv ℝ (field p q) x
  have inj : Function.Injective D := by
    intro v w eq
    by_contra ne
    have low : Conditioned.slope p q x * ‖v-w‖ ≤ 2^(M+3)*‖D (v-w)‖ := good (v-w)
    rw [map_sub,eq,sub_self,norm_zero,mul_zero] at low
    exact low.not_gt (mul_pos (Conditioned.slope_pos ⟨0,hq 0⟩ off)
      (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  have onto := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj
  exact JointTailPivot.failure ⟨inj,onto⟩ mem.1.2.1 (bad.2 j arr x vis) good

theorem alternative (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2*M+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ core s τ d)
    (arr : JointTailNamed.arrives s j y) (vis : x ∈ path p q (z j) (field p q y))
    (out : ¬ band p q M x) (near : gap p x = dist x (p i))
    (lay : Layout p x (p i) (group p i l)) :
    (2^M * |RayDipoleInside.net q (group p i l)| ≤ load q (group p i l) ∧
      Resolution.BranchSpectrum.Flat p q x M) ∨
    (2:ℝ)^(M+33)*(load q (group p i l)/dist x (p i)^2) ≤
      dist x (p i)*grade p q (p i) (group p i l) := by
  rcases either_side out near lay with lo|hi
  · have off (k) := dist_pos.mp (lay.pos.trans_le (lay.least k))
    exact Or.inl (collapse lay (weak hp hq h bounds fee hd s mem arr vis off)
      (fun k => remote out near (k,0)) lo)
  exact Or.inr hi

theorem dominates (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2*M+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ core s τ d)
    (arr : JointTailNamed.arrives s j y) (vis : x ∈ path p q (z j) (field p q y))
    (out : ¬ band p q M x) (near : gap p x = dist x (p i))
    (lay : Layout p x (p i) (group p i l))
    (strong : ¬ Resolution.BranchSpectrum.Flat p q x M) :
    (2:ℝ)^(M+33)*(load q (group p i l)/dist x (p i)^2) ≤
      dist x (p i)*grade p q (p i) (group p i l) :=
  (alternative hp hq h bounds fee hd s mem arr vis out near lay).resolve_left
    fun z => strong z.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionOffband
