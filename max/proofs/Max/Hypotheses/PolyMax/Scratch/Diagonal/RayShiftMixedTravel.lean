import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedBall

/-! # A projected inverse test for reaching a terminal height

Write A for a signed transport cost, and β·A for a lower bound on
the least singular value at the start. The only directional test
is A times the norm of the linear inverse of the bearing, bounded
by 2^k β. In particular two full inverse norms are not needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedTravel

open Electrostatics Resolution.SplitScale Resolution.BranchCuspImplicit RayAngle RaySurface
open RayShiftMixedCost RayShiftMixedRate RayShiftMixedControl RayShiftMixedBall RaySignedPlan
open RayTrace

set_option autoImplicit false
noncomputable section

variable {n l k b d : ℕ} [NeZero n] {p : Fin n → Space} {q u : Fin n → ℝ}
  {T : Plan n l} {x y w : Space} {a : Plane} {A β C : ℝ}

structure Fits (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (A : ℝ)
    (k : ℕ) (a : Plane) : Prop where
  test : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ (∀ v, β * A * ‖v‖ ≤ ‖J p q x v‖) ∧
    ∃ w, J p q x w = dir a ∧ A * ‖w‖ ≤ 2^k * β

def signal (p : Fin n → Space) (x : Space) (A : ℝ) (d : ℕ) :=
  2^24 * gap p x * A / 2^d

theorem pos (ap : 0 < A) (off : ∀ i, x ≠ p i) (d : ℕ) : 0 < signal p x A d := by
  have := gap_pos off
  unfold signal
  positivity

theorem head (t : ℝ) (a : Plane) : (t • dir a) 0 = t := by simp [dir]

theorem angle_eq {t : ℝ} (tp : 0 < t) (a : Plane) : angle (t • dir a) = a := by
  simp [angle,dir,tp.ne']

theorem short (bounds : Bounds C) (fee : C ≤ 2^b) (hd : k+b+31 ≤ d)
    (off : ∀ i, x ≠ p i) (ap : 0 < A) (bp : 0 < β) (low : A * ‖w‖ ≤ 2^k * β) :
    2 * ‖signal p x A d • w‖ < radius p x C β := by
  have gp := gap_pos off
  have cp := zero_lt_one.trans_le bounds.one
  have price : C * 2^k * 2^31 ≤ (2:ℝ)^d := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right fee (by positivity)) (by positivity)).trans ?_
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have cmp := mul_le_mul_of_nonneg_left low (show 0 ≤ C by positivity)
  have high := mul_le_mul_of_nonneg_right price (show 0 ≤ β by positivity)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pos ap off d),signal,radius]
  field_simp
  linarith only [cmp,high,show 0 < C * 2^k * β by positivity]

theorem arrive (bounds : Bounds C) (fee : C ≤ 2^b) (hd : k+b+31 ≤ d)
    (root : Nondegenerate p q x) (eq : add u T = q) (fit : Fits p q x (cost p u T x) k a) :
    let c := signal p x (cost p u T x) d • dir a
    (∃ y, (1,y) ∈ route p q x c) ∧
      ∀ t z, (t,z) ∈ route p q x c → dist x z < gap p x / 4 := by
  obtain ⟨β,bp,le,stretch,w,e,low⟩ := fit.test
  have ap := positive bounds root eq
  have control := on_ball bounds root eq bp le stretch
  have tiny := short bounds fee hd root.1.1 ap bp low
  let t := signal p x (cost p u T x) d
  have image : J p q x (t • w) = t • dir a := by rw [map_smul,e]
  exact ⟨full control root image tiny,fun _ _ hit =>
    (confine control root.1 image tiny hit).trans_le
      (RayShiftMixedBall.range bounds root.1.1 bp le).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedTravel
