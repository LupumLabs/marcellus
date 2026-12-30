import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteScaling

/-! # The derivative on approach to a disappearing pole

Take the spatial derivative at fixed time and only then substitute
the physical clock. Multiplication by distance cubed removes the
singularity of its determinant. The result is nonzero with sign
opposite the old charge unless the final rest field is exactly zero.
The limit holds in the whole punctured neighborhood.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteResidue

open Electrostatics Energy.Flux Set Filter Topology
open JointWeakDeleteSpine JointWeakDeleteClock JointWeakDeleteScaling JointWeakDeletePairs

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {k : Fin n}

def moving (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :=
  jac p (load q Q (clock p q Q x)) x

def residue (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Fin n) :=
  (‖field p Q (p k)‖ / |q k|) ^ 3 * (-2 * q k ^ 3)

def ratio (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Fin n) (x : Space) :=
  (1 - clock p q Q x) / dist x (p k)^2

theorem settling (hp : Function.Injective p) (active : q k ≠ 0) (done : Q k = 0) :
    Tendsto (ratio p q Q k) (𝓝[≠] (p k)) (𝓝 (‖field p Q (p k)‖ / |q k|)) := by
  have total := (pole_field hp q k).add (pole_field hp Q k)
  rw [done,abs_zero,add_zero] at total
  have mass := (smooth hp done).continuousAt.norm.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {p k}ᶜ))
  have pos := (pole_field hp q k).eventually (lt_mem_nhds (abs_pos.mpr active))
  refine (mass.div total (abs_ne_zero.mpr active)).congr' ?_
  filter_upwards [near hp k,pos] with x h hi
  have live : 0 < dist x (p k)^2 * ‖field p q x‖ := hi
  have dn := dist_pos.mpr (h.1 k)
  have sum := add_pos_of_pos_of_nonneg
    (pos_of_mul_pos_right live (sq_nonneg _)) (norm_nonneg (field p Q x))
  simp only [Pi.div_apply,ratio,clock,if_pos h.1,JointWeakDeleteTrace.time,← mul_add]
  field_simp
  ring

theorem fading (hp : Function.Injective p) (active : q k ≠ 0) (done : Q k = 0) :
    Tendsto (fun x => (dist x (p k) * clock p q Q x) • fderiv ℝ (field p Q) x)
      (𝓝[≠] (p k)) (𝓝 0) := by
  have sm : ContDiffAt ℝ 1 (field p Q) (p k) := (smooth hp done).contDiffAt
  have mul := (continuousAt_id.dist (continuousAt_const (y := p k))).mul
    (terminal hp active done)
  have ct := (mul.smul (sm.continuousAt_fderiv one_ne_zero))
  simpa using ct.mono_left (nhdsWithin_le_nhds (s := {p k}ᶜ))

theorem scaled (hp : Function.Injective p) (active : q k ≠ 0) (done : Q k = 0) :
    Tendsto (fun x => dist x (p k)^3 * moving p q Q x)
      (𝓝[≠] (p k)) (𝓝 (residue p q Q k)) := by
  let l := 𝓝[≠] (p k)
  let d := fun x => dist x (p k)
  let U := fun x => d x ^ 3 • fderiv ℝ (field p q) x
  let A := fun x => ratio p q Q k x • U x
  let B := fun x => (d x * clock p q Q x) • fderiv ℝ (field p Q) x
  have step := settling hp active done
  have before : Tendsto (fun x => (U x).det) l (𝓝 (-2 * q k ^ 3)) := by
    refine (Discriminant.pole_limit hp k (q := q)).congr ?_
    intro x
    simp only [U,d,det_mul,← pow_mul]
  have first : Tendsto (fun x => (A x).det) l (𝓝 (residue p q Q k)) := by
    refine ((step.pow 3).mul before).congr ?_
    intro x
    exact (det_mul _ _).symm
  let H := ‖‖field p Q (p k)‖ / |q k|‖ + 1
  have cap : ∀ᶠ x in l, ‖A x‖ ≤ H * (4 * ∑ i, |q i|) := by
    have pos : 0 < H := by unfold H; positivity
    filter_upwards [old hp q k,step.norm.eventually (gt_mem_nhds
      (lt_add_one ‖‖field p Q (p k)‖ / |q k|‖))] with x b h
    unfold A
    rw [norm_smul]
    exact mul_le_mul (show ‖ratio p q Q k x‖ < H from h).le b (norm_nonneg _) pos.le
  have limit : Tendsto (fun x => (A x + B x).det) l (𝓝 (residue p q Q k)) := by
    simpa only [sub_add_cancel,zero_add] using
      (small cap (show Tendsto B l (𝓝 0) from fading hp active done)).add first
  refine limit.congr' ?_
  filter_upwards [near hp k] with x h
  have nz := dist_pos.mpr (h.1 k)
  have eq : A x + B x = d x • fderiv ℝ (field p (load q Q (clock p q Q x))) x := by
    rw [derivative h.1,smul_add,smul_smul,smul_smul]
    unfold A B U
    rw [smul_smul]
    congr 2
    unfold ratio d
    field_simp
  rw [eq,det_mul]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteResidue
