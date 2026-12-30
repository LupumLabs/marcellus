import Navier.StaggeredCapture.Energy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds on the two real quadratic forms of a complex mode. Translation
pairs every link with its other endpoint, even on a one-cell axis. -/

namespace Navier.StepLimit

open Finset Navier.StaggeredCapture

set_option autoImplicit false
noncomputable section

variable {A C : Type} [Fintype A] [Fintype C]

def advective (m : Mesh A C) (speed : A → ℝ) : ℝ := ∑ b, |m.g b| * speed b

def viscous (m : Mesh A C) (k : ℝ) : ℝ := ∑ b, 4 * (k * m.g b ^ 2)

def mass (x y : C → ℝ) : ℝ := ∑ i, (x i ^ 2 + y i ^ 2)

private theorem two_ends (s : Equiv.Perm C) (f : C → ℝ) (a : ℝ) :
    ∑ i, a * (f (s i) + f i) = 2 * a * ∑ i, f i := by
  rw [← mul_sum, sum_add_distrib, Equiv.sum_comp]
  ring

private theorem oriented (g u v s a b c d : ℝ) (hu : |u| ≤ s) (hv : |v| ≤ s) :
    |(b - a) * flux g u v c d - (d - c) * flux g u v a b| ≤
      |g| * s / 2 * ((a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2)) := by
  have mean : |(u + v) / 2| ≤ s := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith [abs_add_le u v]
  have wedge : |b * c - a * d| ≤ ((a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2)) / 2 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (b+c), sq_nonneg (a-d)]
    · nlinarith [sq_nonneg (b-c), sq_nonneg (a+d)]
  have eq : (b-a) * flux g u v c d - (d-c) * flux g u v a b =
      g * ((u+v)/2) * (b*c - a*d) := by unfold flux; ring
  rw [eq, abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left mean (abs_nonneg _)) wedge
    (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hu))).trans_eq (by ring)

/-- Bound the skew part directly. Applying the triangle inequality before
combining the two pairings would lose the sharp factor of one. -/
theorem transport_bound (m : Mesh A C) (offset : C → C) (u : A → C → ℝ) (speed : A → ℝ)
    (hu : ∀ b i, |u b i| ≤ speed b) (x y : C → ℝ) :
    |pairing x (m.transport offset u y) - pairing y (m.transport offset u x)| ≤
      advective m speed * mass x y := by
  rw [m.transport_work, m.transport_work, ← sum_sub_distrib, advective, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro b _
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun i _ => oriented (m.g b) _ _ _ (x (m.prev b i)) (x i)
    (y (m.prev b i)) (y i) (hu b (offset i)) (hu b i)).trans_eq ?_
  unfold Mesh.prev
  rw [two_ends (m.next b).symm (fun i => x i ^ 2 + y i ^ 2)]
  unfold mass
  ring

private def leak : Side → ℝ
  | .held _ => 2
  | _ => 0

/-- Subtract the affine forcing. The linear part of a prescribed flux
or a tangential free-slip link contributes zero on that side. -/
private def stiffness (e : Link) (a b x y : ℝ) : ℝ :=
  match e with
  | .pair => (b - a) * (y - x)
  | .walls lo hi => leak hi * a * x + leak lo * b * y

private theorem symmetric (e : Link) (a b x y : ℝ) :
    stiffness e a b x y = stiffness e x y a b := by
  cases e <;> simp only [stiffness] <;> ring

private theorem stiffness_bounds (e : Link) (a b : ℝ) :
    0 ≤ stiffness e a b a b ∧ stiffness e a b a b ≤ 2 * (a ^ 2 + b ^ 2) := by
  cases e with
  | pair =>
    unfold stiffness
    exact ⟨mul_self_nonneg _, by nlinarith [sq_nonneg (a+b)]⟩
  | walls lo hi =>
    have edge (s : Side) (x : ℝ) : 0 ≤ leak s * x * x ∧ leak s * x * x ≤ 2 * x ^ 2 := by
      cases s <;> simp only [leak] <;> constructor <;> nlinarith [sq_nonneg x]
    simp only [stiffness]
    constructor <;> linarith [edge hi a, edge lo b]

private theorem link_form (e : Link) (k g a b x y : ℝ) :
    b * e.rightRate k g 0 0 + a * e.leftRate k g 0 0 -
      (b * e.rightRate k g x y + a * e.leftRate k g x y) =
        k * g ^ 2 * stiffness e a b x y := by
  cases e with
  | pair => simp only [Link.rightRate, Link.leftRate, Link.down, Link.up, stiffness]; ring
  | walls lo hi =>
    cases lo <;> cases hi <;>
      simp only [Link.rightRate, Link.leftRate, Link.down, Link.up, stiffness, leak, Side.ghost] <;>
      ring

variable (m : Mesh A C) (e : A → C → Link) (k : ℝ)

def diffusionForm (x y : C → ℝ) : ℝ :=
  pairing x (m.diffusion e k 0) - pairing x (m.diffusion e k y)

private theorem diffusion_links (x y : C → ℝ) :
    diffusionForm m e k x y =
      ∑ b, ∑ i, k * m.g b ^ 2 * stiffness (e b i)
        (x (m.prev b i)) (x i) (y (m.prev b i)) (y i) := by
  simp only [diffusionForm, Mesh.diffusion_pairing, Pi.zero_apply, ← sum_sub_distrib, link_form]

theorem diffusion_symmetric (x y : C → ℝ) :
    diffusionForm m e k x y = diffusionForm m e k y x := by
  rw [diffusion_links, diffusion_links]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg (_ * ·) (symmetric ..)

theorem diffusion_bounds (hk : 0 ≤ k) (x : C → ℝ) :
    0 ≤ diffusionForm m e k x x ∧
    diffusionForm m e k x x ≤ viscous m k * ∑ i, x i ^ 2 := by
  rw [diffusion_links, viscous, sum_mul]
  constructor
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (stiffness_bounds _ _ _).1
  apply sum_le_sum
  intro b _
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (stiffness_bounds (e b i) (x (m.prev b i)) (x i)).2
    (show 0 ≤ k * m.g b ^ 2 by positivity)).trans_eq ?_
  unfold Mesh.prev
  simp only [← mul_assoc]
  rw [two_ends (m.next b).symm (fun i => x i ^ 2)]
  ring
/-- Frozen carrier, diffusivity, fixed wall data and total drag coefficient.
Only perturbations of the transported field enter. -/
def frozen (offset : C → C) (u : A → C → ℝ) (drag x : C → ℝ) (i : C) : ℝ :=
  m.transport offset u x i + (m.diffusion e k x i - m.diffusion e k 0 i) - drag i * x i

/-- Unnormalized negative real and signed imaginary parts. -/
structure Sector (V A M X Y : ℝ) : Prop where
  passive : 0 ≤ X
  decay : X ≤ V * M
  wave : |Y| ≤ A * M

private theorem drag_bounds (d : C → ℝ) (K : ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ K)
    (x : C → ℝ) :
    0 ≤ pairing x (fun i => d i * x i) ∧
    pairing x (fun i => d i * x i) ≤ K * ∑ i, x i ^ 2 := by
  unfold pairing
  rw [mul_sum]
  constructor
  · apply sum_nonneg
    intro i _
    rw [← mul_assoc, mul_comm (x i), mul_assoc]
    exact mul_nonneg (hd i).1 (mul_self_nonneg _)
  · apply sum_le_sum
    intro i _
    rw [← mul_assoc, mul_comm (x i), mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right (hd i).2 (mul_self_nonneg _)

theorem component_bounds (offset : C → C)
    (commutes : ∀ b i, offset (m.next b i) = m.next b (offset i))
    (u : A → C → ℝ) (sol : m.Solenoidal u) (speed : A → ℝ)
    (hu : ∀ b i, |u b i| ≤ speed b) (hk : 0 ≤ k)
    (d : C → ℝ) (K : ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ K) (x y : C → ℝ) :
    let L := frozen m e k offset u d
    Sector (viscous m k + K) (advective m speed) (mass x y)
      (-(pairing x (L x) + pairing y (L y))) (pairing x (L y) - pairing y (L x)) := by
  dsimp only
  have form (v z : C → ℝ) :
      pairing v (frozen m e k offset u d z) =
        pairing v (m.transport offset u z) - diffusionForm m e k v z -
        pairing v (fun i => d i * z i) := by
    simp only [pairing, frozen, diffusionForm, mul_add, mul_sub, sum_sub_distrib, sum_add_distrib]
    ring
  have symm : pairing x (fun i => d i * y i) = pairing y (fun i => d i * x i) := by
    apply sum_congr rfl
    intros
    ring
  simp only [form, m.no_transport_work offset commutes u sol, diffusion_symmetric m e k x y, symm]
  have dx := diffusion_bounds m e k hk x
  have dy := diffusion_bounds m e k hk y
  have tx := drag_bounds d K hd x
  have ty := drag_bounds d K hd y
  constructor
  · linarith
  · rw [mass, sum_add_distrib]
    linarith
  · convert transport_bound m offset u speed hu x y using 2
    ring
end
/-- info: 'Navier.StepLimit.transport_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transport_bound

/-- info: 'Navier.StepLimit.diffusion_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diffusion_symmetric

/-- info: 'Navier.StepLimit.diffusion_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diffusion_bounds

/-- info: 'Navier.StepLimit.component_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms component_bounds

end Navier.StepLimit
