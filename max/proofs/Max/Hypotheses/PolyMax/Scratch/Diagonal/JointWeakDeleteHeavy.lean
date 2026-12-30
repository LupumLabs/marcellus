import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSlender
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSupport

/-! # Projection price on the actual residual sample

For n at least 512, every positive-weight start admits a single
normal putting all locally certified increments into a strip of
relative width 2^(13−⌊n/8⌋). Short-solution certificates have
relative width at most 2^(6−2⌊n/8⌋). These widths are normalized
by the original gap times the unsigned inverse-cube slope.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteHeavy

open Electrostatics Conditioned Resolution.SplitScale Level JointTailCensus
open JointWeakFloor JointMixedRoot JointPolynomialPrice JointPolynomialCrowd
open JointWeakDeleteCertificate JointWeakDeleteStrip JointWeakDeleteDual
open JointWeakDeleteMerge JointWeakDeleteProjected RayPruneProjectionAtom
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {z : Fin m → Space} {τ : ℝ}

def depth (n : ℕ) := n/8-13

def width (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (K : ℕ) :=
  gap p x * slope p q x / 2^K

theorem thin (hn : 512 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (f : Floor p q τ) (s : Sample p q 0 z) (row : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x) : ¬ Gain p q x (depth n) := by
  intro gain
  have hn' : 128 ≤ n := by omega
  have bound := JointWeakDeleteSupport.depth hn' hp hq f s row pos gain
  have high := (room hn').1
  have eq : linear n = 2 ^ JointPolynomialCrowd.level n * 2 := by
    rw [← pow_succ,JointPolynomialCrowd.level,Nat.sub_add_cancel (by omega)]
    rfl
  have below := (JointPolynomialPrice.range n).2
  unfold depth at bound
  omega

theorem strip (root : Nondegenerate p q x) (low : ¬ Gain p q x K) :
    ∃ e : Space, ‖e‖ = 1 ∧ ∀ j i,
      (Checked p q i j x → |delta p q x e j i| ≤ width p q x K) ∧
      ∀ L, Gain p q x L → Short p q (merge q i j) x L →
        |delta p q x e j i| ≤ width p q x (2*K+20) := by
  obtain ⟨e,unit,detect⟩ := JointWeakDeleteDual.normal root low
  refine ⟨e,unit,fun j i => ⟨fun ok => ?_,fun L gain short => ?_⟩⟩
  · rw [width,le_div_iff₀ (by positivity),mul_comm]
    exact JointWeakDeleteSlender.measured root detect ok
  rw [width,le_div_iff₀ (by positivity),mul_comm]
  exact JointWeakDeleteSlender.projected low detect gain short

theorem common (hn : 512 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (f : Floor p q τ) (s : Sample p q 0 z) (row : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x) :
    ∃ e : Space, ‖e‖ = 1 ∧ ∀ j i,
      (Checked p q i j x → |delta p q x e j i| ≤ width p q x (depth n)) ∧
      ∀ L, Gain p q x L → Short p q (merge q i j) x L →
        |delta p q x e j i| ≤ width p q x (2*depth n+20) :=
  strip (JointTailCensus.regular s x row) (thin hn hp hq f s row pos)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteHeavy
