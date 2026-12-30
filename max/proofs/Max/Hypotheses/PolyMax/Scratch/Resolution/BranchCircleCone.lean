import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCount
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleVariation

/-! # A conical count on actual nearby configurations

The first input need only have infinitely many roots in the same
closed ball. Its equilibrium curve need not have the same centre,
scale or tangent as the reference circle. The result bounds all
physical roots of the second input there, with no regularity test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCone

open Electrostatics BranchCircleInverse BranchCirclePath BranchCircleVariation
open BranchCircleCount BranchCircleWindow Metric Set
open scoped Topology

set_option autoImplicit false
noncomputable section

variable {n L M k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}
  {d b : Data n} {α ρ : ℝ}

def roots (a : Data n) (x : Space) (ρ : ℝ) :=
  {y | dist x y ≤ ρ ∧ Equilibrium a.1 a.2 y}

def Cone (a : Data n) (x : Space) (d : Data n) (ρ : ℝ)
    (P : Data n → ℝ → Prop) : Prop :=
  ∀ b ∈ ball a ρ, (roots b x ρ).Infinite →
    ∀ u ∈ ball d ρ, ∀ s : ℝ, s ≠ 0 → b+s • u ∈ ball a ρ → P (b+s • u) s

def Cap (a : Data n) (x : Space) (d : Data n) (ρ : ℝ) (k : ℕ) :=
  Cone a x d ρ fun v _ => (roots v x ρ).encard ≤ k

variable [NeZero n] {C : BranchChartLine.Param p q x e L M} (H : Chart C)

theorem transfer (sub : closedBall ((p,q),x) ρ ⊆ H.P.source)
    (near : b ∈ ball (p,q) ρ) :
    MapsTo (BranchChart.height x e) (roots b x ρ) (zeros (response H) b ρ) ∧
      InjOn (BranchChart.height x e) (roots b x ρ) := by
  have src (y) (hy : y ∈ roots b x ρ) : (b,y) ∈ H.P.source := by
    apply sub
    rw [mem_closedBall,Prod.dist_eq,dist_comm y x]
    exact max_le (mem_ball.mp near).le hy.1
  constructor
  · intro y hy
    exact ⟨abs_le.mp ((BranchChart.norm_height x y C.axis.1).trans hy.1),
      (recover H (src y hy) hy.2.2).2⟩
  intro y hy z hz eq
  exact (recover H (src y hy) hy.2.2).1.symm.trans
    ((congrArg (fun t => path H (b,t)) eq).trans (recover H (src z hz) hz.2.2).1)

theorem uniform (pos : 0 < α) (hit : α < |iteratedDeriv k (variation H d) 0|) :
    ∃ ρ > 0, Cap (p,q) x d ρ k ∧ Cone (p,q) x d ρ fun v s =>
      ∀ t ∈ Icc (-ρ) ρ, |s| * α ≤ |iteratedDeriv k (fun t => response H (v,t)) t| := by
  obtain ⟨r,W⟩ := persist (d := d) (k := k) (analytic H) pos hit
  obtain ⟨δ,dp,src⟩ := nhds_basis_closedBall.mem_iff.mp (H.P.open_source.mem_nhds H.src)
  let R := min δ (r/2)
  have rp := W.pos
  have sp : 0 < R := lt_min dp (by positivity)
  have sh : R < r := (min_le_right ..).trans_lt (by linarith)
  have subset := (closedBall_subset_closedBall (min_le_left δ (r/2))).trans src
  have inc (z : Data n) : ball z R ⊆ ball z r := ball_subset_ball sh.le
  refine ⟨R,sp,?_,?_⟩
  · intro b hb many u hu s nz hs
    obtain ⟨m,i⟩ := transfer H subset hb
    obtain ⟨m',i'⟩ := transfer H subset hs
    exact (encard_le_encard_of_injOn m' i').trans
      (count W (inc _ hb) (inc _ hs) (inc _ hu) sh (infinite_of_injOn_mapsTo i m many) nz)
  intro b hb many u hu s _ hs t ht
  obtain ⟨m,i⟩ := transfer H subset hb
  exact rate W (inc _ hb) (inc _ hs) (inc _ hu) sh (infinite_of_injOn_mapsTo i m many)
    ⟨(neg_lt_neg sh).trans_le ht.1,ht.2.trans_lt sh⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCone
