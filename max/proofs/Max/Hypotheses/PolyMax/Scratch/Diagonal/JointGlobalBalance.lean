import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalCount
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalRegions
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallDegree
import Max.Hypotheses.PolyMax.Index.Reduction.Counts
import Max.Hypotheses.PolyMax.Resolution.Component

/-! # Signed count on any bounded union of small-field components -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalBalance

open Electrostatics Conditioned JointGlobalForce JointGlobalTail JointGlobalCount
  JointGlobalOutside JointGlobalRegions JointWallDegree Filter Topology Set MeasureTheory
set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {τ : ℝ}
  {S A : Finset Space}

theorem open_field (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) :
    IsOpen (smallField p q τ) :=
  (isOpen_smallField n τ).preimage ((continuous_const (y := (p,q))).prodMk continuous_id)

theorem contains (act : ∃ i, q i ≠ 0) (tp : 0 < τ)
    (zero : ∀ x ∈ A, Equilibrium p q x) : (A : Set Space) ⊆ smallField p q τ := by
  intro x hx
  have root := zero x hx
  refine ⟨root.1,?_⟩
  rw [root.2,norm_zero]
  exact mul_pos tp (Resolution.Component.scale_positive act root.1)

theorem local_count (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (hi : eps L < τ) (lo : τ < 1)
    (zeros : ∀ x, x ∈ S ↔ Equilibrium p q x) (reg : ∀ x ∈ S, Nondegenerate p q x)
    (subA : A ⊆ S) (sat : ∀ x ∈ A, ∀ y ∈ S, y ∈ connectedComponentIn (smallField p q τ) x → y ∈ A)
    (cp : IsCompact (closure (region (smallField p q τ) A))) :
    |balance (field p q) A| ≤ (JointGlobalCount.budget n (steps L) : ℝ) := by
  let U := region (smallField p q τ) A
  let g := approx p q (steps L)
  have tp := (eps_pos L).trans hi
  have op := open_field p q τ
  have active : ∃ i, q i ≠ 0 := ⟨Classical.arbitrary _,hq _⟩
  have off (x) (hx : x ∈ closure U) :=
    JointGlobalOutside.away hp hq tp.le lo (closure_mono JointGlobalRegions.sub hx)
  have h : Wall (field p q) g U A := by
    refine ⟨opened op _,cp,fun x hx => (analyticAt_field (off x hx) q).contDiffAt,
      fun x hx => JointGlobalSmooth.force (off x hx) q _,?_,?_,fun x hx => (reg x (subA hx)).2⟩
    · intro x hx
      have clear := off x hx.1
      have large : τ * scale p q x ≤ ‖field p q x‖ :=
        le_of_not_gt fun e => JointGlobalRegions.outside op hx ⟨clear,e⟩
      rw [norm_sub_rev]
      exact (estimate clear q L).trans_lt ((mul_lt_mul_of_pos_right hi
        (Resolution.Component.scale_positive active clear)).trans_le large)
    intro x
    constructor
    · intro hx
      have mem : (A : Set Space) ⊆ smallField p q τ :=
        contains active tp (fun y hy => (zeros y).mp (subA hy))
      exact ⟨own mem hx,((zeros x).mp (subA hx)).2⟩
    rintro ⟨⟨y,hy,hit⟩,e⟩
    exact sat y hy x ((zeros x).mpr ⟨(connectedComponentIn_subset _ _ hit).1,e⟩) hit
  have near := mem_closure_iff_frequently.mp (Measure.dense_of_ae (ae_regular_value g) 0)
  obtain ⟨b,generic,keep⟩ := (near.and_eventually h.near).exists
  obtain ⟨t,le,check⟩ := Wall.shift keep generic
  have count := JointGlobalCount.count (p := p) (q := q) (D := steps L) (b := b) t
    (fun x hx => ⟨off x (subset_closure (check x hx).1),(check x hx).2⟩)
  exact le.trans (Nat.cast_le.mpr count)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalBalance
