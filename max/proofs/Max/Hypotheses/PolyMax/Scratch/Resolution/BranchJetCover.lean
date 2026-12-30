import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPick

/-! # An explicit reuse radius for a real jet chart

Use the first n physical coefficients to choose m at the outer radius.
A single priced order k ≤ m then pays for the entire concentric ball
of radius gap / (24·loss(n,m,D)). In particular every signed array on
distinct sites with nonempty support admits a finite test at each root.
The result does not supply a uniform bound on the conditioning parameter D.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetCover

open Electrostatics BranchJetMeasure BranchJetPick BranchJetMenu BranchJetFit
open BranchJetPrimitive BranchJetResultant LiftProject
open SplitScale (gap gap_pos)

set_option autoImplicit false
noncomputable section

variable {n m d k L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {D r : ℝ}

def loss (n m : ℕ) (D : ℝ) := 768 * n * D * (16*D)^(2*m-1) * 192 * (8*D)

theorem loss_pos (n : ℕ) [NeZero n] (d : ℕ) (dp : 0 < D) : 0 < loss n d D := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  unfold loss
  positivity

theorem room (dp : 1 ≤ D) (h : Picked p q c D m k r) (md : m ≤ d) :
    gap p c ≤ loss n d D * (r*(8*D)⁻¹) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have dd := zero_lt_one.trans_le dp
  have rp := h.pos
  have le := (div_le_iff₀' (by positivity : 0 < 768*n*D)).mp h.lower
  apply le.trans
  calc
    _ ≤ 768*n*D*((16*D)^(2*d-1)*(192*r)) := by
      have a : 1 ≤ 16*D := by linarith
      gcongr
    _ = _ := by unfold loss; field_simp

/-- One chart, selected before seeing the finite sample or determinant floor. -/
theorem chart (root : Equilibrium p q c) (dp : 1 ≤ D) (w : Wins p q c D m)
    (md : m ≤ d) (ok : Measured p q c d D) :
    ∃ k r F B, k ≤ d ∧ gap p c ≤ loss n d D * (r*(8*D)⁻¹) ∧
      Witness p q c r (amp p q c (192*r) k) (8*D)⁻¹ k F (form p q c r k) B := by
  obtain ⟨k,r,h⟩ := pick root dp w
  have kd := h.limit.trans md
  obtain ⟨F,B,cert⟩ := h.witness root.1 dp (ok k kd h.order h.active)
  exact ⟨k,r,F,B,kd,room dp h md,cert⟩

theorem exists_chart (inj : Function.Injective p) (live : ∃ i, q i ≠ 0)
    (root : Equilibrium p q c) :
    ∃ D m k r F B, 1 ≤ D ∧ Wins p q c D m ∧ k ≤ m ∧
      gap p c ≤ loss n m D * (r*(8*D)⁻¹) ∧
      Witness p q c r (amp p q c (192*r) k) (8*D)⁻¹ k F (form p q c r k) B := by
  obtain ⟨D,dp,ok⟩ := BranchJetMenu.finite root.1 q n
  obtain ⟨m,w⟩ := winner inj live root.1 (zero_lt_one.trans_le dp)
  obtain ⟨k,r,F,B,km,le,cert⟩ := chart root dp w le_rfl
    (fun j jm => ok j (jm.trans w.index.le))
  exact ⟨D,m,k,r,F,B,dp,w,km,le,cert⟩

theorem count (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c) (dp : 1 ≤ D)
    (w : Wins p q c D m) (md : m ≤ d) (ok : Measured p q c d D)
    {T : Finset Space} (roots : ∀ x ∈ T, Equilibrium p q x)
    (close : ∀ x ∈ T, dist c x ≤ gap p c / loss n d D / 24)
    (det : ∀ x ∈ T, 1 ≤ (2:ℝ)^L * |relative p q x|) :
    T.card ≤ (width d)^2*(L+2*width d+22) := by
  obtain ⟨k,r,F,B,kd,le,cert⟩ := chart root dp w md ok
  have bound := (div_le_iff₀' (loss_pos n d (zero_lt_one.trans_le dp))).mpr le
  apply le_trans (BranchJetCount.count live cert roots
    (fun x hx => (close x hx).trans (div_le_div_of_nonneg_right bound (by norm_num))) det)
  have ww : width k ≤ width d := by unfold width; omega
  gcongr

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetCover
