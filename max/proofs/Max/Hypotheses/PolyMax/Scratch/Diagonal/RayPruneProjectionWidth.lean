import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionPlane

/-! # A positive plane width fixed before all observations

General position gives a common width for every translated plane
with unit normal. The bound of three includes sites on the boundary
of the closed strip. No arithmetic height bound is asserted.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionWidth

open Challenge RayPruneProjectionPlane Metric Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x e v : Space} {q : Fin n → ℝ}

def Width (p : Fin n → Space) (d : ℝ) :=
  0 < d ∧ ∀ x v : Space, ‖v‖ = 1 → ∀ T : Finset (Fin n),
    (∀ i ∈ T, |⟪x-p i,v⟫| ≤ d) → T.card ≤ 3

theorem unit (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) :
    ∃ v, ‖v‖ = 1 ∧ Normal p q x e v := by
  obtain ⟨v,nz,perp,eq⟩ := RayPruneProjectionPlane.choose p q x e
  let a := ‖v‖⁻¹
  have one : ‖a • v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold a; positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)
  refine ⟨a • v,one,norm_ne_zero_iff.mp (one.trans_ne one_ne_zero),?_,?_⟩
  · rw [real_inner_smul_left,perp,mul_zero]
  rw [← mul_zero a,← eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RayPruneProjectionAtom.linear,RayPruneProjectionAtom.linear,real_inner_smul_right]
  ring

theorem spread (gp : GeneralPosition p) (T : Finset (Fin n)) (j : Fin n)
    (large : 3 < T.card) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : Space, ‖v‖ = 1 → m ≤ ∑ i ∈ T, |⟪p j-p i,v⟫| := by
  let F (w : Space) := ∑ i ∈ T, |⟪p j-p i,w⟫|
  have ct : Continuous F := by unfold F; fun_prop
  obtain ⟨u,one,_⟩ := unit p (fun _ => 0) 0 0
  have mem : u ∈ sphere (0 : Space) 1 := by simpa using one
  obtain ⟨w,hw,least⟩ := (isCompact_sphere (0 : Space) 1).exists_isMinOn
    ⟨_,mem⟩ ct.continuousOn
  have nz : w ≠ 0 := norm_ne_zero_iff.mp ((show ‖w‖ = 1 by simpa using hw).trans_ne one_ne_zero)
  refine ⟨F w,?_,fun v hv => least (by simpa using hv)⟩
  by_contra! no
  apply large.not_ge
  apply three (x := p j) gp nz
  intro i hi
  exact abs_nonpos_iff.mp ((Finset.single_le_sum
    (f := fun a => |⟪p j-p a,w⟫|) (fun _ _ => abs_nonneg _) hi).trans no)

theorem available (gp : GeneralPosition p) : ∃ d, Width p d := by
  have pick (T : Finset (Fin n)) (j : Fin n) :
      ∀ᶠ d : ℝ in 𝓝[>] 0, 3 < T.card →
        ∀ v : Space, ‖v‖ = 1 → T.card * (2*d) < ∑ i ∈ T, |⟪p j-p i,v⟫| := by
    by_cases large : 3 < T.card
    · obtain ⟨m,pos,least⟩ := spread gp T j large
      have ct : Continuous (fun d : ℝ => T.card * (2*d)) := by fun_prop
      have small := ct.continuousAt (x := 0) |>.eventually
        (gt_mem_nhds (show (T.card : ℝ) * (2*0) < m by simpa using pos))
      exact (small.filter_mono nhdsWithin_le_nhds).mono fun _ h _ v hv =>
        h.trans_le (least v hv)
    exact Eventually.of_forall fun _ lt => (large lt).elim
  have pos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,dp,ok⟩ := (pos.and (eventually_all.mpr
    fun T => eventually_all.mpr (pick T))).exists
  refine ⟨d,dp,fun x v hv T near => ?_⟩
  by_contra! large
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  apply (ok T j large v hv).not_ge
  have bound (i) (hi : i ∈ T) : |⟪p j-p i,v⟫| ≤ 2*d := by
    rw [show p j-p i = (x-p i)-(x-p j) by abel,inner_sub_left,two_mul]
    exact (abs_sub ..).trans (add_le_add (near i hi) (near j hj))
  simpa using Finset.sum_le_sum bound

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionWidth
