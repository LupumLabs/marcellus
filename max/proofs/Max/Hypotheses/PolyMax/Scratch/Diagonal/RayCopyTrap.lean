import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyCount

/-! # Compact control of whole components, including the small target interval

A sphere around each start excludes all small target values. A common
outer boundary then needs to exclude only a closed band of nonzero
magnitudes. Time is injective on each regular component, so the path
before a small target cannot visit the later large targets first.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyTrap

open Electrostatics Level Set Metric Function RayChart RayEnd RayCount RayDirection RayCopyCount
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {v : unitInterval → Space} {z : Fin m → Space} {K : Set Space} {c x : Space} {r e R : ℝ}

def Shelter (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space)
    (c : Space) (K : Set Space) :=
  ∀ j, ∃ x r e, z j ∈ ball x r ∧ closedBall x r ⊆ interior K ∧
    (∀ y ∈ sphere x r, e < ‖field p q y‖) ∧
    ∀ y ∈ K \ interior K, ‖field p q y‖ < e ∨ ‖c‖ < ‖field p q y‖

theorem before {a b : locus p q v} (cv : Continuous v) (zero : time a = 0)
    (hb : b ∈ connectedComponent a) (start : point a ∈ ball x r)
    (out : r ≤ dist (point b) x) :
    ∃ d : locus p q v, time d ≤ time b ∧ point d ∈ sphere x r := by
  letI : Nonempty (locus p q v) := ⟨a⟩
  let C := connectedComponent a
  let g := invFunOn time C
  have map := chart (p := p) (q := q) cv
  have patch : SignSpread.Sheet.Patch time C :=
    ⟨SignSpread.Interval.components map a,isPreconnected_connectedComponent,
      SignSpread.Sheet.injective map a⟩
  have sub : Icc (time a) (time b) ⊆ time '' C :=
    patch.con.intermediate_value mem_connectedComponent hb cont.continuousOn
  have ct : ContinuousOn (fun t => dist (point (g t)) x) (Icc (time a) (time b)) :=
    fun t ht => (spatial.continuousAt.comp_continuousWithinAt
      (((SignSpread.Sheet.inverse map patch).mono sub) t ht)).dist continuousWithinAt_const
  have le := zero.trans_le (unitInterval.nonneg (time b))
  have inside : r ∈ Icc (dist (point (g (time a))) x) (dist (point (g (time b))) x) := by
    rw [show g (time a) = a from patch.inj.leftInvOn_invFunOn mem_connectedComponent,
      show g (time b) = b from patch.inj.leftInvOn_invFunOn hb]
    exact ⟨(mem_ball.mp start).le,out⟩
  obtain ⟨t,ht,eq⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr le) (right_mem_Icc.mpr le) ct inside
  exact ⟨g t,(invFunOn_pos (sub ht)).2.trans_le ht.2,mem_sphere.mpr eq⟩

theorem trap (cv : Continuous v) (mono : Monotone (fun t => ‖v t‖))
    (cp : IsCompact K) (s : Sample p q (v 0) z) (safe : Shelter p q z (v 1) K) :
    Confined s K := by
  intro j
  let a := starts v s j
  obtain ⟨x,r,e,start,sub,early,late⟩ := safe j
  have init : point a ∈ ball x r := start
  have cover : connectedComponent a ⊆ point ⁻¹' interior K ∪ point ⁻¹' Kᶜ := by
    intro b hb
    by_cases bk : point b ∈ K
    · left
      by_contra bad
      have out : r ≤ dist (point b) x :=
        le_of_not_gt fun h => bad (sub (mem_closedBall.mpr h.le))
      obtain ⟨d,ht,hd⟩ := before cv (a := a) rfl hb init out
      have big := early _ hd
      have lost := late _ ⟨bk,bad⟩
      rw [(reg d).value] at big
      rw [(reg b).value] at lost
      exact lost.elim (fun l => l.not_ge (big.le.trans (mono ht)))
        (fun l => l.not_ge (mono (unitInterval.le_one _)))
    exact Or.inr bk
  apply closure_minimal _ (cp.isClosed.preimage continuous_snd)
  rintro _ ⟨b,hb,rfl⟩
  change point b ∈ K
  by_contra bad
  obtain ⟨d,_,pos,neg⟩ := isPreconnected_connectedComponent _ _
    (isOpen_interior.preimage spatial) (cp.isClosed.isOpen_compl.preimage spatial) cover
    ⟨a,mem_connectedComponent,sub (ball_subset_closedBall init)⟩ ⟨b,hb,bad⟩
  exact neg (interior_subset pos)

theorem ray (hc : c ≠ 0) (pos : 0 < R) (cp : IsCompact K) (s : Sample p q 0 z)
    (safe : Shelter p q z (R • c) K) : Confined (sample c R s) K := by
  apply trap (line hc pos).cont _ cp
  · rwa [final]
  intro a b le
  simp only [path,norm_smul,Real.norm_of_nonneg
    (mul_nonneg (unitInterval.nonneg _) pos.le)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le pos.le) (norm_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyTrap
