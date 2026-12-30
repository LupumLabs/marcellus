import Max.Hypotheses.PolyMax.Challenge.Gluing.Scales

/-! # Exhaustion by the two families of branches -/

namespace Max.Hypotheses.PolyMax.Challenge.Gluing

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ}
  {b : Fin m → Space} {r : Fin m → ℝ} {t : ℝ} {x y : Space}

open Set Metric

variable {I J : Type*} {a : I → Space} {c : J → Space}
  {g : I → ℝ → Space} {h : J → ℝ → Space}

private theorem outer_capture (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : ∑ i, r i = q 0) (roots : ∀ y, Equilibrium p q y → ∃ i, a i = y)
    (br : ∀ i, Branch (fun t => field (place p b t) (charge q r)) (a i) (g i))
    (ne : x ≠ p 0) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0,x), Equilibrium (place p b z.1) (charge q r) z.2 →
      ∃ i, g i z.1 = z.2 := by
  by_cases away : ∀ i, x ≠ p i
  · by_cases zero : field p q x = 0
    · obtain ⟨i,rfl⟩ := roots x ⟨away,zero⟩
      filter_upwards [(br i).unique] with z hz he
      exact ⟨i,hz he.2⟩
    have hc := (outer_smooth q b r away).continuousAt
    have hn : (Function.uncurry fun t => field (place p b t) (charge q r)) (0,x) ≠ 0 := by
      simpa only [Function.uncurry_apply_pair,field_zero p b mass] using zero
    filter_upwards [hc.eventually_ne hn] with z hz he
    exact (hz he.2).elim
  push Not at away
  obtain ⟨k,hk⟩ := away
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show k ≠ 0 by rintro rfl; contradiction)
  subst x
  have off (j : Fin n ⊕ Fin m) (hj : j ≠ .inl i) :
      place p b 0 (.inl i) ≠ place p b 0 j := by
    cases j with
    | inl j => exact hp.ne (fun e => hj (congrArg Sum.inl (Fin.succ_injective n e.symm)))
    | inr j => simpa [place,rest] using ne
  have pole := pole_exclusion (u := place p b) (w := charge q r)
    (E := fun _ => 0) (place_smooth p b) off (hq i.succ) continuousAt_const
  filter_upwards [pole] with z hz he
  exact (hz (he.1 _) (by rw [add_zero]; exact he.2)).elim

theorem exhaust [NeZero m] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (hb : Function.Injective b) (hr : ∀ j, r j ≠ 0) (mass : ∑ i, r i = q 0)
    (old : ∀ x, Equilibrium p q x → ∃ i, a i = x)
    (new : ∀ y, Equilibrium b r y → ∃ j, c j = y)
    (go : ∀ i, Branch (fun t => field (place p b t) (charge q r)) (a i) (g i))
    (hi : ∀ j, Branch (micro p q b r) (c j) (h j))
    {R : ℝ} (bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
      Equilibrium (place p b t) (charge q r) x → ‖x‖ ≤ R) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, Equilibrium (place p b t) (charge q r) x →
      ∃ i, combine p g h t i = x := by
  have cover : ∀ᶠ t in 𝓝 0, ∀ x ∈ closedBall (0 : Space) R, 0 < t →
      Equilibrium (place p b t) (charge q r) x → ∃ i, combine p g h t i = x := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually ?_
    intro x _
    by_cases e : x = p 0
    · subst x
      filter_upwards [anchor_capture hp hb hr (mass.symm ▸ hq 0) new hi] with z hz ht he
      obtain ⟨j,hj⟩ := hz ht he
      exact ⟨.inr j,hj⟩
    filter_upwards [outer_capture hp hq mass old go e] with z hz _ he
    obtain ⟨i,hi⟩ := hz he
    exact ⟨.inl i,hi⟩
  filter_upwards [cover.filter_mono nhdsWithin_le_nhds,bound,self_mem_nhdsWithin]
    with t ht hbnd hpos
  intro x he
  exact ht x (by rw [mem_closedBall,dist_zero_right]; exact hbnd x he) hpos he

end
end Max.Hypotheses.PolyMax.Challenge.Gluing
