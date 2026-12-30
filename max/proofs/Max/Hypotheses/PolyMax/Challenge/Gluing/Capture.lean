import Max.Hypotheses.PolyMax.Challenge.Gluing.Combine

/-! # Capturing all bounded roots of the magnified field -/

namespace Max.Hypotheses.PolyMax.Challenge.Gluing

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ}
  {b : Fin m → Space} {r : Fin m → ℝ} {t : ℝ} {x y : Space}

open Set Metric

/-- A pole separated from the others at scale zero excludes nearby zeros,
even with a continuous additive perturbation of the field. -/
theorem pole_exclusion {ι : Type*} [Fintype ι] {u : ℝ → ι → Space} {w : ι → ℝ}
    {i : ι} {E : ℝ × Space → Space} (sm : ∀ j, ContDiff ℝ 1 (fun t => u t j))
    (off : ∀ j, j ≠ i → u 0 i ≠ u 0 j) (nz : w i ≠ 0)
    (hc : ContinuousAt E (0,u 0 i)) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0,u 0 i), z.2 ≠ u z.1 i → field (u z.1) w z.2 + E z ≠ 0 := by
  classical
  let H (z : ℝ × Space) :=
    ∑ j ∈ Finset.univ.erase i, weight (u z.1) w z.2 j • (z.2 - u z.1 j)
  have hh : ContinuousAt H (0,u 0 i) :=
    (partial_smooth (u := u) (s := Finset.univ.erase i) w sm
      (fun j hj => off j (Finset.mem_erase.mp hj).1)).continuousAt
  have hd : Continuous (fun z : ℝ × Space => dist z.2 (u z.1 i)) :=
    continuous_snd.dist ((sm i).continuous.comp continuous_fst)
  have small := ((hd.continuousAt.pow 2).mul (hh.add hc).norm).eventually
    (gt_mem_nhds (by simpa using norm_pos_iff.mpr nz :
      dist (u 0 i) (u 0 i)^2 * ‖H (0,u 0 i) + E (0,u 0 i)‖ < ‖w i‖))
  filter_upwards [small] with z hz
  intro ha he
  have eq : weight (u z.1) w z.2 i • (z.2 - u z.1 i) + (H z + E z) = 0 := by
    rw [← add_assoc, show weight (u z.1) w z.2 i • (z.2 - u z.1 i) + H z =
      field (u z.1) w z.2 from Finset.univ.add_sum_erase
        (fun j => weight (u z.1) w z.2 j • (z.2 - u z.1 j)) (Finset.mem_univ i)]
    exact he
  apply hz.ne
  change dist z.2 (u z.1 i)^2 * ‖H z + E z‖ = ‖w i‖
  rw [eq_neg_of_add_eq_zero_right eq, norm_neg, norm_smul, ← dist_eq_norm,
    weight, norm_div, norm_pow, Real.norm_of_nonneg dist_nonneg]
  have ne := dist_ne_zero.mpr ha
  field_simp

variable {J : Type*} {c : J → Space} {h : J → ℝ → Space}

/-- In any fixed compact set the magnified equation has only its regular
branches for sufficiently small scales. The field uses total division at
the poles, so the statement explicitly requires points away from them. -/
theorem micro_capture (hp : Function.Injective p) (hb : Function.Injective b)
    (hr : ∀ i, r i ≠ 0) (roots : ∀ y, Equilibrium b r y → ∃ j, c j = y)
    (br : ∀ j, Branch (micro p q b r) (c j) (h j))
    {K : Set Space} (compact : IsCompact K) :
    ∀ᶠ t in 𝓝 0, ∀ y ∈ K, (∀ j, y ≠ b j) → micro p q b r t y = 0 → ∃ j, h j t = y := by
  refine compact.eventually_forall_of_forall_eventually ?_
  intro y _
  by_cases away : ∀ j, y ≠ b j
  · by_cases zero : field b r y = 0
    · obtain ⟨j,rfl⟩ := roots y ⟨away,zero⟩
      filter_upwards [(br j).unique] with z hz _ he
      exact ⟨j,hz he⟩
    have hc := (inner_smooth q r hp away).continuousAt
    have hn : (Function.uncurry (micro p q b r)) (0,y) ≠ 0 := by
      simpa only [Function.uncurry_apply_pair,micro_zero] using zero
    filter_upwards [hc.eventually_ne hn] with z hz _ he
    exact (hz he).elim
  push Not at away
  obtain ⟨i,rfl⟩ := away
  have hd : ContinuousAt (fun z : ℝ × Space => zoom p z.1 z.2) (0,b i) :=
    continuousAt_const.add (continuousAt_fst.smul continuousAt_snd)
  have hc : ContinuousAt (field (rest p) (rest q)) (zoom p 0 (b i)) := by
    rw [zoom_zero]
    exact (static_smooth _ (anchor_away hp)).continuousAt
  have pole := pole_exclusion (u := fun _ => b) (E := fun z =>
      z.1^2 • field (rest p) (rest q) (zoom p z.1 z.2)) (fun _ => contDiff_const)
    (fun j hj => hb.ne hj.symm) (hr i) ((continuousAt_fst.pow 2).smul (hc.comp_of_eq hd rfl))
  filter_upwards [pole] with z hz ha he
  exact (hz (ha i) he).elim

end
end Max.Hypotheses.PolyMax.Challenge.Gluing
