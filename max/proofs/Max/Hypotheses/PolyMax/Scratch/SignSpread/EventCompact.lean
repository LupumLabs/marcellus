import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBarrier

/-! # Every simple event is eventually resolved

The compact sphere argument gives a finite precision for each isolated
zero, and for any finite family of them. It does not bound that precision
uniformly across arrays.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventCompact

open Filter Topology Metric EventModel EventZeros EventSize EventCount EventBarrier

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}

theorem radius (data : Prepared.Data p q) (zero : Vanishing p q i x) :
    ∃ r, Ball p q i x r := by
  obtain ⟨u,hu,iso⟩ := Metric.eventually_nhds_iff.mp (isolated data zero)
  have small : ∀ᶠ r in 𝓝 (0:ℝ), ∀ j, r ≤ dist x (p j)/8 := by
    refine eventually_all.mpr fun j => ?_
    exact eventually_le_nhds (div_pos (dist_pos.mpr (zero.1 j)) (by norm_num))
  obtain ⟨v,hv,bound⟩ := Metric.eventually_nhds_iff.mp small
  let r := min (u/4) (v/2)
  have pos : 0 < r := by unfold r; positivity
  have su : r ≤ u/4 := min_le_left _ _
  have sv : r ≤ v/2 := min_le_right _ _
  refine ⟨r,zero,pos,bound ?_,fun y hy => iso ?_⟩
  · rw [Real.dist_eq,sub_zero,abs_of_pos pos]
    linarith
  rw [dist_comm]
  linarith

theorem persist (off : ∀ j, x ≠ p j) (bad : ¬Vanishing p q i x) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0,x), ¬Small p q i z.2 (exactInput p z.2) z.1 := by
  have w (j) : ContinuousAt (fun y => exactInput p y j) x :=
    ((continuousAt_id.dist continuousAt_const).pow 5).inv₀
      (pow_ne_zero _ (dist_ne_zero.mpr (off j)))
  have m : ContinuousAt (fun y => mass p q i y (exactInput p y)) x := by
    unfold mass massTerm r2
    fun_prop
  have v (a) : ContinuousAt (fun y => residual p q i y (exactInput p y) a) x := by
    unfold EventModel.residual forceTerm r2
    fun_prop
  have k (a b) : ContinuousAt (fun y => matrix p q i y (exactInput p y) a b) x := by
    simp only [matrix,Matrix.of_apply,jacTerm,tidal,r2]
    fun_prop
  have d : ContinuousAt (fun y => (matrix p q i y (exactInput p y)).det) x := by
    simp only [Matrix.det_fin_three]
    fun_prop
  have snd : ContinuousAt (fun z : ℝ × Space => z.2) (0,x) := continuousAt_snd
  have s := snd.dist (continuousAt_const (y := p i))
  have f := m.comp snd
  by_cases h : ∀ a, residual p q i x (exactInput p x) a = 0
  · have ne : (matrix p q i x (exactInput p x)).det ≠ 0 := fun e => bad ⟨off,h,e⟩
    have t : ContinuousAt (fun z : ℝ × Space =>
        z.1 * (dist z.2 (p i)^6 * mass p q i z.2 (exactInput p z.2)^3)) (0,x) :=
      continuousAt_fst.mul ((s.pow 6).mul (f.pow 3))
    have e := t.eventually_lt (d.abs.comp snd)
      (by simpa using abs_pos.mpr ne)
    filter_upwards [e] with z hz pass
    exact hz.not_ge pass.2
  push Not at h
  obtain ⟨a,ne⟩ := h
  have t : ContinuousAt (fun z : ℝ × Space =>
      z.1 * (dist z.2 (p i) * mass p q i z.2 (exactInput p z.2))) (0,x) :=
    continuousAt_fst.mul (s.mul f)
  have e := t.eventually_lt ((v a).abs.comp snd)
    (by simpa using abs_pos.mpr ne)
  filter_upwards [e] with z hz pass
  exact hz.not_ge (pass.1 a)

theorem eventual (data : Prepared.Data p q) (zero : Vanishing p q i x) :
    ∀ᶠ L in atTop, Resolved p q i L x := by
  obtain ⟨r,b⟩ := radius data zero
  have h : ∀ᶠ s in 𝓝 (0:ℝ), ∀ y ∈ sphere x r, ¬Small p q i y (exactInput p y) s := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually ?_
    intro y hy
    have eq : dist x y = r := (dist_comm x y).trans (mem_sphere.mp hy)
    refine persist (away b eq.le) (fun z => ?_)
    have same := b.only y (by linarith [b.pos]) z
    rw [same,dist_self] at eq
    exact b.pos.ne eq
  have t : Tendsto tol atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  filter_upwards [t.eventually h] with L good
  exact ⟨r,b,fun y eq => good y (mem_sphere.mpr ((dist_comm y x).trans eq))⟩

theorem finite (data : Prepared.Data p q) (T : Finset Space)
    (all : ∀ x ∈ T, Vanishing p q i x) : ∀ᶠ L in atTop, ∀ x ∈ T, Resolved p q i L x :=
  (eventually_all_finite T.finite_toSet).mpr fun x hx => eventual data (all x hx)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventCompact
