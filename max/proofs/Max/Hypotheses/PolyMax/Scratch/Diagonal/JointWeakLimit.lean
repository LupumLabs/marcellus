import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakEntry

/-! # A usable cone at an off-site limit

On the regular part take the strict certificate on every fitted
cone. At a limit, preserve a single fitted cone, shift and row
attaining at least the same positive threshold. A tie that first
appears at the limit can add new cones. There is no assertion about
those extra cones or about uniqueness of the incoming starts.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakLimit

open Electrostatics RayRationalFrame RayShiftPivot RayShiftGrid JointWeak JointWeakFloor
open JointWeakEntry RayRationalField RayShiftModel RayRationalCost RayRationalBuild
open Set Filter Topology
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {τ : ℝ} {a : Key n} {f : Chart n} {S : Set Space}

def Usable (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) (a : Key n) (x : Space) :=
  Ready p q a x ∧ threshold p q τ d a.1 x ≤ pivot p q a x

omit [NeZero n] in
theorem pos (act : ∃ i, q i ≠ 0) (tp : 0 < τ) (cone : Fits p f x)
    (nn : 0 ≤ field p q x 0) (d : ℕ) : 0 < threshold p q τ d f x :=
  add_pos_of_pos_of_nonneg (mul_pos tp (RayRationalField.positive act cone.pos))
    (mul_nonneg (by positivity) nn)

omit [NeZero n] in
theorem cont {g : Space → ℝ} {D : ℕ} (cone : Fits p f x)
    (h : Build (half p f) g D) : ContinuousAt g x := by
  have t : Continuous (height p f) := by unfold height; fun_prop
  exact (RaySeriesRecords.smooth h.choose_spec.2
    (t.continuousAt.eventually (lt_mem_nhds cone.pos))).continuousAt

omit [NeZero n] in
theorem fails (off : ∀ i, x ≠ p i) (miss : ¬ Fits p f x) :
    ∀ᶠ y in 𝓝 x, ¬ Fits p f y := by
  let q (_ : Fin n) : ℝ := 0
  have bad := mt (JointConeFace.fitted off q f).mp miss
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  have ct := (JointWall.analytic p q (JointConeFace.face p f i) x
    (fun ⟨j,e⟩ => off j e.symm)).continuousAt
  filter_upwards [ct.eventually (lt_mem_nhds hi)] with y hy fit
  exact hy.not_ge ((JointConeFace.fitted (fun j => dist_pos.mp (RayShiftNodes.rpos fit j))
    q f).mpr fit i)

theorem absent (act : ∃ i, q i ≠ 0) (tp : 0 < τ) (off : ∀ i, x ≠ p i)
    (nn : 0 ≤ field p q x 0) (bad : ¬Usable p q τ d a x) :
    ∀ᶠ y in 𝓝 x, ¬Usable p q τ d a y := by
  by_cases fit : Fits p a.1 x
  case neg => exact (fails off fit).mono fun _ h u => h u.1.cone
  have cp : ContinuousAt (pivot p q a) x := cont fit RayShiftModel.pivot_cost
  by_cases hi : threshold p q τ d a.1 x ≤ pivot p q a x
  case neg =>
    have ct : ContinuousAt (threshold p q τ d a.1) x := by
      have c0 : ContinuousAt (fun y => field p q y 0) x :=
        (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.continuousAt.comp
          (analyticAt_field off q).continuousAt
      exact (continuousAt_const.mul (cont fit sum_cost)).add (continuousAt_const.mul c0)
    exact (cp.eventually_lt ct (lt_of_not_ge hi)).mono fun _ h u => h.not_ge u.2
  have low : ¬ ∀ r, |entry p q a.1 (shift a) r x| ≤ pivot p q a x :=
    fun h => bad ⟨⟨fit,(pos act tp fit nn d).trans_le hi,h⟩,hi⟩
  push Not at low
  obtain ⟨r,hr⟩ := low
  have ce : ContinuousAt (entry p q a.1 (shift a) r) x :=
    cont fit (RayShiftModel.item (RayShiftGrid.small a.2.1) r)
  exact (cp.eventually_lt ce.abs hr).mono fun _ h u => h.not_ge (u.1.high r)

theorem limit (act : ∃ i, q i ≠ 0) (tp : 0 < τ) (off : ∀ i, x ≠ p i)
    (nn : 0 ≤ field p q x 0) (lim : x ∈ closure S)
    (ok : ∀ y ∈ S, ∃ a, Usable p q τ d a y) :
    ∃ a, Usable p q τ d a x := by
  by_contra! bad
  have ev := eventually_all.mpr fun a => absent act tp off nn (bad a)
  obtain ⟨y,hy,no⟩ := ((mem_closure_iff_frequently.mp lim).and_eventually ev).exists
  obtain ⟨a,ha⟩ := ok y hy
  exact no a ha

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakLimit
