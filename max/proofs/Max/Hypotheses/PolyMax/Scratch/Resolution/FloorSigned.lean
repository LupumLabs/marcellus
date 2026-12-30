import Max.Hypotheses.PolyMax.Scratch.Resolution.LiftNormalizer

/-! # A common integer equation along physical right-hand-side rays

Only the three spatial coordinates invoke an inverse function theorem.
All radial coordinates follow the requested signing continuously.
The limiting polynomial and its coefficient budget are chosen before
the signing, the equilibrium, the right-hand-side direction and the
branch of the local inverse.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.FloorSigned

open Height Peak Electrostatics Filter Topology LiftCleared LiftNormalizer
open LiftInteger (sites charges)

set_option autoImplicit false
noncomputable section

variable {n h b : ℕ} {p : Fin n → Space} {r : Fin n → ℝ} {x : Space}
  {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ} {c : Axis n → ℕ} {s : Sheet.Signs n}

theorem inverse (reg : Nondegenerate p r x) :
    ∃ g : Space → Space, Tendsto g (𝓝 0) (𝓝 x) ∧ ∀ᶠ y in 𝓝 0, field p r (g y) = y := by
  let D := fderiv ℝ (field p r) x
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr reg.2.1)
    (LinearMap.range_eq_top.mpr reg.2.2)
  have der : HasStrictFDerivAt (field p r) (e : Space →L[ℝ] Space) x := by
    change HasStrictFDerivAt (field p r) (fderiv ℝ (field p r) x) x
    rw [fderiv_field reg.1.1]
    exact hasStrictFDerivAt_field reg.1.1
  have lim := der.localInverse_tendsto
  have eq := der.eventually_right_inverse
  rw [reg.1.2] at lim eq
  exact ⟨_, lim, eq⟩

def Graph (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (c : Axis n → ℕ)
    (Q : Poly (Option (Fin 3))) :=
  ∀ (s : Sheet.Signs n) (x : Space), (∀ i, x ≠ sites a i) →
    value Q (Floor.adjoin (projected a q c s x)
      (field (sites a) (Sheet.charges (charges q) s) x).ofLp) = 0

theorem equation (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0) (small : ∀ j, c j ≤ 2^b) :
    ∃ Q : Poly (Option (Fin 3)), Q ≠ 0 ∧
      Height.weight Q ≤ 2 ^ HeightClearance.allowance n h b ∧ Graph a q c Q := by
  have hn : 0 < n := by obtain ⟨i, _⟩ := live; exact Nat.zero_lt_of_lt i.isLt
  obtain ⟨Q, nz, bound, rel⟩ := HeightClearance.relation H hn small
  refine ⟨Q, nz, bound, fun s x off => rel x (Sheet.distance (sites a) s x) _
    (LiftSigned.radial s _ _) (fun i => (denominator_pos live off i).ne') ?_⟩
  rintro (_ | j)
  · exact observable live off c s
  exact LiftSigned.force q s off j

theorem continuous (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (small : ∀ j, c j ≤ 2^b) (off : ∀ i, x ≠ sites a i) (s : Sheet.Signs n) :
    ContinuousAt (projected a q c s) x := by
  have num := HeightClearance.continuous (top_cost H small none)
    (LiftSigned.radial s _) (LiftSigned.continuous s _)
  have den : Continuous (fun z : Space => value (bottom a q none) z) :=
    (differentiable_value _).continuous.comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
  apply (num.continuousAt.div den.continuousAt (denominator_pos live off none).ne').congr
  have away : ∀ᶠ z in 𝓝 x, ∀ i, z ≠ sites a i :=
    eventually_all.mpr fun i => continuousAt_id.eventually_ne (off i)
  filter_upwards [away] with z hz
  rw [Pi.div_apply, observable live hz, mul_div_cancel_left₀ _ (denominator_pos live hz none).ne']

theorem along (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0) (small : ∀ j, c j ≤ 2^b)
    {Q : Poly (Option (Fin 3))} (rel : Graph a q c Q)
    (reg : Nondegenerate (sites a) (Sheet.charges (charges q) s) x) :
    Along Q (projected a q c s x) := by
  obtain ⟨g, lim, eq⟩ := inverse reg
  intro v
  let line (t : ℝ) : Space := t • WithLp.toLp 2 v
  have zero : Tendsto line (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [line] using (continuous_id.smul
      (continuous_const (y := (WithLp.toLp 2 v : Space)))).tendsto (0 : ℝ)
  have near := lim.comp zero
  refine ⟨fun t => projected a q c s (g (line t)),
    (continuous H live small reg.1.1 s).tendsto.comp near, ?_⟩
  have away : ∀ᶠ z in 𝓝 x, ∀ i, z ≠ sites a i :=
    eventually_all.mpr fun i => continuousAt_id.eventually_ne (reg.1.1 i)
  filter_upwards [zero.eventually eq, near.eventually away] with t ht off
  rw [← show Floor.adjoin (projected a q c s (g (line t))) (line t).ofLp =
    ray v t (projected a q c s (g (line t))) from rfl]
  exact (by simpa only [ht] using rel s (g (line t)) off)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.FloorSigned
