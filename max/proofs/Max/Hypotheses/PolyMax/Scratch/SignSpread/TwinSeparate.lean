import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinRows

/-! # Distinct positions even across different reversed sites

At a common nonzero stationary height the ratio of the two time
functions would have zero derivative. That ratio is the square of
a nonconstant linear fractional function with neither a zero nor a
pole in the interval.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSeparate

open TwinLayout TwinModel Filter Topology Set TwinHill TwinBox TwinWindow TwinChoice TwinRows
open TwinJet

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {r ε δ τ u : ℝ} {g h : Fin m} {i j : Fin k}

def rangeTo (g : Fin m) (j : Fin k) (δ u : ℝ) := label j - location g δ u

theorem range_deriv (g : Fin m) (j : Fin k) (δ u : ℝ) :
    HasDerivAt (rangeTo g j δ) (-δ) u := by
  simpa only [mul_one] using!
    ((((hasDerivAt_id' u).const_mul δ).const_add (center g)).const_sub (label j))

theorem identity (g : Fin m) (i j : Fin k) (δ ε u : ℝ) :
    graph g i δ ε u * rangeTo g j δ u ^ 2 = graph g j δ ε u * rangeTo g i δ u ^ 2 := by
  unfold graph slice turn rangeTo atRow
  ring

theorem stationary (w : Ready m k τ r ε δ)
    (p : Peak (graph g i δ ε) r u) (j : Fin k) :
    HasDerivAt (fun v => graph g i δ ε v * rangeTo g j δ v ^ 2)
      (graph g i δ ε u * (2 * rangeTo g j δ u * (-δ))) u := by
  have a : HasDerivAt (graph g i δ ε) 0 u := by
    rw [← p.flat]
    exact (both (safe w g i p.mem).smooth).1
  simpa using a.fun_mul ((range_deriv g j δ u).pow 2)

theorem column (w : Ready m k τ r ε δ)
    (p : Peak (graph g i δ ε) r u) (q : Peak (graph g j δ ε) r u) : i = j := by
  have d := stationary w p j
  simp_rw [identity g i j] at d
  have eq := d.unique (stationary w q i)
  have lin : graph g i δ ε u * rangeTo g j δ u =
      graph g j δ ε u * rangeTo g i δ u := by
    apply mul_right_cancel₀ (show 2 * (-δ) ≠ 0 from
      mul_ne_zero (by norm_num) (neg_ne_zero.mpr w.scale.ne'))
    linear_combination eq
  have nz : rangeTo g j δ u ≠ 0 := (far (safe w g j q.mem).near j).ne'
  have e : rangeTo g j δ u = rangeTo g i δ u := by
    apply mul_left_cancel₀ (mul_ne_zero (high w p).1.ne' nz)
    linear_combination identity g i j δ ε u - rangeTo g i δ u * lin
  exact labels (sub_left_inj.mp e.symm)

theorem place (w : Ready m k τ r ε δ) {v : ℝ}
    (p : Peak (graph g i δ ε) r u) (q : Peak (graph h j δ ε) r v)
    (eq : location g δ u = location h δ v) : g = h ∧ i = j := by
  have a : Near g (location g δ u) := (safe w g i p.mem).near
  have b : Near h (location h δ v) := (safe w h j q.mem).near
  obtain rfl := separate (eq ▸ a) b
  have e : u = v := mul_left_cancel₀ w.scale.ne' (add_left_cancel eq)
  subst v
  exact ⟨rfl,column w p q⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSeparate
