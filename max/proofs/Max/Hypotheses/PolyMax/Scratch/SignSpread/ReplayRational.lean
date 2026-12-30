import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayFold

/-! # A rational family with a two-start fold

For every sufficiently large natural N use the charge 1 + 1/(N+1)
at the varying site. The fixed charges are 1/4, 3 and 3. At time
1/(2(N+2)) the moving charge is one. Two regular roots at time zero
reach the origin then. The physical seven-variable differential in
the definition of Fold is invertible. This local example is symmetric.
It makes no assertion that all the other reversal lines are generic.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayRational

open Filter Topology Challenge Folds EndMap ReplaySites ReplayAxis ReplayReach ReplayPair

set_option autoImplicit false
noncomputable section

def strength (N : ℕ) : ℝ := 1 + 1/((N:ℝ)+1)

theorem big (N : ℕ) : 1 < strength N := by
  unfold strength
  exact lt_add_of_pos_right _ (by positivity)

theorem limit : Tendsto strength atTop (𝓝[>] 1) := by
  have t : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := tendsto_inv_atTop_zero.comp t
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall big⟩
  unfold strength
  simpa [one_div,Function.comp_def] using h.const_add (1:ℝ)

theorem when (N : ℕ) :
    (time (strength N) 0 : ℝ) = 1/(2*((N:ℝ)+2)) := by
  have b := big N
  rw [value (by linarith : 0 < strength N) center.1.ge (center.1.le.trans b.le),center.1]
  unfold strength
  field_simp
  ring

theorem meeting {u : ℝ} (b : 1 < u) :
    u + Prepared.time (q u) 0 (time u 0) = 1 := by
  rw [Prepared.time,value (by linarith : 0 < u) center.1.ge (center.1.le.trans b.le),center.1]
  change u + -2 * ((u-1)/(2*u)) * u = 1
  have : 0 < u := by linarith
  field_simp
  ring

theorem two : ∀ᶠ N : ℕ in atTop,
    let u := strength N
    let t := time u 0
    let k := Prepared.time (q u) 0 t
    let line := Prepared.line p (q u) 0
    (t:ℝ) = 1/(2*((N:ℝ)+2)) ∧ Critical (line k) 0 axis ∧ Fold line k 0 axis ∧
    ∃ x y, x ≠ y ∧ Ends p (q u) 0 x t 0 ∧ Ends p (q u) 0 y t 0 := by
  filter_upwards [limit.eventually incoming] with N pair
  have eq := meeting (big N)
  refine ⟨when N,?_,?_,?_⟩
  · simpa only [zero] using ReplayKernel.critical eq
  · simpa only [zero] using ReplayFold.fold eq
  · simpa only [Incoming,zero] using pair

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayRational
