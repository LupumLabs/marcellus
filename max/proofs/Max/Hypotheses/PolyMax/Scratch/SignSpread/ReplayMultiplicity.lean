import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySheet

/-! # Elimination adds an extra multiplicity at the physical fold

At charge one the squared restriction has a triple root at the origin.
The physical demand has derivative zero and second derivative 18 there.
The guard restores the correct set but cannot turn polynomial multiplicity
into the number of physical starts.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayMultiplicity

open ReplaySites ReplayAxis ReplayCalculus ReplaySheet Polynomial Filter Topology

set_option autoImplicit false
noncomputable section


def rest : ℝ[X] :=
  -108 + 189*X + 828*X^2 + 99*X^3 - 1332*X^4 + 351*X^5 + 1188*X^6 - 567*X^7

theorem factorization : poly 1 = rest * (X - C 0)^3 := by
  simp only [poly,rest,map_zero,map_one]
  ring

theorem triple : (poly 1).rootMultiplicity 0 = 3 := by
  have nonroot : ¬rest.IsRoot 0 := by norm_num [IsRoot,rest]
  have nz : rest ≠ 0 := by
    rintro e
    exact nonroot (by simp [e])
  rw [factorization,rootMultiplicity_mul_X_sub_C_pow nz,rootMultiplicity_eq_zero nonroot,
    zero_add]

theorem double : HasDerivAt demand 0 0 ∧ HasDerivAt (deriv demand) 18 0 := by
  refine ⟨stationary,?_⟩
  have a := (ReplayCalculus.slope stationary center.1)
  have d := (((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).fun_mul a
  have h : HasDerivAt (fun s => (1-s)^2 * axial s (demand s)) 18 0 := by
    simpa [center.1,center.2.1] using d
  exact h.congr_of_eventuallyEq (near.mono fun _ e => (dd e).deriv)

theorem regression : ∀ᶠ N : ℕ in atTop,
    let u := ReplayRational.strength N
    let t := ReplayReach.time u 0
    (poly 1).rootMultiplicity 0 = 3 ∧ Guard 1 0 ∧
      {x | EndMap.Ends p (q u) 0 x t 0}.encard = 2 := by
  filter_upwards [ReplaySharp.sharp] with N h
  exact ⟨triple,by norm_num [Guard,rhs],h.2.2.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayMultiplicity
