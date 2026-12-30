import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustOffset

/-! # One bounded real coefficient on each of four segments

For an invertible compact system with distinct radii, every possible
solution occurs up to positive scaling on the boundary |m| + |n| = 1.
Each edge prescribes the two gradient coefficients affinely in a single
bounded variable. The remaining six physical weights are then forced.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustSolve

open WindowBlock WindowSolve TrustRay TrustBasis TrustOffset TrustProblem

set_option autoImplicit false
noncomputable section

variable {W : Data} {p : Pair} {s : ℝ}

/-- One of the four edges of the unit diamond. -/
def edge (a b : ℝ) (s : ℝ) : Data :=
  ![a * (1 - s),b * s,0,0,0,0,0,0,0,0]

/-- A choice of signs and one bounded parameter, followed by a univariate test. -/
def Feasible (p : Pair) : Prop :=
  ∃ a b : ℝ, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, Test (solve (edge a b s) p)

/-- The compact equation is homogeneous in the physical weights. -/
theorem scale (h : Test W) (hs : 0 ≤ s) : Test (s • W) := by
  rw [test_iff]
  intro k hk x y u
  have e : Schur.form (matrix (s • W) k) x y (height k) =
      s * Schur.form (matrix W k) x y (height k) := by
    rw [unchanged _ _ _ _ u, unchanged W _ _ _ u]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact mul_nonneg hs (test_iff.mp h k hk x y u)

private theorem sign (x : ℝ) : ∃ a : ℝ, a ^ 2 = 1 ∧ x = a * |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [one_mul, abs_of_nonneg h]⟩
  exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩

private theorem normalize (h : W 0 ≠ 0 ∨ W 1 ≠ 0) :
    ∃ a b : ℝ, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ c : ℝ, 0 < c ∧ c • rhs W = rhs (edge a b s) := by
  obtain ⟨a,ha,ea⟩ := sign (W 0)
  obtain ⟨b,hb,eb⟩ := sign (W 1)
  let d := |W 0| + |W 1|
  have pos : 0 < d := by
    rcases h with h | h <;> unfold d <;> positivity
  have e₀ : 1 / d * W 0 = a * (1 - |W 1| / d) := by
    field_simp
    unfold d
    linarith
  have e₁ : 1 / d * W 1 = b * (|W 1| / d) := by
    field_simp
    linarith
  refine ⟨a,b,ha,hb,|W 1| / d,⟨by positivity, (div_le_one pos).mpr ?_⟩,1/d,by positivity,?_⟩
  · exact le_add_of_nonneg_left (abs_nonneg _)
  ext i
  fin_cases i
  · exact e₀
  · exact e₁
  all_goals simp [rhs]

private theorem nonzero (inj : Function.Injective (system p)) (ne : physical W ≠ 0)
    (a : Hit W p.1) (b : Hit W p.2) : W 0 ≠ 0 ∨ W 1 ≠ 0 := by
  by_contra! bad
  have eq : system p W = 0 := by rw [base a b]; simp [rhs,bad.1,bad.2]
  have z : W = 0 := inj (eq.trans (map_zero _).symm)
  exact ne (by rw [z]; simp [physical])

/-- No nonzero solution is lost by the gradient parametrization. -/
theorem feasible (reg : Regular p) (inj : Function.Injective (system p)) (h : Solution W p) :
    Feasible p := by
  obtain ⟨r,t,first,second⟩ := interpolate reg h
  have ne : physical (adjust W r t) ≠ 0 := by rw [physical_adjust]; exact h.ne
  obtain ⟨a,b,ha,hb,s,hs,c,hc,eq⟩ := normalize (nonzero inj ne first second)
  have e : solve (edge a b s) p = c • adjust W r t := by
    apply inj
    rw [correct _ (unit inj), map_smul, base first second, eq]
  refine ⟨a,b,ha,hb,s,hs,?_⟩
  rw [e]
  exact scale (test_adjust r t h.sign) hc.le

/-- The reverse needs only invertibility, with no regularity assumption. -/
theorem solution (inj : Function.Injective (system p)) (h : Feasible p) :
    ∃ W, Solution W p := by
  obtain ⟨a,b,ha,hb,s,_,t⟩ := h
  let W := solve (edge a b s) p
  have e : system p W = rhs (edge a b s) := correct _ (unit inj)
  obtain ⟨first,second⟩ := equations e
  refine ⟨W, ?_, zero W _ first, zero W _ second, t⟩
  intro z
  have u : W 0 = 0 := congrFun z 0
  have v : W 1 = 0 := congrFun z 1
  have f : W 0 = a * (1 - s) := congrFun e 0
  have g : W 1 = b * s := congrFun e 1
  have sn := (mul_eq_zero.mp (g.symm.trans v)).resolve_left
    (by intro k; rw [k] at hb; norm_num at hb)
  rw [sn,sub_zero,mul_one] at f
  rw [← f,u] at ha
  norm_num at ha

theorem feasible_iff (reg : Regular p) (inj : Function.Injective (system p)) :
    Feasible p ↔ ∃ W, Solution W p :=
  ⟨solution inj, fun ⟨_,h⟩ => feasible reg inj h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustSolve
