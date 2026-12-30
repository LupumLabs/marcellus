import Max.Hypotheses.PolyMax.Annulus.Half

/-! # Replacing a pair of opposite signs by one evaluation

Reflect in the real axis. On the imaginary axis the two evaluations
are already opposite. The rational barrier pays for the two circular
edges. No choice of branch or integration through the punctures is needed. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Half

variable {R B : ℝ} {u : ℂ → ℝ} {bad : Set ℂ}

def cost (R : ℝ) : ℝ := 1 + 4/(R+1)

theorem cost_nonneg (h : 1 ≤ R) : 0 ≤ cost R := by
  have : 0 < R := by linarith
  unfold cost
  positivity

/-- A uniform bound on the sum over two signs controls a selected
sign up to a factor tending to one as the annulus widens. -/
theorem pair (hR : 1 ≤ R) (hB : 0 ≤ B) (fin : bad.Finite) (start : 1 ∉ bad)
    (good : ∀ z, Band R z → z ∉ bad → SupportedAt u z)
    (bound : ∀ z, Band R z → z ∉ bad → u z ≤ 2*B ∧ u z + u (-z) ≤ 2*B) :
    u 1 ≤ cost R * B := by
  classical
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let A := (fin.union (fin.image (conj : ℂ → ℂ))).toFinset
  have regular (z) : z ∉ A ↔ z ∉ bad ∧ conj z ∉ bad := by
    have eq : z ∈ (conj : ℂ → ℂ) '' bad ↔ conj z ∈ bad := by
      constructor
      · rintro ⟨w,hw,rfl⟩; simpa
      exact fun h => ⟨conj z,h,by simp⟩
    simp only [A,Set.Finite.mem_toFinset,Set.mem_union,eq,not_or]
  let F : ℂ → ℂ := fun z => (2*B : ℂ) * barrier R z
  let v (z) := (u z + u (conj z)) - (F z).re
  have re (z) : (F z).re = 2*B * (barrier R z).re := by
    simp [F,two_mul,Complex.mul_re]
  have major (z) (hz : z ∈ region R) : 2*B ≤ (F z).re := by
    rw [re]
    exact le_mul_of_one_le_right (by positivity) (one_le hr hz)
  have apply : v 1 ≤ 0 := by
    refine maximum (compact R) A (C := 2*B) ?_ ?_ ?_ ⟨Band.one hR,by simp⟩
      ((regular 1).mpr ⟨start,by simpa⟩)
    · intro z hz h
      obtain ⟨a,b⟩ := (regular z).mp h
      unfold v
      linarith only [major z hz,(bound z hz.1 a).1,(bound (conj z) hz.1.conj b).1]
    · intro z hz h
      obtain ⟨a,b⟩ := (regular z).mp h
      exact ((good z hz.1 a).add (good (conj z) hz.1.conj b).reflect).sub_re
        (analyticAt_const.mul (analytic hr hz))
    intro z hz h outer
    obtain ⟨a,b⟩ := (regular z).mp h
    apply sub_nonpos.mpr
    by_cases vertical : z.re = 0
    · have e : conj z = -z := by apply Complex.ext <;> simp [vertical]
      rw [e]
      exact (bound z hz.1 a).2.trans (major z hz)
    have c := two_le hr hz (by rcases edge hz outer with e|e|e <;> tauto)
    rw [re]
    linarith only [(bound z hz.1 a).1,(bound (conj z) hz.1.conj b).1,
      mul_le_mul_of_nonneg_left c hB]
  simp only [v,map_one,re,Half.center] at apply
  unfold cost
  linarith only [apply]

end
end Max.Hypotheses.PolyMax.Annulus
