import Max.Hypotheses.PolyMax.Sheet.Relative.Graph

/-! # Recovering the real sheet at every root -/

namespace Max.Hypotheses.PolyMax.Sheet.Proper

open Filter Topology Relative

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

private theorem signed_ratio {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (eq : u^2 * a = b) :
    u = polarity (decide (0 < u)) * Real.sqrt b / Real.sqrt a := by
  have den := Real.sqrt_pos.mpr ha
  have pos := div_pos (Real.sqrt_pos.mpr hb) den
  have same : u^2 = (Real.sqrt b / Real.sqrt a)^2 := by
    rw [div_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,← eq,mul_div_cancel_right₀ _ ha.ne']
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with h | h
  · simp [h,polarity,pos]
  · have neg : ¬ 0 < u := by rw [h]; linarith
    simp only [neg,decide_false,polarity,Bool.false_eq_true,↓reduceIte,neg_mul,one_mul,neg_div]
    exact h

/-- The ratios determine the signs, with the anchor fixed positive. -/
theorem graph_signs (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) {t : ℝ}
    (ht : 0 < t) (z : Point j) (h : system p q j t z = 0) :
    ∃ x, z = lift p j t (fun i => decide (0 < v j z i)) x := by
  let x : Space := WithLp.toLp 2 (fun k => z.1 (some k))
  let s : Signs n := fun i => decide (0 < v j z i)
  refine ⟨x,?_⟩
  have first : z.1 = (lift p j t s x).1 := by
    funext a
    cases a with
    | some => rfl
    | none =>
      change z.1 none = ‖x‖^2
      have g : z.1 none = ∑ k, z.1 (some k)^2 := sub_eq_zero.mp (congrFun h (.inl none))
      simpa [EuclideanSpace.norm_sq_eq,x] using g
  have d (i) : D p j t z i = Soft.square p t x i := by
    rw [← D_lift p j t s x i,D,D,first]
  refine Prod.ext first (funext fun i => ?_)
  have eq : z.2 i ^ 2 * D p j t z i.val = D p j t z j :=
    sub_eq_zero.mp (congrFun h (.inr i))
  rw [d,d] at eq
  have sign : s i.val = decide (0 < z.2 i) := by simp [s,v,i.property]
  change z.2 i = polarity (s i.val) * Real.sqrt _ / Real.sqrt _
  rw [sign]
  exact signed_ratio (Soft.square_pos p ht.ne' x i.val) (Soft.square_pos p ht.ne' x j) eq

/-- The real zero set has no additional sheets. -/
theorem graph (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) {t : ℝ}
    (ht : 0 < t) (z : Point j) (h : system p q j t z = 0) :
    ∃ s x, s j = true ∧ z = lift p j t s x := by
  obtain ⟨x,hx⟩ := graph_signs p q j ht z h
  exact ⟨_,x,by simp [v],hx⟩

end
end Max.Hypotheses.PolyMax.Sheet.Proper
