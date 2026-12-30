import Max.Hypotheses.PolyMax.Sheet.Relative.Basic

/-! # Equations on the graph of a sign sheet

The spatial rows of the relative system are the softened field times
one common positive factor. The other rows vanish on the entire graph.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Relative

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ}
  {t : ℝ} {x y : Space} {s u : Signs n}

theorem radial_pos (ht : 0 < t) (p : Fin n → Space) (x : Space) (i : Fin n) :
    0 < Real.sqrt (Soft.square p t x i) :=
  Real.sqrt_pos.mpr (Soft.square_pos p ht.ne' x i)

theorem ratio_ne (ht : 0 < t) (p : Fin n → Space) (s : Signs n) (x : Space) (i : Ratio j) :
    (lift p j t s x).2 i ≠ 0 :=
  div_ne_zero (mul_ne_zero (polarity_ne _) (radial_pos ht p x j).ne')
    (radial_pos ht p x i.val).ne'

theorem v_lift (ht : 0 < t) (hs : s j = true) (p : Fin n → Space)
    (x : Space) (i : Fin n) :
    v j (lift p j t s x) i =
      polarity (s i) * Real.sqrt (Soft.square p t x j) / Real.sqrt (Soft.square p t x i) := by
  by_cases h : i = j
  · subst i
    simp [v,hs,polarity,(radial_pos ht p x j).ne']
  simp [v,h,lift]

/-- Read the position from the spatial coordinates and the anchored
signing from the ratios. Coincident positions on different sheets
therefore have distinct lifts. -/
theorem recover (ht : 0 < t) (hs : s j = true) (hu : u j = true)
    (eq : lift p j t s x = lift p j t u y) : s = u ∧ x = y := by
  have xy : x = y := by
    ext k
    exact congrArg (fun z : Point j => z.1 (some k)) eq
  subst y
  refine ⟨funext fun i => ?_,rfl⟩
  have a := congrArg (fun z => v j z i) eq
  simp only [v_lift ht hs, v_lift ht hu] at a
  have e := mul_right_cancel₀ (radial_pos ht p x j).ne'
    ((div_left_inj' (radial_pos ht p x i).ne').mp a)
  cases h : s i <;> cases k : u i <;> first | rfl | norm_num [polarity,h,k] at e

@[simp] theorem D_lift (p : Fin n → Space) (j : Fin n) (t : ℝ) (s : Signs n)
    (x : Space) (i : Fin n) :
    D p j t (lift p j t s x) i = Soft.square p t x i := by
  change ‖x‖^2 + ‖p i‖^2 + t^2 - 2 * ∑ k, x k * p i k =
    dist x (p i)^2 + t^2
  simp only [EuclideanSpace.norm_sq_eq,EuclideanSpace.dist_sq_eq,Real.dist_eq,
    Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
  ring

theorem graph_norm (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (t : ℝ)
    (s : Signs n) (x : Space) :
    system p q j t (lift p j t s x) (.inl none) = 0 := by
  change ‖x‖^2 - ∑ k, x k ^ 2 = 0
  simp [EuclideanSpace.norm_sq_eq]

theorem graph_ratio (ht : 0 < t) (p : Fin n → Space) (q : Fin n → ℝ)
    (s : Signs n) (x : Space) (i : Ratio j) :
    system p q j t (lift p j t s x) (.inr i) = 0 := by
  rw [system_ratio,D_lift,D_lift]
  have h : polarity (s i.val)^2 = 1 := by cases h : s i.val <;> simp [polarity]
  have pos := Soft.square_pos p ht.ne' x
  change (polarity (s i.val) * Real.sqrt (Soft.square p t x j) /
    Real.sqrt (Soft.square p t x i.val))^2 * _ - _ = 0
  rw [div_pow,mul_pow,h,one_mul,Real.sq_sqrt (pos j).le,Real.sq_sqrt (pos i).le,
    div_mul_cancel₀ _ (pos i).ne',sub_self]

theorem graph_force (ht : 0 < t) (hs : s j = true) (p : Fin n → Space)
    (q : Fin n → ℝ) (x : Space) (k : Fin 3) :
    system p q j t (lift p j t s x) (.inl (some k)) =
      Real.sqrt (Soft.square p t x j) ^ 3 * Soft.soft p (charges q s) j t x k := by
  rw [system_force,D_lift,Soft.soft,PiLp.sub_apply,mul_sub (Real.sqrt _ ^ 3)]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul,mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [v_lift ht hs,div_pow,mul_pow]
    have pol : polarity (s i)^3 = polarity (s i) := by cases h : s i <;> norm_num [polarity]
    rw [pol, charges]
    change q i * _ * (x k - p i k) = _
    ring
  have eq : Soft.square p t x j - t^2 = ‖x - p j‖^2 := by
    rw [Soft.square,dist_eq_norm,add_sub_cancel_right]
  rw [eq]
  field_simp [(radial_pos ht p x j).ne']

theorem system_zero (ht : 0 < t) (hs : s j = true)
    (root : Soft.soft p (charges q s) j t x = 0) :
    system p q j t (lift p j t s x) = 0 := by
  funext a
  rcases a with (_ | k) | i
  · exact graph_norm _ _ _ _ _ _
  · rw [graph_force ht hs,root]
    simp
  · exact graph_ratio ht _ _ _ _ i

end
end Max.Hypotheses.PolyMax.Sheet.Relative
