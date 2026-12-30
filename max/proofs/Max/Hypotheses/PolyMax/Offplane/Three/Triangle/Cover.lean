import Max.Hypotheses.PolyMax.Offplane.Three.Triangle
import Max.Hypotheses.PolyMax.Offplane.Three
import Max.Hypotheses.PolyMax.Offplane.Three.Frontier

/-! # The triangle of three like charges: the cover

Three sites s of space, not on one line, lie in the plane ⟪v, x⟫ = b
with v a unit vector. The parameters are determined by their point
(`Triangle.point_injective`). For positive weights the point is not a
site (`Triangle.away`), the power is positive
(`Triangle.power_pos_of_pos`) and the point is an equilibrium of its own
charges (`Triangle.equilibrium`). Where the power is not zero their
potential at the point is 1 (`Triangle.unit`). The fold is homogeneous
of degree 2 in the charges (`Triangle.fold_smul`), so by
`Offplane.crest_iff` the second derivative of the own potential is
positive on the plane for parameters in the region
(`Triangle.hessian_pos`).

Every equilibrium z of positive charges t at which the second derivative
of the potential is positive on the plane is the point of a parameter x
of the region, and t is a positive multiple of the charges of x
(`Triangle.cover`): the weights of x are the Coulomb weights of t at z
divided by their sum.

The region is open (`Triangle.region_open`). In it nine times the sum of
the pairwise products of the weights exceeds 2, since the squared sines
in the fold are at most 1 and vanish on the diagonal. Hence the closure
of the region is compact (`Triangle.region_compact`), the power is
positive on it (`Triangle.power_pos`), and the potential at a fixed
point of the charges of x is continuous in x there
(`Triangle.continuous`). These are the hypotheses of `Frontier.rigid`
other than the absence of local minima and the inequality on the
frontier.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {v : Space} {b : ℝ} {x y : ℝ × ℝ}

/-- The range of three sites is the set of the three. -/
private theorem range_three : Set.range s = {s 0, s 1, s 2} := by
  ext y
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> exact ⟨_,rfl⟩

/-- Weights of equal sums and equal moments on three sites off a line are equal. -/
private theorem same (line : ¬Collinear ℝ (Set.range s)) {w w' : Fin 3 → ℝ}
    (mass : ∑ j, w j = ∑ j, w' j) (moment : ∑ j, w j • s j = ∑ j, w' j • s j) : w = w' := by
  have line' : ¬Collinear ℝ {s 0, s 1, s 2} := by rwa [← range_three]
  have zero := vanish (w := w - w') (by simp [sum_sub_distrib,mass])
    (by simp [sub_smul,sum_sub_distrib,moment]) line' fun m m0 m1 m2 => by
      fin_cases m <;>
        first
        | exact absurd rfl m0
        | exact absurd rfl m1
        | exact absurd rfl m2
  exact sub_eq_zero.mp zero

/-- Parameters with the same point are equal. -/
theorem point_injective (line : ¬Collinear ℝ (Set.range s)) : Function.Injective (point s) := by
  intro x y h
  have e := same line (by rw [weights_sum,weights_sum]) h
  exact Prod.ext (congrFun e 1) (congrFun e 2)

/-- A point with positive weights is not a site. -/
theorem away (line : ¬Collinear ℝ (Set.range s)) (pos : ∀ i, 0 < weights x i) (i : Fin 3) :
    point s x ≠ s i := by
  intro h
  have e := same line (w := weights x) (w' := Pi.single i 1) (by simp [weights_sum])
    (by simp [Pi.single_apply,ite_smul]; exact h)
  obtain ⟨j,hj⟩ := exists_ne i
  have zero := congrFun e j
  rw [Pi.single_eq_of_ne hj] at zero
  exact (pos j).ne' zero

/-- With positive weights the power is positive. -/
theorem power_pos_of_pos (line : ¬Collinear ℝ (Set.range s)) (pos : ∀ i, 0 < weights x i) :
    0 < power s x :=
  sum_pos (fun i _ => mul_pos (pos i) (pow_pos (dist_pos.mpr (away line pos i)) 2))
    univ_nonempty

/-- Where the power and the distance from site i are not zero, the Coulomb weight at the
point of its own charges at site i is the weight of index i divided by the power. -/
private theorem own {i : Fin 3} (hP : power s x ≠ 0) (hr : dist (point s x) (s i) ≠ 0) :
    weight s (charge s x) (point s x) i = weights x i / power s x := by
  rw [weight,charge]
  field_simp

/-- A point with positive weights is an equilibrium of its own charges. -/
theorem equilibrium (line : ¬Collinear ℝ (Set.range s)) (pos : ∀ i, 0 < weights x i) :
    Equilibrium s (charge s x) (point s x) := by
  refine ⟨away line pos,?_⟩
  have hP := (power_pos_of_pos line pos).ne'
  rw [field]
  calc ∑ i, weight s (charge s x) (point s x) i • (point s x - s i)
      = ∑ i, (power s x)⁻¹ • (weights x i • (point s x - s i)) :=
        sum_congr rfl fun i _ => by
          rw [own hP (dist_ne_zero.mpr (away line pos i)),div_eq_inv_mul,mul_smul]
    _ = 0 := by rw [← smul_sum,point_sub,smul_zero]

/-- Where the power is not zero, the potential of the own charges at the point is 1. -/
theorem unit (h : power s x ≠ 0) : Kelvin.potential s (charge s x) (point s x) = 1 := by
  rw [Kelvin.potential]
  calc ∑ i, charge s x i / dist (point s x) (s i)
      = ∑ i, weights x i * dist (point s x) (s i) ^ 2 / power s x :=
        sum_congr rfl fun i _ => by
          rcases eq_or_ne (dist (point s x) (s i)) 0 with r | r
          · simp [r]
          · rw [charge]
            field_simp
    _ = 1 := by
      rw [← sum_div]
      exact div_self h

/-- The potential of the charges of x at the point of y is the sum of the weights of x times
the cubed distances of the point of x from the sites, divided by the distances of the point
of y, all divided by the power of x. -/
theorem potential_charge (x y : ℝ × ℝ) : Kelvin.potential s (charge s x) (point s y) =
    (∑ i, weights x i * dist (point s x) (s i) ^ 3 / dist (point s y) (s i)) / power s x := by
  rw [Kelvin.potential,sum_div]
  exact sum_congr rfl fun i _ => by rw [charge,div_right_comm]

/-- The Coulomb weights of scaled charges are scaled. -/
private theorem weight_smul (k : ℝ) (q : Fin 3 → ℝ) (z : Space) (i : Fin 3) :
    weight s (k • q) z i = k * weight s q z i := by
  rw [weight,weight,Pi.smul_apply,smul_eq_mul,mul_div_assoc]

/-- The fold is homogeneous of degree 2 in the charges. -/
theorem fold_smul (k : ℝ) (q : Fin 3 → ℝ) (z : Space) :
    fold s (k • q) z = k ^ 2 * fold s q z := by
  simp only [fold,weight_smul,← mul_sum]
  have e : ∑ i, ∑ j, k * weight s q z i * (k * weight s q z j) *
      (1 - ⟪z - s i, z - s j⟫ ^ 2 / (dist z (s i) ^ 2 * dist z (s j) ^ 2)) =
        k ^ 2 * ∑ i, ∑ j, weight s q z i * weight s q z j *
          (1 - ⟪z - s i, z - s j⟫ ^ 2 / (dist z (s i) ^ 2 * dist z (s j) ^ 2)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e]
  ring

/-- The fold does not change when the charges are negated. -/
theorem fold_neg (q : Fin 3 → ℝ) (z : Space) : fold s (-q) z = fold s q z := by
  rw [← neg_one_smul ℝ q,fold_smul]
  ring

/-- The point is in each plane through the sites. -/
theorem on (level : ∀ i, ⟪v, s i⟫ = b) (x : ℝ × ℝ) : ⟪v, point s x⟫ = b := by
  simp only [point,inner_sum,real_inner_smul_right,level]
  rw [← sum_mul,weights_sum,one_mul]

/-- For parameters in the region, the second derivative at the point of the potential of its
own charges is positive on the nonzero vectors orthogonal to v. -/
theorem hessian_pos (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ region s) (a : Space) (ha : ⟪v, a⟫ = 0)
    (a0 : a ≠ 0) :
    0 < iteratedFDeriv ℝ 2 (Kelvin.potential s (charge s x)) (point s x) ![a, a] := by
  have hP := power_pos_of_pos line hx.1
  have neg := (crest_iff (q := -charge s x) hv level (on level x) (away line hx.1)).mpr
    ⟨?_,?_⟩ a ha a0
  · change iteratedFDeriv ℝ 2 (Kelvin.potential s (-charge s x)) _ _ < 0 at neg
    rw [Lone.Dual.potential_neg,iteratedFDeriv_neg_apply,ContinuousMultilinearMap.neg_apply]
      at neg
    linarith
  · have e (j : Fin 3) : weight s (-charge s x) (point s x) j = -(weights x j / power s x) := by
      rw [← neg_one_smul ℝ (charge s x),weight_smul,
        own hP.ne' (dist_ne_zero.mpr (away line hx.1 j))]
      ring
    simp only [e,sum_neg_distrib,← sum_div,weights_sum]
    exact neg_neg_of_pos (one_div_pos.mpr hP)
  · rw [fold_neg]
    exact hx.2

/-- Every equilibrium z of positive charges t at which the second derivative of the potential
is positive on the nonzero vectors orthogonal to v is the point of a parameter of the region,
and t is a positive multiple of the charges of that point. -/
theorem cover (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) {t : Fin 3 → ℝ} {z : Space} (pos : ∀ i, 0 < t i)
    (eq : Equilibrium s t z)
    (hess : ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]) :
    ∃ x ∈ region s, point s x = z ∧ ∃ k : ℝ, 0 < k ∧ t = k • charge s x := by
  have hz : z ∈ equilibria t s := mem_iff.mpr eq
  have r (i : Fin 3) : 0 < dist z (s i) := dist_pos.mpr (eq.1 i)
  obtain ⟨w,hw⟩ : ∃ w : Fin 3 → ℝ, ∀ i, w i = t i / dist z (s i) ^ 3 := ⟨_,fun _ => rfl⟩
  have wpos (i : Fin 3) : 0 < w i := by
    rw [hw]
    exact div_pos (pos i) (pow_pos (r i) 3)
  obtain ⟨W,hW⟩ : ∃ W : ℝ, W = ∑ i, w i := ⟨_,rfl⟩
  have Wpos : 0 < W := by
    rw [hW]
    exact sum_pos (fun i _ => wpos i) univ_nonempty
  have mom : W • z = ∑ i, w i • s i := by
    have c := centre hz
    simp only [weight,← hw] at c
    rw [hW,c]
  obtain ⟨x,hx⟩ : ∃ x : ℝ × ℝ, x = (w 1 / W, w 2 / W) := ⟨_,rfl⟩
  have lam (i : Fin 3) : weights x i = w i / W := by
    rw [hx]
    fin_cases i
    · show 1 - w 1 / W - w 2 / W = w 0 / W
      rw [hW,Fin.sum_univ_three] at Wpos ⊢
      field_simp
      ring
    · rfl
    · rfl
  have hP : point s x = z := by
    simp only [point,lam,div_eq_inv_mul,mul_smul]
    rw [← smul_sum,← mom,smul_smul,inv_mul_cancel₀ Wpos.ne',one_smul]
  have Ppos : 0 < power s x := by
    simp only [power,hP,lam]
    exact sum_pos (fun i _ => mul_pos (div_pos (wpos i) Wpos) (pow_pos (r i) 2)) univ_nonempty
  have ht : t = (W * power s x) • charge s x := by
    funext i
    have := (r i).ne'
    have := Ppos.ne'
    have := Wpos.ne'
    rw [Pi.smul_apply,smul_eq_mul,charge,hP,lam,hw]
    field_simp
  have neg := (crest_iff (q := -t) hv level (three_plane level line (fun j => (pos j).ne') hz)
    eq.1).mp fun u hu u0 => by
      change iteratedFDeriv ℝ 2 (Kelvin.potential s (-t)) z ![u, u] < 0
      rw [Lone.Dual.potential_neg,iteratedFDeriv_neg_apply,ContinuousMultilinearMap.neg_apply,
        neg_lt_zero]
      exact hess u (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu) u0
  have ft := neg.2
  rw [fold_neg,ht,fold_smul] at ft
  refine ⟨x,⟨fun i => ?_,?_⟩,hP,W * power s x,mul_pos Wpos Ppos,ht⟩
  · rw [lam]
    exact div_pos (wpos i) Wpos
  · rw [hP]
    exact pos_of_mul_pos_right ft (sq_nonneg _)

/-- The weights are continuous in the parameters. -/
theorem cont_weights (i : Fin 3) : Continuous fun x : ℝ × ℝ => weights x i := by
  fin_cases i
  · exact (continuous_const.sub continuous_fst).sub continuous_snd
  · exact continuous_fst
  · exact continuous_snd

/-- The point is continuous in the parameters. -/
theorem cont_point : Continuous (point s) :=
  continuous_finsetSum _ fun i _ => (cont_weights i).smul continuous_const

/-- The distance of the point from a site is continuous in the parameters. -/
theorem cont_dist (i : Fin 3) : Continuous fun x => dist (point s x) (s i) :=
  cont_point.dist continuous_const

/-- The charges of the point are continuous on a set where the power is not zero. -/
theorem cont_charge {S : Set (ℝ × ℝ)} (h : ∀ x ∈ S, power s x ≠ 0) (i : Fin 3) :
    ContinuousOn (fun x => charge s x i) S :=
  ((cont_weights i).mul ((cont_dist i).pow 3)).continuousOn.div
    (continuous_finsetSum _ fun j _ => (cont_weights j).mul ((cont_dist j).pow 2)).continuousOn
    h

/-- The region is open. -/
theorem region_open (line : ¬Collinear ℝ (Set.range s)) : IsOpen (region s) := by
  have O : IsOpen {x : ℝ × ℝ | ∀ i, 0 < weights x i} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (cont_weights i)
  have hw (i : Fin 3) : ContinuousOn (fun x => weight s (charge s x) (point s x) i)
      {x : ℝ × ℝ | ∀ i, 0 < weights x i} :=
    (cont_charge (fun _ hx => (power_pos_of_pos line hx).ne') i).div
      ((cont_dist i).pow 3).continuousOn
      fun _ hx => pow_ne_zero 3 (dist_ne_zero.mpr (away line hx i))
  have hc (i j : Fin 3) : ContinuousOn (fun x => 1 - ⟪point s x - s i, point s x - s j⟫ ^ 2 /
      (dist (point s x) (s i) ^ 2 * dist (point s x) (s j) ^ 2))
      {x : ℝ × ℝ | ∀ i, 0 < weights x i} :=
    continuousOn_const.sub ((((cont_point.sub continuous_const).inner
      (cont_point.sub continuous_const)).pow 2).continuousOn.div
        (((cont_dist i).pow 2).mul ((cont_dist j).pow 2)).continuousOn fun _ hx =>
          mul_ne_zero (pow_ne_zero 2 (dist_ne_zero.mpr (away line hx i)))
            (pow_ne_zero 2 (dist_ne_zero.mpr (away line hx j))))
  have f : ContinuousOn (fun x => fold s (charge s x) (point s x))
      {x : ℝ × ℝ | ∀ i, 0 < weights x i} :=
    (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => ((hw i).mul (hw j)).mul (hc i j))).sub
        (continuousOn_const.mul ((continuousOn_finsetSum _ fun j _ => hw j).pow 2))
  exact f.isOpen_inter_preimage O isOpen_Ioi

/-- In the region nine times the sum of the pairwise products of the weights exceeds 2. -/
private theorem bound (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ region s) :
    2 < 9 * (weights x 0 * weights x 1 + weights x 0 * weights x 2 +
      weights x 1 * weights x 2) := by
  have hP := power_pos_of_pos line hx.1
  have r (i : Fin 3) : dist (point s x) (s i) ≠ 0 := dist_ne_zero.mpr (away line hx.1 i)
  obtain ⟨u,hu⟩ : ∃ u : Fin 3 → ℝ, ∀ i, u i = weights x i / power s x := ⟨_,fun _ => rfl⟩
  have hw (i : Fin 3) : weight s (charge s x) (point s x) i = u i := by
    rw [hu,own hP.ne' (r i)]
  have diag (i : Fin 3) : u i * u i * (1 - ⟪point s x - s i, point s x - s i⟫ ^ 2 /
      (dist (point s x) (s i) ^ 2 * dist (point s x) (s i) ^ 2)) = 0 := by
    have := r i
    rw [real_inner_self_eq_norm_sq,← dist_eq_norm]
    field_simp
    ring
  have off (i j : Fin 3) : u i * u j * (1 - ⟪point s x - s i, point s x - s j⟫ ^ 2 /
      (dist (point s x) (s i) ^ 2 * dist (point s x) (s j) ^ 2)) ≤ u i * u j := by
    have nn : 0 ≤ u i * u j := by
      rw [hu,hu]
      exact mul_nonneg (div_pos (hx.1 i) hP).le (div_pos (hx.1 j) hP).le
    have q : 0 ≤ ⟪point s x - s i, point s x - s j⟫ ^ 2 /
        (dist (point s x) (s i) ^ 2 * dist (point s x) (s j) ^ 2) := by positivity
    nlinarith
  have f := hx.2
  simp only [fold,hw,Fin.sum_univ_three,diag] at f
  have key : 0 < 9 * (u 0 * u 1 + u 0 * u 2 + u 1 * u 2) - 2 * (u 0 + u 1 + u 2) ^ 2 := by
    linarith [off 0 1,off 0 2,off 1 0,off 1 2,off 2 0,off 2 1]
  have one : weights x 0 + weights x 1 + weights x 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact weights_sum x
  have e : 9 * (u 0 * u 1 + u 0 * u 2 + u 1 * u 2) - 2 * (u 0 + u 1 + u 2) ^ 2 =
      (9 * (weights x 0 * weights x 1 + weights x 0 * weights x 2 +
        weights x 1 * weights x 2) - 2 * (weights x 0 + weights x 1 + weights x 2) ^ 2) /
          power s x ^ 2 := by
    rw [hu,hu,hu]
    field_simp
  rw [e,one,div_pos_iff_of_pos_right (pow_pos hP 2)] at key
  linarith

/-- The closure of the region lies in the closed set of nonnegative weights for which nine
times the sum of the pairwise products is at least 2. -/
private theorem closure_sub (line : ¬Collinear ℝ (Set.range s)) :
    closure (region s) ⊆ {x | (∀ i, 0 ≤ weights x i) ∧ 2 ≤ 9 * (weights x 0 * weights x 1 +
      weights x 0 * weights x 2 + weights x 1 * weights x 2)} := by
  refine closure_minimal (fun x hx => ⟨fun i => (hx.1 i).le,(bound line hx).le⟩) ?_
  rw [Set.setOf_and,Set.setOf_forall]
  refine (isClosed_iInter fun i => isClosed_le continuous_const (cont_weights i)).inter
    (isClosed_le continuous_const ?_)
  exact continuous_const.mul ((((cont_weights 0).mul (cont_weights 1)).add
    ((cont_weights 0).mul (cont_weights 2))).add ((cont_weights 1).mul (cont_weights 2)))

/-- The closure of the region is compact. -/
theorem region_compact (line : ¬Collinear ℝ (Set.range s)) : IsCompact (closure (region s)) :=
  (isCompact_Icc (a := ((0 : ℝ),(0 : ℝ))) (b := ((1 : ℝ),(1 : ℝ)))).of_isClosed_subset
    isClosed_closure fun x hx => by
      obtain ⟨h,-⟩ := closure_sub line hx
      have h0 : 0 ≤ 1 - x.1 - x.2 := h 0
      have h1 : 0 ≤ x.1 := h 1
      have h2 : 0 ≤ x.2 := h 2
      exact ⟨⟨h1,h2⟩,⟨by linarith,by linarith⟩⟩

/-- The power is positive on the closure of the region. -/
theorem power_pos (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ closure (region s)) :
    0 < power s x := by
  obtain ⟨nn,two⟩ := closure_sub line hx
  have terms (i : Fin 3) : 0 ≤ weights x i * dist (point s x) (s i) ^ 2 :=
    mul_nonneg (nn i) (sq_nonneg _)
  refine lt_of_le_of_ne (sum_nonneg fun i _ => terms i) fun zero => ?_
  have z (j : Fin 3) : weights x j = 0 ∨ point s x = s j := by
    have h := (sum_eq_zero_iff_of_nonneg fun i _ => terms i).mp zero.symm j (mem_univ j)
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h))
  have pair (j k : Fin 3) (jk : j ≠ k) : weights x j * weights x k = 0 := by
    rcases z j with h | h
    · rw [h,zero_mul]
    rcases z k with h' | h'
    · rw [h',mul_zero]
    exact absurd (three_injective line (h.symm.trans h')) jk
  linarith [pair 0 1 (by decide),pair 0 2 (by decide),pair 1 2 (by decide)]

/-- For each parameter y, the potential at the point of y of the charges of the point of x is
continuous in x on the closure of the region. -/
theorem continuous (line : ¬Collinear ℝ (Set.range s)) (y : ℝ × ℝ) :
    ContinuousOn (fun x => Kelvin.potential s (charge s x) (point s y)) (closure (region s)) :=
  continuousOn_finsetSum _ fun i _ =>
    (cont_charge (fun _ hx => (power_pos line hx).ne') i).div_const _

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
