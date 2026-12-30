import Max.Hypotheses.PolyMax.Offplane.Field

/-! # Five coplanar sites with a curve of equilibria

Two pairs of sites on perpendicular lines through a fifth site are
inverse in the unit sphere about it. The outer sites carry charge 1, the
inner sites the image charge -1/2 and the fifth site the charge 3/4. A
point of that sphere off the plane of the sites is an equilibrium when
the inverse cubes of its distances to the two outer sites add up to 1/4.
This gives infinitely many equilibria off the plane. The sites have two
collinear triples and are not all on one circle or on one line. So the
hypothesis of `Offplane.five_bound` that no three sites are on one line
cannot be weakened to the sites not all being on one line.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Sharp

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Two pairs of sites inverse in the unit sphere about the fifth site. -/
def sites : Fin 5 → Space := ![!₂[2,0,0], !₂[1/2,0,0], !₂[0,2,0], !₂[0,1/2,0], 0]

/-- Image charges on each pair and a charge at the center. -/
def charges : Fin 5 → ℝ := ![1, -1/2, 1, -1/2, 3/4]

/-- Every charge is nonzero. -/
theorem charges_ne (j : Fin 5) : charges j ≠ 0 := by
  fin_cases j <;> simp [charges]

/-- Each inverse pair is on one line with the fifth site. -/
theorem triples : Collinear ℝ {sites 0, sites 1, sites 4} ∧
    Collinear ℝ {sites 2, sites 3, sites 4} := by
  constructor
  · refine (collinear_iff_of_mem (p₀ := sites 4) (by simp)).mpr ⟨sites 0,fun q hq => ?_⟩
    rcases hq with rfl | rfl | rfl
    · exact ⟨1,by simp [sites]⟩
    · exact ⟨1/4,by ext k; fin_cases k <;> simp [sites]; norm_num⟩
    · exact ⟨0,by simp [sites]⟩
  · refine (collinear_iff_of_mem (p₀ := sites 4) (by simp)).mpr ⟨sites 2,fun q hq => ?_⟩
    rcases hq with rfl | rfl | rfl
    · exact ⟨1,by simp [sites]⟩
    · exact ⟨1/4,by ext k; fin_cases k <;> simp [sites]; norm_num⟩
    · exact ⟨0,by simp [sites]⟩

/-- The sites are orthogonal to the third coordinate direction. -/
private theorem level (j : Fin 5) : ⟪EuclideanSpace.single 2 (1:ℝ), sites j⟫ = 0 := by
  fin_cases j <;> simp [sites,EuclideanSpace.inner_single_left]

/-- The five sites are in one plane. -/
theorem plane : Coplanar ℝ (Set.range sites) :=
  Planar.coplanar_of_level (v := EuclideanSpace.single 2 1) (b := 0) (by simp)
    (Set.forall_mem_range.mpr level)

/-- The inner product in coordinates. -/
private theorem dot (x y : Space) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,mul_comm]

/-- A point with nonzero third coordinate is not coplanar with the sites. -/
private theorem not_coplanar {x : Space} (off : x 2 ≠ 0) :
    ¬Coplanar ℝ (insert x (Set.range sites)) := by
  intro h
  obtain ⟨v,hv,b,hb⟩ := Planar.normal h
  have site (j : Fin 5) : ⟪v, sites j⟫ = b :=
    hb _ (Set.mem_insert_of_mem _ (Set.mem_range_self j))
  have zero : b = 0 := by simpa [sites] using (site 4).symm
  have z₀ : v 0 = 0 := by simpa [dot,sites,zero] using site 0
  have z₁ : v 1 = 0 := by simpa [dot,sites,zero] using site 2
  have z₂ : v 2 = 0 := by simpa [dot,zero,z₀,z₁,off] using hb x (Set.mem_insert _ _)
  have n := EuclideanSpace.real_norm_sq_eq v
  simp [Fin.sum_univ_three,hv,z₀,z₁,z₂] at n

/-- The five sites are not on one line. -/
theorem not_collinear : ¬Collinear ℝ (Set.range sites) := fun h =>
  not_coplanar (x := EuclideanSpace.single 2 1) (by simp) (h.coplanar_insert _)

/-- The squared distance in coordinates. -/
private theorem gap (x y : Space) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rfl

/-- The five sites are not on one circle. -/
theorem not_concyclic : ¬EuclideanGeometry.Concyclic (Set.range sites) := by
  rintro ⟨⟨c,R,h⟩,-⟩
  have e (j : Fin 5) : dist (sites j) c ^ 2 = R ^ 2 := by rw [h _ (Set.mem_range_self j)]
  have h₀ := e 0
  have h₁ := e 1
  have h₄ := e 4
  rw [gap] at h₀ h₁ h₄
  simp [sites] at h₀ h₁ h₄
  linarith

/-- The weight at a point of the unit sphere of the unit charge at an outer
site, in terms of the coordinate of the point along that site. -/
private def outer (u : ℝ) : ℝ := 1 / √(5 - 4 * u) ^ 3

/-- The outer weight at `u` is at most the inverse cube of any positive number
whose square is at most `5 - 4 * u`. -/
private theorem outer_le {u c : ℝ} (hc : 0 < c) (h : c ^ 2 ≤ 5 - 4 * u) : outer u ≤ 1 / c ^ 3 :=
  one_div_le_one_div_of_le (pow_pos hc 3) (pow_le_pow_left₀ hc.le (Real.le_sqrt_of_sq_le h) 3)

/-- When `5 - 4 * u` is positive, the outer weight at `u` is at least the
inverse cube of any nonnegative number whose square is at least `5 - 4 * u`. -/
private theorem le_outer {u c : ℝ} (pos : 0 < 5 - 4 * u) (hc : 0 ≤ c) (h : 5 - 4 * u ≤ c ^ 2) :
    1 / c ^ 3 ≤ outer u :=
  one_div_le_one_div_of_le (pow_pos (Real.sqrt_pos.mpr pos) 3)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_left hc).mpr h) 3)

/-- For every `a` in `[0, 1/4]` some `b` in `[1/4, 1/2]` has `outer a + outer b = 1/4`. -/
private theorem balance {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/4)) :
    ∃ b ∈ Set.Icc (1/4 : ℝ) (1/2), outer a + outer b = 1/4 := by
  have cont : ContinuousOn outer (Set.Icc (1/4) (1/2)) :=
    continuousOn_const.div (by fun_prop) fun u hu =>
      (pow_pos (Real.sqrt_pos.mpr (by linarith [hu.2])) 3).ne'
  have h₁ : outer a ≤ 1 / 2 ^ 3 := outer_le two_pos (by linarith [ha.2])
  have h₂ : outer (1/4) ≤ 1 / 2 ^ 3 := outer_le two_pos (by norm_num)
  have h₃ : 1 / (9/4) ^ 3 ≤ outer a :=
    le_outer (by linarith [ha.2]) (by norm_num) (by linarith [ha.1])
  have h₄ : 1 / (7/4) ^ 3 ≤ outer (1/2) := le_outer (by norm_num) (by norm_num) (by norm_num)
  have mem : 1/4 - outer a ∈ Set.Icc (outer (1/4)) (outer (1/2)) := ⟨by linarith,by linarith⟩
  obtain ⟨b,hb,eq⟩ := intermediate_value_Icc (by norm_num) cont mem
  exact ⟨b,hb,eq_sub_iff_add_eq'.mp eq⟩

/-- A point `x` of the unit sphere with nonzero third coordinate and
`outer (x 0) + outer (x 1) = 1/4` is an equilibrium off the plane of the sites. -/
private theorem curve {x : Space} (unit : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (off : x 2 ≠ 0)
    (h : outer (x 0) + outer (x 1) = 1/4) : x ∈ outside sites charges := by
  have d₀ : dist x (sites 0) ^ 2 = 5 - 4 * x 0 := by
    rw [gap]; simp [sites]; linear_combination unit
  have d₁ : dist x (sites 1) = dist x (sites 0) / 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity),div_pow,d₀,gap]
    simp [sites]; linear_combination unit
  have d₂ : dist x (sites 2) ^ 2 = 5 - 4 * x 1 := by
    rw [gap]; simp [sites]; linear_combination unit
  have d₃ : dist x (sites 3) = dist x (sites 2) / 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity),div_pow,d₂,gap]
    simp [sites]; linear_combination unit
  have d₄ : dist x (sites 4) = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one,gap]; simpa [sites] using unit
  rw [outer,outer,← d₀,← d₂,Real.sqrt_sq dist_nonneg,Real.sqrt_sq dist_nonneg] at h
  have rel : weight sites charges x ∈ relations sites := by
    refine ⟨?_,?_⟩ <;> simp only [Fin.sum_univ_five,weight,d₁,d₃,d₄]
    · simp [charges]
      linear_combination (-3) * h
    · ext k
      fin_cases k <;> simp [sites,charges] <;> ring
  have up : ⟪EuclideanSpace.single 2 (1:ℝ), x⟫ ≠ 0 := by
    simpa [EuclideanSpace.inner_single_left] using off
  exact ⟨(equilibrium_iff level up).mpr rel,not_coplanar off⟩

/-- These five charges have infinitely many equilibria off the plane of their sites. -/
theorem infinite : (outside sites charges).Infinite := by
  refine .of_image (β := ℝ) (fun x => x 0)
    ((Set.Icc_infinite (by norm_num : (0:ℝ) < 1/4)).mono fun a ha => ?_)
  obtain ⟨b,hb,eq⟩ := balance ha
  have pos : 0 < 1 - a ^ 2 - b ^ 2 := by nlinarith [ha.1,ha.2,hb.1,hb.2]
  have unit : a ^ 2 + b ^ 2 + √(1 - a ^ 2 - b ^ 2) ^ 2 = 1 := by rw [Real.sq_sqrt pos.le]; ring
  exact ⟨!₂[a,b,√(1 - a ^ 2 - b ^ 2)],curve unit (Real.sqrt_pos.mpr pos).ne' eq,rfl⟩

end
end Max.Hypotheses.PolyMax.Offplane.Sharp
