import Max.Hypotheses.PolyMax.Offplane.Twin.Form

/-! # Two negative charges with two peaks on one side of the plane

Five sites of one plane, not on one line (`Peaks.plane`,
`Peaks.not_collinear`), carry two negative charges and three positive
charges (`Peaks.signs`). The two points `Peaks.peak 1` and
`Peaks.peak (-1)` are distinct (`Peaks.peak_ne`) and both are
equilibria on one side of the plane (`Peaks.peak_side`). At each of
them the Hessian of the potential is negative on every nonzero
direction parallel to the plane (`Peaks.peak_down`) and positive on
some direction (`Peaks.peak_up`), so it is nondegenerate
(`Peaks.peak_regular`). `Peaks.two_peaks` collects these statements.

So with two negative charges among positive ones, one side of the
plane of the sites can hold two equilibria at which the Hessian is
negative on a plane of directions. With one negative charge and every
other charge positive, at sites of a plane that are not on one line,
each side holds at most one equilibrium (`Offplane.lone_side`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Twin.Peaks

open Electrostatics Finset Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- The sites of the two negative charges, then the sites of the three positive charges. -/
def sites : Fin 5 → Space :=
  ![!₂[-2,0,0], !₂[2,0,0], !₂[0,114/131,0], !₂[-3,-1,0], !₂[3,-1,0]]

/-- Two equal negative charges and three positive charges, two of them equal. -/
def charges : Fin 5 → ℝ :=
  ![-9072 * √2, -9072 * √2, 2151441 / 17161 * √26561, 1520 * √5, 1520 * √5]

/-- The two equilibria, for s equal to 1 and to -1. -/
def peak (s : ℝ) : Space := !₂[5 * s,-4,√7]

/-- The inner product in coordinates. -/
private theorem dot (x y : Space) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,mul_comm]

/-- The squared distance in coordinates. -/
private theorem span (x y : Space) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rfl

/-- The sites are orthogonal to the third coordinate direction. -/
theorem level (j : Fin 5) : ⟪EuclideanSpace.single 2 (1:ℝ), sites j⟫ = 0 := by
  fin_cases j <;> simp [sites,EuclideanSpace.inner_single_left]

/-- The five sites are in one plane. -/
theorem plane : Coplanar ℝ (Set.range sites) :=
  Planar.coplanar_of_level (v := EuclideanSpace.single 2 1) (b := 0) (by simp)
    (Set.forall_mem_range.mpr level)

/-- A point with nonzero third coordinate is not coplanar with the sites. -/
theorem not_coplanar {x : Space} (off : x 2 ≠ 0) :
    ¬Coplanar ℝ (insert x (Set.range sites)) := by
  intro h
  obtain ⟨v,hv,b,hb⟩ := Planar.normal h
  have site (j : Fin 5) : ⟪v, sites j⟫ = b :=
    hb _ (Set.mem_insert_of_mem _ (Set.mem_range_self j))
  have s₀ := site 0
  have s₁ := site 1
  have s₃ := site 3
  have sx := hb x (Set.mem_insert _ _)
  simp only [dot,sites] at s₀ s₁ s₃
  simp at s₀ s₁ s₃
  rw [dot] at sx
  have z₀ : v 0 = 0 := by linarith
  have zero : b = 0 := by linarith
  have z₁ : v 1 = 0 := by linarith
  have z₂ : v 2 = 0 := by
    rw [z₀,z₁,zero] at sx
    simpa [off] using sx
  have n := EuclideanSpace.real_norm_sq_eq v
  simp [Fin.sum_univ_three,hv,z₀,z₁,z₂] at n

/-- The five sites are not on one line. -/
theorem not_collinear : ¬Collinear ℝ (Set.range sites) := fun h =>
  not_coplanar (x := EuclideanSpace.single 2 1) (by simp) (h.coplanar_insert _)

/-- The first two charges are negative and the other three positive. -/
theorem signs : charges 0 < 0 ∧ charges 1 < 0 ∧ ∀ j, j ≠ 0 → j ≠ 1 → 0 < charges j := by
  have h₂ : (0:ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h₅ : (0:ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have h : (0:ℝ) < √26561 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_,?_,fun j n₀ n₁ => ?_⟩
  · simp only [charges,Matrix.cons_val_zero]
    linarith
  · simp only [charges,Matrix.cons_val_one,Matrix.cons_val_zero]
    linarith
  · fin_cases j
    · exact absurd rfl n₀
    · exact absurd rfl n₁
    · simp [charges]
    · simp [charges]
    · simp [charges]

/-- A multiple of a square root over the cube of another multiple of it. -/
private theorem cube {c : ℝ} (hc : 0 < c) (a : ℝ) {k : ℝ} (hk : k ≠ 0) :
    a * √c / (k * √c) ^ 3 = a / (k ^ 3 * c) := by
  have h := Real.sq_sqrt hc.le
  have r := (Real.sqrt_pos.mpr hc).ne'
  rw [div_eq_div_iff (pow_ne_zero 3 (mul_ne_zero hk r)) (mul_ne_zero (pow_ne_zero 3 hk) hc.ne')]
  linear_combination (-(a * k ^ 3 * √c)) * h

/-- A multiple of a square root over the fifth power of another multiple of it. -/
private theorem fifth {c : ℝ} (hc : 0 < c) (a : ℝ) {k : ℝ} (hk : k ≠ 0) :
    a * √c / (k * √c) ^ 5 = a / (k ^ 5 * c ^ 2) := by
  have h := Real.sq_sqrt hc.le
  have r := (Real.sqrt_pos.mpr hc).ne'
  rw [div_eq_div_iff (pow_ne_zero 5 (mul_ne_zero hk r))
    (mul_ne_zero (pow_ne_zero 5 hk) (pow_ne_zero 2 hc.ne'))]
  linear_combination (-(a * k ^ 5 * √c * (√c ^ 2 + c))) * h

/-- The distances from the two points to the sites. -/
private theorem far {s : ℝ} (hs : s = 1 ∨ s = -1) :
    dist (peak s) (sites 0) = (5 + s) * √2 ∧ dist (peak s) (sites 1) = (5 - s) * √2 ∧
      dist (peak s) (sites 2) = 6 / 131 * √26561 ∧ dist (peak s) (sites 3) = (3 + s) * √5 ∧
        dist (peak s) (sites 4) = (3 - s) * √5 := by
  have h₂ : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₅ : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h : (√26561 : ℝ) ^ 2 = 26561 := Real.sq_sqrt (by norm_num)
  have sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have lo : -1 ≤ s ∧ s ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),span]
    simp [sites,peak]
    linear_combination -(25 + 10 * s + s ^ 2) * h₂ + 23 * sq
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),span]
    simp [sites,peak]
    linear_combination -(25 - 10 * s + s ^ 2) * h₂ + 23 * sq
  · rw [← sq_eq_sq₀ dist_nonneg (by positivity),span]
    simp [sites,peak]
    linear_combination -36 / 17161 * h + 25 * sq
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),span]
    simp [sites,peak]
    linear_combination -(9 + 6 * s + s ^ 2) * h₅ + 20 * sq
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),span]
    simp [sites,peak]
    linear_combination -(9 - 6 * s + s ^ 2) * h₅ + 20 * sq

/-- The weights at the two points. -/
private theorem masses {s : ℝ} (hs : s = 1 ∨ s = -1) :
    weight sites charges (peak s) 0 = -4536 / (5 + s) ^ 3 ∧
      weight sites charges (peak s) 1 = -4536 / (5 - s) ^ 3 ∧
        weight sites charges (peak s) 2 = 393 / 8 ∧
          weight sites charges (peak s) 3 = 304 / (3 + s) ^ 3 ∧
            weight sites charges (peak s) 4 = 304 / (3 - s) ^ 3 := by
  obtain ⟨d₀,d₁,d₂,d₃,d₄⟩ := far hs
  have k₀ : 5 + s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have k₁ : 5 - s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have k₃ : 3 + s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have k₄ : 3 - s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [weight,d₀,show charges 0 = -9072 * √2 from rfl,cube (by norm_num) _ k₀]
    field_simp
    ring
  · rw [weight,d₁,show charges 1 = -9072 * √2 from rfl,cube (by norm_num) _ k₁]
    field_simp
    ring
  · rw [weight,d₂,show charges 2 = 2151441 / 17161 * √26561 from rfl,
      cube (by norm_num) _ (by norm_num)]
    norm_num
  · rw [weight,d₃,show charges 3 = 1520 * √5 from rfl,cube (by norm_num) _ k₃]
    field_simp
    ring
  · rw [weight,d₄,show charges 4 = 1520 * √5 from rfl,cube (by norm_num) _ k₄]
    field_simp
    ring

/-- The charges over the fifth powers of the distances at the two points. -/
private theorem fifths {s : ℝ} (hs : s = 1 ∨ s = -1) :
    charges 0 / dist (peak s) (sites 0) ^ 5 = -2268 / (5 + s) ^ 5 ∧
      charges 1 / dist (peak s) (sites 1) ^ 5 = -2268 / (5 - s) ^ 5 ∧
        charges 2 / dist (peak s) (sites 2) ^ 5 = 2248091 / 2549856 ∧
          charges 3 / dist (peak s) (sites 3) ^ 5 = 304 / (5 * (3 + s) ^ 5) ∧
            charges 4 / dist (peak s) (sites 4) ^ 5 = 304 / (5 * (3 - s) ^ 5) := by
  obtain ⟨d₀,d₁,d₂,d₃,d₄⟩ := far hs
  have k₀ : 5 + s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have k₁ : 5 - s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have k₃ : 3 + s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have k₄ : 3 - s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [d₀,show charges 0 = -9072 * √2 from rfl,fifth (by norm_num) _ k₀]
    field_simp
    ring
  · rw [d₁,show charges 1 = -9072 * √2 from rfl,fifth (by norm_num) _ k₁]
    field_simp
    ring
  · rw [d₂,show charges 2 = 2151441 / 17161 * √26561 from rfl,
      fifth (by norm_num) _ (by norm_num)]
    norm_num
  · rw [d₃,show charges 3 = 1520 * √5 from rfl,fifth (by norm_num) _ k₃]
    field_simp
    ring
  · rw [d₄,show charges 4 = 1520 * √5 from rfl,fifth (by norm_num) _ k₄]
    field_simp
    ring

/-- The height of the two points above the plane of the sites. -/
private theorem height (s : ℝ) : ⟪EuclideanSpace.single 2 (1:ℝ), peak s⟫ = √7 := by
  simp [peak,EuclideanSpace.inner_single_left]

/-- Both points are equilibria on one side of the plane of the sites. -/
theorem peak_side {s : ℝ} (hs : s = 1 ∨ s = -1) :
    peak s ∈ side sites charges (EuclideanSpace.single 2 1) 0 1 := by
  have pos : (0:ℝ) < √7 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨m₀,m₁,m₂,m₃,m₄⟩ := masses hs
  have rel : weight sites charges (peak s) ∈ relations sites := by
    refine ⟨?_,?_⟩ <;> simp only [Fin.sum_univ_five,m₀,m₁,m₂,m₃,m₄]
    · rcases hs with rfl | rfl <;> norm_num
    · ext k
      rcases hs with rfl | rfl <;> fin_cases k <;> simp [sites] <;> norm_num
  refine ⟨(equilibrium_iff level (by rw [height]; exact pos.ne')).mpr rel,?_⟩
  rw [height]
  linarith

/-- The two points are distinct. -/
theorem peak_ne : peak 1 ≠ peak (-1) := fun e => by
  have h := congrArg (fun x : Space => x 0) e
  simp [peak] at h
  linarith

/-- At both points the Hessian of the potential is negative on every nonzero direction
parallel to the plane of the sites. -/
theorem peak_down {s : ℝ} (hs : s = 1 ∨ s = -1) {a : Space} (ne : a ≠ 0)
    (flat : ⟪EuclideanSpace.single 2 (1:ℝ), a⟫ = 0) :
    iteratedFDeriv ℝ 2 (potential charges sites) (peak s) ![a, a] < 0 := by
  have hx := peak_side hs
  have away := (mem_iff.mp hx.1).1
  have mass := ((equilibrium_iff level (side_off hx)).mp hx.1).1
  obtain ⟨c₀,c₁,c₂,c₃,c₄⟩ := fifths hs
  have a₂ : a 2 = 0 := by simpa [EuclideanSpace.inner_single_left] using flat
  have some : 0 < a 0 ^ 2 + a 1 ^ 2 := by
    by_contra h
    have z₀ : a 0 = 0 := by
      refine (pow_eq_zero_iff two_ne_zero).mp ?_
      nlinarith [sq_nonneg (a 0),sq_nonneg (a 1)]
    have z₁ : a 1 = 0 := by
      refine (pow_eq_zero_iff two_ne_zero).mp ?_
      nlinarith [sq_nonneg (a 0),sq_nonneg (a 1)]
    refine ne ?_
    ext i
    fin_cases i <;> simp [z₀,z₁,a₂]
  rw [hessian_self away,mass,zero_mul,sub_zero,Fin.sum_univ_five,c₀,c₁,c₂,c₃,c₄]
  simp only [dot,PiLp.sub_apply,a₂,mul_zero,add_zero]
  rcases hs with rfl | rfl
  · simp [sites,peak]
    nlinarith [sq_nonneg (a 0 - 3 / 5 * a 1),some]
  · simp [sites,peak]
    nlinarith [sq_nonneg (a 0 + 3 / 5 * a 1),some]

/-- At both points the Hessian of the potential is positive on some direction. -/
theorem peak_up {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ z : Space, 0 < iteratedFDeriv ℝ 2 (potential charges sites) (peak s) ![z, z] := by
  have off : ¬Coplanar ℝ (insert (peak s) (Set.range sites)) :=
    not_coplanar (by simp [peak])
  obtain ⟨z,-,-,up⟩ := twin_up (k := 0) (l := 1) signs.2.2 (side_light level (peak_side hs))
    (Or.inr off)
  exact ⟨z,up⟩

/-- Both points are nondegenerate. -/
theorem peak_regular {s : ℝ} (hs : s = 1 ∨ s = -1) :
    HasNondegenerateHessianAt (potential charges sites) (peak s) := by
  obtain ⟨z,up⟩ := peak_up hs
  exact regular (mem_iff.mp (peak_side hs).1).1 (fun a ne flat => peak_down hs ne flat) up

/-- Five coplanar sites, not on one line, with two negative and three positive charges and
two distinct equilibria on one side of the plane of the sites, at each of which the Hessian
of the potential is nondegenerate, negative on every nonzero direction parallel to the plane
and positive on some direction. -/
theorem two_peaks :
    Coplanar ℝ (Set.range sites) ∧ ¬Collinear ℝ (Set.range sites) ∧
      (charges 0 < 0 ∧ charges 1 < 0 ∧ ∀ j, j ≠ 0 → j ≠ 1 → 0 < charges j) ∧
        peak 1 ≠ peak (-1) ∧ ∀ s : ℝ, s = 1 ∨ s = -1 →
          peak s ∈ side sites charges (EuclideanSpace.single 2 1) 0 1 ∧
            HasNondegenerateHessianAt (potential charges sites) (peak s) ∧
              (∀ a : Space, a ≠ 0 → ⟪EuclideanSpace.single 2 (1:ℝ), a⟫ = 0 →
                iteratedFDeriv ℝ 2 (potential charges sites) (peak s) ![a, a] < 0) ∧
                ∃ z : Space, 0 < iteratedFDeriv ℝ 2 (potential charges sites) (peak s) ![z, z] :=
  ⟨plane,not_collinear,signs,peak_ne,fun _ hs =>
    ⟨peak_side hs,peak_regular hs,fun _ ne flat => peak_down hs ne flat,peak_up hs⟩⟩

end
end Max.Hypotheses.PolyMax.Offplane.Twin.Peaks
