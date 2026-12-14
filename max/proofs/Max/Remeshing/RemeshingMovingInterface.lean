import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Physical projection gaps at a moving Whitney interface

All errors are squared physical L² norms in a fixed frame with unit material.
A homogeneous mass-orthogonal transfer loses half its squared error in energy.

For planar edge elements, `Square.no_quadratic_gap` excludes a Lipschitz family
of full projectors on a regular four-triangle square with a moving vertical
jump interface and its adjacent diagonals. `accumulated_sweep` charges motion
where the incoming field has a certified jump. General planar cycle transport
remains open here.

For top forms on the unit interval, `Ordered.Route.closed_cell_return` bounds
a fixed positive-width cell reading on any closed route of partitions, directly
from the rectangular overlap matrices. The proof uses spatial order.
-/

namespace Max.RemeshingMovingInterface
open scoped BigOperators Interval

/-! ## A local obstruction for all lowest-order planar Whitney edge fields -/

/-- On a planar simplex every lowest-order Whitney one-form has this vector proxy.
Coordinates are orthonormal, oriented so x is normal to the old edge. -/
structure Whitney where
  ax : ℝ
  ay : ℝ
  spin : ℝ

def Whitney.normal (w : Whitney) (y : ℝ) := w.ax-w.spin*y
def Whitney.tangent (w : Whitney) (x : ℝ) := w.ay+w.spin*x

def normalCost (s t : Whitney) (y : ℝ) := (s.normal y-t.normal y)^2

/-- The determinant formula for every oriented barycentric Whitney atom
λ∇μ-μ∇λ gives precisely the polynomial proxy used in the fiber lower bound. -/
theorem oriented_atom (l₀ l₁ l₂ m₀ m₁ m₂ x y : ℝ) :
    let w : Whitney := ⟨l₀*m₁-m₀*l₁,l₀*m₂-m₀*l₂,l₁*m₂-m₁*l₂⟩
    (l₀+l₁*x+l₂*y)*m₁-(m₀+m₁*x+m₂*y)*l₁ = w.normal y ∧
    (l₀+l₁*x+l₂*y)*m₂-(m₀+m₁*x+m₂*y)*l₂ = w.tangent x := by
  constructor <;> dsimp [Whitney.normal,Whitney.tangent] <;> ring

/-- The normal component of the target is one number on an entire normal fiber.
Both anchored source and swept source must be compared to that same number. -/
theorem fiber_variance {u v l r z : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    u*(l-z)^2+v*(r-z)^2 =
      u*v/(u+v)*(l-r)^2 + (u+v)*(z-(u*l+v*r)/(u+v))^2 := by
  have h : u+v ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

private theorem affine_square (A B lo hi : ℝ) :
    (∫ y in lo..hi, (A+B*y)^2) =
      (hi-lo)*(A+B*((lo+hi)/2))^2 + (hi-lo)^3/12*B^2 := by
  have hfun : (fun y : ℝ => (A+B*y)^2) =
      fun y => A^2+(2*A*B)*y+B^2*y^2 := by funext y; ring
  rw [hfun,intervalIntegral.integral_add,intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_id,integral_pow]
    simp only [smul_eq_mul,Nat.cast_ofNat]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- A planar anchor of width u on one side and swept width v on the other in a
single target simplex. The affine old normal jump has separate midpoint and slope
contributions. Its zero at one tangential location cannot remove the slope term. -/
theorem anchored_normal_gap (L R T : Whitney) {u v lo hi : ℝ} (hu : 0 < u)
    (hv : 0 ≤ v) (hI : lo ≤ hi) :
    u*v/(u+v)*((hi-lo)*(L.normal ((lo+hi)/2)-R.normal ((lo+hi)/2))^2 +
      (hi-lo)^3/12*(R.spin-L.spin)^2) ≤
      ∫ y in lo..hi, u*normalCost L T y + v*normalCost R T y := by
  have he (y : ℝ) : L.normal y-R.normal y = (L.ax-R.ax)+(R.spin-L.spin)*y := by
    unfold Whitney.normal; ring
  have hm (y : ℝ) : u*v/(u+v)*((L.ax-R.ax)+(R.spin-L.spin)*y)^2 ≤
      u*normalCost L T y+v*normalCost R T y := by
    unfold normalCost
    rw [fiber_variance hu hv,← he]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))
  have proof := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hI
    (f:=fun y => u*v/(u+v)*((L.ax-R.ax)+(R.spin-L.spin)*y)^2)
    (g:=fun y => u*normalCost L T y+v*normalCost R T y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold normalCost Whitney.normal; fun_prop) _ _) (fun y _ => hm y)
  rw [intervalIntegral.integral_const_mul,affine_square,← he] at proof
  exact proof

/-- Across distinct transfer events, a persistent integrated normal-jump floor β
charges swept width linearly. Each event must supply an anchor in one target
simplex, the jump of the *actual incoming field*, and its own physical error debit. -/
theorem accumulated_sweep {I : Type*} [Fintype I] (L R T : I → Whitney)
    (u v lo hi debit : I → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hu : ∀ i,0 < u i) (hv : ∀ i,0 ≤ v i) (anchor : ∀ i,v i ≤ u i) (band : ∀ i,lo i ≤ hi i)
    (jump : ∀ i, β ≤ (hi i-lo i)*((L i).normal ((lo i+hi i)/2)-(R i).normal ((lo i+hi i)/2))^2+
      (hi i-lo i)^3/12*((R i).spin-(L i).spin)^2)
    (charged : ∀ i, (∫ y in lo i..hi i, u i*normalCost (L i) (T i) y+
      v i*normalCost (R i) (T i) y) ≤ debit i) :
    β/2*(∑ i,v i) ≤ ∑ i,debit i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hfrac : v i/2 ≤ u i*v i/(u i+v i) := by
    apply (le_div_iff₀ (by linarith [hu i,hv i])).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (anchor i) (hv i)]
  have bound := mul_le_mul hfrac (jump i) hβ (div_nonneg (mul_nonneg (hu i).le (hv i)) (by linarith [hu i,hv i]))
  have localGap := anchored_normal_gap (L i) (R i) (T i) (hu i) (hv i) (band i)
  calc
    β/2*v i = v i/2*β := by ring
    _ ≤ _ := bound.trans (localGap.trans (charged i))

/-- Squared vector error bounds the tested normal component on each side; tangential
terms and additional target degrees of freedom cannot cancel it. -/
theorem vector_fiber_gap (L R T : Whitney) (a y : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    u*v/(u+v)*(L.normal y-R.normal y)^2 ≤
      (∫ x in (a-u)..a, normalCost L T y+(L.tangent x-T.tangent x)^2) +
      (∫ x in a..(a+v), normalCost R T y+(R.tangent x-T.tangent x)^2) := by
  have hs (W : Whitney) {b c : ℝ} (hle : b ≤ c) : (c-b)*normalCost W T y ≤
      ∫ x in b..c, normalCost W T y+(W.tangent x-T.tangent x)^2 := by
    have h := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hle
      (f:=fun _ => normalCost W T y) (g:=fun x => normalCost W T y+(W.tangent x-T.tangent x)^2)
      (continuous_const.intervalIntegrable _ _) (Continuous.intervalIntegrable
        (by unfold Whitney.tangent; fun_prop) _ _) (fun x _ => le_add_of_nonneg_right (sq_nonneg _))
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  have h := add_le_add (hs L (show a-u ≤ a by linarith)) (hs R (show a ≤ a+v by linarith))
  rw [show a-(a-u)=u by ring,show a+v-a=v by ring] at h
  apply le_trans _ h
  unfold normalCost
  rw [fiber_variance hu hv]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))

/-- For a conforming Whitney field, vanishing normal jump at two distinct edge points
and tangential continuity give equality of the *entire* two local polynomial pieces. -/
theorem zero_jump_rigidity (L R : Whitney) {a lo hi : ℝ} (hne : lo ≠ hi)
    (tangential : L.tangent a=R.tangent a) (hlo : L.normal lo=R.normal lo)
    (hhi : L.normal hi=R.normal hi) : L=R := by
  unfold Whitney.normal at hlo hhi
  unfold Whitney.tangent at tangential
  have hc : (L.spin-R.spin)*(lo-hi)=0 := by linarith only [hlo,hhi]
  have he := (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hne)
  have hspin := sub_eq_zero.mp he
  rw [hspin] at hlo tangential
  cases L; cases R; congr <;> simp_all

/-- For a square split into rectangles at x=a or x=a+δ, triangulate each rectangle by
its rising diagonal. For the stated band, the old left/right pieces are each single
simplices and the complete two-sided comparison lies in one new left-lower simplex.
These inequalities are the actual half-plane tests for those triangles. -/
theorem square_anchor_geometry {a δ x y : ℝ} (ha : 3/8 ≤ a) (hb : a ≤ 5/8)
    (_hd : 0 ≤ δ) (hD : δ ≤ 1/32) (hy : 1/8 ≤ y) (hY : y ≤ 1/4)
    (hx : a-1/8 ≤ x) (hX : x ≤ a+δ) :
    0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
    (a+δ)*y ≤ x ∧ a*y ≤ x ∧ x ≤ a+(1-a)*y := by
  have h₁ := mul_le_mul (show a+δ ≤ 3/4 by linarith) hY (by linarith) (by norm_num)
  have h₂ := mul_le_mul hb hY (by linarith) (by norm_num)
  have h₃ := mul_le_mul (show 3/8 ≤ 1-a by linarith) hy (by norm_num) (by linarith)
  constructor <;> [linarith; skip]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

namespace Square

noncomputable section

/-- Moments of the thin overlay in the left target rectangle, with u=δ/b.
On the rising diagonal t=x/b, the lower simplex has barycentrics (1-t,t-y,y)
and the upper simplex (1-y,t,y-t). Integrating in y gives exactly three weights. -/
def wA (δ u : ℝ) := δ*u*(3-2*u)/6
def wB (δ u : ℝ) := δ*(3-3*u+u^2)/6
def wC (δ u : ℝ) := δ*u^2/6

theorem fiber_barycentric_moments (t : ℝ) :
    (∫ _ in (0:ℝ)..t, 1-t) = (1-t)*t ∧
    (∫ y in (0:ℝ)..t, t-y) = t^2/2 ∧ (∫ y in (0:ℝ)..t, y) = t^2/2 ∧
    (∫ y in t..1, 1-y) = (1-t)^2/2 ∧ (∫ _ in t..1, t) = (1-t)*t ∧
    (∫ y in t..1, y-t) = (1-t)^2/2 := by
  have hc (a b c : ℝ) : (∫ y in a..b, c-y) = (b-a)*c-(b^2-a^2)/2 := by
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const,integral_id,smul_eq_mul]
    all_goals apply Continuous.intervalIntegrable; fun_prop
  have hd (a b c : ℝ) : (∫ y in a..b, y-c) = (b^2-a^2)/2-(b-a)*c := by
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const,integral_id,smul_eq_mul]
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [hc,hc,hd,intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id]
  simp only [smul_eq_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | ring

/-- Substitute x=b-δs on the actual strip. These are physical overlay integrals,
not collocation data. -/
theorem strip_barycentric_moments (δ u : ℝ) :
    δ*(∫ s in (0:ℝ)..1, u*s*(1-u*s)) = wA δ u ∧
    δ/2*(∫ s in (0:ℝ)..1, (1+(-u)*s)^2) = wB δ u ∧
    δ/2*(∫ s in (0:ℝ)..1, (0+u*s)^2) = wC δ u := by
  rw [affine_square,affine_square]
  have hfun : (fun s : ℝ => u*s*(1-u*s)) = fun s => u*s-u^2*s^2 := by funext s; ring
  rw [hfun,intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,integral_pow]
    dsimp [wA,wB,wC]
    exact ⟨by ring,by ring,by ring⟩
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The actual two triangular portions of the swept strip, using x=b-δs and t=x/b. -/
def stripLoad (δ u : ℝ) (l h : Fin 3 → ℝ) :=
  δ*(∫ s in (0:ℝ)..1,
    let t := 1-u*s
    (∫ y in (0:ℝ)..t, (1-t)*l 0+(t-y)*l 1+y*l 2)+
    (∫ y in t..1, (1-y)*h 0+t*h 1+(y-t)*h 2))

private theorem linear_three (a b : ℝ) (f g h : ℝ → ℝ) (x y z : ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    (∫ t in a..b,f t*x+g t*y+h t*z) =
      (∫ t in a..b,f t)*x+(∫ t in a..b,g t)*y+(∫ t in a..b,h t)*z := by
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add]
  · simp [intervalIntegral.integral_mul_const]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem strip_load_integral (δ u : ℝ) (l h : Fin 3 → ℝ) :
    stripLoad δ u l h = wA δ u*(l 0+h 1)+wB δ u*(l 1+l 2)+wC δ u*(h 0+h 2) := by
  have fiber (t : ℝ) :
      (∫ y in (0:ℝ)..t, (1-t)*l 0+(t-y)*l 1+y*l 2)+
      (∫ y in t..1, (1-y)*h 0+t*h 1+(y-t)*h 2) =
      (1-t)*t*(l 0+h 1)+t^2*((l 1+l 2)/2)+(1-t)^2*((h 0+h 2)/2) := by
    rw [linear_three 0 t (fun _ => 1-t) (fun y => t-y) (fun y => y) (l 0) (l 1) (l 2)
      (by fun_prop) (by fun_prop) (by fun_prop)]
    rw [linear_three t 1 (fun y => 1-y) (fun _ => t) (fun y => y-t) (h 0) (h 1) (h 2)
      (by fun_prop) (by fun_prop) (by fun_prop)]
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := fiber_barycentric_moments t
    rw [ha,hb,hc,hd,he,hf]
    ring
  unfold stripLoad
  simp_rw [fiber]
  have simp1 (s : ℝ) : 1-(1-u*s)=u*s := by ring
  have simp2 (s : ℝ) : 1-u*s=1+ -u*s := by ring
  simp_rw [simp1]
  rw [linear_three 0 1 (fun s => u*s*(1-u*s)) (fun s => (1-u*s)^2) (fun s => (u*s)^2)
    (l 0+h 1) ((l 1+l 2)/2) ((h 0+h 2)/2) (by fun_prop) (by fun_prop) (by fun_prop)]
  obtain ⟨ha,hb,hc⟩ := strip_barycentric_moments δ u
  simp only [zero_add,←simp2] at hb hc
  calc
    _ = (δ*(∫ s in (0:ℝ)..1,u*s*(1-u*s)))*(l 0+h 1)+
        (δ/2*(∫ s in (0:ℝ)..1,(1-u*s)^2))*(l 1+l 2)+
        (δ/2*(∫ s in (0:ℝ)..1,(u*s)^2))*(h 0+h 2) := by ring
    _ = _ := by rw [ha,hb,hc]

def weights (δ u : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![wA δ u,wB δ u,wB δ u],![wC δ u,wA δ u,wC δ u],0,0]

theorem weights_prob {δ u : ℝ} (hd : 0 ≤ δ) (hu : 0 ≤ u) (hU : u ≤ 1) :
    (∀ i j, 0 ≤ weights δ u i j) ∧ ∑ i,∑ j,weights δ u i j = δ := by
  have hA : 0 ≤ wA δ u := by unfold wA; exact div_nonneg (mul_nonneg (mul_nonneg hd hu) (by linarith)) (by norm_num)
  have hB : 0 ≤ wB δ u := by unfold wB; exact div_nonneg (mul_nonneg hd (by nlinarith [sq_nonneg u])) (by norm_num)
  have hC : 0 ≤ wC δ u := by unfold wC; positivity
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> simp [weights,hA,hB,hC]
  · simp [weights,Fin.sum_univ_succ,wA,wB,wC]; ring

/-- Exact affine mass on a triangle of physical area a, from the three Cartesian
vertex samples. The two components may vary independently at every vertex. -/
def triangleMass (a : ℝ) (x y : Fin 3 → ℝ) :=
  a/12*((∑ j,x j)^2+∑ j,x j^2+(∑ j,y j)^2+∑ j,y j^2)

/-- Pull back each physical triangle to 0≤y≤t≤1 by an affine chart. These are the
actual integrals for *real* vertex values, including arbitrary independently chosen
broken P1 data. Physical area A gives chart Jacobian 2A. -/
def referenceEnergy (z : Fin 3 → ℝ) :=
  ∫ t in (0:ℝ)..1, ∫ y in (0:ℝ)..t, ((1-t)*z 0+(t-y)*z 1+y*z 2)^2

theorem reference_energy (z : Fin 3 → ℝ) :
    referenceEnergy z = ((∑ i,z i)^2+∑ i,(z i)^2)/24 := by
  let a := z 0
  let c := (z 1+z 2)/2-z 0
  let d := z 2-z 1
  have inner (t : ℝ) : (∫ y in (0:ℝ)..t, ((1-t)*z 0+(t-y)*z 1+y*z 2)^2) =
      a^2*t+(2*a*c)*t^2+(c^2+d^2/12)*t^3 := by
    have hi : (fun y : ℝ => ((1-t)*z 0+(t-y)*z 1+y*z 2)^2) =
      fun y => ((1-t)*z 0+t*z 1 + d*y)^2 := by funext y; dsimp [d]; ring
    rw [hi,affine_square]
    dsimp [a,c,d]; ring
  unfold referenceEnergy
  simp_rw [inner]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul (a^2),integral_id]
    simp only [intervalIntegral.integral_const_mul,integral_pow]
    simp [a,c,d,Fin.sum_univ_succ]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem triangle_mass_integral (A : ℝ) (x y : Fin 3 → ℝ) :
    triangleMass A x y = 2*A*(referenceEnergy x+referenceEnergy y) := by
  rw [reference_energy,reference_energy]
  unfold triangleMass
  ring

/-- Every triangle is right, with legs 1 and w. Its physical diameter is the
hypotenuse d, and its inradius is twice area divided by perimeter. This bound
applies to both rectangle widths throughout the chosen moving-square family. -/
theorem shape_regular {w : ℝ} (hw : 1/4 ≤ w) (hW : w ≤ 3/4) :
    let d := Real.sqrt (1+w^2)
    d ≤ 15*(w/(1+w+d)) := by
  let d := Real.sqrt (1+w^2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hmax : d ≤ 5/4 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith only [mul_self_le_mul_self (show 0 ≤ w by linarith) hW]
  have hpos : 0 < 1+w+d := by linarith
  have hr : (1/12:ℝ) ≤ w/(1+w+d) := (le_div_iff₀ hpos).mpr (by linarith)
  change d ≤ 15*(w/(1+w+d))
  linarith

/-- Four triangles, lower and upper in each rectangle. -/
def area (b : ℝ) (i : Fin 4) := if i.val < 2 then b/2 else (1-b)/2

/-- The old field is (1,0) to the left of x=a, zero to the right. Subtract the
corresponding conforming comparison at b. For any target correction with vertex
samples x,y this is δ + its two cross terms + its full squared affine mass. -/
def error (b δ : ℝ) (x y : Fin 4 → Fin 3 → ℝ) :=
  δ + 2*(∑ i,∑ j,weights δ (δ/b) i j*x i j) + ∑ i,triangleMass (area b i) (x i) (y i)

/-- Physical integral form of the assembled squared error: swept area, the actual
thin-strip load, and the four complete triangle energies with their Jacobians. -/
theorem error_integral (b δ : ℝ) (x y : Fin 4 → Fin 3 → ℝ) :
    error b δ x y = δ+2*stripLoad δ (δ/b) (x 0) (x 1)+
      ∑ i,2*area b i*(referenceEnergy (x i)+referenceEnergy (y i)) := by
  unfold error
  simp_rw [triangle_mass_integral,strip_load_integral]
  congr 1
  simp [weights,Fin.sum_univ_succ]
  ring

/-- Uniform bound for the full broken affine target, hence for *every* conforming
Whitney competitor, with no constraint selecting one line. Areas at least 1/8 give
squared error δ-O(δ²). The admissible comparison has squared error exactly δ. -/
theorem full_target_sandwich {b δ : ℝ} (hb : 1/4 ≤ b) (hB : b ≤ 3/4)
    (hd : 0 ≤ δ) (hD : δ ≤ b) (x y : Fin 4 → Fin 3 → ℝ) :
    δ-96*δ^2 ≤ error b δ x y ∧ error b δ 0 0 = δ := by
  let w := weights δ (δ/b)
  have hpos : 0 < b := by linarith
  obtain ⟨hw,ht⟩ := weights_prob hd (div_nonneg hd hpos.le) ((div_le_one hpos).2 hD)
  have hrow (i : Fin 4) : 0 ≤ ∑ j,w i j := Finset.sum_nonneg fun j _ => hw i j
  have hwδ (i : Fin 4) (j : Fin 3) : w i j ≤ δ := by
    have h1 := Finset.single_le_sum (f:=fun k => w i k) (fun k _ => hw i k) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f:=fun k => ∑ l,w k l) (fun k _ => hrow k) (Finset.mem_univ i)
    exact (h1.trans h2).trans_eq ht
  have hw2 : ∑ i,∑ j,w i j^2 ≤ δ^2 := by
    calc
      _ ≤ ∑ i,∑ j,w i j*δ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_left (hwδ i j) (hw i j)
      _ = _ := by simp_rw [←Finset.sum_mul]; rw [ht]; ring
  have hm (i : Fin 4) : (∑ j,x i j^2)/96 ≤ triangleMass (area b i) (x i) (y i) := by
    have ha : 1/8 ≤ area b i := by unfold area; split <;> linarith
    have hx := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Fin 3) _ => sq_nonneg (x i j))
    have hy := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Fin 3) _ => sq_nonneg (y i j))
    let v := (∑ j,x i j)^2+∑ j,x i j^2+(∑ j,y i j)^2+∑ j,y i j^2
    have hV : (∑ j,x i j^2) ≤ v := by dsimp [v]; linarith [sq_nonneg (∑ j,x i j),sq_nonneg (∑ j,y i j)]
    have hmul := mul_le_mul_of_nonneg_left hV (show 0 ≤ area b i/12 by linarith)
    change _ ≤ area b i/12*v
    nlinarith [mul_le_mul_of_nonneg_right ha hx]
  have hc (i : Fin 4) (j : Fin 3) : -96*(w i j)^2 ≤ 2*(w i j*x i j)+x i j^2/96 := by
    nlinarith [sq_nonneg (x i j + 96*w i j)]
  have hs (i : Fin 4) : -96*(∑ j,w i j^2) ≤ 2*(∑ j,w i j*x i j)+triangleMass (area b i) (x i) (y i) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hc i j)
    rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div] at h
    linarith [hm i]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum] at h
  constructor
  · change δ-96*δ^2 ≤ δ+2*(∑ i,∑ j,w i j*x i j)+_
    linarith
  · simp [error,triangleMass]

/-- Reference vertex labels are (0,0), (b,0), (b,1), (0,1), (1,0), (1,1).
The triangles are 012, 023, 145, 152 in that order. The nine global oriented
edge integrals are 01, 02, 03, 12, 14, 15, 23, 25, 45. -/
def localEdges (c : Fin 9 → ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![c 0,c 3,-c 1],![c 1,c 6,-c 2],![c 4,c 8,-c 5],![c 5,-c 7,-c 3] ]

/-- At each reference vertex, evaluate the three oriented Whitney edge atoms on the
local edges 01, 12, 20. The argument g contains one Cartesian component of ∇λ. -/
def evaluate (g c : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![c 0*g 1-c 2*g 2,-c 0*g 0+c 1*g 2,-c 1*g 1+c 2*g 0]

def gradX (b : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![-b⁻¹,b⁻¹,0],![0,b⁻¹,-b⁻¹],![-(1-b)⁻¹,(1-b)⁻¹,0],![0,(1-b)⁻¹,-(1-b)⁻¹] ]

def gradY : Fin 4 → Fin 3 → ℝ :=
  ![![0,-1,1],![-1,0,1],![0,-1,1],![-1,0,1] ]

def coeffX (b : ℝ) (c : Fin 9 → ℝ) (f : Fin 4) := evaluate (gradX b f) (localEdges c f)
def coeffY (c : Fin 9 → ℝ) (f : Fin 4) := evaluate (gradY f) (localEdges c f)

def stepEdges (b : ℝ) : Fin 9 → ℝ := ![b,b,0,0,0,0,-b,0,0]

/-- The physical comparison step is a genuine conforming Whitney field on both
meshes. Its jump is purely normal. There is no selected direction or imposed constraint. -/
theorem step_reconstruction {b : ℝ} (hb : 0 < b) :
    (∀ f j, coeffX b (stepEdges b) f j = if f.val < 2 then 1 else 0) ∧
    (∀ f j, coeffY (stepEdges b) f j = 0) := by
  constructor <;> intro f j <;> fin_cases f <;> fin_cases j <;>
    simp [coeffX,coeffY,evaluate,gradX,gradY,localEdges,stepEdges,Matrix.cons_val,hb.ne']

/-- The common Cartesian field dx is an exact counter-control to a cost per unit
edge displacement independent of the incoming trace. Its signed cochain changes
with b while its physical field stays fixed. -/
def dxEdges (b : ℝ) : Fin 9 → ℝ := ![b,b,0,0,1-b,1-b,-b,1-b,0]

theorem dx_reconstruction {b : ℝ} (hb : 0 < b) (hB : b < 1) :
    (∀ f j, coeffX b (dxEdges b) f j=1) ∧ (∀ f j, coeffY (dxEdges b) f j=0) := by
  have hne : 1-b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hB)
  constructor <;> intro f j <;> fin_cases f <;> fin_cases j <;>
    simp [coeffX,coeffY,evaluate,gradX,gradY,localEdges,dxEdges,Matrix.cons_val,hb.ne',hne] <;> field_simp [hne] <;> ring

private theorem zero_evaluation (g : Fin 3 → ℝ) : evaluate g 0=0 := by
  funext j
  fin_cases j <;> simp [evaluate]

private theorem zero_edges (f : Fin 4) : localEdges 0 f=0 := by
  funext j
  fin_cases f <;> fin_cases j <;> simp [localEdges]

/-- Best squared error for the full nine-edge target, in coordinates centered at
its admissible comparison step. -/
def best (b δ : ℝ) := sInf (Set.range fun c : Fin 9 → ℝ => error b δ (coeffX b c) (coeffY c))

/-- First-order coefficient one for the best approximation itself. This compares
against all nine independent edge coefficients, including boundary edges. -/
theorem best_ratio {b δ : ℝ} (hb : 1/4 ≤ b) (hB : b ≤ 3/4) (hd : 0 < δ) (hD : δ ≤ b) :
    1-96*δ ≤ best b δ/δ ∧ best b δ/δ ≤ 1 := by
  let F := fun c : Fin 9 → ℝ => error b δ (coeffX b c) (coeffY c)
  have low (c) : δ-96*δ^2 ≤ F c := (full_target_sandwich hb hB hd.le hD _ _).1
  have bounded : BddBelow (Set.range F) := ⟨δ-96*δ^2,by rintro _ ⟨c,rfl⟩; exact low c⟩
  have hx : coeffX b 0=0 := by funext f; exact (congrArg (evaluate (gradX b f)) (zero_edges f)).trans (zero_evaluation _)
  have hy : coeffY 0=0 := by funext f; exact (congrArg (evaluate (gradY f)) (zero_edges f)).trans (zero_evaluation _)
  have hz : F 0=δ := by
    dsimp only [F]
    rw [hx,hy]
    exact (full_target_sandwich hb hB hd.le hD 0 0).2
  have lb : δ-96*δ^2 ≤ best b δ := le_csInf (Set.range_nonempty F) (by rintro _ ⟨c,rfl⟩; exact low c)
  have ub : best b δ ≤ δ := (csInf_le bounded (Set.mem_range_self 0)).trans_eq hz
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith only [lb]
  · apply (div_le_iff₀ hd).mpr
    simpa using ub

/-- Even after minimizing over every target degree of freedom, a smooth motion of
these vertices admits no quadratic bound on squared gap for this fixed physical
source. In particular a fixed-Hilbert-space Lipschitz projector estimate would fail. -/
theorem no_quadratic_gap {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < 1/4 ∧ C*δ^2 < best (1/2+δ) δ := by
  have hden : 0 < 96+C := by linarith
  obtain ⟨δ,hd,hsmall⟩ := exists_between (lt_min hε (lt_min (by norm_num : (0:ℝ)<1/4) (one_div_pos.mpr hden)))
  obtain ⟨he,hh⟩ := lt_min_iff.mp hsmall
  obtain ⟨hquarter,hscale⟩ := lt_min_iff.mp hh
  have estimate := (le_div_iff₀ hd).mp (best_ratio (b:=1/2+δ) (by linarith) (by linarith) hd (by linarith)).1
  have hcoeff := (lt_div_iff₀ hden).mp hscale
  refine ⟨δ,hd,he,hquarter,?_⟩
  nlinarith only [estimate,mul_lt_mul_of_pos_right hcoeff hd]

end

end Square

namespace Ordered
open Matrix

/-- Nonnegative ordered 2-by-2 minors. -/
def TP₂ {I J : Type*} [LT I] [LT J] (P : Matrix I J ℝ) : Prop :=
  ∀ i k, i<k → ∀ j l, j<l → P i l*P k j ≤ P i j*P k l

/-- Genuine interval-overlap weights for a target row and source column. -/
def overlap (a b c d : ℝ) := max 0 (min b d-max a c)

theorem overlap_tp {I J : Type*} [LT I] [LT J] (a b : I → ℝ) (c d : J → ℝ)
    (targetOrder : ∀ i k, i<k → b i ≤ a k) (sourceOrder : ∀ j l, j<l → d j ≤ c l)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    TP₂ (fun i j => w i*overlap (a i) (b i) (c j) (d j)) := by
  intro i k hik j l hjl
  have hcross : overlap (a i) (b i) (c l) (d l) = 0 ∨ overlap (a k) (b k) (c j) (d j)=0 := by
    by_cases h : b i ≤ c l
    · exact Or.inl (max_eq_left (by linarith [min_le_left (b i) (d l),le_max_right (a i) (c l)]))
    · exact Or.inr (max_eq_left (by linarith [min_le_right (b k) (d j),le_max_left (a k) (c j),
                                  targetOrder i k hik,sourceOrder j l hjl]))
  dsimp only
  rcases hcross with h|h <;> rw [h] <;> simp only [mul_zero,zero_mul] <;>
    exact mul_nonneg (mul_nonneg (hw _) (le_max_left ..)) (mul_nonneg (hw _) (le_max_left ..))

/-- Two-by-two Cauchy-Binet in a form that also permits rectangular meshes. -/
theorem product_tp {I J K : Type*} [LT I] [LinearOrder J] [Fintype J] [LT K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (hA : TP₂ A) (hB : TP₂ B) : TP₂ (A*B) := by
  intro i k hik j l hjl
  let f (u v : J) := A i u * B u j * (A k v * B v l) - A i u * B u l * (A k v*B v j)
  have hterm (u v : J) : 0 ≤ f u v + f v u := by
    have he : f u v+f v u = (A i u*A k v-A i v*A k u)*(B u j*B v l-B u l*B v j) := by dsimp [f]; ring
    rw [he]
    rcases lt_trichotomy u v with h|rfl|h
    · exact mul_nonneg (sub_nonneg.mpr (hA i k hik u v h)) (sub_nonneg.mpr (hB u v h j l hjl))
    · ring_nf; exact le_rfl
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hA i k hik v u h))
      have H := hB v u h j l hjl
      linarith only [H]
  have hsum := Finset.sum_nonneg (s:=Finset.univ) (fun u _ =>
    Finset.sum_nonneg (s:=Finset.univ) fun v _ => hterm u v)
  simp_rw [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f:=fun u v => f v u)] at hsum
  have nf : 0 ≤ ∑ u,∑ v,f u v := by linarith
  dsimp only [f] at nf
  simp_rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul] at nf
  exact sub_nonneg.mp nf

theorem row_scale_tp {I J : Type*} [LT I] [LT J] (P : Matrix I J ℝ) (h : TP₂ P)
    (w : I → ℝ) (hw : ∀ i,0 ≤ w i) : TP₂ (fun i j => w i*P i j) := by
  intro i k hik j l hjl
  have hm := mul_le_mul_of_nonneg_left (h i k hik j l hjl) (mul_nonneg (hw i) (hw k))
  linarith only [hm]

/-- Contiguous block aggregation also preserves TP₂. -/
def group {I J : Type*} [DecidableEq J] (g : I → J) : Matrix J I ℝ := fun j i => if g i=j then 1 else 0

theorem group_tp {I J : Type*} [LinearOrder I] [LinearOrder J] (g : I → J) (h : Monotone g) :
    TP₂ (group g) := by
  intro i k hik j l hjl
  have hx : ¬ (g l=i ∧ g j=k) := by rintro ⟨hl,hj⟩; have := h hjl.le; rw [hl,hj] at this; exact (not_le_of_gt hik) this
  unfold group
  split_ifs <;> simp_all

theorem transpose_tp {I J : Type*} [LT I] [LT J] (P : Matrix I J ℝ) (h : TP₂ P) : TP₂ P.transpose := by
  intro i k hik j l hjl
  simpa [Matrix.transpose_apply,mul_comm] using h j l hjl i k hik

theorem aggregate_tp {I J : Type*} [Fintype I] [LinearOrder I] [LinearOrder J]
    (P : Matrix I I ℝ) (hp : TP₂ P) (g : I → J) (hg : Monotone g) :
    TP₂ (group g * P * (group g).transpose) :=
  product_tp _ _ (product_tp _ _ (group_tp g hg) hp) (transpose_tp _ (group_tp g hg))

private theorem wing {t e d b c h : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (he : e<t)
    (hd : 2*t ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (inflow : 5*t=b+e+h) (cross : d-b ≤ c) (minor₁ : b*d ≤ e) (minor₂ : c*h ≤ b) :
    t^3 ≤ e := by
  have hd' : t ≤ d := by linarith
  by_cases bbig : t ≤ b
  · have H := mul_le_mul bbig hd' ht hb
    have H' := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
    nlinarith
  · have hC : t ≤ c := by linarith
    have hH : t ≤ h := by linarith
    have hB := (mul_le_mul hC hH ht hc).trans minor₂
    have hD := mul_le_mul hB hd' ht hb
    nlinarith

/-- Aggregate source and target into the blocks left / exposed / right. A normalized
stationary TP₂ coupling cannot transport all mass away from the exposed diagonal.
The cubic constant is conservative. No lower bound is needed on either neighboring block. -/
theorem exposed_diagonal (P : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ)
    (pos : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ 1) (hμ : μ ≤ 1)
    (hp : TP₂ P) (row : μ=P 1 0+P 1 1+P 1 2) (col : μ=P 0 1+P 1 1+P 2 1)
    (left : P 0 1+P 0 2=P 1 0+P 2 0) :
    (μ/5)^3 ≤ P 1 1 := by
  let t := μ/5
  have ht : 0 ≤ t := by dsimp [t]; linarith [pos 1 0,pos 1 1,pos 1 2]
  have h1 : t ≤ 1 := by dsimp [t]; linarith
  have hmass : 5*t=μ := by dsimp [t]; ring
  have minL := hp 0 1 (by decide) 0 1 (by decide)
  have minR := hp 1 2 (by decide) 1 2 (by decide)
  have outR := hp 0 2 (by decide) 1 2 (by decide)
  have outL := hp 0 2 (by decide) 0 1 (by decide)
  have ml : P 0 1 * P 1 0 ≤ P 1 1 :=
    minL.trans (by simpa using mul_le_mul_of_nonneg_right (cap 0 0) (pos 1 1))
  have mr : P 2 1 * P 1 2 ≤ P 1 1 := by
    have h := mul_le_mul_of_nonneg_left (cap 2 2) (pos 1 1)
    nlinarith only [minR,h]
  have orr : P 0 2 * P 2 1 ≤ P 0 1 := outR.trans (by simpa using mul_le_mul_of_nonneg_left (cap 2 2) (pos 0 1))
  have oll : P 2 0 * P 0 1 ≤ P 2 1 := by
    have h := mul_le_mul_of_nonneg_right (cap 0 0) (pos 2 1)
    nlinarith only [outL,h]
  change t^3 ≤ _
  by_cases he : t ≤ P 1 1
  · have h2 := pow_le_one₀ ht h1 (n:=2)
    have h3 := mul_le_mul_of_nonneg_right h2 ht
    nlinarith
  · rcases (show 2*t ≤ P 1 0 ∨ 2*t ≤ P 1 2 by by_contra! h; linarith) with h|h
    · exact wing ht h1 (lt_of_not_ge he) h (pos 0 1) (pos 0 2) (by linarith)
        (by linarith [pos 2 0]) ml orr
    · exact wing ht h1 (lt_of_not_ge he) h (pos 2 1) (pos 2 0) (by linarith)
        (by linarith [pos 0 2]) mr oll

/-- For the physical endpoint coupling Pᵢⱼ and final conditional means yᵢ, this is
the exact Jensen debit. In a cycle both marginals equal the same physical cell masses. -/
theorem variance_ledger {I : Type*} [Fintype I] (P : Matrix I I ℝ) (mass x y : I → ℝ)
    (rows : ∀ i,∑ j,P i j=mass i) (cols : ∀ j,∑ i,P i j=mass j)
    (mean : ∀ i,∑ j,P i j*x j=mass i*y i) :
    ∑ i,∑ j,P i j*(x j-y i)^2 = (∑ j,mass j*x j^2)-(∑ i,mass i*y i^2) := by
  have h (i j) : P i j*(x j-y i)^2 = P i j*x j^2 - (P i j*x j)*(2*y i) + P i j*y i^2 := by ring
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,rows,mean]
  rw [Finset.sum_comm (f:=fun i j => P i j*x j^2)]
  simp_rw [←Finset.sum_mul,cols]
  simp_rw [show ∀ i, mass i*y i*(2*y i)=2*(mass i*y i^2) by intro i; ring,←Finset.mul_sum]
  ring

private theorem row_sum_mul {I J K : Type*} [Fintype J] [Fintype K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) :
    ∑ k,(A*B) i k = ∑ j,A i j*(∑ k,B j k) := by
  simp_rw [Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem col_sum_mul {I J K : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (k : K) :
    ∑ i,(A*B) i k = ∑ j,(∑ i,A i j)*B j k := by
  simp_rw [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem mul_nonnegative {I J K : Type*} [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (ha : ∀ i j,0 ≤ A i j) (hb : ∀ j k,0 ≤ B j k) (i k) : 0 ≤ (A*B) i k :=
  Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (hb j k)

def side {I : Type*} [LinearOrder I] (i j : I) : Fin 3 := if j < i then 0 else if j = i then 1 else 2

private theorem side_mono {I : Type*} [LinearOrder I] (i : I) : Monotone (side i) := by
  intro a b hab
  unfold side
  split_ifs <;> first | decide | order

/-- No signed drift of a fixed positive-mass 1D cell at vanishing projection loss.
P is the actual normalized endpoint joint mass. Products of physical interval averages
give TP₂ by overlap_tp and product_tp; scaling by endpoint mass preserves it. The
visible cell can have arbitrarily many additional cells on either side. -/
theorem fixed_cell_return {I : Type*} [Fintype I] [LinearOrder I]
    (P : Matrix I I ℝ) (mass x y : I → ℝ) (pos : ∀ i j,0 ≤ P i j)
    (rows : ∀ i,∑ j,P i j=mass i) (cols : ∀ j,∑ i,P i j=mass j) (one : ∑ i,mass i=1)
    (mean : ∀ i,∑ j,P i j*x j=mass i*y i) (tp : TP₂ P) (i : I) :
    (mass i/5)^3*(x i-y i)^2 ≤ (∑ j,mass j*x j^2)-(∑ j,mass j*y j^2) := by
  classical
  let G := group (side i)
  let Q := G*P*G.transpose
  have hG (a j) : 0 ≤ G a j := by dsimp [G,group]; split <;> norm_num
  have hQ (a b) : 0 ≤ Q a b := mul_nonnegative _ _ (mul_nonnegative G P hG pos)
    (fun j a => hG a j) a b
  have hm (j) : 0 ≤ mass j := (Finset.sum_nonneg fun k _ => pos j k).trans_eq (rows j)
  have hemi (j) : (side i j=1) ↔ j=i := by unfold side; split_ifs <;> simp_all; order
  have unit (j) : (∑ a,G a j)=1 := by simp [G,group]
  have rowQ (a) : ∑ b,Q a b=∑ j,G a j*mass j := by
    rw [row_sum_mul]
    simp only [Matrix.transpose_apply,unit,mul_one]
    rw [row_sum_mul]; simp_rw [rows]
  have colQ (a) : ∑ b,Q b a=∑ j,G a j*mass j := by
    rw [col_sum_mul]
    simp_rw [col_sum_mul,unit,one_mul,cols,Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have diag : Q 1 1=P i i := by simp [Q,G,group,Matrix.mul_apply,hemi,mul_ite,ite_mul]
  have center : ∑ j,G 1 j*mass j=mass i := by simp [G,group,hemi,ite_mul]
  have maxQ (a b) : Q a b ≤ 1 := by
    apply (Finset.single_le_sum (f:=Q a) (fun k _ => hQ a k) (Finset.mem_univ b)).trans
    rw [rowQ,←one]
    apply Finset.sum_le_sum
    intro j _
    dsimp [G,group]; split <;> simp [hm]
  have hmi : mass i ≤ 1 := (Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ i)).trans_eq one
  have qrow := (rowQ 1).trans center
  have qcol := (colQ 1).trans center
  have qleft := (rowQ 0).trans (colQ 0).symm
  simp [Fin.sum_univ_succ] at qrow qcol qleft
  change Q 1 0+(Q 1 1+Q 1 2)=mass i at qrow
  change Q 0 1+(Q 1 1+Q 2 1)=mass i at qcol
  have qleft' : Q 0 1+Q 0 2=Q 1 0+Q 2 0 := qleft
  have hdiag := exposed_diagonal Q (mass i) hQ maxQ hmi (aggregate_tp P tp (side i) (side_mono i))
    (by linarith only [qrow]) (by linarith only [qcol]) qleft'
  rw [diag] at hdiag
  have hs (a b) : 0 ≤ P a b*(x b-y a)^2 := mul_nonneg (pos a b) (sq_nonneg _)
  have hd := Finset.single_le_sum (f:=fun b => P i b*(x b-y i)^2) (fun b _ => hs i b) (Finset.mem_univ i)
  have hfull := Finset.single_le_sum (f:=fun a => ∑ b,P a b*(x b-y a)^2)
    (fun a _ => Finset.sum_nonneg fun b _ => hs a b) (Finset.mem_univ i)
  exact (mul_le_mul_of_nonneg_right hdiag (sq_nonneg _)).trans
    ((hd.trans hfull).trans_eq (variance_ledger P mass x y rows cols mean))

/-- Strict finite subdivisions of the physical unit interval. The extension of the node
list beyond the last index is immaterial. -/
structure Partition where
  n : ℕ
  node : ℕ → ℝ
  ordered : Monotone node
  start : node 0 = 0
  stop : node n = 1
  positive : ∀ i : Fin n, node i.val < node (i.val+1)

namespace Partition

def mass (S : Partition) (i : Fin S.n) := S.node (i.val+1)-S.node i.val

theorem mass_pos (S : Partition) (i : Fin S.n) : 0 < S.mass i := sub_pos.mpr (S.positive i)

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin n, (f (i.val+1)-f i.val) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    ring

theorem mass_sum (S : Partition) : ∑ i,S.mass i=1 := by
  unfold mass
  rw [telescope,S.start,S.stop]
  norm_num

private def clip (c d t : ℝ) := max c (min d t)

private theorem clip_diff {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    overlap a b c d = clip c d b - clip c d a := by
  unfold overlap clip
  simp only [min_def,max_def]
  split_ifs <;> linarith

/-- Exact interval lengths telescope. In particular no conservation assertion about
the transfer is an input certificate. -/
theorem cover (S : Partition) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    ∑ i : Fin S.n, overlap (S.node i.val) (S.node (i.val+1)) c d = d-c := by
  simp_rw [clip_diff (S.ordered (Nat.le_succ _)) hcd]
  calc
    _ = clip c d (S.node S.n)-clip c d (S.node 0) :=
      telescope (fun k => clip c d (S.node k)) S.n
    _ = d-c := by
      rw [S.start,S.stop]
      unfold clip
      rw [min_eq_left hd,min_eq_right (hc.trans hcd),max_eq_right hcd,max_eq_left hc]

private theorem left_nonneg (S : Partition) (i : Fin S.n) : 0 ≤ S.node i.val := by
  rw [←S.start]
  exact S.ordered (Nat.zero_le _)

private theorem right_bound (S : Partition) (i : Fin S.n) : S.node (i.val+1) ≤ 1 := by
  rw [←S.stop]
  exact S.ordered i.isLt

/-- Target rows average the entire physical source field against exact overlap
lengths, the orthogonal projection on all piecewise constants. -/
noncomputable def kernel (A B : Partition) : Matrix (Fin B.n) (Fin A.n) ℝ := fun i j =>
  (B.mass i)⁻¹ * overlap (B.node i.val) (B.node (i.val+1)) (A.node j.val) (A.node (j.val+1))

theorem kernel_pos (A B : Partition) (i j) : 0 ≤ kernel A B i j :=
  mul_nonneg (inv_nonneg.mpr (B.mass_pos i).le) (le_max_left ..)

theorem kernel_tp (A B : Partition) : TP₂ (kernel A B) :=
  overlap_tp _ _ _ _ (fun _ _ h => B.ordered h) (fun _ _ h => A.ordered h)
    _ (fun i => inv_nonneg.mpr (B.mass_pos i).le)

private theorem overlap_symm (a b c d : ℝ) : overlap a b c d=overlap c d a b := by
  unfold overlap
  rw [min_comm b d,max_comm a c]

theorem kernel_rows (A B : Partition) (i : Fin B.n) : ∑ j,kernel A B i j=1 := by
  unfold kernel
  rw [←Finset.mul_sum]
  simp_rw [overlap_symm (B.node i.val) (B.node (i.val+1))]
  rw [A.cover (B.left_nonneg i) (B.positive i).le (B.right_bound i)]
  exact inv_mul_cancel₀ (B.mass_pos i).ne'

theorem kernel_cols (A B : Partition) (j : Fin A.n) :
    ∑ i,B.mass i*kernel A B i j=A.mass j := by
  have term (i : Fin B.n) : B.mass i*kernel A B i j =
      overlap (B.node i.val) (B.node (i.val+1)) (A.node j.val) (A.node (j.val+1)) := by
    unfold kernel
    rw [←mul_assoc,mul_inv_cancel₀ (B.mass_pos i).ne',one_mul]
  simp_rw [term]
  exact B.cover (A.left_nonneg j) (A.positive j).le (A.right_bound j)

/-- The assembled transfer solves every independent target coefficient minimization.
The weighted terms are exactly the physical overlap-cell squared integrals. -/
theorem orthogonal_projection (A B : Partition) (x : Fin A.n → ℝ) (z : Fin B.n → ℝ) (i : Fin B.n) :
    let y := (kernel A B *ᵥ x) i
    let w := fun (j : Fin A.n) => B.mass i*kernel A B i j
    (∑ j,w j*(x j-z i)^2) = (∑ j,w j*(x j-y)^2)+B.mass i*(y-z i)^2 := by
  let y := (kernel A B *ᵥ x) i
  let w := fun (j : Fin A.n) => B.mass i*kernel A B i j
  have total : ∑ j,w j=B.mass i := by dsimp [w]; rw [←Finset.mul_sum,A.kernel_rows B,mul_one]
  have mean : ∑ j,w j*x j=B.mass i*y := by
    dsimp [w,y,Matrix.mulVec,dotProduct]
    simp_rw [mul_assoc,←Finset.mul_sum]
  have point (j) : w j*(x j-z i)^2 =
      w j*(x j-y)^2+(2*(y-z i))*(w j*x j)+(z i^2-y^2)*w j := by ring
  change (∑ j,w j*(x j-z i)^2) = (∑ j,w j*(x j-y)^2)+B.mass i*(y-z i)^2
  simp_rw [point,Finset.sum_add_distrib,←Finset.mul_sum,mean,total]
  ring

end Partition

/-- A nonempty sequence through arbitrary subdivisions, including changes in cell count. -/
inductive Route (A : Partition) : Partition → Type
  | first (B : Partition) : Route A B
  | append {B : Partition} (r : Route A B) (C : Partition) : Route A C

namespace Route

noncomputable def kernel {A B : Partition} (r : Route A B) : Matrix (Fin B.n) (Fin A.n) ℝ :=
  match r with
  | .first B => Partition.kernel A B
  | .append (B:=B) r C => Partition.kernel B C * r.kernel

theorem laws {A B : Partition} (r : Route A B) :
    (∀ i j, 0 ≤ r.kernel i j) ∧ TP₂ r.kernel ∧
    (∀ i,∑ j,r.kernel i j=1) ∧ (∀ j,∑ i,B.mass i*r.kernel i j=A.mass j) := by
  induction r with
  | first B => exact ⟨A.kernel_pos B,A.kernel_tp B,A.kernel_rows B,A.kernel_cols B⟩
  | @append B r C ih =>
    obtain ⟨hn,ht,hr,hc⟩ := ih
    refine ⟨mul_nonnegative _ _ (B.kernel_pos C) hn,product_tp _ _ (B.kernel_tp C) ht,?_,?_⟩
    · intro i
      change ∑ j,(Partition.kernel B C*r.kernel) i j = 1
      rw [row_sum_mul]
      simp only [hr,mul_one]
      exact B.kernel_rows C i
    · intro j
      change ∑ i,C.mass i*(Partition.kernel B C*r.kernel) i j=A.mass j
      simp_rw [Matrix.mul_apply,Finset.mul_sum,←mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_mul,B.kernel_cols C]
      exact hc j

/-- A quantitative obstruction on *every* literal closed route of physical interval
P0 projections. The exposed cell's mass alone controls the constant; the number,
locations, and widths of all intermediate cells are unrestricted. -/
theorem closed_cell_return {A : Partition} (r : Route A A) (x : Fin A.n → ℝ) (i : Fin A.n) :
    (A.mass i/5)^3*(x i-(r.kernel *ᵥ x) i)^2 ≤
      (∑ j,A.mass j*x j^2)-(∑ j,A.mass j*((r.kernel *ᵥ x) j)^2) := by
  obtain ⟨hn,ht,hr,hc⟩ := laws r
  let P : Matrix (Fin A.n) (Fin A.n) ℝ := fun a b => A.mass a*r.kernel a b
  apply fixed_cell_return P A.mass x (r.kernel *ᵥ x) (fun a b => mul_nonneg (A.mass_pos a).le (hn a b))
    _ hc A.mass_sum _ (row_scale_tp r.kernel ht A.mass fun a => (A.mass_pos a).le)
  · intro a
    dsimp [P]
    rw [←Finset.mul_sum,hr,mul_one]
  · intro a
    dsimp [P,Matrix.mulVec,dotProduct]
    simp_rw [mul_assoc,←Finset.mul_sum]

end Route

/-- An abstract stochastic relabeling can reverse a signed reading with no debit.
The offending minor shows the exact geometric condition it violates. This matrix
is not claimed to be an interval projection or a periodic-mesh realization. -/
theorem relabel_control :
    let K : Matrix (Fin 3) (Fin 3) ℝ := ![![0,1,0],![0,0,1],![1,0,0] ]
    let x : Fin 3 → ℝ := ![1,-1,0]
    (∀ i j,0 ≤ K i j) ∧ (∀ i,∑ j,K i j=1) ∧ (∀ j,∑ i,K i j=1) ∧
    ¬TP₂ K ∧ (K *ᵥ x) 0 = -1 ∧ (∑ j,((K *ᵥ x) j)^2)=∑ j,x j^2 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ]
  · intro j; fin_cases j <;> norm_num [Fin.sum_univ_succ]
  · intro h
    have w := h 0 2 (by decide) 0 1 (by decide)
    change (1:ℝ)*1 ≤ 0*0 at w
    norm_num at w
  · norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

end Ordered

end Max.RemeshingMovingInterface
