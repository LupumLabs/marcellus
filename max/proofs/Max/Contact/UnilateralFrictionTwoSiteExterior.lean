import Max.Contact.UnilateralFrictionTwoSite
import Mathlib.NumberTheory.Real.Irrational

/-! # Rational two-site synthesis beyond the segment

A negative share on the first site makes the rim load opposite the tangent
displacement the worst load for both blocks with constant normal corrections.
An arbitrary scatter evaluated on that load supplies an interval for the
constant. If its endpoints coincide, they determine the slope length by a
linear equation over the rationals.
-/

namespace Max.UnilateralFrictionTwoSite

open Matrix TransferRigidMotion UnilateralFrictionScatter UnilateralFrictionCertificate
open UnilateralFrictionSynthesis UnilateralWrenchEnergy

set_option autoImplicit false

section Bounds

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A single rim load bounds the correction of any feasible extrapolation. -/
theorem exterior_bounds {μ ν ω c k a b w : K} (hν : 0 < ν) (hω : 0 < ω) (hc : 0 < c)
    (first : ChartMaps μ ν (-c) k a b w) (second : ChartMaps μ ω (1+c) k (-a) (-b) (-w)) :
    ∃ r : K, 0 < r ∧ c*(ν+μ) ≤ (ν-k)*r ∧ (ω+k)*r ≤ (1+c)*(ω-μ) := by
  obtain ⟨n₀,q₀⟩ := first 1 (-μ) 0 (by norm_num) (by simp)
  obtain ⟨n₁,q₁⟩ := second 1 (-μ) 0 (by norm_num) (by simp)
  have s₀ := support_bound (u := 1) (v := 0) hν.le n₀ q₀ (by ring)
  have s₁ := support_bound (u := -1) (v := 0) hω.le n₁ q₁ (by ring)
  exact ⟨a-b*μ,by linarith only [hc,n₀],by nlinarith only [s₀],by nlinarith only [s₁]⟩

private theorem shifted_disk {μ n x y p m N ν : K} (hμ : 0 ≤ μ) (hn : 0 ≤ n)
    (hq : x^2+y^2 ≤ (μ*n)^2) (hp : 0 ≤ p) (hm : 0 ≤ m) (h : p*μ+m ≤ ν*N) :
    (p*x-m*n)^2+(p*y)^2 ≤ (ν*(N*n))^2 := by
  have hLo := support_bound (u := -1) (v := 0) hμ hn hq (by ring)
  have hnon : 0 ≤ p*μ+m := add_nonneg (mul_nonneg hp hμ) hm
  calc
    _ ≤ ((p*μ+m)*n)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg p),
        mul_nonneg (mul_nonneg (mul_nonneg hp hm) hn) (show 0 ≤ μ*n+x by linarith only [hLo])]
    _ ≤ _ := by
      rw [← mul_assoc ν N n]
      exact (sq_le_sq₀ (mul_nonneg hnon hn) (mul_nonneg (hnon.trans h) hn)).mpr
        (mul_le_mul_of_nonneg_right h hn)

/-- Every constant in the interval obtained at the single rim load gives
valid blocks everywhere on the disk. -/
theorem exterior_constant_of_bounds {μ ν ω c k r : K} (hμ : 0 ≤ μ) (hν : 0 < ν)
    (hω : 0 < ω) (hc : 0 ≤ c) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (lower : c*(ν+μ) ≤ (ν-k)*r) (upper : (ω+k)*r ≤ (1+c)*(ω-μ)) :
    ChartMaps μ ν (-c) k r 0 0 ∧ ChartMaps μ ω (1+c) k (-r) 0 0 := by
  have h₀ : c*μ+k*r ≤ ν*(-c+r) := by nlinarith only [lower]
  have h₁ : (1+c)*μ+k*r ≤ ω*((1+c)-r) := by nlinarith only [upper]
  have hc₁ : 0 ≤ 1+c := by linarith
  have hp₀ : 0 ≤ -c+r := nonneg_of_mul_nonneg_right
    ((add_nonneg (mul_nonneg hc hμ) (mul_nonneg hk hr)).trans h₀) hν
  have hp₁ : 0 ≤ (1+c)-r := nonneg_of_mul_nonneg_right
    ((add_nonneg (mul_nonneg hc₁ hμ) (mul_nonneg hk hr)).trans h₁) hω
  constructor
  · intro n x y hn hq
    refine ⟨by simpa only [add_mul,zero_mul,add_zero] using mul_nonneg hp₀ hn,?_⟩
    convert shifted_disk hμ hn hq hc (mul_nonneg hk hr) h₀ using 1 <;> ring
  · intro n x y hn hq
    refine ⟨by nlinarith only [mul_nonneg hp₁ hn],?_⟩
    convert shifted_disk hμ hn hq hc₁ (mul_nonneg hk hr) h₁ using 1 <;> ring

end Bounds

/-- With rational data and positive numerators, an isolated admissible
constant forces the real slope length to be rational. -/
theorem rational_between_exterior_bounds {l u ν ω : ℚ} {k : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hd : 0 < (ν : ℝ)-k) (he : 0 < (ω : ℝ)+k)
    (order : (l : ℝ)/((ν : ℝ)-k) ≤ (u : ℝ)/((ω : ℝ)+k)) :
    ∃ r : ℚ, (l : ℝ)/((ν : ℝ)-k) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (u : ℝ)/((ω : ℝ)+k) := by
  rcases order.lt_or_eq with openInterval | single
  · obtain ⟨r,lo,hi⟩ := exists_rat_btwn openInterval
    exact ⟨r,lo.le,hi.le⟩
  · let t := (u*ν-l*ω)/(l+u)
    have cross := (div_eq_div_iff hd.ne' he.ne').mp single
    have z : (l : ℝ)+(u : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast add_pos hl hu)
    have kt : k=(t : ℝ) := by
      dsimp [t]
      push_cast
      rw [eq_div_iff z]
      nlinarith only [cross]
    refine ⟨l/(ν-t),?_,?_⟩
    · rw [Rat.cast_div, Rat.cast_sub, ← kt]
    · rw [Rat.cast_div, Rat.cast_sub, ← kt, single]

/-- Real feasibility of the exterior chart has a rational constant
correction, including at singleton feasible intervals. -/
theorem exterior_chart_rational {μ ν ω c : ℚ} {k a b w : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hω : 0 < ω) (hc : 0 < c) (hk : 0 ≤ k)
    (first : ChartMaps (μ : ℝ) ν (-(c : ℝ)) k a b w)
    (second : ChartMaps (μ : ℝ) ω (1+(c : ℝ)) k (-a) (-b) (-w)) :
    ∃ r : ℚ, ChartMaps (μ : ℝ) ν (-(c : ℝ)) k (r : ℝ) 0 0 ∧
      ChartMaps (μ : ℝ) ω (1+(c : ℝ)) k (-(r : ℝ)) 0 0 := by
  let l := c*(ν+μ)
  let u := (1+c)*(ω-μ)
  have hl : 0 < l := mul_pos hc (add_pos hν hμ)
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  have he : 0 < (ω : ℝ)+k := add_pos_of_pos_of_nonneg (by exact_mod_cast hω) hk
  obtain ⟨r,hr,lo,hi⟩ := exterior_bounds (by exact_mod_cast hν) (by exact_mod_cast hω) (by exact_mod_cast hc) first second
  have lo' : (l : ℝ) ≤ ((ν : ℝ)-k)*r := by simpa [l] using lo
  have hi' : ((ω : ℝ)+k)*r ≤ (u : ℝ) := by simpa [u] using hi
  have hu : 0 < u := by exact_mod_cast (mul_pos he hr).trans_le hi'
  have hd : 0 < (ν : ℝ)-k := pos_of_mul_pos_left (hlR.trans_le lo') hr.le
  have loDiv : (l : ℝ)/((ν : ℝ)-k) ≤ r := (div_le_iff₀ hd).mpr (by simpa [mul_comm r] using lo')
  have hiDiv : r ≤ (u : ℝ)/((ω : ℝ)+k) := (le_div_iff₀ he).mpr (by simpa [mul_comm r] using hi')
  obtain ⟨z,hz₀,hz₁⟩ := rational_between_exterior_bounds hl hu hd he (loDiv.trans hiDiv)
  refine ⟨z,exterior_constant_of_bounds (by exact_mod_cast hμ.le) (by exact_mod_cast hν)
    (by exact_mod_cast hω) (by exact_mod_cast hc.le) hk ((div_pos hlR hd).le.trans hz₀) ?_ ?_⟩
  · simpa [l,mul_comm (z : ℝ)] using (div_le_iff₀ hd).mp hz₀
  · simpa [u,mul_comm (z : ℝ)] using (le_div_iff₀ he).mp hz₁

/-- A target beyond site one has a negative first-site share. Real feasibility
of rational data then implies a rational pair, at any positive coefficients. -/
theorem rational_exterior_two_site (μ : ℚ) (ν : Fin 2 → ℚ) (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ)
    (hμ : 0 < μ) (hν : ∀ i, 0 < ν i) (hnormal : p 0 0 ≠ p 1 0)
    (outside : (q 0-p 1 0)/(p 0 0-p 1 0) < 0)
    (h : ∃ A, Feasible (μ : ℝ) (fun i => (ν i : ℝ)) (fun i => realPoint (p i)) (realPoint q) A) :
    ∃ R : Fin 2 → Block ℚ, Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) (fun i => realMatrix (R i)) := by
  apply rational_two_site_of_rows μ ν p q hnormal _ h
  intro α t₁ t₂ share w
  dsimp only
  intro first second
  let c := -α
  have hc : 0 < c := by dsimp [c]; rw [share]; linarith
  have hα : (α : ℝ)= -(c : ℝ) := by simp [c]
  obtain ⟨k,u,v,hk,unit,hx,hy⟩ := tangent_frame (t₁ : ℝ) (t₂ : ℝ)
  rw [hα,hx,hy,mapsCone_lineBlock_chart unit] at first
  rw [hα,hx,hy,complement_lineBlock,mapsCone_lineBlock_chart unit] at second
  have wide : ChartMaps (μ : ℝ) (ν 1) (1+(c : ℝ)) k (-(w 0)) (-(w 1*u+w 2*v)) (-(w 2*u-w 1*v)) := by
    convert second using 1 <;> simp <;> ring
  obtain ⟨r,h₀,h₁⟩ := exterior_chart_rational hμ (hν 0) (hν 1) hc hk first wide
  refine ⟨![r,0,0],?_⟩
  rw [hα,hx,hy,complement_lineBlock,mapsCone_lineBlock_chart unit,mapsCone_lineBlock_chart unit]
  simpa [realPoint] using And.intro h₀ h₁


namespace ExteriorControls

def irrationalSites : Fin 2 → Vec3 ℚ := ![![1,1/4,1/4],0]

def irrationalTarget : Vec3 ℚ := ![-1/8,-1/32,-1/32]

def irrationalBlocks : Fin 2 → Block ℚ :=
  let A := lineBlock (-1/8) (siteDirection (1/4) (1/4)) ![1/3,0,0]
  ![A,1-A]

private def irrationalWitness : Fin 2 → RationalWitness := ![
  ⟨1/32, !![1,24/121,24/121; 0,1,-16/105; 0,0,1], ![121/2304,105/7744,89/6720]⟩,
  ⟨3/2, !![1,27/286,27/286; 0,1,-27/688; 0,0,1], ![143/144,129/572,9915/44032]⟩]

/-- Strictly wide unequal sources admit a rational exterior scatter when the
normalized tangent slope has the irrational length √2/4. -/
theorem irrational_slope_exterior :
    (let d := irrationalSites 0-irrationalSites 1
     Irrational (Real.sqrt (((d 1/d 0)^2+(d 2/d 0)^2 : ℚ) : ℝ))) ∧
    Feasible 1 ![3/2,2] (fun i => realPoint (irrationalSites i)) (realPoint irrationalTarget)
      (fun i => realMatrix (irrationalBlocks i)) := by
  have pass : checkWrenchScatter 1 ![3/2,2] irrationalSites irrationalTarget irrationalBlocks irrationalWitness = true := by
    decide +kernel
  have h := checkWrenchScatter_sound pass
  refine ⟨?_,h.1,h.2.1,?_⟩
  · dsimp only
    decide +kernel
  · intro i
    fin_cases i <;> first | simpa using (h.2.2 0) | simpa using (h.2.2 1)

def sharpSites : Fin 2 → Vec3 ℚ := ![![2,1,0],0]

def sharpTarget : Vec3 ℚ := ![-4/5,-2/5,0]

def sharpBlocks : Fin 2 → Block ℚ :=
  let A := lineBlock (-2/5) (siteDirection (1/2) 0) ![4/5,0,0]
  ![A,1-A]

private def sharpWitness : Fin 2 → RationalWitness :=
  let rows : Block ℚ := !![1,1,0; 0,0,0; 0,0,1]
  ![⟨8/25,rows,![4/25,0,4/25]⟩,⟨63/25,rows,![14/25,0,14/25]⟩]

/-- The two interval inequalities meet at the sole constant r=4/5.
The corresponding blocks satisfy both real cones and the registered moments. -/
theorem singleton_exterior :
    (∀ r : ℝ, ((2/5)*(2+1) ≤ (2-1/2)*r ∧ (3+1/2)*r ≤ (1+2/5)*(3-1)) ↔ r=4/5) ∧
    Feasible 1 ![2,3] (fun i => realPoint (sharpSites i)) (realPoint sharpTarget)
      (fun i => realMatrix (sharpBlocks i)) := by
  have pass : checkWrenchScatter 1 ![2,3] sharpSites sharpTarget sharpBlocks sharpWitness = true := by
    decide +kernel
  have h := checkWrenchScatter_sound pass
  refine ⟨?_,h.1,h.2.1,?_⟩
  · intro r
    constructor
    · rintro ⟨l,u⟩; linarith
    · rintro rfl; norm_num
  · intro i
    fin_cases i <;> first | simpa using (h.2.2 0) | simpa using (h.2.2 1)


/-- Every scatter for the sharp tilted instance takes both outputs to their
respective cone rims on the same load. This includes nonconstant corrections. -/
theorem singleton_rim_pinned (A : Fin 2 → Block ℝ)
    (h : Feasible 1 ![2,3] (fun i => realPoint (sharpSites i)) (realPoint sharpTarget) A) :
    A 0 *ᵥ ![1,-1,0] = ![2/5,4/5,0] ∧ A 1 *ᵥ ![1,-1,0] = ![3/5,-9/5,0] := by
  let p (i : Fin 2) := realPoint (sharpSites i)
  have distinct : p 0 ≠ p 1 := by
    intro eq
    have eq0 := congrFun eq 0
    norm_num [p,realPoint,sharpSites] at eq0
  obtain ⟨α,v,he,h₀,h₁⟩ := (balances_iff_linePair p (realPoint sharpTarget) A distinct).mp ⟨h.1,h.2.1⟩
  have share : α= -2/5 := by
    have q0 := congrFun he 0
    norm_num [p,realPoint,sharpTarget,sharpSites] at q0
    linarith
  let f : Vec3 ℝ := ![1,-1,0]
  let r := 2*(v ⬝ᵥ f)
  have act₀ : A 0 *ᵥ f = ![-2/5+r,2/5+r/2,0] := by
    rw [h₀,share,lineBlock_apply]
    funext j
    fin_cases j <;> norm_num [f,r,p,realPoint,sharpSites]
    ring
  have act₁ : A 1 *ᵥ f = ![7/5-r,-7/5-r/2,0] := by
    rw [h₁,sub_mulVec,one_mulVec,act₀]
    funext j
    fin_cases j <;> norm_num [f] <;> ring
  have hf : InCone (1 : ℝ) f := by
    change (0 : ℝ) ≤ 1 ∧ (-1)^2+0^2 ≤ (1*1)^2
    norm_num
  have n := h.2.2 0 f hf
  have w := h.2.2 1 f hf
  rw [act₀] at n
  rw [act₁] at w
  have left := support_bound (u := 1) (v := 0) (ν := (2 : ℝ)) (by norm_num) n.1 n.2 (by norm_num)
  have right := support_bound (u := -1) (v := 0) (ν := (3 : ℝ)) (by norm_num) w.1 w.2 (by norm_num)
  change 1*(2/5+r/2)+0*0 ≤ 2*(-2/5+r) at left
  change -1*(-7/5-r/2)+0*0 ≤ 3*(7/5-r) at right
  have pinned : r=4/5 := by linarith only [left,right]
  change A 0 *ᵥ f = _ ∧ A 1 *ᵥ f = _
  rw [act₀,act₁,pinned]
  norm_num

end ExteriorControls

end Max.UnilateralFrictionTwoSite

/-- info: 'Max.UnilateralFrictionTwoSite.exterior_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSite.exterior_bounds

/-- info: 'Max.UnilateralFrictionTwoSite.exterior_constant_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSite.exterior_constant_of_bounds

/-- info: 'Max.UnilateralFrictionTwoSite.rational_between_exterior_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSite.rational_between_exterior_bounds

/-- info: 'Max.UnilateralFrictionTwoSite.exterior_chart_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSite.exterior_chart_rational

/-- info: 'Max.UnilateralFrictionTwoSite.rational_exterior_two_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSite.rational_exterior_two_site

/-- info: 'Max.UnilateralFrictionTwoSite.ExteriorControls.irrational_slope_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSite.ExteriorControls.irrational_slope_exterior

/-- info: 'Max.UnilateralFrictionTwoSite.ExteriorControls.singleton_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSite.ExteriorControls.singleton_exterior

/-- info: 'Max.UnilateralFrictionTwoSite.ExteriorControls.singleton_rim_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSite.ExteriorControls.singleton_rim_pinned
