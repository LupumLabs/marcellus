import Max.Contact.UnilateralFrictionTwoSite

/-! # Registered tilted two-site controls

The two sites have the same nonzero inclination in each control. Exact
rational multiplier certificates cover an interval of wider-source
coefficients and a target beyond the segment. A harmonic-budget equality
excludes all scatters at a lower coefficient with the geometry fixed.
-/

namespace Max.UnilateralFrictionTwoSite.Controls

open Matrix TransferRigidMotion UnilateralFrictionScatter UnilateralFrictionCertificate
open UnilateralFrictionSynthesis UnilateralWrenchEnergy

set_option autoImplicit false

def sites : Fin 2 → Vec3 ℚ := ![![2,1/2,0],0]

def midpoint : Vec3 ℚ := ![1,1/4,0]

def positiveBlocks : Fin 2 → Block ℚ :=
  let wide : Block ℚ := !![1/4,0,0; -1/16,1/2,0; 0,0,1/2]
  ![1-wide,wide]

private def positiveWitness : Fin 2 → RationalWitness := ![
  ⟨9/32, !![1,-1,0; 0,0,0; 0,0,1], ![1/32,0,1/32]⟩,
  ⟨9/32, !![1,1,0; 0,0,0; 0,0,1], ![1/32,0,1/32]⟩]

/-- The narrow coefficient is fixed at 3/4. The same nonscalar rational
scatter works for every wider-source coefficient at least 9/4. -/
theorem positive_tilted_family (ω : ℝ) (hω : 9/4 ≤ ω) :
    Feasible 1 ![3/4,ω] (fun i => realPoint (sites i)) (realPoint midpoint)
      (fun i => realMatrix (positiveBlocks i)) := by
  have pass : checkWrenchScatter 1 ![3/4,9/4] sites midpoint positiveBlocks positiveWitness = true := by
    decide +kernel
  have valid := checkWrenchScatter_sound pass
  refine ⟨valid.1,valid.2.1,?_⟩
  intro i
  fin_cases i
  · simpa using valid.2.2 0
  · intro f hf
    have h := valid.2.2 1 f (by simpa using hf)
    let g := realMatrix (positiveBlocks 1) *ᵥ f
    change InCone ((9/4 : ℚ) : ℝ) g at h
    change InCone ω g
    norm_num at h
    refine ⟨h.1,h.2.trans ?_⟩
    exact (sq_le_sq₀ (mul_nonneg (by norm_num) h.1) (mul_nonneg (by linarith) h.1)).mpr
      (mul_le_mul_of_nonneg_right hω h.1)

def exteriorTarget : Vec3 ℚ := ![-1/4,-1/16,0]

def negativeBlocks : Fin 2 → Block ℚ :=
  let narrow : Block ℚ := !![13/64,-7/64,0; 21/256,-39/256,0; 0,0,-1/8]
  ![narrow,1-narrow]

private def negativeWitness : Fin 2 → RationalWitness := ![
  ⟨135/8192, 1, ![0,0,7/8192]⟩,
  ⟨3/2, !![1,9681/22573,0; 0,1,0; 0,0,1], ![67719/65536,10797/361168,15/64]⟩]

/-- A negative barycentric share of −1/8 at the narrow source is admissible
at this tilted layout. Its canonical block has rational entries. -/
theorem negative_tilted :
    negativeBlocks 0 = lineBlock (-1/8) (siteDirection (1/4) 0) (chordRow 1 (3/4) (-1) (1/8) (1/4) 0) ∧
    Feasible 1 ![3/4,2] (fun i => realPoint (sites i)) (realPoint exteriorTarget)
      (fun i => realMatrix (negativeBlocks i)) := by
  have pass : checkWrenchScatter 1 ![3/4,2] sites exteriorTarget negativeBlocks negativeWitness = true := by
    decide +kernel
  refine ⟨by decide +kernel,?_⟩
  have h := checkWrenchScatter_sound pass
  refine ⟨h.1,h.2.1,?_⟩
  intro i
  fin_cases i <;> first | simpa using (h.2.2 0) | simpa using (h.2.2 1)

/-- Holding the positive control's sites and target fixed, lowering the wide
coefficient to 3/2 excludes every real scatter. -/
theorem harmonic_tilted_exclusion :
    ¬∃ A : Fin 2 → Block ℝ, Feasible 1 ![3/4,3/2] (fun i => realPoint (sites i)) (realPoint midpoint) A := by
  rintro ⟨A,force,moment,maps⟩
  let p (i : Fin 2) := realPoint (sites i)
  have distinct : p 0 ≠ p 1 := by
    intro eq
    have eq0 := congrFun eq 0
    norm_num [p,realPoint,sites] at eq0
  obtain ⟨α,v,he,h₀,h₁⟩ := (balances_iff_linePair p (realPoint midpoint) A distinct).mp ⟨force,moment⟩
  have share : α=1/2 := by
    have h := congrFun he 0
    norm_num [p,realPoint,sites,midpoint] at h
    linarith
  have pos : p 0-p 1 = (2 : ℝ) • siteDirection (1/4*1) (1/4*0) := by
    funext j
    fin_cases j <;> norm_num [p,realPoint,sites,siteDirection]
  rw [share,pos,lineBlock_scaleDirection] at h₀
  have n := maps 0
  have w := maps 1
  rw [h₀] at n
  rw [h₁,h₀,complement_lineBlock] at w
  let v' := (2 : ℝ) • v
  have unit : (1 : ℝ)^2+0^2=1 := by norm_num
  have nChart : ChartMaps 1 (3/4) (1/2) (1/4) (v' 0) (v' 1) (v' 2) := by
    simpa [v'] using (mapsCone_lineBlock_chart unit _ _ _ _ _).mp n
  have wChart : ChartMaps 1 (3/2) (1-1/2) (1/4) (-(v' 0)) (-(v' 1)) (-(v' 2)) := by
    simpa [v'] using (mapsCone_lineBlock_chart unit _ _ _ _ _).mp w
  have impossible := chart_harmonic_strict (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) nChart wChart
  norm_num at impossible

end Max.UnilateralFrictionTwoSite.Controls

/-- info: 'Max.UnilateralFrictionTwoSite.Controls.positive_tilted_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSite.Controls.positive_tilted_family

/-- info: 'Max.UnilateralFrictionTwoSite.Controls.negative_tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSite.Controls.negative_tilted

/-- info: 'Max.UnilateralFrictionTwoSite.Controls.harmonic_tilted_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSite.Controls.harmonic_tilted_exclusion
