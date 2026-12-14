import Max.Contact.UnilateralFrictionScatter
import Max.Contact.UnilateralWrenchEnergy
import Mathlib.Analysis.Real.Sqrt

/-! # All-load certificates for unequal circular friction cones

A point-force block acts in one registered normal and tangent frame. Each
source has its own friction coefficient. A dual-cone check gives the sign
of the output normal on the target cone. A quadratic multiplier checks the
squared tangential bound. Rational diagonal Gram factors replay the latter
inequality for real loads, including when the slack is singular.
-/

namespace Max.UnilateralFrictionCertificate

open Matrix TransferRigidMotion UnilateralFrictionScatter UnilateralWrenchEnergy

set_option autoImplicit false

variable {K I : Type*}

/-- The signed quadratic form for the circular cone in coordinates `(n,x,y)`. -/
def coneMatrix [Ring K] (μ : K) : Block K := diagonal ![μ^2, -1, -1]

/-- The same multiplier is used in all directions of one block. -/
def slack [Ring K] (μ ν : K) (A : Block K) (l : K) : Block K :=
  energyGram (coneMatrix ν) A - l • coneMatrix μ

/-- The normal row lies in the dual of the target cone. -/
def NormalCondition [Ring K] [LE K] (μ : K) (A : Block K) : Prop :=
  0 ≤ A 0 0 ∧ μ^2 * ((A 0 1)^2 + (A 0 2)^2) ≤ (A 0 0)^2

/-- Every target load maps into this source's oriented cone. -/
def MapsCone [Ring K] [LE K] (μ ν : K) (A : Block K) : Prop :=
  ∀ f, InCone μ f → InCone ν (A *ᵥ f)

/-- A dual normal row and one real multiplier for the whole block. -/
def BlockCertificate (μ ν : ℝ) (A : Block ℝ) : Prop :=
  NormalCondition μ A ∧ ∃ l : ℝ, 0 ≤ l ∧ (slack μ ν A l).PosSemidef

private def quad {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℝ) : ℝ :=
  v ⬝ᵥ (M *ᵥ v)

private theorem quad_line {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x y : n → ℝ) (t : ℝ) :
    quad M (x + t • y) = quad M x + ((x ⬝ᵥ (M *ᵥ y)) + (y ⬝ᵥ (M *ᵥ x))) * t +
      quad M y * t^2 := by
  simp only [quad, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

/-- On a plane through a positive and a negative direction, the null cone
meets the line at parameters of opposite signs with product `a / d`. -/
private theorem opposite_roots (a b d : ℝ) (ha : 0 < a) (hd : d < 0) :
    ∃ p m : ℝ, 0 < p ∧ m < 0 ∧ p*m = a/d ∧ a+b*p+d*p^2 = 0 ∧ a+b*m+d*m^2 = 0 := by
  let h := -d
  let c := b / (2*h)
  let v := a / h
  let s := Real.sqrt (c^2 + v)
  have hh : 0 < h := neg_pos.mpr hd
  have hv : 0 < v := div_pos ha hh
  have hs : s^2 = c^2+v := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hc : 2*h*c = b := by dsimp [c]; field_simp
  have hav : h*v = a := by dsimp [v]; field_simp
  have root (t : ℝ) (ht : (t-c)^2 = c^2+v) : a+b*t+d*t^2 = 0 := by
    rw [← hav, ← hc, show d = -h by simp [h]]
    linear_combination -h*ht
  refine ⟨c+s, c-s, ?_, ?_, ?_, root _ ?_, root _ ?_⟩
  · by_contra! hn
    nlinarith only [hs, hv, mul_nonneg (neg_nonneg.mpr hn) (by linarith only [hn, hs0] : 0 ≤ s-c)]
  · by_contra! hn
    nlinarith only [hs, hv, mul_nonneg hn (by linarith only [hn, hs0] : 0 ≤ c+s)]
  · calc (c+s)*(c-s) = c^2-s^2 := by ring
         _ = -v := by linarith only [hs]
         _ = a/d := by simp [v, h, div_neg]
  · linear_combination hs
  · linear_combination hs

/-- Evaluating a second quadratic at the two null directions cancels its
mixed term and orders the slopes of the two forms. -/
private theorem ratio_le {n : Type*} [Fintype n] (J C : Matrix n n ℝ)
    (valid : ∀ z, quad J z = 0 → 0 ≤ quad C z) (x y : n → ℝ)
    (hx : 0 < quad J x) (hy : quad J y < 0) : quad C y / quad J y ≤ quad C x / quad J x := by
  obtain ⟨p, m, hp, hm, product, jp, jm⟩ := opposite_roots (quad J x)
    ((x ⬝ᵥ (J *ᵥ y)) + (y ⬝ᵥ (J *ᵥ x))) (quad J y) hx hy
  have atRoot (t : ℝ) (h : quad J x + ((x ⬝ᵥ (J *ᵥ y)) + (y ⬝ᵥ (J *ᵥ x))) * t +
      quad J y * t^2 = 0) := valid (x+t•y) (by rw [quad_line, h])
  have cp := atRoot p jp
  have cm := atRoot m jm
  rw [quad_line] at cp cm
  have combined := add_nonneg (mul_nonneg (neg_nonneg.mpr hm.le) cp) (mul_nonneg hp.le cm)
  have h : 0 ≤ (p-m)*(quad C x - (p*m)*quad C y) := by linarith only [combined]
  have h' := nonneg_of_mul_nonneg_right h (sub_pos.mpr (hm.trans hp))
  rw [product] at h'
  apply (le_div_iff₀ hx).mpr
  linarith only [show quad C y / quad J y * quad J x = quad J x / quad J y * quad C y by ring, h']

/-- A quadratic form nonnegative on the zero set of an indefinite form is
bounded below by a real multiple of that form. -/
theorem multiplier_of_null_nonnegative {n : Type*} [Fintype n] (J C : Matrix n n ℝ)
    (positive : ∃ x, 0 < x ⬝ᵥ (J *ᵥ x)) (negative : ∃ x, x ⬝ᵥ (J *ᵥ x) < 0)
    (valid : ∀ x, x ⬝ᵥ (J *ᵥ x) = 0 → 0 ≤ x ⬝ᵥ (C *ᵥ x)) :
    ∃ l : ℝ, ∀ x, l * (x ⬝ᵥ (J *ᵥ x)) ≤ x ⬝ᵥ (C *ᵥ x) := by
  change ∃ x, 0 < quad J x at positive
  change ∃ x, quad J x < 0 at negative
  change ∃ l : ℝ, ∀ x, l * quad J x ≤ quad C x
  let slopes : Set ℝ := {r | ∃ y, quad J y < 0 ∧ r = quad C y / quad J y}
  obtain ⟨x₀, hx₀⟩ := positive
  obtain ⟨y₀, hy₀⟩ := negative
  have nonempty : slopes.Nonempty := ⟨_, y₀, hy₀, rfl⟩
  have upper (x : n → ℝ) (hx : 0 < quad J x) : ∀ r ∈ slopes, r ≤ quad C x / quad J x := by
    rintro r ⟨y, hy, rfl⟩
    exact ratio_le J C valid x y hx hy
  have bounded : BddAbove slopes := ⟨_, upper x₀ hx₀⟩
  refine ⟨sSup slopes, fun x => ?_⟩
  rcases lt_trichotomy (quad J x) 0 with hx | hx | hx
  · apply (div_le_iff_of_neg hx).mp
    exact le_csSup bounded (show quad C x / quad J x ∈ slopes from ⟨x, hx, rfl⟩)
  · rw [hx, mul_zero]
    exact valid x hx
  · exact (le_div_iff₀ hx).mp (csSup_le nonempty (upper x hx))

/-- Homogeneous one-constraint quadratic separation with a strictly
positive direction for the constraining form. -/
private theorem multiplier_of_nonnegative {n : Type*} [Fintype n] (J C : Matrix n n ℝ)
    (interior : ∃ x, 0 < quad J x) (valid : ∀ x, 0 ≤ quad J x → 0 ≤ quad C x) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ x, l * quad J x ≤ quad C x := by
  let lower : Set ℝ := {r | r = 0 ∨ ∃ y, quad J y < 0 ∧ r = quad C y / quad J y}
  have zero : (0 : ℝ) ∈ lower := Or.inl rfl
  have upper (x : n → ℝ) (hx : 0 < quad J x) : ∀ r ∈ lower, r ≤ quad C x / quad J x := by
    rintro r (rfl | ⟨y, hy, rfl⟩)
    · exact div_nonneg (valid x hx.le) hx.le
    · exact ratio_le J C (fun z hz => valid z hz.ge) x y hx hy
  obtain ⟨x₀, hx₀⟩ := interior
  have bounded : BddAbove lower := ⟨_, upper x₀ hx₀⟩
  refine ⟨sSup lower, le_csSup bounded zero, fun x => ?_⟩
  rcases lt_trichotomy (quad J x) 0 with hx | hx | hx
  · apply (div_le_iff_of_neg hx).mp
    exact le_csSup bounded (show quad C x / quad J x ∈ lower from Or.inr ⟨x, hx, rfl⟩)
  · rw [hx, mul_zero]
    exact valid x hx.ge
  · exact (le_div_iff₀ hx).mp (csSup_le ⟨0, zero⟩ (upper x hx))

private theorem quad_coneMatrix (μ : ℝ) (f : Vec3 ℝ) :
    quad (coneMatrix μ) f = (μ*f 0)^2 - ((f 1)^2+(f 2)^2) := by
  simp [quad, coneMatrix, mulVec, dotProduct, diagonal_apply, Fin.sum_univ_three,
    Matrix.cons_val_two]
  ring

private theorem inCone_iff (μ : ℝ) (f : Vec3 ℝ) :
    InCone μ f ↔ 0 ≤ f 0 ∧ 0 ≤ quad (coneMatrix μ) f := by
  rw [quad_coneMatrix, sub_nonneg]
  rfl

private theorem normal_row (A : Block ℝ) (f : Vec3 ℝ) :
    (A *ᵥ f) 0 = A 0 0*f 0 + A 0 1*f 1 + A 0 2*f 2 := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

private theorem normalCondition_iff (μ : ℝ) (hμ : 0 < μ) (A : Block ℝ) :
    NormalCondition μ A ↔ ∀ f, InCone μ f → 0 ≤ (A *ᵥ f) 0 := by
  let a := A 0 0
  let b := A 0 1
  let c := A 0 2
  constructor
  · rintro ⟨ha, h⟩ f hf
    have bound : (b*f 1+c*f 2)^2 ≤ (a*f 0)^2 := calc
      _ ≤ (b^2+c^2)*((f 1)^2+(f 2)^2) := by nlinarith only [sq_nonneg (b*f 2-c*f 1)]
      _ ≤ (b^2+c^2)*(μ*f 0)^2 := mul_le_mul_of_nonneg_left hf.2 (by positivity)
      _ = (μ^2*(b^2+c^2))*(f 0)^2 := by ring
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    have absBound := sq_le_sq.mp bound
    rw [abs_of_nonneg (mul_nonneg ha hf.1)] at absBound
    rw [normal_row]
    change 0 ≤ a*f 0 + b*f 1 + c*f 2
    linarith only [neg_le_abs (b*f 1+c*f 2), absBound]
  · intro h
    have axis : InCone μ ![1,0,0] := by
      change (0 : ℝ) ≤ 1 ∧ 0^2+0^2 ≤ (μ*1)^2
      simpa using sq_nonneg μ
    have ha : 0 ≤ a := by simpa [normal_row] using h _ axis
    let r := Real.sqrt (b^2+c^2)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r^2 = b^2+c^2 := Real.sq_sqrt (by positivity)
    have rim : InCone μ ![r, -μ*b, -μ*c] := by
      refine ⟨hr, ?_⟩
      change (-μ*b)^2+(-μ*c)^2 ≤ (μ*r)^2
      rw [mul_pow μ r, hr2]
      exact le_of_eq (by ring)
    have fit := h _ rim
    rw [normal_row] at fit
    change 0 ≤ a*r + b*(-μ*b) + c*(-μ*c) at fit
    have bound : μ*r ≤ a := by
      rcases hr.eq_or_lt with hz | hr'
      · simpa [← hz] using ha
      · apply le_of_mul_le_mul_right (a := r) _ hr'
        nlinarith only [fit, show μ*r^2 = μ*(b^2+c^2) by rw [hr2]]
    refine ⟨ha, ?_⟩
    change μ^2*(b^2+c^2) ≤ a^2
    rw [← hr2, ← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg hμ.le hr) ha).mpr bound

private theorem quad_gram (ν : ℝ) (A : Block ℝ) (f : Vec3 ℝ) :
    quad (energyGram (coneMatrix ν) A) f = quad (coneMatrix ν) (A *ᵥ f) := by
  rw [quad, energyGram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec f, vecMul_transpose]
  rfl

private theorem slack_posSemidef_iff (μ ν : ℝ) (A : Block ℝ) (l : ℝ) :
    (slack μ ν A l).PosSemidef ↔
      ∀ f, l * quad (coneMatrix μ) f ≤ quad (energyGram (coneMatrix ν) A) f := by
  have symm (r : ℝ) : (coneMatrix r).IsSymm := isSymm_diagonal _
  have gram : (energyGram (coneMatrix ν) A).IsHermitian := by
    simpa only [energyGram, conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul A (isHermitian_iff_isSymm.2 (symm ν))
  have herm : (slack μ ν A l).IsHermitian := isHermitian_iff_isSymm.2
    ((isHermitian_iff_isSymm.1 gram).sub ((symm μ).smul l))
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right herm]
  simp only [star_trivial, slack, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg, quad]

/-- For a positive target coefficient, the normal-row test and a single
nonnegative scalar multiplier characterize preservation of all real loads.
The squared cone inequality depends only on the square of the source
coefficient. The rational checker below admits nonnegative source values. -/
theorem mapsCone_iff_certificate (μ ν : ℝ) (hμ : 0 < μ) (A : Block ℝ) :
    MapsCone μ ν A ↔ BlockCertificate μ ν A := by
  constructor
  · intro maps
    refine ⟨(normalCondition_iff μ hμ A).mpr (fun f hf => (maps f hf).1), ?_⟩
    have interior : ∃ f, 0 < quad (coneMatrix μ) f := by
      refine ⟨![1,0,0], ?_⟩
      simpa [quad_coneMatrix] using sq_pos_of_pos hμ
    have valid (f : Vec3 ℝ) (hf : 0 ≤ quad (coneMatrix μ) f) :
        0 ≤ quad (energyGram (coneMatrix ν) A) f := by
      rw [quad_gram]
      rcases le_total 0 (f 0) with hn | hn
      · exact ((inCone_iff ν _).mp (maps f ((inCone_iff μ f).mpr ⟨hn, hf⟩))).2
      · have even (M : Block ℝ) (x : Vec3 ℝ) : quad M (-x) = quad M x := by
          simp only [quad, mulVec_neg, neg_dotProduct_neg]
        have negFit := maps (-f) ((inCone_iff μ _).mpr ⟨neg_nonneg.mpr hn, (even _ f).symm ▸ hf⟩)
        simpa only [mulVec_neg, even] using ((inCone_iff ν _).mp negFit).2
    obtain ⟨l, hl, bound⟩ := multiplier_of_nonnegative _ _ interior valid
    exact ⟨l, hl, (slack_posSemidef_iff μ ν A l).mpr bound⟩
  · rintro ⟨normal, l, hl, psd⟩ f hf
    refine (inCone_iff ν _).mpr ⟨(normalCondition_iff μ hμ A).mp normal f hf, ?_⟩
    rw [← quad_gram]
    exact (mul_nonneg hl ((inCone_iff μ f).mp hf).2).trans
      ((slack_posSemidef_iff μ ν A l).mp psd f)

/-- Resultant conservation is one matrix equality. Each source uses its
own coefficient and its own quadratic multiplier. -/
theorem scatter_iff_certificates [Fintype I] (μ : ℝ) (hμ : 0 < μ) (ν : I → ℝ) (A : I → Block ℝ) :
    (ConservesResultant A ∧ ∀ i, MapsCone μ (ν i) (A i)) ↔
      ConservesResultant A ∧ ∀ i, BlockCertificate μ (ν i) (A i) := by
  simp only [mapsCone_iff_certificate μ _ hμ]

/-- The zero-friction target consists of the nonnegative normal ray. -/
theorem mapsCone_zero_iff (ν : ℝ) (A : Block ℝ) :
    MapsCone 0 ν A ↔ InCone ν (A *ᵥ ![1,0,0]) := by
  constructor
  · intro h
    exact h _ (by norm_num [InCone, Matrix.cons_val_two])
  · intro ray f hf
    have h : (f 1)^2 + (f 2)^2 ≤ 0 := by simpa using hf.2
    have first : f 1 = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith only [h, sq_nonneg (f 2)]) (sq_nonneg _))
    have second : f 2 = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith only [h, sq_nonneg (f 1)]) (sq_nonneg _))
    have shape : f = f 0 • ![1,0,0] := by
      funext j
      fin_cases j <;> simp [Matrix.cons_val_two, first, second]
    rw [shape, mulVec_smul]
    refine ⟨mul_nonneg hf.1 ray.1, ?_⟩
    let g := A *ᵥ ![1,0,0]
    change (f 0*g 1)^2+(f 0*g 2)^2 ≤ (ν*(f 0*g 0))^2
    nlinarith only [mul_le_mul_of_nonneg_left ray.2 (sq_nonneg (f 0))]

/-- A proposed exact multiplier and a rational three-row diagonal Gram
factor. Zero pivots are allowed. -/
structure RationalWitness where
  multiplier : ℚ
  rows : Block ℚ
  pivots : Vec3 ℚ

/-- Finite replay for a positive target coefficient and a nonnegative
source coefficient. Acceptance uses rational comparisons and identities. -/
def checkBlock (μ ν : ℚ) (A : Block ℚ) (w : RationalWitness) : Bool :=
  @decide (0 < μ ∧ 0 ≤ ν ∧ NormalCondition μ A ∧ 0 ≤ w.multiplier ∧
    NonnegativeDiagonalFactor (slack μ ν A w.multiplier) w.rows w.pivots) (by
      unfold NormalCondition NonnegativeDiagonalFactor
      infer_instance)

/-- Check force balance and one proposed witness per source. -/
def checkScatter [Fintype I] (μ : ℚ) (ν : I → ℚ) (A : I → Block ℚ) (w : I → RationalWitness) :
    Bool := decide ((∑ i, A i) = 1 ∧ ∀ i, checkBlock μ (ν i) (A i) (w i) = true)

private theorem real_coneMatrix (r : ℚ) : realMatrix (coneMatrix r) = coneMatrix (r : ℝ) := by
  unfold realMatrix coneMatrix
  rw [diagonal_map (map_zero (Rat.castHom ℝ))]
  congr 1
  funext i
  fin_cases i <;> norm_num [Matrix.cons_val_two]

private theorem real_slack (μ ν : ℚ) (A : Block ℚ) (l : ℚ) :
    realMatrix (slack μ ν A l) = slack (μ : ℝ) ν (realMatrix A) l := by
  let φ : Block ℚ →+* Block ℝ := (Rat.castHom ℝ).mapMatrix
  change φ (Aᵀ * coneMatrix ν * A - l • coneMatrix μ) = _
  rw [map_sub, map_mul, map_mul]
  have scaled : φ (l • coneMatrix μ) = (l : ℝ) • realMatrix (coneMatrix μ) :=
    Matrix.map_smul' (Rat.castHom ℝ) _ _ (map_mul _)
  rw [scaled, real_coneMatrix]
  change (realMatrix A)ᵀ * realMatrix (coneMatrix ν) * realMatrix A - _ = _
  rw [real_coneMatrix]
  rfl

/-- A supplied rational diagonal Gram certificate proves the assertion for
every real load. -/
theorem checkBlock_sound {μ ν : ℚ} {A : Block ℚ} {w : RationalWitness}
    (pass : checkBlock μ ν A w = true) : MapsCone (μ : ℝ) ν (realMatrix A) := by
  simp only [checkBlock, decide_eq_true_eq] at pass
  obtain ⟨hμ, _, ⟨ha, hb⟩, hl, factor⟩ := pass
  apply (mapsCone_iff_certificate _ _ (by exact_mod_cast hμ) _).mpr
  have psd := factor.real.posSemidef
  rw [real_slack] at psd
  refine ⟨⟨?_, ?_⟩, (w.multiplier : ℝ), by exact_mod_cast hl, psd⟩
  · change 0 ≤ (A 0 0 : ℝ)
    exact_mod_cast ha
  · change (μ : ℝ)^2 * ((A 0 1 : ℝ)^2 + (A 0 2 : ℝ)^2) ≤ (A 0 0 : ℝ)^2
    exact_mod_cast hb

theorem checkScatter_sound [Fintype I] {μ : ℚ} {ν : I → ℚ} {A : I → Block ℚ}
    {w : I → RationalWitness} (pass : checkScatter μ ν A w = true) :
    ConservesResultant (fun i => realMatrix (A i)) ∧
      ∀ i, MapsCone (μ : ℝ) (ν i) (realMatrix (A i)) := by
  unfold checkScatter at pass
  obtain ⟨force, blocks⟩ := of_decide_eq_true pass
  refine ⟨?_, fun i => checkBlock_sound (blocks i)⟩
  let φ : Block ℚ →+* Block ℝ := (Rat.castHom ℝ).mapMatrix
  change ∑ i, φ (A i) = 1
  rw [← map_sum, force, map_one]

/-- A rational target load can also replay an exclusion of this block. -/
def checkCounterexample (μ ν : ℚ) (A : Block ℚ) (f : Vec3 ℚ) : Bool :=
  @decide (0 < μ ∧ 0 ≤ ν ∧ InCone μ f ∧ ¬ InCone ν (A *ᵥ f)) (by unfold InCone; infer_instance)

theorem checkCounterexample_sound {μ ν : ℚ} {A : Block ℚ} {f : Vec3 ℚ}
    (pass : checkCounterexample μ ν A f = true) : ¬MapsCone (μ : ℝ) ν (realMatrix A) := by
  simp only [checkCounterexample, decide_eq_true_eq] at pass
  obtain ⟨_, _, target, bad⟩ := pass
  have castCone (r : ℚ) (v : Vec3 ℚ) : InCone (r : ℝ) (fun j => (v j : ℝ)) ↔ InCone r v := by
    unfold InCone
    dsimp only
    norm_cast
  intro maps
  apply bad
  apply (castCone _ _).mp
  have image : (fun j => ((A *ᵥ f) j : ℝ)) = realMatrix A *ᵥ (fun j => (f j : ℝ)) :=
    funext (RingHom.map_mulVec (Rat.castHom ℝ) A f)
  rw [image]
  exact maps _ ((castCone μ f).mpr target)

namespace Controls

def splitCoefficients : Fin 2 → ℚ := ![3/2, 2]

def splitBlocks : Fin 2 → Block ℚ :=
  ![diagonal ![1/2,3/4,0], diagonal ![1/2,1/4,1]]

def splitWitness : Fin 2 → RationalWitness :=
  ![⟨9/16, 1, ![0,0,9/16]⟩, ⟨1, 1, ![0,15/16,0]⟩]

/-- These non-scalar blocks have singular slack for unequal source
coefficients. Rational replay gives force balance and all-load real inclusion. -/
theorem split_scatter_admitted :
    checkScatter 1 splitCoefficients splitBlocks splitWitness = true ∧
    (∀ i, ¬∃ a : ℝ, realMatrix (splitBlocks i) = a • (1 : Block ℝ)) ∧
    ConservesResultant (fun i => realMatrix (splitBlocks i)) ∧
    ∀ i, MapsCone (1 : ℝ) (splitCoefficients i) (realMatrix (splitBlocks i)) := by
  have pass : checkScatter 1 splitCoefficients splitBlocks splitWitness = true := by decide +kernel
  refine ⟨pass, ?_, by simpa only [Rat.cast_one] using checkScatter_sound pass⟩
  rintro i ⟨a, h⟩
  have normal := congrArg (fun M : Block ℝ => M 0 0) h
  have first := congrArg (fun M : Block ℝ => M 1 1) h
  fin_cases i <;> norm_num [splitBlocks, realMatrix] at normal first <;> linarith

/-- The normal direction bounds each multiplier from above. The active
tangent attains the opposite bound, so the two multipliers are forced. -/
theorem split_multiplier_forced (i : Fin 2) (l : ℝ)
    (psd : (slack (1 : ℝ) (splitCoefficients i) (realMatrix (splitBlocks i)) l).PosSemidef) :
    l = ((splitWitness i).multiplier : ℝ) := by
  have normal := psd.diag_nonneg (i := 0)
  have first := psd.diag_nonneg (i := 1)
  have second := psd.diag_nonneg (i := 2)
  fin_cases i <;>
    norm_num [slack, energyGram, splitBlocks, splitCoefficients, splitWitness, coneMatrix,
      realMatrix, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply, Matrix.cons_val_two]
      at normal first second ⊢ <;> linarith

theorem split_no_common_multiplier :
    ¬∃ l : ℝ, ∀ i, (slack (1 : ℝ) (splitCoefficients i) (realMatrix (splitBlocks i)) l).PosSemidef := by
  rintro ⟨l, all⟩
  have first := split_multiplier_forced 0 l (all 0)
  have second := split_multiplier_forced 1 l (all 1)
  norm_num [splitWitness] at first second
  linarith

open UnilateralFrictionScatter.Controls (widerBlocks oblique)

/-- This target load is on the rim. Every multiplier leaves the same
strictly negative squared slack at the first source. -/
theorem wider_oblique_slack (l : ℝ) :
    let f := fun j => (oblique j : ℝ)
    f ⬝ᵥ (slack 1 2 (realMatrix (widerBlocks 0)) l *ᵥ f) = -213/400 := by
  dsimp only
  simp only [slack, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  change quad (energyGram (coneMatrix 2) _) _ - l * quad (coneMatrix 1) _ = _
  rw [quad_gram, quad_coneMatrix, quad_coneMatrix]
  norm_num [realMatrix, widerBlocks, oblique, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

/-- The four cardinal tests in the original fixture passed. The exact
oblique replay excludes every real slack multiplier and every proposed
family of rational witnesses. -/
theorem wider_scatter_excluded :
    checkCounterexample 1 2 (widerBlocks 0) oblique = true ∧
    (∀ l : ℝ, ¬(slack 1 2 (realMatrix (widerBlocks 0)) l).PosSemidef) ∧
    ¬BlockCertificate 1 2 (realMatrix (widerBlocks 0)) ∧
    ∀ w, checkScatter 1 (fun _ => 2) widerBlocks w = false := by
  have bad : checkCounterexample 1 2 (widerBlocks 0) oblique = true := by decide +kernel
  have noSlack (l : ℝ) (psd : (slack 1 2 (realMatrix (widerBlocks 0)) l).PosSemidef) : False := by
    have h := (posSemidef_iff_dotProduct_mulVec.mp psd).2 (fun j => (oblique j : ℝ))
    rw [star_trivial, wider_oblique_slack] at h
    norm_num at h
  refine ⟨bad, noSlack, fun ⟨_, l, _, psd⟩ => noSlack l psd, fun w => ?_⟩
  cases accepted : checkScatter 1 (fun _ => 2) widerBlocks w with
  | false => rfl
  | true => exact False.elim (checkCounterexample_sound bad ((checkScatter_sound accepted).2 0))

/-- Negating every force preserves the squared form exactly and reverses
the normal on the positive axis. -/
theorem reversed_normal_excluded :
    (slack 1 1 (-1 : Block ℝ) 1).PosSemidef ∧ ¬BlockCertificate 1 1 (-1 : Block ℝ) := by
  constructor
  · simpa [slack, energyGram] using (PosSemidef.zero : (0 : Block ℝ).PosSemidef)
  · intro h
    have normal := h.1.1
    norm_num at normal

end Controls

end Max.UnilateralFrictionCertificate

/-- info: 'Max.UnilateralFrictionCertificate.mapsCone_iff_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionCertificate.mapsCone_iff_certificate

/-- info: 'Max.UnilateralFrictionCertificate.scatter_iff_certificates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionCertificate.scatter_iff_certificates

/-- info: 'Max.UnilateralFrictionCertificate.mapsCone_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionCertificate.mapsCone_zero_iff

/-- info: 'Max.UnilateralFrictionCertificate.checkBlock_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionCertificate.checkBlock_sound

/-- info: 'Max.UnilateralFrictionCertificate.checkScatter_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionCertificate.checkScatter_sound

/-- info: 'Max.UnilateralFrictionCertificate.checkCounterexample_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionCertificate.checkCounterexample_sound

/-- info: 'Max.UnilateralFrictionCertificate.Controls.split_scatter_admitted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionCertificate.Controls.split_scatter_admitted

/-- info: 'Max.UnilateralFrictionCertificate.Controls.split_no_common_multiplier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionCertificate.Controls.split_no_common_multiplier

/-- info: 'Max.UnilateralFrictionCertificate.Controls.wider_scatter_excluded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionCertificate.Controls.wider_scatter_excluded

/-- info: 'Max.UnilateralFrictionCertificate.Controls.reversed_normal_excluded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionCertificate.Controls.reversed_normal_excluded
