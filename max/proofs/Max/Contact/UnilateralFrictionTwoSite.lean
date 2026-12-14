import Max.Contact.UnilateralFrictionSynthesis
import Mathlib.LinearAlgebra.CrossProduct

/-! # Force and moment balance for two friction sites

With displacement `d = p₁ − p₂`, a balanced first block consists of a scalar
share of the identity plus an arbitrary correction along `d`. This description
works over the field of the input coordinates.
-/

namespace Max.UnilateralFrictionTwoSite

open Matrix TransferRigidMotion UnilateralFrictionScatter UnilateralFrictionCertificate
open UnilateralFrictionSynthesis

set_option autoImplicit false

variable {K : Type*}

/-- The block sends each force to its share plus a correction parallel to the site line. -/
def lineBlock [Semiring K] (α : K) (d v : Vec3 K) : Block K :=
  α • (1 : Block K) + vecMulVec d v

theorem lineBlock_apply [CommRing K] (α : K) (d v f : Vec3 K) :
    lineBlock α d v *ᵥ f = α • f + (v ⬝ᵥ f) • d := by
  rw [lineBlock, add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec]
  rw [op_smul_eq_smul]

private theorem parallel_of_cross_zero [Field K] {d w : Vec3 K} (hd : d ≠ 0)
    (h : d ⨯₃ w = 0) : ∃ c : K, w = c • d := by
  by_contra! bad
  apply (crossProduct_ne_zero_iff_linearIndependent.mpr ?_) h
  exact (LinearIndependent.pair_iff' hd).mpr fun c eq => bad c eq.symm

/-- Exact affine reduction after eliminating the second block by force balance.
The target displacement and every column correction must lie on the site line. -/
theorem torque_iff_lineBlock [Field K] {d : Vec3 K} (hd : d ≠ 0) (e : Vec3 K) (A : Block K) :
    (∀ f, d ⨯₃ (A *ᵥ f) = e ⨯₃ f) ↔ ∃ α v, e = α • d ∧ A = lineBlock α d v := by
  constructor
  · intro h
    have pair : d ⨯₃ e = 0 := by
      funext j
      change (d ⨯₃ e) j = 0
      rw [← dotProduct_single_one (d ⨯₃ e) j, dotProduct_comm, triple_product_permutation,
        ← h, dot_self_cross]
    obtain ⟨α, he⟩ := parallel_of_cross_zero hd pair
    have ker (j : Fin 3) : d ⨯₃ ((A - α • (1 : Block K)).col j) = 0 := by
      rw [← mulVec_single_one, sub_mulVec, smul_mulVec, one_mulVec, map_sub, map_smul, h, he,
        LinearMap.map_smul₂, sub_self]
    choose v hv using fun j => parallel_of_cross_zero hd (ker j)
    refine ⟨α, v, he, ?_⟩
    ext i j
    have eq := congrFun (hv j) i
    change A i j - α * (1 : Block K) i j = v j * d i at eq
    change A i j = α * (1 : Block K) i j + d i * v j
    rw [mul_comm (d i)]
    exact sub_eq_iff_eq_add'.mp eq
  · rintro ⟨α, v, rfl, rfl⟩ f
    rw [lineBlock_apply, map_add, map_smul, map_smul, cross_self, smul_zero, add_zero,
      LinearMap.map_smul₂]


/-- The complete affine family in the original force and moment equations. -/
theorem balances_iff_linePair [Field K] (p : Fin 2 → Vec3 K) (q : Vec3 K)
    (A : Fin 2 → Block K) (distinct : p 0 ≠ p 1) :
    ConservesResultant A ∧ BalancesMoment p q A ↔
      ∃ α v, q - p 1 = α • (p 0 - p 1) ∧ A 0 = lineBlock α (p 0 - p 1) v ∧ A 1 = 1 - A 0 := by
  have eqn (force : ConservesResultant A) :
      BalancesMoment p q A ↔ ∀ f, (p 0 - p 1) ⨯₃ (A 0 *ᵥ f) = (q - p 1) ⨯₃ f := by
    rw [← balancesMoment_at_iff p q (p 1) A force]
    simp only [BalancesMoment, Fin.sum_univ_two, sub_self,
      show momentMatrix (0 : Vec3 K) = 0 by ext i j; fin_cases i <;> fin_cases j <;> simp [momentMatrix],
      Matrix.zero_mul, add_zero]
    constructor
    · intro h f
      have eq := congrArg (fun (M : Block K) => M *ᵥ f) h
      simpa only [← mulVec_mulVec, momentMatrix_mulVec, cross, cross_apply] using eq
    · intro h
      apply ext_of_mulVec_single
      intro j
      simpa only [← mulVec_mulVec, momentMatrix_mulVec, cross, cross_apply] using h (Pi.single j 1)
  have hd : p 0 - p 1 ≠ 0 := sub_ne_zero.mpr distinct
  constructor
  · rintro ⟨force, moment⟩
    obtain ⟨α,v,he,ha⟩ := (torque_iff_lineBlock hd _ _).mp ((eqn force).mp moment)
    refine ⟨α,v,he,ha,?_⟩
    change ∑ i, A i = 1 at force
    rw [Fin.sum_univ_two] at force
    exact eq_sub_of_add_eq' force
  · rintro ⟨α,v,he,ha,hb⟩
    have force : ConservesResultant A := by simp [ConservesResultant, Fin.sum_univ_two, hb]
    exact ⟨force, (eqn force).mpr ((torque_iff_lineBlock hd _ _).mpr ⟨α,v,he,ha⟩)⟩

/-- In a frame with tangent axis along the site displacement, the block has a
single scalar correction to the normal and `k` times that correction along
the first tangent. The second tangent retains its scalar share. -/
def ChartMaps [Field K] [LinearOrder K] (μ ν α k a b c : K) : Prop :=
  ∀ n x y : K, 0 ≤ n → x^2 + y^2 ≤ (μ*n)^2 →
    let r := a*n+b*x+c*y
    0 ≤ α*n+r ∧ (α*x+k*r)^2+(α*y)^2 ≤ (ν*(α*n+r))^2

section Geometry

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every unit tangent direction supports the circular cone. -/
theorem support_bound {ν n x y u v : K} (hν : 0 ≤ ν) (hn : 0 ≤ n)
    (hq : x^2+y^2 ≤ (ν*n)^2) (unit : u^2+v^2=1) : u*x+v*y ≤ ν*n := by
  have sq : (u*x+v*y)^2 ≤ (ν*n)^2 := calc
    _ ≤ (u^2+v^2)*(x^2+y^2) := by nlinarith only [sq_nonneg (u*y-v*x)]
    _ ≤ _ := by rw [unit, one_mul]; exact hq
  have absBound := sq_le_sq.mp sq
  rw [abs_of_nonneg (mul_nonneg hν hn)] at absBound
  exact (le_abs_self _).trans absBound

private theorem x_bounds {μ n x y : K} (hμ : 0 ≤ μ) (hn : 0 ≤ n)
    (hq : x^2+y^2 ≤ (μ*n)^2) : 0 ≤ μ*n+x ∧ 0 ≤ μ*n-x := by
  have left := support_bound (u := -1) (v := 0) hμ hn hq (by ring)
  have right := support_bound (u := 1) (v := 0) hμ hn hq (by ring)
  constructor <;> linarith

/-- A linear form nonnegative at the two rim endpoints is nonnegative on
the full interval at every normal load. -/
private theorem chord_nonneg {μ n x a b : K} (hμ : 0 < μ) (hx : 0 ≤ μ*n+x ∧ 0 ≤ μ*n-x)
    (right : 0 ≤ a+b*μ) (left : 0 ≤ a-b*μ) : 0 ≤ a*n+b*x := by
  apply nonneg_of_mul_nonneg_right (a := 2*μ) _ (by positivity)
  nlinarith only [mul_nonneg hx.1 right, mul_nonneg hx.2 left]

/-- Adding a nonnegative load along a site direction inside the output cone
leaves the output admissible. -/
private theorem add_direction {ν k n x y m : K} (hk : 0 ≤ k) (hkν : k ≤ ν)
    (hn : 0 ≤ n) (hq : x^2+y^2 ≤ (ν*n)^2) (hm : 0 ≤ m) :
    0 ≤ n+m ∧ (x+k*m)^2+y^2 ≤ (ν*(n+m))^2 := by
  have hν := hk.trans hkν
  have hx := support_bound (u := 1) (v := 0) hν hn hq (by ring)
  have hxn : x ≤ ν*n := by simpa using hx
  have cross : 0 ≤ ν^2*n-k*x := by
    nlinarith only [mul_le_mul_of_nonneg_left hxn hk,
      mul_nonneg (sub_nonneg.mpr hkν) (mul_nonneg hν hn)]
  refine ⟨add_nonneg hn hm,?_⟩
  nlinarith only [hq, mul_nonneg hm cross,
    mul_nonneg (sq_nonneg m) (mul_nonneg (sub_nonneg.mpr hkν) (add_nonneg hν hk))]

/-- Rational coefficients for the correction on a narrow source. Here `s`
is the sign of its share, `c` the magnitude and `z` the squared tangent slope. -/
def chordNormal (μ ν s c z : K) : K := c*(μ-s*ν)*ν/(ν^2-z)

def chordTangent (μ ν s c z : K) : K := c*(μ-s*ν)*s/(μ*(ν^2-z))

private theorem chord_endpoints {μ ν k s c : K} (hμ : 0 < μ) (hk : 0 ≤ k) (hkν : k < ν)
    (hs : s = 1 ∨ s = -1) :
    let a := chordNormal μ ν s c (k^2)
    let b := chordTangent μ ν s c (k^2) * k
    (a+b*μ)*(ν-s*k)=c*(μ-s*ν) ∧ (a-b*μ)*(ν+s*k)=c*(μ-s*ν) := by
  have den : 0 < ν^2-k^2 := by nlinarith only [mul_pos (sub_pos.mpr hkν) (by linarith : 0 < ν+k)]
  rcases hs with rfl | rfl <;>
    simp only [chordNormal, chordTangent] <;> constructor <;> field_simp [hμ.ne', den.ne'] <;> ring

/-- The endpoint chord maps the entire target cone into the narrow source,
even when the scalar share is negative. -/
theorem chartMaps_chord {μ ν k s c : K} (hν : 0 < ν) (hμν : ν < μ)
    (hk : 0 ≤ k) (hkν : k < ν) (hc : 0 ≤ c) (hs : s = 1 ∨ s = -1) :
    ChartMaps μ ν (s*c) k (chordNormal μ ν s c (k^2)) (chordTangent μ ν s c (k^2)*k) 0 := by
  have hμ := hν.trans hμν
  have den : 0 < ν^2-k^2 := by nlinarith only [mul_pos (sub_pos.mpr hkν) (by linarith : 0 < ν+k)]
  have musq : 0 ≤ μ^2-ν^2 := by nlinarith only [mul_pos (sub_pos.mpr hμν) (by linarith : 0 < μ+ν)]
  let a := chordNormal μ ν s c (k^2)
  let b := chordTangent μ ν s c (k^2)*k
  obtain ⟨right,left⟩ := chord_endpoints (c := c) hμ hk hkν hs
  change (a+b*μ)*(ν-s*k)=_ at right
  change (a-b*μ)*(ν+s*k)=_ at left
  have ends : 0 ≤ (s*c+a)+b*μ ∧ 0 ≤ (s*c+a)-b*μ := by
    constructor
    · apply nonneg_of_mul_nonneg_left (b := ν-s*k) _ (by rcases hs with rfl | rfl <;> linarith)
      have id : ((s*c+a)+b*μ)*(ν-s*k)=c*(μ-k) := by
        rcases hs with rfl | rfl <;> linear_combination right
      rw [id]
      exact mul_nonneg hc (by linarith)
    · apply nonneg_of_mul_nonneg_left (b := ν+s*k) _ (by rcases hs with rfl | rfl <;> linarith)
      have id : ((s*c+a)-b*μ)*(ν+s*k)=c*(μ+k) := by
        rcases hs with rfl | rfl <;> linear_combination left
      rw [id]
      exact mul_nonneg hc (by linarith)
  intro n x y hn hq
  change 0 ≤ s*c*n+(a*n+b*x+0*y) ∧ _ ≤ _
  refine ⟨by simpa only [zero_mul, add_zero, add_mul, add_assoc] using
    chord_nonneg hμ (x_bounds hμ.le hn hq) ends.1 ends.2,?_⟩
  let L := c^2*ν^2*(μ^2-k^2)/(μ^2*(ν^2-k^2))
  let P := c^2*k^2*(μ^2-ν^2)/(μ^2*(ν^2-k^2))
  have hL : 0 ≤ L := by
    dsimp [L]
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (sq_nonneg _) den.le)
  have hP : 0 ≤ P := div_nonneg (mul_nonneg (by positivity) musq) (mul_nonneg (sq_nonneg _) den.le)
  have ident : (ν*(s*c*n+(a*n+b*x+0*y)))^2 -
      ((s*c*x+k*(a*n+b*x+0*y))^2+(s*c*y)^2) =
      L*((μ*n)^2-(x^2+y^2))+P*y^2 := by
    rcases hs with rfl | rfl <;>
      dsimp [L,P,a,b,chordNormal,chordTangent] <;> field_simp [hμ.ne', den.ne'] <;> ring
  exact sub_nonneg.mp (ident ▸ add_nonneg (mul_nonneg hL (sub_nonneg.mpr hq)) (mul_nonneg hP (sq_nonneg y)))


/-- Necessity of the chord for a pair. The wide source can take the load
released by replacing any admissible narrow block with the endpoint chord. -/
theorem chartMaps_wide_complement {μ ν ω k s c a b w : K} (hν : 0 < ν) (hμν : ν < μ)
    (hω : μ ≤ ω) (hk : 0 ≤ k) (hkν : k < ν) (hs : s = 1 ∨ s = -1)
    (narrow : ChartMaps μ ν (s*c) k a b w)
    (wide : ChartMaps μ ω (1-s*c) k (-a) (-b) (-w)) :
    ChartMaps μ ω (1-s*c) k (-chordNormal μ ν s c (k^2)) (-(chordTangent μ ν s c (k^2)*k)) 0 := by
  let A := chordNormal μ ν s c (k^2)
  let B := chordTangent μ ν s c (k^2)*k
  have hμ := hν.trans hμν
  obtain ⟨rA,lA⟩ := chord_endpoints (c := c) hμ hk hkν hs
  change (A+B*μ)*(ν-s*k)=_ at rA
  change (A-B*μ)*(ν+s*k)=_ at lA
  have right := narrow 1 μ 0 (by norm_num) (by simp)
  have left := narrow 1 (-μ) 0 (by norm_num) (by simp)
  have hr := support_bound (u := s) (v := 0) hν.le right.1 right.2
    (by rcases hs with rfl | rfl <;> ring)
  have hl := support_bound (u := -s) (v := 0) hν.le left.1 left.2
    (by rcases hs with rfl | rfl <;> ring)
  have rDiff : 0 ≤ (a-A)+(b-B)*μ := by
    apply nonneg_of_mul_nonneg_left (b := ν-s*k) _ (by rcases hs with rfl | rfl <;> linarith)
    rcases hs with rfl | rfl <;> nlinarith only [hr,rA]
  have lDiff : 0 ≤ (a-A)-(b-B)*μ := by
    apply nonneg_of_mul_nonneg_left (b := ν+s*k) _ (by rcases hs with rfl | rfl <;> linarith)
    rcases hs with rfl | rfl <;> nlinarith only [hl,lA]
  intro n x y hn hq
  obtain ⟨z,hz,hzsq⟩ : ∃ z : K, 0 ≤ w*z ∧ z^2=y^2 := by
    by_cases h : 0 ≤ w*y
    · exact ⟨y,h,rfl⟩
    · exact ⟨-y,by rw [mul_neg]; linarith,by ring⟩
  let m := (a-A)*n+(b-B)*x+w*z
  have hm : 0 ≤ m := add_nonneg (chord_nonneg hμ (x_bounds hμ.le hn hq) rDiff lDiff) hz
  obtain ⟨wn,wq⟩ := wide n x z hn (hzsq ▸ hq)
  obtain ⟨sn,sq⟩ := add_direction hk (hkν.le.trans (hμν.le.trans hω)) wn wq hm
  change 0 ≤ (1-s*c)*n+(-A*n + -B*x + 0*y) ∧ _ ≤ _
  have normEq : (1-s*c)*n+(-a*n + -b*x + -w*z)+m = (1-s*c)*n+(-A*n + -B*x + 0*y) := by
    dsimp [m]; ring
  have tangEq : (1-s*c)*x+k*(-a*n + -b*x + -w*z)+k*m =
      (1-s*c)*x+k*(-A*n + -B*x + 0*y) := by dsimp [m]; ring
  rw [normEq] at sn sq
  rw [tangEq, mul_pow (1-s*c) z, hzsq, ← mul_pow] at sq
  exact ⟨sn,sq⟩


/-- A genuinely tilted direction makes the normal-axis harmonic budget
strict for a positive narrow share. The perpendicular rim load fixes the
transverse components and charges the necessary displacement in the first tangent. -/
theorem chart_harmonic_strict {μ ν ω k α a b w : K} (hν : 0 < ν) (hμν : ν < μ)
    (hω : 0 < ω) (hk : 0 < k) (hα : 0 < α) (narrow : ChartMaps μ ν α k a b w)
    (wide : ChartMaps μ ω (1-α) k (-a) (-b) (-w)) :
    α*μ/ν+(1-α)*μ/ω < 1 := by
  let r := a+w*μ
  obtain ⟨n0,q0⟩ := narrow 1 0 μ (by norm_num) (by simp)
  obtain ⟨n1,q1⟩ := wide 1 0 μ (by norm_num) (by simp)
  have s0 := support_bound (u := 0) (v := 1) hν.le n0 q0 (by ring)
  have s1 := support_bound (u := 0) (v := 1) hω.le n1 q1 (by ring)
  have h0 : α*μ/ν ≤ α+r := (div_le_iff₀ hν).mpr (by dsimp [r]; linarith only [s0])
  have h1 : (1-α)*μ/ω ≤ (1-α)-r := (div_le_iff₀ hω).mpr (by dsimp [r]; linarith only [s1])
  have strict : α*μ/ν < α+r := by
    by_contra! reverse
    have same : α*μ=ν*(α+r) := by rw [mul_comm ν, ← div_eq_iff hν.ne']; exact le_antisymm h0 reverse
    have hr : 0 < r := by
      apply pos_of_mul_pos_right (a := ν) _ hν.le
      nlinarith only [same,mul_pos hα (sub_pos.mpr hμν)]
    have cone : (k*r)^2+(α*μ)^2 ≤ (ν*(α+r))^2 := by simpa [r] using q0
    rw [← same] at cone
    linarith only [cone, sq_pos_of_pos (mul_pos hk hr)]
  linarith only [strict,h1]

end Geometry

/-- A nonzero share sent to a strictly narrower source forces the site
direction to lie strictly inside that source cone. This includes the
boundary `k = ν`. -/
theorem chart_narrow_slope_lt {μ ν k s c a b w : ℝ} (hν : 0 < ν) (hμν : ν < μ)
    (hc : 0 < c) (hs : s = 1 ∨ s = -1) (narrow : ChartMaps μ ν (s*c) k a b w) : k < ν := by
  by_contra! h
  have hk : 0 < k := hν.trans_le h
  let u := ν/k
  have hu : u*k=ν := div_mul_cancel₀ _ hk.ne'
  have hu0 : 0 ≤ u := div_nonneg hν.le hk.le
  have hu1 : u ≤ 1 := (div_le_one hk).mpr h
  let v := Real.sqrt (1-u^2)
  have unit : u^2+v^2=1 := by
    have hv := Real.sq_sqrt (show 0 ≤ 1-u^2 by nlinarith only [mul_nonneg (sub_nonneg.mpr hu1) (by linarith : 0 ≤ 1+u)])
    dsimp [v]; linarith
  have rim : (s*μ*u)^2+(s*μ*v)^2 ≤ (μ*1)^2 := by
    rcases hs with rfl | rfl <;> linear_combination μ^2*unit
  let r := a*1+b*(s*μ*u)+w*(s*μ*v)
  obtain ⟨hn,hq⟩ := narrow 1 (s*μ*u) (s*μ*v) (by norm_num) rim
  have bound := support_bound hν.le hn hq unit
  change u*(s*c*(s*μ*u)+k*r)+v*(s*c*(s*μ*v)) ≤ ν*(s*c*1+r) at bound
  have ident : u*(s*c*(s*μ*u)+k*r)+v*(s*c*(s*μ*v)) =
      c*μ+ν*r := calc
    _ = c*μ*(u^2+v^2)+(u*k)*r := by rcases hs with rfl | rfl <;> ring
    _ = _ := by rw [unit, hu, mul_one]
  rw [ident] at bound
  rcases hs with rfl | rfl <;> nlinarith only [bound, mul_pos hc (sub_pos.mpr hμν), mul_pos hc hν]


/-- Normalize the nonzero normal displacement to one. The two tangent entries
are rational whenever the site coordinates are rational. -/
def siteDirection [One K] (t₁ t₂ : K) : Vec3 K := ![1,t₁,t₂]

/-- The canonical row expressed in the registered frame. Only the squared slope
enters the denominators, so the unit tangent axis need never be rational. -/
def chordRow [Field K] [LinearOrder K] (μ ν s c t₁ t₂ : K) : Vec3 K :=
  let z := t₁^2+t₂^2
  ![chordNormal μ ν s c z, chordTangent μ ν s c z*t₁, chordTangent μ ν s c z*t₂]

private def frameLoad [Ring K] (u v n x y : K) : Vec3 K := ![n,u*x-v*y,v*x+u*y]

private theorem frameCone_iff [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {u v : K} (unit : u^2+v^2=1) (μ n x y : K) :
    InCone μ (frameLoad u v n x y) ↔ 0 ≤ n ∧ x^2+y^2 ≤ (μ*n)^2 := by
  change 0 ≤ n ∧ (u*x-v*y)^2+(v*x+u*y)^2 ≤ (μ*n)^2 ↔ _
  rw [show (u*x-v*y)^2+(v*x+u*y)^2 = x^2+y^2 by linear_combination (x^2+y^2)*unit]

/-- Equivalence between the registered block and a unit tangent frame. -/
theorem mapsCone_lineBlock_chart [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {u v : K} (unit : u^2+v^2=1) (μ ν α k : K) (w : Vec3 K) :
    MapsCone μ ν (lineBlock α (siteDirection (k*u) (k*v)) w) ↔
      ChartMaps μ ν α k (w 0) (w 1*u+w 2*v) (w 2*u-w 1*v) := by
  let r (n x y : K) := w 0*n+(w 1*u+w 2*v)*x+(w 2*u-w 1*v)*y
  have act (n x y : K) : lineBlock α (siteDirection (k*u) (k*v)) w *ᵥ frameLoad u v n x y =
      frameLoad u v (α*n+r n x y) (α*x+k*r n x y) (α*y) := by
    rw [lineBlock_apply]
    funext i
    fin_cases i <;> simp [frameLoad, siteDirection, r, dotProduct, Fin.sum_univ_three] <;> ring
  constructor
  · intro h n x y hn hq
    have img := h _ ((frameCone_iff unit μ n x y).mpr ⟨hn,hq⟩)
    rw [act, frameCone_iff unit] at img
    exact img
  · intro h f hf
    let x := u*f 1+v*f 2
    let y := u*f 2-v*f 1
    have feq : f = frameLoad u v (f 0) x y := by
      funext j
      fin_cases j <;> simp [frameLoad,x,y] <;> first
        | linear_combination -(f 1)*unit
        | linear_combination -(f 2)*unit
    have hcoord := (frameCone_iff unit μ (f 0) x y).mp (feq ▸ hf)
    rw [feq, act, frameCone_iff unit]
    exact h (f 0) x y hcoord.1 hcoord.2

theorem complement_lineBlock [CommRing K] (α : K) (d v : Vec3 K) :
    1-lineBlock α d v = lineBlock (1-α) d (-v) := by
  ext i j
  change (1 : Block K) i j - (α*(1 : Block K) i j + d i*v j) =
    (1-α)*(1 : Block K) i j + d i*(-v j)
  ring

theorem lineBlock_scaleDirection [CommRing K] (α ρ : K) (d v : Vec3 K) :
    lineBlock α (ρ • d) v = lineBlock α d (ρ • v) := by
  ext i j
  change α*(1 : Block K) i j+(ρ*d i)*v j = α*(1 : Block K) i j+d i*(ρ*v j)
  ring

/-- Resolve a registered tangent displacement into its nonnegative length and a unit axis. -/
theorem tangent_frame (t₁ t₂ : ℝ) :
    ∃ k u v : ℝ, 0 ≤ k ∧ u^2+v^2=1 ∧ t₁=k*u ∧ t₂=k*v := by
  let k := Real.sqrt (t₁^2+t₂^2)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have sq : k^2=t₁^2+t₂^2 := Real.sq_sqrt (by positivity)
  by_cases hz : k=0
  · refine ⟨0,1,0,le_rfl,by norm_num,?_,?_⟩
    · nlinarith only [sq, hz, sq_nonneg t₂, sq_nonneg t₁, sq_nonneg (t₁-1), sq_nonneg (t₁+1)]
    · nlinarith only [sq, hz, sq_nonneg t₁, sq_nonneg t₂, sq_nonneg (t₂-1), sq_nonneg (t₂+1)]
  · refine ⟨k,t₁/k,t₂/k,hk,?_,?_,?_⟩
    · field_simp [hz]; linarith
    · field_simp [hz]
    · field_simp [hz]

private theorem cone_one_widen {μ ω : ℝ} (hμ : 0 ≤ μ) (hω : μ ≤ ω) :
    MapsCone μ ω (1 : Block ℝ) := by
  intro f hf
  rw [one_mulVec]
  refine ⟨hf.1, hf.2.trans ?_⟩
  exact (sq_le_sq₀ (mul_nonneg hμ hf.1) (mul_nonneg (hμ.trans hω) hf.1)).mpr
    (mul_le_mul_of_nonneg_right hω hf.1)

/-- In every normalized registered frame, a feasible mixed pair has the
canonical narrow block and its complement as another feasible pair. This
proves rationality of the pair for rational parameters, even when the
orthonormal tangent frame used in the proof has irrational entries. -/
theorem mixed_chord_of_maps {μ ν ω s c t₁ t₂ : ℝ} (hν : 0 < ν) (hμν : ν < μ)
    (hω : μ ≤ ω) (hc : 0 ≤ c) (hs : s=1 ∨ s= -1) (w : Vec3 ℝ)
    (narrow : MapsCone μ ν (lineBlock (s*c) (siteDirection t₁ t₂) w))
    (wide : MapsCone μ ω (1-lineBlock (s*c) (siteDirection t₁ t₂) w)) :
    let B := lineBlock (s*c) (siteDirection t₁ t₂) (chordRow μ ν s c t₁ t₂)
    MapsCone μ ν B ∧ MapsCone μ ω (1-B) := by
  rcases hc.eq_or_lt with hz | hc
  · rw [← hz]
    have zero : lineBlock (s*0) (siteDirection t₁ t₂) (chordRow μ ν s 0 t₁ t₂) = 0 := by
      ext i j; fin_cases j <;> simp [lineBlock, chordRow, chordNormal, chordTangent, vecMulVec]
    simp only [zero, sub_zero]
    exact ⟨fun f _ => by simp [InCone], cone_one_widen (hν.trans hμν).le hω⟩
  obtain ⟨k,u,v,hk,unit,rfl,rfl⟩ := tangent_frame t₁ t₂
  have hN := (mapsCone_lineBlock_chart unit _ _ _ _ _).mp narrow
  rw [complement_lineBlock, mapsCone_lineBlock_chart unit] at wide
  have hW : ChartMaps μ ω (1-s*c) k (-(w 0)) (-(w 1*u+w 2*v)) (-(w 2*u-w 1*v)) := by
    convert wide using 1 <;> simp <;> ring
  have hkν := chart_narrow_slope_lt hν hμν hc hs hN
  have hNC := chartMaps_chord hν hμν hk hkν hc.le hs
  have hWC := chartMaps_wide_complement hν hμν hω hk hkν hs hN hW
  have sq : (k*u)^2+(k*v)^2=k^2 := by linear_combination k^2*unit
  let a := chordNormal μ ν s c (k^2)
  let b := chordTangent μ ν s c (k^2)
  let vC := chordRow μ ν s c (k*u) (k*v)
  have coords : vC 0=a ∧ vC 1*u+vC 2*v=b*k ∧ vC 2*u-vC 1*v=0 := by
    dsimp [vC,chordRow,a,b]
    rw [sq]
    exact ⟨rfl, by linear_combination chordTangent μ ν s c (k^2)*k*unit, by ring⟩
  change MapsCone μ ν (lineBlock (s*c) (siteDirection (k*u) (k*v)) vC) ∧ _
  constructor
  · rw [mapsCone_lineBlock_chart unit, coords.1, coords.2.1, coords.2.2]
    exact hNC
  · rw [complement_lineBlock, mapsCone_lineBlock_chart unit]
    change ChartMaps μ ω (1-s*c) k (-(vC 0)) (-(vC 1)*u + -(vC 2)*v) (-(vC 2)*u - -(vC 1)*v)
    rw [coords.1, show -(vC 1)*u + -(vC 2)*v = -(b*k) by linear_combination -coords.2.1,
      show -(vC 2)*u - -(vC 1)*v = 0 by linear_combination -coords.2.2]
    exact hWC


/-- A registered normalized-line block commutes with extension from the rational field. -/
theorem lift_lineBlock (α t₁ t₂ : ℚ) (v : Vec3 ℚ) :
    UnilateralWrenchEnergy.realMatrix (lineBlock α (siteDirection t₁ t₂) v) =
      lineBlock (α : ℝ) (siteDirection (t₁ : ℝ) (t₂ : ℝ)) (realPoint v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [UnilateralWrenchEnergy.realMatrix, realPoint, lineBlock, siteDirection, Matrix.vecMulVec]

/-- A rational row selection for the normalized site line yields rational
blocks for the supplied positions and target. Moment balance determines the
rational share before this selection is applied. -/
theorem rational_two_site_of_rows (μ : ℚ) (ν : Fin 2 → ℚ) (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ)
    (hnormal : p 0 0 ≠ p 1 0)
    (rows : ∀ α t₁ t₂ : ℚ, α=(q 0-p 1 0)/(p 0 0-p 1 0) → ∀ w : Vec3 ℝ,
      let D := siteDirection (t₁ : ℝ) (t₂ : ℝ)
      MapsCone (μ : ℝ) (ν 0) (lineBlock (α : ℝ) D w) →
      MapsCone (μ : ℝ) (ν 1) (1-lineBlock (α : ℝ) D w) →
        ∃ r : Vec3 ℚ, MapsCone (μ : ℝ) (ν 0) (lineBlock (α : ℝ) D (realPoint r)) ∧
          MapsCone (μ : ℝ) (ν 1) (1-lineBlock (α : ℝ) D (realPoint r)))
    (h : ∃ A, Feasible (μ : ℝ) (fun i => (ν i : ℝ)) (fun i => realPoint (p i)) (realPoint q) A) :
    ∃ R : Fin 2 → Block ℚ, Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) (fun i => UnilateralWrenchEnergy.realMatrix (R i)) := by
  let pR (i : Fin 2) := realPoint (p i)
  let d : Vec3 ℚ := p 0-p 1
  let ρ := d 0
  let t₁ := d 1/ρ
  let t₂ := d 2/ρ
  let α := (q 0-p 1 0)/ρ
  have hρ : ρ ≠ 0 := sub_ne_zero.mpr hnormal
  have hρR : (ρ : ℝ) ≠ 0 := by exact_mod_cast hρ
  have distinct : pR 0 ≠ pR 1 := by
    intro eq
    apply hnormal
    have same := congrFun eq 0
    change (p 0 0 : ℝ) = (p 1 0 : ℝ) at same
    exact_mod_cast same
  have pos : pR 0-pR 1 = (ρ : ℝ) • siteDirection (t₁ : ℝ) (t₂ : ℝ) := by
    funext j
    have eq : (pR 0-pR 1) j = (d j : ℝ) := by simp [d,pR,realPoint]
    rw [eq]
    fin_cases j
    · change (ρ : ℝ) = (ρ : ℝ)*1; ring
    · change (d 1 : ℝ) = (ρ : ℝ)*((t₁ : ℚ) : ℝ)
      rw [show (t₁ : ℝ) = (d 1 : ℝ)/(ρ : ℝ) from Rat.cast_div _ _]
      field_simp
    · change (d 2 : ℝ) = (ρ : ℝ)*((t₂ : ℚ) : ℝ)
      rw [show (t₂ : ℝ) = (d 2 : ℝ)/(ρ : ℝ) from Rat.cast_div _ _]
      field_simp
  obtain ⟨W,force,moment,maps⟩ := h
  obtain ⟨a,w,he,h₀,h₁⟩ := (balances_iff_linePair pR (realPoint q) W distinct).mp ⟨force,moment⟩
  have aeq : (α : ℝ)=a := by
    have hcoord := congrFun he 0
    change (q 0 : ℝ) - (p 1 0 : ℝ) = a*((p 0 0 : ℝ)-(p 1 0 : ℝ)) at hcoord
    dsimp [α]
    rw [Rat.cast_div, Rat.cast_sub, div_eq_iff hρR]
    simpa [ρ,d] using hcoord
  rw [← aeq] at he h₀
  rw [pos,lineBlock_scaleDirection] at h₀
  have nmap := maps 0
  have wmap := maps 1
  rw [h₀] at nmap
  rw [h₁,h₀] at wmap
  obtain ⟨r,fit₀,fit₁⟩ := rows α t₁ t₂ rfl _ nmap wmap
  let B := lineBlock α (siteDirection t₁ t₂) r
  let R : Fin 2 → Block ℚ := ![B,1-B]
  let cast : Block ℚ →+* Block ℝ := (Rat.castHom ℝ).mapMatrix
  have cast0 : UnilateralWrenchEnergy.realMatrix (R 0) =
      lineBlock (α : ℝ) (siteDirection (t₁ : ℝ) (t₂ : ℝ)) (realPoint r) :=
    lift_lineBlock _ _ _ _
  have cast1 : UnilateralWrenchEnergy.realMatrix (R 1) = 1-UnilateralWrenchEnergy.realMatrix (R 0) := by
    change cast (1-B)=1-cast B
    rw [map_sub, map_one]
  refine ⟨R,?_⟩
  obtain ⟨f,m⟩ := (balances_iff_linePair pR (realPoint q)
    (fun i => UnilateralWrenchEnergy.realMatrix (R i)) distinct).mpr
    ⟨(α : ℝ), (ρ : ℝ)⁻¹ • realPoint r, he, by
      rw [cast0,pos,lineBlock_scaleDirection,smul_inv_smul₀ hρR],cast1⟩
  refine ⟨f,m,?_⟩
  intro i
  fin_cases i
  · change MapsCone (μ : ℝ) (ν 0) (UnilateralWrenchEnergy.realMatrix (R 0))
    rw [cast0]; exact fit₀
  · change MapsCone (μ : ℝ) (ν 1) (UnilateralWrenchEnergy.realMatrix (R 1))
    rw [cast1,cast0]; exact fit₁

/-- Rational synthesis for two sites with nonzero normal separation, one
strictly narrower source and one source at least as wide as the target.
Every rational block in the conclusion is replayed on all real loads. -/
theorem rational_mixed_two_site (μ : ℚ) (ν : Fin 2 → ℚ) (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ)
    (hnarrow : 0 < ν 0) (hmix : ν 0 < μ) (hwide : μ ≤ ν 1)
    (hnormal : p 0 0 ≠ p 1 0)
    (h : ∃ A, Feasible (μ : ℝ) (fun i => (ν i : ℝ)) (fun i => realPoint (p i)) (realPoint q) A) :
    ∃ R : Fin 2 → Block ℚ, Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) (fun i => UnilateralWrenchEnergy.realMatrix (R i)) := by
  apply rational_two_site_of_rows μ ν p q hnormal _ h
  intro α t₁ t₂ _ w
  dsimp only
  intro nmap wmap
  obtain ⟨s,c,hs,hc,sc⟩ : ∃ s c : ℚ, (s=1 ∨ s= -1) ∧ 0 ≤ c ∧ α=s*c := by
    by_cases ha : 0 ≤ α
    · exact ⟨1,α,Or.inl rfl,ha,by ring⟩
    · exact ⟨-1,-α,Or.inr rfl,by linarith,by ring⟩
  have hsR : (s : ℝ)=1 ∨ (s : ℝ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  have scR : (α : ℝ)=(s : ℝ)*(c : ℝ) := by exact_mod_cast sc
  rw [scR] at nmap wmap
  have good := mixed_chord_of_maps (ν := (ν 0 : ℝ)) (ω := (ν 1 : ℝ)) (by exact_mod_cast hnarrow)
    (by exact_mod_cast hmix) (by exact_mod_cast hwide) (by exact_mod_cast hc) hsR w nmap wmap
  refine ⟨chordRow μ (ν 0) s c t₁ t₂,?_⟩
  have castRow : realPoint (chordRow μ (ν 0) s c t₁ t₂) = chordRow (μ : ℝ) (ν 0) s c t₁ t₂ := by
    funext j
    fin_cases j <;> simp [realPoint,chordRow,chordNormal,chordTangent]
  rw [castRow,scR]
  exact good

end Max.UnilateralFrictionTwoSite

/-- info: 'Max.UnilateralFrictionTwoSite.torque_iff_lineBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSite.torque_iff_lineBlock

/-- info: 'Max.UnilateralFrictionTwoSite.balances_iff_linePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSite.balances_iff_linePair

/-- info: 'Max.UnilateralFrictionTwoSite.chartMaps_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSite.chartMaps_chord

/-- info: 'Max.UnilateralFrictionTwoSite.chartMaps_wide_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSite.chartMaps_wide_complement

/-- info: 'Max.UnilateralFrictionTwoSite.chart_harmonic_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSite.chart_harmonic_strict

/-- info: 'Max.UnilateralFrictionTwoSite.chart_narrow_slope_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSite.chart_narrow_slope_lt

/-- info: 'Max.UnilateralFrictionTwoSite.mixed_chord_of_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSite.mixed_chord_of_maps

/-- info: 'Max.UnilateralFrictionTwoSite.rational_mixed_two_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSite.rational_mixed_two_site
