import Mhd.Hall.Layer.QuinticOrientation

/-!
# Stationary composition of overlapping two-cell observations

The elementary spectral parameter is `s`. In the pair coordinate it is `4*s`
and the boundary energy is twice the sum of the two elementary energies.
Eliminating the shared value gives an exact square and a fourth-order
remainder for the composed cubic Taylor polynomial. Only the constant
entries of the elementary third-order matrices enter the corresponding
constant entry of the pair.
-/

namespace Mhd.HallLayer.Overlap

open Filter Topology

noncomputable section

/-- Entries 00, 01, 11 of a symmetric matrix in average and difference coordinates. -/
abbrev Form := ℝ × ℝ × ℝ

def quad (T : Form) (x y : ℝ) : ℝ :=
  T.1 * x ^ 2 + 2 * T.2.1 * x * y + T.2.2 * y ^ 2

def commonMass : Form := (1, 0, 1 / 12)

/-- Each half of the pair contributes half its pullback mass. -/
def pairM (L R : Form) : Form :=
  ((L.1 + R.1) / 2,
   (R.1 - L.1) / 8 + (L.2.1 + R.2.1) / 4,
   (L.1 + R.1) / 32 + (R.2.1 - L.2.1) / 8 + (L.2.2 + R.2.2) / 8)

theorem pairM_quad (L R : Form) (A B : ℝ) :
    quad (pairM L R) A B =
      (quad L (A - B / 4) (B / 2) + quad R (A + B / 4) (B / 2)) / 2 := by
  unfold pairM quad
  dsimp only
  ring

theorem pairM_common : pairM commonMass commonMass = commonMass := by
  norm_num [pairM, commonMass]

def pairW (L R : Form) : Form :=
  (1 / 16 + (L.1 + R.1) / 8,
   (R.1 - L.1) / 32 + (L.2.1 + R.2.1) / 16,
   (L.1 + R.1) / 128 + (R.2.1 - L.2.1) / 32 + (L.2.2 + R.2.2) / 32)

/-- The constant pair entry can be evaluated without the other entries of Z. -/
def pairZ00 (L R : Form) (zL zR : ℝ) : ℝ :=
  1 / 192 + (zL + zR) / 32 + (L.1 + R.1) / 64 + (L.2.1 - R.2.1) / 32

def pairZ (L R P Q : Form) : Form :=
  (pairZ00 L R P.1 Q.1,
   (Q.1 - P.1) / 128 + (P.2.1 + Q.2.1) / 64 +
     (R.1 - L.1) / 512 + (L.2.2 - R.2.2) / 128,
   (P.1 + Q.1) / 512 + (Q.2.1 - P.2.1) / 128 + (P.2.2 + Q.2.2) / 128)

/-- Boundary form through third order for an elementary cell with the common mass. -/
def boundary (W Z : Form) (s x y : ℝ) : ℝ :=
  y ^ 2 - s * quad commonMass x y - s ^ 2 * quad W x y - s ^ 3 * quad Z x y

/-- The endpoints are `A - B/2`, `A + η`, and `A + B/2`. -/
def joint (L R P Q : Form) (s A B η : ℝ) : ℝ :=
  2 * (boundary L P s (A - B / 4 + η / 2) (B / 2 + η) +
    boundary R Q s (A + B / 4 + η / 2) (B / 2 - η))

/-- Coefficient of twice the internal displacement in the sum of two forms. -/
def coupling (L R : Form) (A B : ℝ) : ℝ :=
  A * ((L.1 + R.1) / 2 + L.2.1 - R.2.1) +
    B * ((R.1 - L.1) / 8 + (L.2.2 - R.2.2) / 2)

def internal (L R : Form) : ℝ := quad L (1 / 2) 1 + quad R (1 / 2) (-1)

private theorem split_quad (L R : Form) (A B η : ℝ) :
    quad L (A - B / 4 + η / 2) (B / 2 + η) +
      quad R (A + B / 4 + η / 2) (B / 2 - η) =
      2 * quad (pairM L R) A B + 2 * η * coupling L R A B + η ^ 2 * internal L R := by
  rw [pairM_quad]
  unfold coupling internal quad
  ring

theorem pairW_quad (L R : Form) (A B : ℝ) :
    quad (pairW L R) A B = (2 * quad (pairM L R) A B + A ^ 2 / 2) / 8 := by
  rw [pairM_quad]
  simp only [quad, pairW]
  ring

theorem pairZ_quad (L R P Q : Form) (A B : ℝ) :
    quad (pairZ L R P Q) A B =
      (2 * quad (pairM P Q) A B + A * coupling L R A B + A ^ 2 / 6) / 32 := by
  rw [pairM_quad]
  simp only [quad, pairZ, pairZ00, coupling]
  ring

/-- Quadratic coefficient in the internal displacement before the factor two. -/
def pivot (L R P Q : Form) (s : ℝ) : ℝ :=
  2 - 2 / 3 * s - s ^ 2 * (internal L R + s * internal P Q)

def stationary (L R P Q : Form) (s A B : ℝ) : ℝ :=
  s * (A + s * (coupling L R A B + s * coupling P Q A B)) / pivot L R P Q s

private def tailNumerator (A w z u v s : ℝ) : ℝ :=
  (w + s * z) ^ 2 + 2 * A * z +
    (u + s * v) * (A ^ 2 / 2 + s * (A * w + A ^ 2 / 6)) +
    2 / 3 * (A * w + A ^ 2 / 6)

def remainder (L R P Q : Form) (A B s : ℝ) : ℝ :=
  -2 * tailNumerator A (coupling L R A B) (coupling P Q A B)
    (internal L R) (internal P Q) s / pivot L R P Q s

private theorem complete_square (A w z u v s η e : ℝ)
    (he : e = 2 - 2 / 3 * s - s ^ 2 * (u + s * v)) (hne : e ≠ 0) :
    2 * (e * η ^ 2 - 2 * s * (A + s * (w + s * z)) * η) =
      -s ^ 2 * A ^ 2 - 2 * s ^ 3 * (A * w + A ^ 2 / 6) +
      s ^ 4 * (-2 * tailNumerator A w z u v s / e) +
      2 * e * (η - s * (A + s * (w + s * z)) / e) ^ 2 := by
  field_simp
  rw [he]
  unfold tailNumerator
  ring

/-- Exact stationary elimination. The correction to the composed polynomial
is divisible by `s^4` at the stationary shared value. -/
theorem joint_eq (L R P Q : Form) (s A B η : ℝ) (hp : pivot L R P Q s ≠ 0) :
    joint L R P Q s A B η =
      boundary (pairW L R) (pairZ L R P Q) (4 * s) A B +
      s ^ 4 * remainder L R P Q A B s +
      2 * pivot L R P Q s * (η - stationary L R P Q s A B) ^ 2 := by
  have h := complete_square A (coupling L R A B) (coupling P Q A B)
    (internal L R) (internal P Q) s η _ rfl hp
  unfold joint boundary stationary remainder
  rw [pairW_quad, pairZ_quad]
  have hw := split_quad L R A B η
  have hz := split_quad P Q A B η
  simp only [quad, commonMass] at *
  unfold pivot at *
  linear_combination h - 2 * s ^ 2 * hw - 2 * s ^ 3 * hz

private theorem joint_min (L R P Q : Form) (s A B : ℝ) (hs : 0 < pivot L R P Q s) :
    IsLeast (Set.range (joint L R P Q s A B))
      (boundary (pairW L R) (pairZ L R P Q) (4 * s) A B +
        s ^ 4 * remainder L R P Q A B s) := by
  refine ⟨⟨stationary L R P Q s A B, ?_⟩, ?_⟩
  · rw [joint_eq _ _ _ _ _ _ _ _ hs.ne', sub_self]
    ring
  · rintro _ ⟨η, rfl⟩
    rw [joint_eq _ _ _ _ _ _ _ _ hs.ne']
    exact le_add_of_nonneg_right (by positivity)

/-- Near zero the pivot is positive and the exact fourth-order remainder
has a continuous coefficient. Thus the displayed pair matrices are the
stationary Taylor coefficients for all real boundary tests. -/
theorem stationary_expansion (L R P Q : Form) (A B : ℝ) :
    ContinuousAt (remainder L R P Q A B) 0 ∧
    ∀ᶠ s in 𝓝 (0 : ℝ), IsLeast (Set.range (joint L R P Q s A B))
      (boundary (pairW L R) (pairZ L R P Q) (4 * s) A B +
        s ^ 4 * remainder L R P Q A B s) := by
  have hp : 0 < pivot L R P Q 0 := by norm_num [pivot]
  have hc : ContinuousAt (pivot L R P Q) 0 := by unfold pivot; fun_prop
  refine ⟨?_, ?_⟩
  · unfold remainder tailNumerator
    exact ContinuousAt.div (by fun_prop) hc hp.ne'
  · filter_upwards [hc.eventually (lt_mem_nhds hp)] with s hs
    exact joint_min L R P Q s A B hs

/-- Absorb an arbitrary fourth-order symmetric correction into the cubic block. -/
theorem boundary_tail (W Z F : Form) (s x y : ℝ) :
    boundary W (Z + s • F) s x y = boundary W Z s x y - s ^ 4 * quad F x y := by
  simp only [boundary, quad, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- The same pair coefficients apply to exact boundary responses with
continuous fourth-order tails. The tails may differ across the interface. -/
theorem stationary_with_tails (L R P Q : Form) (A B : ℝ) {F G : ℝ → Form}
    (hF : ContinuousAt F 0) (hG : ContinuousAt G 0) :
    ∃ r : ℝ → ℝ, ContinuousAt r 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), IsLeast (Set.range (joint L R (P + s • F s) (Q + s • G s) s A B))
        (boundary (pairW L R) (pairZ L R P Q) (4 * s) A B + s ^ 4 * r s) := by
  let X (s : ℝ) := P + s • F s
  let Y (s : ℝ) := Q + s • G s
  have hX : ContinuousAt X 0 := by unfold X; fun_prop
  have hY : ContinuousAt Y 0 := by unfold Y; fun_prop
  have hp : 0 < pivot L R (X 0) (Y 0) 0 := by norm_num [pivot]
  have hc : ContinuousAt (fun s ↦ pivot L R (X s) (Y s) s) 0 := by
    unfold pivot internal quad
    fun_prop
  refine ⟨fun s ↦ remainder L R (X s) (Y s) A B s - 4 * quad (pairM (F s) (G s)) A B, ?_, ?_⟩
  · apply ContinuousAt.sub
    · apply ContinuousAt.div _ hc hp.ne'
      unfold tailNumerator coupling internal quad
      fun_prop
    · unfold quad pairM
      fun_prop
  · filter_upwards [hc.eventually (lt_mem_nhds hp)] with s hs
    convert joint_min L R (X s) (Y s) s A B hs using 1
    unfold boundary
    rw [pairZ_quad, pairZ_quad, pairM_quad, pairM_quad, pairM_quad]
    simp only [X, Y, quad, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring

/-! ## Measured elementary entries -/

open LinkOrientation (profile bubble linearBubble compliance oriented)

/-- The remaining cubic compliance entry is the linear test against its bubble. -/
def cubicW (a : ℝ) : Form :=
  (compliance a, oriented a,
    ∫ y in (0 : ℝ)..1, profile a y * (y - 1 / 2) * linearBubble a y)

def cubicZ00 (a : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, profile a y * bubble a y ^ 2

private theorem integral_linear (a : ℝ) :
    (∫ y in (0 : ℝ)..1, a * y) = a / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

local macro "integrate_cubic" : tactic => `(tactic| (
  ring_nf
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, integral_linear]
  norm_num
  ring))

set_option maxHeartbeats 2000000 in
theorem cubicW_eq (a : ℝ) :
    cubicW a = (1 / 12 + a ^ 2 / 630, -a / 210, (10 * a ^ 2 + 77) / 55440) := by
  rw [cubicW, LinkOrientation.compliance_eq, LinkOrientation.oriented_eq]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only [profile, LinkOrientation.cubic, linearBubble]
  integrate_cubic

set_option maxHeartbeats 2000000 in
theorem cubicZ00_eq (a : ℝ) : cubicZ00 a = (10 * a ^ 2 + 231) / 27720 := by
  unfold cubicZ00 profile LinkOrientation.cubic bubble
  integrate_cubic

def quinticW (a : ℝ) : Form :=
  let w := QuinticOrientation.compliance a
  (w.1, w.2.1, w.2.2.2)

def quinticZ (a : ℝ) : Form :=
  (QuinticOrientation.z00 a, QuinticOrientation.z01 a, QuinticOrientation.z11 a)

theorem quinticW_eq (a : ℝ) :
    quinticW a = (1 / 12 + a ^ 2 / 2574, 0, 1 / 720 + a ^ 2 / 32760) := by
  rw [quinticW, QuinticOrientation.compliance_eq]

/-! ## Pair observations for arbitrary signed amplitudes -/

theorem cubic_pairW (a b : ℝ) :
    pairW (cubicW a) (cubicW b) =
      ((a ^ 2 + b ^ 2 + 420) / 5040,
       -(a + b) * (a - b + 6) / 20160,
       (4 * a ^ 2 + 33 * a + 4 * b ^ 2 - 33 * b + 308) / 221760) := by
  simp only [pairW, cubicW_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem cubic_pairZ00 (a b : ℝ) :
    pairZ00 (cubicW a) (cubicW b) (cubicZ00 a) (cubicZ00 b) =
      (8 * a ^ 2 - 33 * a + 8 * b ^ 2 + 33 * b + 1848) / 221760 := by
  simp only [pairZ00, cubicW_eq, cubicZ00_eq]
  ring

theorem quintic_pairW (a b : ℝ) :
    pairW (quinticW a) (quinticW b) =
      ((a ^ 2 + b ^ 2 + 1716) / 20592,
       (b ^ 2 - a ^ 2) / 82368,
       (23 * a ^ 2 + 23 * b ^ 2 + 8008) / 5765760) := by
  simp only [pairW, quinticW_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem quintic_pairZ00 (a b : ℝ) :
    pairZ00 (quinticW a) (quinticW b) (QuinticOrientation.z00 a) (QuinticOrientation.z00 b) =
      (7 * a ^ 2 + 7 * b ^ 2 + 6864) / 823680 := by
  simp only [pairZ00, quinticW_eq, QuinticOrientation.z00_eq]
  ring

/-- Pair mass and the single constant compliance measurement. -/
def cubicData (a b : ℝ) : Form × ℝ :=
  (pairM (LinkOrientation.moments a) (LinkOrientation.moments b),
    (pairW (cubicW a) (cubicW b)).1)

/-- Pair mass, full symmetric compliance and the constant bubble mass. -/
def quinticData (a b : ℝ) : Form × Form × ℝ :=
  (pairM (QuinticOrientation.moments a) (QuinticOrientation.moments b),
   pairW (quinticW a) (quinticW b),
   pairZ00 (quinticW a) (quinticW b) (QuinticOrientation.z00 a) (QuinticOrientation.z00 b))

theorem cubicData_eq (a b : ℝ) :
    cubicData a b = (commonMass, (a ^ 2 + b ^ 2 + 420) / 5040) := by
  rw [cubicData, cubic_pairW, LinkOrientation.moments_eq, LinkOrientation.moments_eq]
  exact Prod.ext pairM_common rfl

theorem quinticData_eq (a b : ℝ) :
    quinticData a b =
      (commonMass, ((a ^ 2 + b ^ 2 + 1716) / 20592, (b ^ 2 - a ^ 2) / 82368,
        (23 * a ^ 2 + 23 * b ^ 2 + 8008) / 5765760),
       (7 * a ^ 2 + 7 * b ^ 2 + 6864) / 823680) := by
  rw [quinticData, quintic_pairW, quintic_pairZ00,
    QuinticOrientation.moments_eq, QuinticOrientation.moments_eq]
  exact Prod.ext pairM_common rfl

private theorem signed_sq (α : ℝ) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    (α * u) ^ 2 = α ^ 2 := by
  rcases hu with rfl | rfl <;> simp

/-- The left and right signs can be altered independently. -/
theorem cubic_collision (α : ℝ) {u v x y : ℝ} (hu : u = 1 ∨ u = -1)
    (hv : v = 1 ∨ v = -1) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    cubicData (α * u) (α * v) = cubicData (α * x) (α * y) := by
  rw [cubicData_eq, cubicData_eq, signed_sq α hu, signed_sq α hv, signed_sq α hx, signed_sq α hy]

theorem quintic_collision (α : ℝ) {u v x y : ℝ} (hu : u = 1 ∨ u = -1)
    (hv : v = 1 ∨ v = -1) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    quinticData (α * u) (α * v) = quinticData (α * x) (α * y) := by
  rw [quinticData_eq, quinticData_eq, signed_sq α hu, signed_sq α hv,
    signed_sq α hx, signed_sq α hy]

/-! ## Additional measurements that recover sign information -/

def cubicMixed (a b : ℝ) : ℝ := (pairW (cubicW a) (cubicW b)).2.1

def quinticMixed (a b : ℝ) : ℝ :=
  (pairZ (quinticW a) (quinticW b) (quinticZ a) (quinticZ b)).2.1

theorem cubic_mixed (α : ℝ) {u v : ℝ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    cubicMixed (α * u) (α * v) = -α * (u + v) / 3360 := by
  rw [cubicMixed, cubic_pairW]
  dsimp only
  linear_combination -1 / 20160 * (signed_sq α hu) + 1 / 20160 * (signed_sq α hv)

theorem quinticMixed_eq (a b : ℝ) :
    quinticMixed a b =
      (a + b) * (a ^ 2 - a * b - 1482 * a + b ^ 2 + 1482 * b + 988) / 1314593280 := by
  simp only [quinticMixed, pairZ, quinticW_eq, quinticZ,
    QuinticOrientation.z00_eq, QuinticOrientation.z01_eq]
  ring

theorem quintic_mixed (α : ℝ) {u v : ℝ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    quinticMixed (α * u) (α * v) = QuinticOrientation.z01 α * (u + v) / 64 := by
  rw [quinticMixed_eq, QuinticOrientation.z01_eq]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> ring

/-- Reversing both equal signs preserves each instrument but changes its
first omitted mixed entry. Reversing opposite signs also changes cubic Z00. -/
theorem mixed_counterexample {a : ℝ} (ha : 0 < a) :
    cubicData a a = cubicData (-a) (-a) ∧ cubicMixed a a ≠ cubicMixed (-a) (-a) ∧
    quinticData a a = quinticData (-a) (-a) ∧ quinticMixed a a ≠ quinticMixed (-a) (-a) ∧
    pairZ00 (cubicW a) (cubicW (-a)) (cubicZ00 a) (cubicZ00 (-a)) ≠
      pairZ00 (cubicW (-a)) (cubicW a) (cubicZ00 (-a)) (cubicZ00 a) := by
  refine ⟨by rw [cubicData_eq, cubicData_eq, neg_sq], ?_,
    by rw [quinticData_eq, quinticData_eq, neg_sq], ?_, ?_⟩
  · simp only [cubicMixed, cubic_pairW]
    linarith
  · rw [quinticMixed_eq, quinticMixed_eq]
    linarith [show 0 < a ^ 3 by positivity]
  · rw [cubic_pairZ00, cubic_pairZ00]
    linarith

end

end Mhd.HallLayer.Overlap
