import Navier.Analysis.ShearColumnLaunchWork
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Curl residuals for the velocity adjoint of a decaying cosine shear

Use reverse time t and forward time s = T-t. The two scalar fields have
vertical frequencies ±1. The adjoint curl has only frequencies 0 and ±2.
On the latter two chains, the outgoing edges of an input m sum to a
constant, even though the individual edges have unequal weights.

All coefficient sums count both signs. The path input is the right
derivative test on the absolute curl error, before estimating either
the shear sum or the scalar products. A piecewise smooth trial may have
corners. At a zero of a coefficient, the right derivative of its
absolute value counts the absolute value of the incoming derivative.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood

open Real Set MeasureTheory

set_option autoImplicit false
noncomputable section

abbrev Wave := ℤ × ℤ

/-- Magnitudes of one signed scalar array, supported at vertical ±1. -/
structure Scalar (B : ℝ) where
  a : Wave → ℝ
  pos : ∀ k, 0 ≤ a k
  band : ∀ k, a k ≠ 0 → |(k.2 : ℝ)| = 1
  finite : Summable fun k => (1 + |(k.1 : ℝ)|) * a k
  cap : (∑' k, (1 + |(k.1 : ℝ)|) * a k) ≤ B

variable {A P eU ep T R C Q N : ℝ}

def wedge (k l : Wave) := (k.1 : ℝ)*l.2 - (k.2 : ℝ)*l.1

/-- Curl of U ∇p, after taking absolute values before convolution. -/
def source (u : Scalar A) (p : Scalar P) :=
  ∑' r : Wave × Wave, |wedge r.1 r.2| * u.a r.1 * p.a r.2

theorem source_bound (u : Scalar A) (p : Scalar P) : source u p ≤ A*P := by
  have hu (k : Wave) := mul_nonneg (by positivity : 0 ≤ 1 + |(k.1 : ℝ)|) (u.pos k)
  have hp (k : Wave) := mul_nonneg (by positivity : 0 ≤ 1 + |(k.1 : ℝ)|) (p.pos k)
  have prod := u.finite.mul_of_nonneg p.finite hu hp
  have bound (r : Wave × Wave) : |wedge r.1 r.2| * u.a r.1 * p.a r.2 ≤
      (1 + |(r.1.1 : ℝ)|) * u.a r.1 * ((1 + |(r.2.1 : ℝ)|) * p.a r.2) := by
    by_cases h : u.a r.1 = 0
    · simp [h]
    by_cases g : p.a r.2 = 0
    · simp [g]
    have det : |wedge r.1 r.2| ≤ (1 + |(r.1.1 : ℝ)|) * (1 + |(r.2.1 : ℝ)|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, u.band _ h, p.band _ g]
      linarith only [mul_nonneg (abs_nonneg (r.1.1 : ℝ)) (abs_nonneg (r.2.1 : ℝ))]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right det
      (u.pos _)) (p.pos _)).trans_eq (by ring)
  have fin := prod.of_nonneg_of_le (fun r => mul_nonneg
    (mul_nonneg (abs_nonneg _) (u.pos _)) (p.pos _)) bound
  refine (fin.tsum_le_tsum bound prod).trans ?_
  rw [← u.finite.tsum_mul_tsum p.finite prod]
  exact mul_le_mul u.cap p.cap (tsum_nonneg hp) ((tsum_nonneg hu).trans u.cap)

/-- For curl input m at vertical ±2 the transport and transpose
stretch terms have combined multiplier 1 + 2 d m/(m²+4), d = ±1. -/
def edge (m d : ℝ) := ((m+d)^2 + 3)/(m^2+4)

theorem curl_edge (m d : ℝ) (hd : d^2 = 1) :
    1 + 2*d*m/(m^2+4) = edge m d ∧ 0 ≤ edge m d := by
  unfold edge
  refine ⟨?_, by positivity⟩
  field_simp
  linarith only [hd]

/-- One Fourier interaction after extracting i times the shear
coefficient. Y and Z can be either real or imaginary parts of the
input. The pressure gradient drops out at the output j = m+d.
The term -d Z in the horizontal component comes from -(∇B)ᵀλ. -/
theorem curl_transport {m l d Y Z : ℝ} (pressure : ℝ)
    (div : m*Y+l*Z = 0) (band : l^2 = 4) (step : d^2 = 1) :
    (m+d)*(l*Z+l*pressure) - l*(l*Y-d*Z+(m+d)*pressure) =
      l * edge m d * (m*Z-l*Y) := by
  have z : (m^2+4)*Z = m*(m*Z-l*Y) := by
    linarith only [congrArg (fun b => l*b) div, congrArg (fun b => b*Z) band]
  rw [← (curl_edge m d step).1]
  field_simp
  linarith only [congrArg (fun b => 2*l*d*b) z]

/-- At m = 2 the two edges are in ratio three to one. Replacing the
larger edge by the transport multiplier alone underestimates it. -/
theorem uneven : edge 2 1 = 1.5 ∧ edge 2 (-1) = 0.5 := by
  norm_num [edge]

theorem edge_sum (m : ℝ) : edge m 1 + edge m (-1) = 2 := by
  unfold edge
  field_simp
  ring

def outgoing (s : ℝ) (v : ℤ → ℝ) :=
  ∑' m : ℤ, (10/3)*exp (-s)*(edge m 1 + edge m (-1))*v m

def transfer (s : ℝ) (v : ℤ → ℝ) (d m : ℤ) :=
  (10/3)*exp (-s)*edge m d * v m

/-- Total incoming magnitude at horizontal frequency j. -/
def incoming (s : ℝ) (v : ℤ → ℝ) (j : ℤ) :=
  transfer s v 1 (j + (-1)) + transfer s v (-1) (j + 1)

private theorem transfer_summable (s : ℝ) {v : ℤ → ℝ} (pos : ∀ m, 0 ≤ v m)
    (fin : Summable v) (d : ℤ) (hd : d^2 = 1) : Summable (transfer s v d) := by
  have he (m : ℤ) : edge m d ≤ 2 := by
    have h : (d:ℝ)^2 = 1 := by exact_mod_cast hd
    unfold edge
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg ((m:ℝ)-d),h]
  refine (fin.mul_left ((10/3)*exp (-s)*2)).of_nonneg_of_le ?_ ?_
  · intro m
    exact mul_nonneg (by unfold edge; positivity) (pos m)
  exact fun m => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he m) (by positivity)) (pos m)

theorem reindex (s : ℝ) {v : ℤ → ℝ} (pos : ∀ m, 0 ≤ v m) (fin : Summable v) :
    HasSum (incoming s v) (outgoing s v) := by
  have aux := transfer_summable s pos fin
  have l := aux 1 (by norm_num)
  have r := aux (-1) (by norm_num)
  have total : outgoing s v = (∑' m, transfer s v 1 m) + ∑' m, transfer s v (-1) m := by
    rw [← l.tsum_add r]
    apply tsum_congr
    intro m
    simp only [transfer,Int.cast_neg,Int.cast_one]
    ring
  rw [total]
  have left := (Equiv.addRight (-1:ℤ)).hasSum_iff.mpr l.hasSum
  have right := (Equiv.addRight (1:ℤ)).hasSum_iff.mpr r.hasSum
  exact left.add right

/-- Pass from estimates on the three vertical rows at each horizontal
frequency to the aggregate curl test. The arrays f and r distribute
absolute scalar products and residuals by output frequency. -/
theorem test_of_rows {s D R B : ℝ} {v d r f : ℤ → ℝ}
    (pos : ∀ m, 0 ≤ v m) (fin : Summable v) (slope : HasSum d D)
    (res : HasSum r R) (force : HasSum f B)
    (row : ∀ j, d j + 4*v j ≤ incoming s v j + r j + f j) :
    D + 4*(∑' m, v m) ≤ outgoing s v + R + B :=
  hasSum_le row (slope.add (fin.hasSum.mul_left 4)) (((reindex s pos fin).add res).add force)

def rate (s : ℝ) := 8/3 - 4*s

theorem shear_bound {s E : ℝ} (hs : s ∈ Icc (0:ℝ) (2/3))
    {v : ℤ → ℝ} (pos : ∀ m, 0 ≤ v m) (mass : (∑' m, v m) ≤ E) :
    outgoing s v - 4*(∑' m, v m) ≤ rate s * E := by
  have decay : exp (-s) ≤ 1 - (3/5)*s := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h : 0 ≤ 1 - (3/5)*s := by linarith only [hs.2]
    linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp s) h,
      mul_le_mul_of_nonneg_left hs.2 hs.1]
  simp only [outgoing, edge_sum, tsum_mul_left]
  unfold rate
  linarith only [mul_le_mul_of_nonneg_right decay (show 0 ≤ ∑' m, v m from tsum_nonneg pos),
    mul_le_mul_of_nonneg_left mass (show 0 ≤ 8/3 - 4*s by linarith only [hs.2])]

def weight (s : ℝ) := exp (8/3*s - 2*s^2)

theorem weight_bounds {s : ℝ} (hs : s ∈ Icc (0:ℝ) (2/3)) :
    1 ≤ weight s ∧ weight s ≤ 2.5 := by
  unfold weight
  constructor
  · apply one_le_exp_iff.mpr
    linarith only [mul_le_mul_of_nonneg_left hs.2 hs.1, hs.1]
  have b : 8/3*s - 2*s^2 ≤ 8/9 := by linarith only [sq_nonneg (s-2/3)]
  refine (exp_le_exp.mpr b).trans ?_
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (1/9)) (exp_pos (8/9)).le
  rw [← exp_add, show (8:ℝ)/9 + 1/9 = 1 by norm_num] at h
  linarith only [h,exp_one_lt_d9]

private theorem dw (T t : ℝ) :
    HasDerivAt (fun x => weight (T-x)) (-(rate (T-t)) * weight (T-t)) t := by
  have d := (hasDerivAt_id' t).const_sub T
  refine (((d.const_mul (8/3)).sub ((d.fun_pow 2).const_mul 2)).exp).congr_deriv ?_
  simp only [weight,rate,Pi.sub_apply]
  ring

/-- The active mass v m counts the two vertical signs together.
Only heat at vertical frequency two is charged. The zero chain has
no transport and its nonnegative dissipation is dropped. -/
structure Slice (s E d r A P eU ep : ℝ) where
  u : Scalar A
  p : Scalar P
  du : Scalar eU
  dp : Scalar ep
  v : ℤ → ℝ
  pos : ∀ m, 0 ≤ v m
  finite : Summable v
  active : (∑' m, v m) ≤ E
  test : d + 4*(∑' m, v m) ≤ outgoing s v + r +
    source du p + source du dp + source u dp

def load (A P eU ep : ℝ) := eU * (P+ep) + A * ep

def curlError (T R A P eU ep : ℝ) := 2.5 * (R + T * load A P eU ep)

theorem Slice.bound {s E d r : ℝ} (a : Slice s E d r A P eU ep)
    (hs : s ∈ Icc (0:ℝ) (2/3)) :
    d - rate s * E ≤ r + load A P eU ep ∧ 0 ≤ load A P eU ep := by
  have nonneg {B : ℝ} (b : Scalar B) : 0 ≤ B :=
    (tsum_nonneg fun k => mul_nonneg (by positivity) (b.pos k)).trans b.cap
  unfold load
  constructor
  · linarith only [a.test, shear_bound hs a.pos a.active, source_bound a.du a.p,
      source_bound a.du a.dp, source_bound a.u a.dp]
  exact add_nonneg (mul_nonneg (nonneg a.du) (add_nonneg (nonneg a.p) (nonneg a.dp)))
    (mul_nonneg (nonneg a.u) (nonneg a.dp))

/-- E is the full signed curl error mass. F accumulates the absolute
trial residual including any mismatch at the terminal condition. -/
structure Tested (T R A P eU ep : ℝ) (E F : ℝ → ℝ) : Prop where
  time : T ∈ Icc (0:ℝ) (2/3)
  error : ContinuousOn E (Icc 0 T)
  residual : ContinuousOn F (Icc 0 T)
  initial : E 0 ≤ F 0
  pos : ∀ t ∈ Icc 0 T, 0 ≤ E t
  budget : ∀ t ∈ Icc 0 T, F t ≤ R
  row : ∀ t ∈ Ico 0 T, ∃ d r, HasDerivWithinAt E d (Ici t) t ∧
    HasDerivWithinAt F r (Ici t) t ∧ 0 ≤ r ∧ Nonempty (Slice (T-t) (E t) d r A P eU ep)

variable {E F : ℝ → ℝ}

theorem Tested.bound (a : Tested T R A P eU ep E F) {t : ℝ} (ht : t ∈ Icc 0 T) :
    E t ≤ curlError T R A P eU ep := by
  let f := fun x => weight (T-x) * E x - 2.5 * (F x + x * load A P eU ep)
  have start : f 0 ≤ 0 := by
    simp only [f,sub_zero,zero_mul,add_zero]
    linarith only [mul_le_mul_of_nonneg_right (weight_bounds a.time).2
      (a.pos 0 (left_mem_Icc.mpr a.time.1)), a.initial]
  have cont : ContinuousOn f (Icc 0 T) := by
    have w : Continuous fun x => weight (T-x) := by unfold weight; fun_prop
    exact (w.continuousOn.mul a.error).sub
      ((a.residual.add (continuousOn_id.mul_const _)).const_mul _)
  have deriv (x : ℝ) (hx : x ∈ Ico 0 T) :
      ∃ v, HasDerivWithinAt f v (Ici x) x ∧ v ≤ 0 := by
    obtain ⟨d,r,de,df,hr,⟨b⟩⟩ := a.row x hx
    have hs : T-x ∈ Icc (0:ℝ) (2/3) :=
      ⟨sub_nonneg.mpr hx.2.le, (sub_le_self _ hx.1).trans a.time.2⟩
    have w := weight_bounds hs
    have h := b.bound hs
    refine ⟨_, ((dw T x).hasDerivWithinAt.mul de).sub
      ((df.add ((hasDerivAt_id' x).mul_const _).hasDerivWithinAt).const_mul 2.5), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h.1 (zero_le_one.trans w.1),
      mul_le_mul_of_nonneg_right w.2 (add_nonneg hr h.2)]
  have h : f t ≤ 0 := by
    refine image_le_of_deriv_right_le_deriv_boundary (f' := fun x => derivWithin f (Ici x) x)
      (B := fun _ => 0) (B' := fun _ => 0) cont ?_ start continuousOn_const
      (fun x _ => (hasDerivAt_const x 0).hasDerivWithinAt) ?_ ht
    · intro x hx
      obtain ⟨v,d,_⟩ := deriv x hx
      rwa [d.derivWithin (uniqueDiffWithinAt_Ici _)]
    intro x hx
    obtain ⟨v,d,hv⟩ := deriv x hx
    rwa [d.derivWithin (uniqueDiffWithinAt_Ici _)]
  have w := weight_bounds (show T-t ∈ Icc (0:ℝ) (2/3) from
    ⟨sub_nonneg.mpr ht.2, (sub_le_self _ ht.1).trans a.time.2⟩)
  have price : t * load A P eU ep ≤ T * load A P eU ep := by
    rcases a.time.1.eq_or_lt with zero|pos
    · rw [le_antisymm (ht.2.trans zero.ge) ht.1, zero]
    obtain ⟨_,_,_,_,_,⟨b⟩⟩ := a.row 0 ⟨le_rfl,pos⟩
    exact mul_le_mul_of_nonneg_right ht.2
      (b.bound (by simpa using a.time)).2
  unfold f at h
  unfold curlError
  linarith only [h, mul_le_mul_of_nonneg_right w.1 (a.pos t ht),
    a.budget t ht, price]

/-- Actual and trial adjoint curls at one time. -/
structure Frame (err : ℝ) where
  actual : Wave → ℂ
  trial : Wave → ℂ
  finite : Summable fun k => ‖trial k‖
  error : HasSum (fun k => ‖actual k - trial k‖) err

def freqSq (k : Wave) := (k.1 : ℝ)^2 + (k.2 : ℝ)^2

/-- Strain along (x,y) per unit of signed curl in the wave k.
The constant velocity has zero strain. -/
def strain (k : Wave) (x y : ℝ) :=
  ((k.1 : ℝ)*x + k.2*y) * ((k.1 : ℝ)*y - k.2*x) / freqSq k

theorem strain_bound (k : Wave) (x y : ℝ) : |strain k x y| ≤ (x^2+y^2)/2 := by
  let a := (k.1 : ℝ)*x + k.2*y
  let b := (k.1 : ℝ)*y - k.2*x
  have rot : a^2 + b^2 = (x^2+y^2) * freqSq k := by unfold a b freqSq; ring
  have pos : 0 ≤ freqSq k := by unfold freqSq; positivity
  rcases pos.eq_or_lt with h|h
  · rw [strain, ← h, div_zero, abs_zero]
    positivity
  change |a*b / freqSq k| ≤ _
  rw [abs_div, abs_of_pos h, le_div_iff₀ (by norm_num : (0:ℝ) < 2),
    div_mul_eq_mul_div, div_le_iff₀ h, abs_mul]
  linarith only [rot, sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]

theorem strain_sharp : strain (1,0) 1 1 = (1^2 + 1^2)/2 := by
  norm_num [strain, freqSq]

variable {err : ℝ}

theorem Frame.pointwise (a : Frame err) (cap : (∑' k, ‖a.trial k‖) ≤ C)
    (x y : ℝ) {c : Wave → ℝ} (phase : ∀ k, |c k| ≤ ‖a.actual k‖) :
    |∑' k, c k * strain k x y| ≤ (C + err)/2 * (x^2 + y^2) := by
  have major := (a.finite.add a.error.summable).mul_right ((x^2+y^2)/2)
  have term (k : Wave) : ‖c k * strain k x y‖ ≤
      (‖a.trial k‖ + ‖a.actual k - a.trial k‖) * ((x^2+y^2)/2) := by
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ((phase k).trans ?_) (strain_bound k x y) (abs_nonneg _) (by positivity)
    simpa [add_comm] using norm_add_le (a.actual k - a.trial k) (a.trial k)
  have fin := major.of_nonneg_of_le (fun k => norm_nonneg _) term
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm fin).trans ((fin.tsum_le_tsum term major).trans ?_)
  rw [tsum_mul_right, a.finite.tsum_add a.error.summable, a.error.tsum_eq]
  linarith only [mul_le_mul_of_nonneg_right cap (show 0 ≤ x^2+y^2 by positivity)]

/-- Space-time work. The measure includes the factor one half.
The signed phase c is the real part of the curl coefficient times
the spatial character at the evaluation point. -/
theorem Tested.stress (path : Tested T R A P eU ep E F)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {power work : Ω → ℝ}
    (hp : Integrable power μ) (hw : Integrable work μ)
    (pair : ∀ᵐ z ∂μ, ∃ (t : ℝ) (_ : t ∈ Icc 0 T) (a : Frame (E t))
      (x y : ℝ) (c : Wave → ℝ), (∑' k, ‖a.trial k‖) ≤ C ∧
      (∀ k, |c k| ≤ ‖a.actual k‖) ∧ power z = x^2+y^2 ∧
      work z = ∑' k, c k * strain k x y) :
    |∫ z, work z ∂μ| ≤ (C + curlError T R A P eU ep)/2 * ∫ z, power z ∂μ := by
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae hw.abs
    (hp.const_mul _) ?_)
  filter_upwards [pair] with z h
  obtain ⟨t,ht,a,x,y,c,cap,phase,hp',hw'⟩ := h
  rw [hw', hp']
  refine (a.pointwise cap x y phase).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith only [path.bound ht]

def outside (N : ℝ) (a : Wave → ℂ) (k : Wave) :=
  if N^2 < freqSq k then ‖a k‖ else 0

theorem Frame.tail (a : Frame err) (cap : (∑' k, outside N a.trial k) ≤ Q) :
    Summable (outside N a.actual) ∧ (∑' k, outside N a.actual k) ≤ Q + err := by
  have pos (b : Wave → ℂ) (k : Wave) : 0 ≤ outside N b k := by
    unfold outside
    split <;> positivity
  have fin := a.finite.of_nonneg_of_le (pos a.trial) (by
    intro k
    unfold outside
    split <;> simp)
  have term (k : Wave) : outside N a.actual k ≤
      outside N a.trial k + ‖a.actual k - a.trial k‖ := by
    unfold outside
    split
    · simpa [add_comm] using norm_add_le (a.actual k - a.trial k) (a.trial k)
    positivity
  have major := fin.add a.error.summable
  have sum := major.of_nonneg_of_le (pos a.actual) term
  refine ⟨sum, (sum.tsum_le_tsum term major).trans ?_⟩
  rw [fin.tsum_add a.error.summable, a.error.tsum_eq]
  exact add_le_add_left cap _

/-- Parseval on the omitted waves. The zero mode never enters this sum.
The factor two counts both signs in the half-average convention. -/
theorem Tested.gradient_sq (path : Tested T R A P eU ep E F)
    {V : Type*} [NormedAddCommGroup V] {q : V} (hn : 0 < N)
    (a : Frame (E T)) (cap : (∑' k, outside N a.trial k) ≤ Q)
    (parseval : HasSum (fun k => outside N a.actual k ^ 2 / freqSq k) (2*‖q‖^2)) :
    2*(N*‖q‖)^2 ≤ (Q + curlError T R A P eU ep)^2 := by
  obtain ⟨fin,b⟩ := a.tail cap
  let m := outside N a.actual
  let M := ∑' k, m k
  have pos (k : Wave) : 0 ≤ m k := by unfold m outside; split <;> positivity
  have hm : 0 ≤ M := tsum_nonneg pos
  have top : M ≤ Q + curlError T R A P eU ep :=
    b.trans (add_le_add_right (path.bound (right_mem_Icc.mpr path.time.1)) _)
  have point (k : Wave) : (m k ^ 2 / freqSq k) * N^2 ≤ m k * M := by
    refine le_trans (b := m k ^ 2) ?_ ?_
    · by_cases h : N^2 < freqSq k
      · rw [div_mul_eq_mul_div, div_le_iff₀ ((sq_pos_of_pos hn).trans h)]
        exact mul_le_mul_of_nonneg_left h.le (sq_nonneg _)
      simp [m, outside, h]
    rw [sq]
    exact mul_le_mul_of_nonneg_left (fin.le_tsum k (fun i _ => pos i)) (pos k)
  have h := (parseval.summable.mul_right (N^2)).tsum_le_tsum point (fin.mul_right M)
  rw [tsum_mul_right, parseval.tsum_eq, tsum_mul_right] at h
  change 2 * ‖q‖^2 * N^2 ≤ M * M at h
  linarith only [h, pow_le_pow_left₀ hm top 2]

theorem Tested.gradient (path : Tested T R A P eU ep E F)
    {V : Type*} [NormedAddCommGroup V] {q : V} (hn : 0 < N)
    (a : Frame (E T)) (cap : (∑' k, outside N a.trial k) ≤ Q)
    (parseval : HasSum (fun k => outside N a.actual k ^ 2 / freqSq k) (2*‖q‖^2)) :
    ‖q‖ ≤ (Q + curlError T R A P eU ep) / N := by
  have pos : 0 ≤ Q + curlError T R A P eU ep := by
    refine le_trans ?_ ((a.tail cap).2.trans
      (add_le_add_right (path.bound (right_mem_Icc.mpr path.time.1)) _))
    apply tsum_nonneg
    intro k
    unfold outside
    split <;> positivity
  rw [le_div_iff₀ hn, mul_comm]
  apply le_of_sq_le_sq _ pos
  linarith only [path.gradient_sq hn a cap parseval, sq_nonneg (N*‖q‖)]

/-- The physical curl includes the factor i. For the cosine roll the
price gradient 0.384 B(0) has curl coefficients -0.64 i j on (±1,0).
This subtraction does not alter the error between trial and actual. -/
def paidCurl (k : Wave) : ℂ :=
  if k.2 = 0 ∧ |k.1| = 1 then -Complex.I * (k.1 : ℂ) * 0.64 else 0

def slopeMass (a : Wave → ℂ) (k : Wave) :=
  ‖a k - paidCurl k‖^2 / freqSq k

private theorem frequency_gap (k : Wave) : freqSq k = 0 ∨ 1 ≤ freqSq k := by
  have h : k.1^2 + k.2^2 = 0 ∨ 1 ≤ k.1^2 + k.2^2 := by
    have z := add_nonneg (sq_nonneg k.1) (sq_nonneg k.2)
    omega
  unfold freqSq
  exact_mod_cast h

theorem Frame.coefficient (a : Frame err) (k : Wave) :
    ‖a.actual k - a.trial k‖ ≤ err :=
  (a.error.summable.le_tsum k fun _ _ => norm_nonneg _).trans_eq a.error.tsum_eq

private theorem Frame.slope_term (a : Frame err) {B : ℝ} (hb : 0 ≤ B)
    (k : Wave) (trial : slopeMass a.trial k ≤ 2*B^2) :
    slopeMass a.actual k ≤ slopeMass a.trial k +
      (4*B+err)*‖a.actual k - a.trial k‖ := by
  let x := ‖a.trial k - paidCurl k‖
  let y := ‖a.actual k - a.trial k‖
  have hy : 0 ≤ y := norm_nonneg _
  have e : y ≤ err := a.coefficient k
  have he := hy.trans e
  rcases frequency_gap k with zero|gap
  · simp only [slopeMass,zero,div_zero,zero_add]
    positivity
  have pos : 0 < freqSq k := zero_lt_one.trans_le gap
  have sq : x^2 ≤ 2*B^2 * freqSq k := (div_le_iff₀ pos).mp trial
  have tilt : x ≤ 2*B*freqSq k := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq, mul_le_mul_of_nonneg_left gap (mul_nonneg (sq_nonneg B) pos.le),
      mul_nonneg (sq_nonneg B) pos.le]
  have triangle : ‖a.actual k - paidCurl k‖ ≤ x+y := by
    simpa [x,y,add_comm] using norm_sub_le_norm_sub_add_norm_sub
      (a.actual k) (a.trial k) (paidCurl k)
  change ‖a.actual k - paidCurl k‖^2 / freqSq k ≤ x^2 / freqSq k + (4*B+err)*y
  rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
  linarith only [pow_le_pow_left₀ (norm_nonneg _) triangle 2,
    mul_le_mul_of_nonneg_right tilt hy, mul_le_mul_of_nonneg_right e hy,
    mul_le_mul_of_nonneg_left gap (mul_nonneg he hy)]

/-- The Fourier form of reality at the origin is real. Odd reflection
about (π/2,0) makes the same two coefficients purely imaginary. -/
theorem mean_zero (m : ℂ × ℂ) (reality : m.1.im = 0 ∧ m.2.im = 0)
    (phase : m.1.re = 0 ∧ m.2.re = 0) : m = 0 := by
  exact Prod.ext (Complex.ext phase.1 reality.1) (Complex.ext phase.2 reality.2)

/-- Without the mean condition a unit constant velocity has zero curl
and meets the zero Parseval remainder, yet its gradient norm is positive. -/
theorem mean_obstruction : ∃ (q : ℝ) (m : ℂ × ℂ), 0 < ‖q‖ ∧
    2*‖q‖^2 - ‖m.1‖^2 - ‖m.2‖^2 = 0 := by
  exact ⟨1,(1,1),by norm_num⟩

/-- Full priced gradient including the constant mode. The curl does not
control the mean. For this shear the separate mean condition comes from
oddness of the adjoint under (y,z) ↦ (π-y,-z). The two Parseval sums
use the full signed lattice, with one half for physical energies. -/
theorem Tested.full_gradient (path : Tested T R A P eU ep E F)
    {V : Type*} [NormedAddCommGroup V] {q : V} {S B : ℝ} (a : Frame (E T))
    (mean : ℂ × ℂ) (zero : mean = 0)
    (actual : HasSum (slopeMass a.actual) (2*‖q‖^2 - ‖mean.1‖^2 - ‖mean.2‖^2))
    (trial : HasSum (slopeMass a.trial) (2*S)) (cap : S ≤ B^2) (hb : 0 ≤ B) :
    ‖q‖ ≤ B + curlError T R A P eU ep := by
  have pos : 0 ≤ E T := path.pos T (right_mem_Icc.mpr path.time.1)
  have bound (k : Wave) : slopeMass a.trial k ≤ 2*B^2 := by
    have small := trial.summable.le_tsum k (fun i _ => by unfold slopeMass freqSq; positivity)
    rw [trial.tsum_eq] at small
    linarith only [small,cap]
  have h := hasSum_le (fun k => a.slope_term hb k (bound k)) actual
    (trial.add (a.error.mul_left (4*B+E T)))
  simp only [zero, Prod.fst_zero, Prod.snd_zero, norm_zero,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero] at h
  refine le_trans (b := B + E T) ?_
    (add_le_add_right (path.bound (right_mem_Icc.mpr path.time.1)) _)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h, cap, sq_nonneg (E T)]

/-- Signed response to a real unit pair at (1,2) with polarization
(2,-1)/√5. The price gradient of the reference has no such wave. -/
def tilt (a : Wave → ℂ) := -(a (1,2)).im / √5

theorem tilt_polarization (a : Wave → ℂ) (Y Z : ℂ)
    (curl : a (1,2) = Complex.I*(Z-2*Y)) :
    tilt a = (2*Y.re-Z.re) / √5 := by
  simp [tilt,curl]

theorem Tested.tilt_error (path : Tested T R A P eU ep E F) (a : Frame (E T)) :
    |tilt a.actual - tilt a.trial| ≤ curlError T R A P eU ep / √5 := by
  rw [tilt,tilt,← sub_div,abs_div,abs_of_pos (by positivity : 0 < √(5:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [neg_sub_neg,abs_sub_comm,← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans ((a.coefficient _).trans
    (path.bound (right_mem_Icc.mpr path.time.1)))

theorem Tested.full_cap (path : Tested T R A P eU ep E F)
    {V : Type*} [NormedAddCommGroup V] {q : V} {S : ℝ} (a : Frame (E T))
    (mean : ℂ × ℂ) (zero : mean = 0)
    (actual : HasSum (slopeMass a.actual) (2*‖q‖^2 - ‖mean.1‖^2 - ‖mean.2‖^2))
    (trial : HasSum (slopeMass a.trial) (2*S)) (cap : S ≤ 0.1194)
    (small : curlError T R A P eU ep ≤ 0.0001) : ‖q‖ ≤ 0.346 := by
  have h := path.full_gradient a mean zero actual trial
    (cap.trans (by norm_num : (0.1194:ℝ) ≤ 0.3456^2)) (by norm_num)
  linarith only [h,small]

theorem Tested.tilt_floor (path : Tested T R A P eU ep E F) (a : Frame (E T))
    (floor : 0.1564 ≤ tilt a.trial) (small : curlError T R A P eU ep ≤ 0.0001) :
    0.1563 ≤ tilt a.actual := by
  have gap : curlError T R A P eU ep / √5 ≤ 0.0001 := by
    rw [div_le_iff₀ (by positivity)]
    have lo : 1 ≤ √(5:ℝ) := by norm_num
    linarith only [small,lo]
  linarith only [floor,(abs_le.mp ((path.tilt_error a).trans gap)).1]

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.source_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.source_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.curl_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.curl_edge

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.curl_transport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.curl_transport

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.uneven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.uneven

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.edge_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.edge_sum

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.reindex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.reindex

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.test_of_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.test_of_rows

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.shear_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.shear_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.weight_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.weight_bounds

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Slice.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Slice.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.strain_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.strain_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.strain_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.strain_sharp

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Frame.pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Frame.pointwise

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.stress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.stress

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Frame.tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Frame.tail

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.gradient_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.gradient_sq

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.gradient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.gradient

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Frame.coefficient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Frame.coefficient

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.mean_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.mean_zero

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.mean_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.mean_obstruction

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.full_gradient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.full_gradient

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.tilt_polarization' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.tilt_polarization

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.tilt_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.tilt_error

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.full_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.full_cap

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.tilt_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Tested.tilt_floor
