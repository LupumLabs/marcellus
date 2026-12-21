import Navier.Analysis.ShearColumnLaunchStability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A weighted velocity test near the decaying cosine shear

P, E, F are the squared homogeneous norms of the mean-free perturbation
of orders 0, −1 and −2. D accumulates P. All squared spatial norms use
half the normalized average. Keep the full perturbation in both nonlinear
tests, including any regenerated low frequencies.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath

open Real Set Strain

set_option autoImplicit false
noncomputable section

/-- The clock pays for the linear shear through the next weaker norm. -/
def weight (s : ℝ) := 51 * exp (5.5 * (exp (-s) - 1))

theorem weight_zero : weight 0 = 51 := by norm_num [weight]

private theorem weight_rate (s : ℝ) :
    HasDerivAt weight (-5.5 * exp (-s) * weight s) s := by
  refine (((((hasDerivAt_id' s).neg.exp.sub_const 1).const_mul 5.5).exp).const_mul
    51).congr_deriv ?_
  simp only [Pi.neg_apply,weight]
  ring

theorem weight_range {s : ℝ} (hs : 0 ≤ s) (endpt : 0.52 ≤ exp (-s)) :
    weight s ∈ Icc (20/3*exp (-s)) 51 := by
  have cap : exp 2.64 ≤ 14.5 := by
    have h := (abs_le.mp (exp_bound (x := 0.66) (n := 6) (by norm_num) (by decide))).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    rw [show (2.64 : ℝ) = (4:ℕ)*0.66 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (show exp 0.66 ≤ 1.95 by linarith) 4).trans
      (by norm_num)
  have hi := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num : (0:ℝ) ≤ 5.5) (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hs))))
  unfold weight
  constructor
  · have lo : exp (-s) ≤ 0.52 * exp (5.5*(exp (-s)-0.52)) := by
      linarith only [endpt,add_one_le_exp (5.5*(exp (-s)-0.52))]
    rw [show 5.5*(exp (-s)-0.52) = 2.64 + 5.5*(exp (-s)-1) by ring, exp_add] at lo
    linarith only [lo,mul_le_mul_of_nonneg_right cap (exp_pos (5.5*(exp (-s)-1))).le,
      exp_pos (5.5*(exp (-s)-1))]
  · linarith only [hi]

/-- The inputs are the three velocity tests at an interior time.
G is enstrophy. U is twice the nonlinear work in the first negative
test, V the nonlinear work in the second. The shear bounds use the
actual decay in both negative tests. -/
structure Slice (x b P E F p e f : ℝ) where
  G : ℝ
  U : ℝ
  V : ℝ
  enstrophy : 0 ≤ G
  energy : 0 ≤ P
  weak : 0 ≤ F
  gap : F ≤ E
  velocity : p + 2*G ≤ 10/3*P
  first : e + 2*P ≤ 20/3*x*E + U
  second : f + E ≤ 5.5*x*F + 2*V
  strain : U^2 ≤ κ * G * E * P
  product : (b*V)^2 ≤ 51^2*(E + b*F)*P^2

/-- Radius in the weighted norm, ordinary energy coefficient,
Young parameter and retained dissipation. -/
structure Regime where
  radius : ℝ
  coeff : ℝ
  young : ℝ
  q : ℝ
  radius_pos : 0 ≤ radius
  coeff_pos : 0 ≤ coeff
  young_pos : 0 ≤ young
  q_pos : 0 ≤ q
  absorb : 3*radius^2 ≤ young*coeff
  cost : q + 10/3*coeff + young + 102*radius ≤ 2

def Regime.narrow : Regime :=
  ⟨0.003,0.000216,0.125,1.56,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩

def Regime.wide : Regime :=
  ⟨0.007,0.0009,0.164,1.119,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩

def charge (g : Regime) (b P E F : ℝ) := E + b*F + g.coeff*P

variable {x b P E F p e f : ℝ}

theorem differential (g : Regime) (row : Slice x b P E F p e f)
    (hx : x ∈ Icc (0:ℝ) 1) (hb : 20/3*x ≤ b)
    (small : charge g b P E F ≤ g.radius^2) :
    e + (-5.5*x*b*F + b*f) + g.coeff*p + g.q*P ≤ 0 := by
  have pos : 0 ≤ b := (mul_nonneg (by norm_num) hx.1).trans hb
  have hE := row.weak.trans row.gap
  have cap : E + b*F ≤ g.radius^2 := by
    unfold charge at small
    linarith only [small,mul_nonneg g.coeff_pos row.energy]
  have low : E ≤ g.radius^2 := by linarith only [cap,mul_nonneg pos row.weak]
  have k : κ ≤ 24 := by
    unfold κ
    linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 3]
  have grad := row.enstrophy
  have y := row.energy
  have u : row.U^2 ≤ 24*row.G*g.radius^2*P :=
    row.strain.trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right k grad) low hE (by positivity)) y)
  have u' : row.U ≤ g.young*P + 2*g.coeff*row.G := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg g.young_pos y)
      (mul_nonneg (mul_nonneg zero_le_two g.coeff_pos) grad))
    linarith only [u,sq_nonneg (g.young*P - 2*g.coeff*row.G),
      mul_le_mul_of_nonneg_right g.absorb (mul_nonneg grad y)]
  have v : b*row.V ≤ 51*g.radius*P := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) g.radius_pos) y)
    linarith only [row.product,mul_le_mul_of_nonneg_right cap (sq_nonneg P)]
  linarith only [mul_le_mul_of_nonneg_left row.velocity g.coeff_pos,
    row.first,mul_le_mul_of_nonneg_left row.second pos,
    u',v,mul_le_mul_of_nonneg_right hb hE,mul_le_mul_of_nonneg_right g.cost y]


/-- First crossing argument with no differentiability at launch.
The derivative is needed only where the energy is below the barrier. -/
private theorem barrier {T a : ℝ} {W : ℝ → ℝ} (ht : 0 ≤ T)
    (cont : ContinuousOn W (Icc 0 T)) (small : W 0 < a)
    (slope : ∀ t ∈ Ioo 0 T, W t < a → ∃ d, HasDerivAt W d t ∧ d ≤ 0) :
    W T ≤ W 0 := by
  have localBound (t : ℝ) (mem : t ∈ Icc 0 T)
      (before : ∀ s ∈ Ioo 0 t, W s < a) : W t ≤ W 0 := by
    have step (s : ℝ) (h : s ∈ interior (Icc 0 t)) :
        ∃ d, HasDerivAt W d s ∧ d ≤ 0 := by
      rw [interior_Icc] at h
      exact slope s ⟨h.1,h.2.trans_le mem.2⟩ (before s h)
    have mono : AntitoneOn W (Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (cont.mono (Icc_subset_Icc_right mem.2))
      · exact fun s h => (step s h).choose_spec.1.differentiableAt.differentiableWithinAt
      intro s h
      rw [(step s h).choose_spec.1.deriv]
      exact (step s h).choose_spec.2
    exact mono (left_mem_Icc.mpr mem.1) (right_mem_Icc.mpr mem.1) mem.1
  apply localBound T (right_mem_Icc.mpr ht)
  intro s hs
  by_contra! bad
  have closed : IsClosed {t ∈ Icc 0 T | a ≤ W t} :=
    isClosed_Icc.isClosed_le continuousOn_const cont
  obtain ⟨t,⟨mem,hit⟩,least⟩ :=
    (isCompact_Icc.of_isClosed_subset closed fun _ h => h.1).exists_isLeast
      ⟨s,⟨hs.1.le,hs.2.le⟩,bad⟩
  refine (not_lt.mpr hit) ((localBound t mem ?_).trans_lt small)
  intro u hu
  exact lt_of_not_ge fun h => hu.2.not_ge (least ⟨⟨hu.1.le,hu.2.le.trans mem.2⟩,h⟩)

/-- The analytic inputs contain no smallness or frequency restriction at
positive times. The velocity tests allow rough launches by continuity. -/
structure Tests (T : ℝ) (P E F D : ℝ → ℝ) : Prop where
  time : T ∈ Icc 0 0.64829497291
  velocity : ContinuousOn P (Icc 0 T)
  first : ContinuousOn E (Icc 0 T)
  second : ContinuousOn F (Icc 0 T)
  cumulative : ContinuousOn D (Icc 0 T)
  start : D 0 = 0
  spent : ∀ s ∈ Ioo 0 T, 0 ≤ D s
  final : 0 ≤ P T ∧ 0 ≤ E T ∧ 0 ≤ F T
  test : ∀ s ∈ Ioo 0 T, ∃ p e f, HasDerivAt P p s ∧ HasDerivAt E e s ∧
    HasDerivAt F f s ∧ HasDerivAt D (P s) s ∧
      Nonempty (Slice (exp (-s)) (weight s) (P s) (E s) (F s) p e f)

variable {T : ℝ} {P E F D : ℝ → ℝ}

theorem path (h : Tests T P E F D) (g : Regime)
    (small : charge g 51 (P 0) (E 0) (F 0) < g.radius^2) :
    g.q*D T ≤ charge g 51 (P 0) (E 0) (F 0) := by
  let W := fun s => charge g (weight s) (P s) (E s) (F s) + g.q*D s
  have start : W 0 = charge g 51 (P 0) (E 0) (F 0) := by simp [W,weight_zero,h.start]
  have cont : Continuous weight := continuous_iff_continuousAt.mpr
    fun s => (weight_rate s).continuousAt
  have full : ContinuousOn W (Icc 0 T) :=
    ((h.first.add (cont.continuousOn.mul h.second)).add (h.velocity.const_mul g.coeff)).add
      (h.cumulative.const_mul g.q)
  have slope (s : ℝ) (hs : s ∈ Ioo 0 T) (low : W s < g.radius^2) :
      ∃ d, HasDerivAt W d s ∧ d ≤ 0 := by
    obtain ⟨p,e,f,hp,he,hf,hd,⟨row⟩⟩ := h.test s hs
    refine ⟨_,((he.add ((weight_rate s).mul hf)).add (hp.const_mul g.coeff)).add
      (hd.const_mul g.q),?_⟩
    have bound := (abs_le.mp (exp_bound (x := -0.65) (n := 7) (by norm_num) (by decide))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at bound
    have endpt : 0.52 ≤ exp (-s) := (show 0.52 ≤ exp (-0.65) by linarith only [bound]).trans
      (exp_le_exp.mpr (by linarith only [hs.2,h.time.2]))
    apply differential g row ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩
      (weight_range hs.1.le endpt).1
    unfold W at low
    linarith only [low,mul_nonneg g.q_pos (h.spent s hs)]
  have total := barrier h.time.1 full (start.trans_lt small) slope
  rw [start] at total
  obtain ⟨p,e,f⟩ := h.final
  have pos : 0 ≤ weight T := by unfold weight; positivity
  unfold W charge at total
  unfold charge
  linarith only [total,mul_nonneg g.coeff_pos p,e,mul_nonneg pos f]

variable {N : ℕ} {w r : ℝ}

/-- w and r bound the core and omitted parts of the mean-free perturbation.
These inequalities concern only the initial time. -/
structure Launch (P E F : ℝ → ℝ) (N : ℕ) (w r : ℝ) : Prop where
  velocity : P 0 ≤ w^2 + r^2
  first : E 0 ≤ w^2 + r^2 / ((N:ℝ)^2 + 1)
  second : F 0 ≤ w^2 + r^2 / ((N:ℝ)^2 + 1)^2

/-- Two applications of the integer gap to the omitted Fourier masses.
The resolved modes use only the unit gap. -/
theorem Launch.of_sums {ι : Type*} {a : ι → ℝ} {m : ι → ℕ}
    (mass : Summable a) (pos : ∀ i, 0 ≤ a i) (outside : ∀ i, N^2 < m i)
    (tail : r^2 = ∑' i, a i) (velocity : P 0 ≤ w^2 + r^2)
    (first : E 0 ≤ w^2 + ∑' i, a i / m i)
    (second : F 0 ≤ w^2 + ∑' i, a i / m i / m i) :
    Launch P E F N w r := by
  have bound (i : ι) : a i / (m i : ℝ) ≤ a i := by
    apply div_le_self (pos i)
    exact_mod_cast Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (outside i))
  have nonneg (i : ι) := div_nonneg (pos i) (Nat.cast_nonneg (α := ℝ) (m i))
  have one : (∑' i, a i / m i) ≤ r^2 / ((N:ℝ)^2+1) := by
    rw [tail, le_div_iff₀ (by positivity)]
    exact integer_gap mass pos outside
  refine ⟨velocity,first.trans (by gcongr),second.trans (add_le_add_right ?_ _)⟩
  rw [sq ((N:ℝ)^2+1),← div_div,le_div_iff₀ (by positivity)]
  exact (integer_gap (mass.of_nonneg_of_le nonneg bound) nonneg outside).trans one

def initial (g : Regime) (N : ℕ) (w r : ℝ) :=
  (52 + g.coeff)*w^2 + (1/((N:ℝ)^2+1) + 51/((N:ℝ)^2+1)^2 + g.coeff)*r^2

theorem projection (h : Tests T P E F D) (g : Regime) (launch : Launch P E F N w r)
    (small : initial g N w r < g.radius^2) : g.q * D T ≤ initial g N w r := by
  have bound : charge g 51 (P 0) (E 0) (F 0) ≤ initial g N w r := by
    unfold charge initial
    simp only [div_eq_mul_inv]
    have a := launch.first
    have b := launch.second
    simp only [div_eq_mul_inv] at a b
    linarith only [a,b,mul_le_mul_of_nonneg_left launch.velocity g.coeff_pos]
  exact (path h g (bound.trans_lt small)).trans bound

/-- Rounded bounds at the four integer cutoffs. -/
def narrowGain (N : ℕ) : ℝ :=
  if N = 8 then 0.01774 else if N = 12 then 0.00612 else if N = 16 then 0.00313 else 0.00243

def wideGain (N : ℕ) : ℝ :=
  if N = 8 then 0.02535 else if N = 12 then 0.00914 else if N = 16 then 0.00498 else 0.00399

theorem narrow (h : Tests T P E F D) (launch : Launch P E F N w r)
    (grid : N = 8 ∨ N = 12 ∨ N = 16 ∨ N = 18)
    (small : initial .narrow N w r < 0.000009) :
    D T ≤ 33.34*w^2 + narrowGain N*r^2 := by
  have main := projection h .narrow launch (by norm_num [Regime.narrow] at small ⊢; exact small)
  rcases grid with rfl|rfl|rfl|rfl <;>
    norm_num [initial,Regime.narrow,narrowGain] at main ⊢ <;>
    linarith only [main,sq_nonneg w,sq_nonneg r]

theorem wide (h : Tests T P E F D) (launch : Launch P E F N w r)
    (grid : N = 8 ∨ N = 12 ∨ N = 16 ∨ N = 18)
    (small : initial .wide N w r < 0.000049) :
    D T ≤ 46.48*w^2 + wideGain N*r^2 := by
  have main := projection h .wide launch (by norm_num [Regime.wide] at small ⊢; exact small)
  rcases grid with rfl|rfl|rfl|rfl <;>
    norm_num [initial,Regime.wide,wideGain] at main ⊢ <;>
    linarith only [main,sq_nonneg w,sq_nonneg r]

/-- For a single Fourier mode, a is its mass with the half-average
normalization and v is its contribution to V. The raw bound follows
from the Fourier coefficient of δ ⊗ δ, of norm at most 2P. -/
theorem product_mode {a v P b m : ℝ} (hb : b ∈ Icc (0:ℝ) 51)
    (hm : 0 < m) (ha : 0 ≤ a) (raw : v^2*m^3 ≤ 2*P^2*a) :
    (b*v)^2 ≤ (a/m + b*a/m^2) * (2*P^2*51^2/(m*(m+51))) := by
  have h : b^2*(m+51) ≤ 51^2*(m+b) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hb.2)
      (add_nonneg (mul_nonneg (add_nonneg (by norm_num : (0:ℝ) ≤ 51) hb.1) hm.le)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 51) hb.1))]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right raw (mul_nonneg (sq_nonneg b)
    (by positivity : 0 ≤ m+51)),mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg P) ha)]

/-- A shell of max-norm j+1 contains 8(j+1) lattice points. -/
def shell (j : ℕ) : ℝ := 8 / (((j:ℝ)+1)*(((j:ℝ)+1)^2+51))

private theorem shells (n : ℕ) : (∑ j ∈ Finset.range n, shell j) ≤ 1/2 := by
  have start : (∑ j ∈ Finset.range 5, shell j) + 4/(5:ℝ)^2 ≤ 1/2 := by
    norm_num [Finset.sum_range_succ,shell]
  rcases le_or_gt n 5 with le|gt
  · have bound := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
      (f := shell) (fun _ _ _ => by unfold shell; positivity)
    linarith only [bound,start]
  have tail (j : ℕ) (lo : 5 ≤ j) :
      (∑ i ∈ Finset.range j, shell i) + 4/(j:ℝ)^2 ≤ 1/2 := by
    induction j, lo using Nat.le_induction with
    | base => exact start
    | succ j hj ih =>
      have pos : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
      have step : shell j + 4/((j:ℝ)+1)^2 ≤ 4/(j:ℝ)^2 := by
        unfold shell
        field_simp
        linarith only [pos,sq_nonneg (j:ℝ)]
      rw [Finset.sum_range_succ,Nat.cast_succ]
      linarith only [step,ih]
  exact (le_add_of_nonneg_right (by positivity)).trans (tail n gt.le)

/-- Cauchy on finite sets, followed by the shell estimate. The
mode bound is supplied by product_mode, with u the weighted mass
and v the weighted work. The conclusion is uniform in the truncation. -/
theorem product_sum {ι : Type*} {P : ℝ} {s : ℕ → Finset ι} {u v m : ι → ℝ}
    (n : ℕ) (card : ∀ j, (s j).card ≤ 8*(j+1))
    (size : ∀ j, ∀ i ∈ s j, ((j:ℝ)+1)^2 ≤ m i)
    (pos : ∀ i, 0 ≤ u i)
    (mode : ∀ i, v i ^ 2 ≤ u i * (2*P^2*51^2/(m i*(m i+51)))) :
    (∑ j ∈ Finset.range n, ∑ i ∈ s j, v i)^2 ≤
      51^2 * (∑ j ∈ Finset.range n, ∑ i ∈ s j, u i) * P^2 := by
  have one (j : ℕ) : (∑ i ∈ s j, v i)^2 ≤
      (∑ i ∈ s j, u i) * (2*P^2*51^2*shell j) := by
    let z := (j:ℝ)+1
    have zp : 0 < z := by unfold z; positivity
    have count : ((s j).card:ℝ) ≤ 8*z := by unfold z; exact_mod_cast card j
    let k := 2*P^2*51^2/(z^2*(z^2+51))
    have kp : 0 ≤ k := by unfold k; positivity
    have localBound (i : ι) (hi : i ∈ s j) : v i ^ 2 ≤ u i*k := by
      have a : z^2 ≤ m i := size j i hi
      refine (mode i).trans (mul_le_mul_of_nonneg_left ?_ (pos i))
      unfold k
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul a (add_le_add_left a _) (by positivity) ((sq_nonneg _).trans a))
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s j)
      (fun i _ => pos i) (fun _ _ => kp) localBound).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _ => pos i)
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right count kp).trans_eq ?_
    change 8*z * (2*P^2*51^2/(z^2*(z^2+51))) = 2*P^2*51^2 * (8/(z*(z^2+51)))
    field_simp
  have total := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range n)
    (fun j _ => Finset.sum_nonneg fun i (_ : i ∈ s j) => pos i)
    (fun j _ => show 0 ≤ 2*P^2*51^2*shell j by unfold shell; positivity) (fun j _ => one j)
  rw [← Finset.mul_sum] at total
  refine total.trans ?_
  have nn : 0 ≤ ∑ j ∈ Finset.range n, ∑ i ∈ s j, u i :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => pos i
  linarith only [mul_le_mul_of_nonneg_left (shells n) (mul_nonneg nn (sq_nonneg P))]

/-- Passing to square truncations requires convergence of the work
and the mass, with no derivative of either series. -/
theorem product_limit {ι : Type*} {P E F b V : ℝ} {s : ℕ → Finset ι}
    {u v m : ι → ℝ} (card : ∀ j, (s j).card ≤ 8*(j+1))
    (size : ∀ j, ∀ i ∈ s j, ((j:ℝ)+1)^2 ≤ m i)
    (pos : ∀ i, 0 ≤ u i)
    (mode : ∀ i, v i ^ 2 ≤ u i * (2*P^2*51^2/(m i*(m i+51))))
    (energy : Filter.Tendsto (fun n => ∑ j ∈ Finset.range n, ∑ i ∈ s j, u i)
      Filter.atTop (nhds (E+b*F)))
    (work : Filter.Tendsto (fun n => ∑ j ∈ Finset.range n, ∑ i ∈ s j, v i)
      Filter.atTop (nhds (b*V))) :
    (b*V)^2 ≤ 51^2*(E+b*F)*P^2 :=
  le_of_tendsto_of_tendsto' (work.pow 2) ((energy.const_mul _).mul_const _)
    (fun n => product_sum n card size pos mode)

/-- For the F test use velocity amplitudes divided by squared
frequency. n is the absolute z frequency. The edge goes from j to
j+1 in absolute y frequency. The squared lengths are m and l. -/
def edge (n j : ℝ) :=
  let m := n^2 + j^2
  let l := n^2 + (j+1)^2
  5/3 * n*(2*j+1) / √(m*l) * (3 + 2*(j*(j+1)-n^2)/(m*l))

/-- Pair the two opposite transfers before taking absolute values.
In vorticity the incoming shear multiplier contains the factor
1 − 1/m because the shear itself is on the first shell. -/
theorem edge_pair {n j m l : ℝ} (hm : m = n^2+j^2) (hl : l = n^2+(j+1)^2)
    (mp : 0 < m) (lp : 0 < l) :
    5/3*n*((l-1)/m^2 - (m-1)/l^2)*√(m*l) = edge n j := by
  have root := sq_sqrt (mul_pos mp lp).le
  have pos := sqrt_pos.mpr (mul_pos mp lp)
  unfold edge
  rw [← hm,← hl]
  field_simp
  rw [mul_comm l m,root,hm,hl]
  ring

private theorem scaled_edge {a d z : ℝ} (a0 : 0 ≤ a) (z0 : 10 ≤ z)
    (id : a^2 + d^2 = z) :
    5/3*a / √z * (3 + 2*d/z) ≤ 5.125 := by
  have zp : 0 < z := by linarith only [z0]
  have root := sq_sqrt zp.le
  have pos := sqrt_pos.mpr zp
  have hi : a ≤ √z := le_of_sq_le_sq (by linarith only [root,id,sq_nonneg d]) pos.le
  have diff : d^2 ≤ 2*√z*(√z-a) := by
    linarith only [root,id,sq_nonneg (√z-a)]
  rcases le_total d 0 with neg|posd
  · have cut : 3+2*d/z ≤ 3 := by
      have t := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two neg)
        zp.le
      linarith only [t]
    refine (mul_le_mul_of_nonneg_left cut (by positivity : 0 ≤ 5/3*a/√z)).trans ?_
    field_simp
    linarith only [hi,pos]
  have penalty : 3*d^2/2 ≥ 2*d-0.075*z := by
    linarith only [sq_nonneg (3*d-2),z0]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hi posd,
    mul_le_mul_of_nonneg_right penalty pos.le,
    mul_le_mul_of_nonneg_right diff pos.le,congrArg (fun t => t*(√z-a)) root]

theorem edge_zero {n : ℝ} (hn : 1 ≤ n) : edge n 0 ≤ 2.375 := by
  have np : 0 < n := by linarith only [hn]
  have root := sq_sqrt (show 0 ≤ n^2*(n^2+1) by positivity)
  unfold edge
  norm_num
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,div_pow,root]
  field_simp
  linarith only [mul_nonneg (sq_nonneg (n^2-1)) (by positivity : 0 ≤ 2*n^2+1),
    show 0 < (n^2+1)^3 by positivity]

theorem edge_pos {n j : ℝ} (hn : 1 ≤ n) (hj : 1 ≤ j) : edge n j ≤ 5.125 := by
  have np : 0 < n := by linarith only [hn]
  have jp : 0 < j := by linarith only [hj]
  have m : 2 ≤ n^2 + j^2 := by nlinarith only [hn,hj]
  have l : 5 ≤ n^2 + (j+1)^2 := by nlinarith only [hn,hj]
  have size : 10 ≤ (n^2+j^2)*(n^2+(j+1)^2) := by
    linarith only [mul_le_mul m l (by norm_num) (by positivity)]
  unfold edge
  rw [mul_assoc (5/3 : ℝ) n]
  apply scaled_edge (by positivity) size
  ring

/-- The incident sum also covers the central mode with two outgoing
edges. z frequency zero has no shear transfer. -/
theorem incident (n j : ℕ) :
    edge n j + edge n (↑(j-1 : ℕ)) ≤ 5.5 + ((n:ℝ)^2 + (j:ℝ)^2) := by
  by_cases hn : n = 0
  · simp only [hn,Nat.cast_zero,edge,mul_zero,zero_mul,zero_div]
    linarith only [sq_nonneg (j:ℝ)]
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have sqn := pow_le_pow_left₀ zero_le_one np 2
  rcases j with _ | _ | j
  · norm_num
    linarith only [edge_zero np,sqn]
  · norm_num
    linarith only [edge_zero np,edge_pos np le_rfl,sqn]
  · have hp : 2 ≤ ((j+2:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 2 j
    have prev : 1 ≤ ((j+2-1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ j+2-1)
    linarith only [edge_pos np (show 1 ≤ ((j+2:ℕ):ℝ) by linarith only [hp]),
      edge_pos np prev,sqn,pow_le_pow_left₀ zero_le_two hp 2]

theorem edge_nonneg {n j : ℝ} (hn : 1 ≤ n) (hj : 0 ≤ j) : 0 ≤ edge n j := by
  have np : 0 < n := by linarith only [hn]
  have mp : 0 < n^2+j^2 := by positivity
  have lp : 0 < n^2+(j+1)^2 := by positivity
  rw [← edge_pair rfl rfl mp lp]
  have gap : n^2+j^2 ≤ n^2+(j+1)^2 := by linarith only [hj]
  have base : 1 ≤ n^2+j^2 := by nlinarith only [hn,sq_nonneg j]
  have term := div_le_div₀ (sub_nonneg.mpr (base.trans gap)) (sub_le_sub_right gap 1)
    (pow_pos mp 2) (pow_le_pow_left₀ mp.le gap 2)
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr term)) (by positivity)

/-- The first off-axis edge (1,1) to (2,1) rules out the tempting
round coefficient five. -/
theorem edge_obstruction : 5 < edge 1 1 := by
  unfold edge
  norm_num
  have root := sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
  have hp : 0 < √(10:ℝ) := by positivity
  field_simp
  nlinarith only [root,hp]

open scoped Matrix

/-- The pointwise shear contribution to the first negative test.
Multiplying by two and using |c| ≤ (10/3) exp(−s) gives the 20/3. -/
theorem shear {D : Mat} (hd : TraceFree D) (c : ℝ) :
    |convection !![0,0;c,0] D| ≤ |c| * mass D := by
  have eq : convection !![0,0;c,0] D = c*(2*D 0 0*(D 1 0-D 0 1)) := by
    unfold TraceFree at hd
    simp only [convection,pair,Fintype.sum_prod_type,Fin.sum_univ_two,
      Matrix.mul_apply,Matrix.sub_apply,Matrix.transpose_apply,hd]
    norm_num
    ring
  rw [eq,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold TraceFree at hd
  simp only [mass,Fintype.sum_prod_type,Fin.sum_univ_two,hd]
  rw [abs_le]
  constructor
  · linarith only [sq_nonneg (D 0 0+D 1 0),sq_nonneg (D 0 0-D 0 1)]
  · linarith only [sq_nonneg (D 0 0-D 1 0),sq_nonneg (D 0 0+D 0 1)]

/-- Sum the row bounds over all frequencies. The input work estimate
uses the two incident edge coefficients after 2uv ≤ u²+v². -/
theorem second_test {ι : Type*} {n j : ι → ℕ} {a : ι → ℝ} {V E F x f : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (pos : ∀ i, 0 ≤ a i)
    (mass : HasSum a F)
    (moment : HasSum (fun i => ((n i:ℝ)^2+(j i:ℝ)^2)*a i) E)
    (work : f + 2*E ≤ x * (∑' i, (edge (n i) (j i) + edge (n i) (↑(j i-1:ℕ)))*a i) + 2*V) :
    f + E ≤ 5.5*x*F + 2*V := by
  have low (u v : ℕ) : 0 ≤ edge u v := by
    by_cases hu : u = 0
    · simp [hu,edge]
    exact edge_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu) (Nat.cast_nonneg _)
  have bound (i : ι) : (edge (n i) (j i) + edge (n i) (↑(j i-1:ℕ)))*a i ≤
      5.5*a i + ((n i:ℝ)^2+(j i:ℝ)^2)*a i := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (incident _ _) (pos i)
  have upper := (mass.mul_left 5.5).add moment
  have lower := upper.summable.of_nonneg_of_le
    (fun i => mul_nonneg (add_nonneg (low _ _) (low _ _)) (pos i)) bound
  have sum := (lower.tsum_le_tsum bound upper.summable).trans_eq upper.tsum_eq
  have energy : 0 ≤ E := moment.nonneg fun i => mul_nonneg (by positivity) (pos i)
  linarith only [work,mul_le_mul_of_nonneg_left sum hx.1,mul_le_mul_of_nonneg_right hx.2 energy]

/-- Assemble a time slice from spatial tests. The strain data use the
gradient of the whole perturbation. The factor one half in the midpoint
has canceled the factor two in the derivative of E. Here a is the mass
in F, n and j are absolute frequencies and v is the mode contribution
to the second nonlinear work. Both Fourier limits use square truncations. -/
theorem Slice.of_tests {Ω ι : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (S : Strain.Slice μ) {x b P E F p e f V : ℝ} {m a v : ι → ℝ}
    {n j : ι → ℕ} {s : ℕ → Finset ι}
    (hx : x ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 51)
    (energy : P = S.diss) (weak : E = S.energy)
    (velocity : p + 2*S.rate ≤ 10/3*P)
    (first : e + 2*P ≤ 20/3*x*E - S.work)
    (freq : ∀ i, m i = (n i:ℝ)^2+(j i:ℝ)^2) (gap : ∀ i, 1 ≤ m i)
    (pos : ∀ i, 0 ≤ a i)
    (mass : HasSum a F) (moment : HasSum (fun i => m i*a i) E)
    (second : f + 2*E ≤ x * (∑' i, (edge (n i) (j i) + edge (n i) (↑(j i-1:ℕ)))*a i) + 2*V)
    (card : ∀ k, (s k).card ≤ 8*(k+1))
    (size : ∀ k, ∀ i ∈ s k, ((k:ℝ)+1)^2 ≤ m i)
    (raw : ∀ i, v i^2*m i ≤ 2*P^2*a i)
    (truncated : Filter.Tendsto
      (fun k => ∑ h ∈ Finset.range k, ∑ i ∈ s h, (m i+b)*a i) Filter.atTop (nhds (E+b*F)))
    (work : Filter.Tendsto (fun k => ∑ h ∈ Finset.range k, ∑ i ∈ s h, v i)
      Filter.atTop (nhds V)) :
    Nonempty (Slice x b P E F p e f) := by
  have mp (i : ι) : 0 < m i := zero_lt_one.trans_le (gap i)
  have pe : 0 ≤ P := by
    rw [energy]
    exact Finset.sum_nonneg fun i _ => S.y_pos i
  have fe : F ≤ E := hasSum_le (fun i => le_mul_of_one_le_left (pos i) (gap i)) mass moment
  refine ⟨⟨S.rate,-S.work,V,S.rate_nonneg,pe,mass.nonneg pos,fe,velocity,first,?_,?_,?_⟩⟩
  · exact second_test hx pos mass (by simpa only [← freq] using moment) second
  · rw [neg_sq,energy,weak]
    exact S.work_sq
  · have weighted (i : ι) :
        (b*v i)^2 ≤ ((m i+b)*a i) * (2*P^2*51^2/(m i*(m i+51))) := by
      have h := product_mode (a := a i*m i^2) hb (mp i) (mul_nonneg (pos i) (sq_nonneg _))
        (v := v i) (P := P) (by
          linarith only [mul_le_mul_of_nonneg_right (raw i) (sq_nonneg (m i))])
      have ident : a i*m i^2/m i + b*(a i*m i^2)/m i^2 = (m i+b)*a i := by
        have hi := mp i
        field_simp
      rw [ident] at h
      exact h
    refine product_limit card size (fun i => mul_nonneg (add_nonneg (mp i).le hb.1) (pos i))
      weighted truncated ?_
    simp only [← Finset.mul_sum]
    exact work.const_mul b

end
end Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.weight_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.weight_zero

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.differential' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.differential

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.path' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.path

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.Launch.of_sums' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.Launch.of_sums

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.projection

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.narrow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.narrow

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.wide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.wide

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.product_mode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.product_mode

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.product_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.product_sum

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.product_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.product_limit

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.edge_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.edge_pair

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.edge_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.edge_zero

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.edge_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.edge_pos

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.incident' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.incident

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.edge_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.edge_nonneg

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.edge_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.edge_obstruction

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.shear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.shear

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.second_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.second_test

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.Slice.of_tests' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.Slice.of_tests

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.weight_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodPath.weight_range
