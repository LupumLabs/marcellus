import Navier.Analysis.ShearColumnBranchPath

/-!
# Velocity comparison with a finite correction to ordinary energy

On the full signed lattice let a_k be half the squared velocity coefficient,
P = ∑ a_k and W = ∑ (ε+c_k) a_k. Only c has finite support. The ε term
uses the ordinary energy cancellation of the full nonlinear transport.
For the other term, testing the stress in the divergence-free direction
gains a factor of two in amplitude. No derivative of the initial error is
needed. The weighted energy test and the Fourier identities are inputs.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath

open Real Set MeasureTheory

set_option autoImplicit false
noncomputable section

/-- Resolve the two factors along a unit vector and its perpendicular.
The Fourier phase can depend on both quadratures of the tested mode. -/
theorem tensor_point {e f t : ℝ} (unit : e^2+f^2 = 1) (phase : |t| ≤ 1) (x y : ℝ) :
    |t*((e*x+f*y)*(f*x-e*y))| ≤ (x^2+y^2)/2 := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right phase (abs_nonneg _)).trans ?_
  rw [one_mul,abs_le]
  constructor <;> linarith only [congrArg (fun a => a*(x^2+y^2)) unit,
    sq_nonneg (e*x+f*y+(f*x-e*y)),sq_nonneg (e*x+f*y-(f*x-e*y))]

/-- Here μ is normalized spatial measure, a is half the squared mode
amplitude and A is its amplitude times the frequency length. The phase
is the real projection against that mode, divided by its amplitude. Use
zero for a vanishing mode. The work is *undoubled*. -/
theorem tensor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y phase : Ω → ℝ}
    {e f A m a P work : ℝ} (unit : e^2+f^2 = 1) (size : A^2 = 2*m*a)
    (bound : ∀ᵐ x ∂μ, |phase x| ≤ 1)
    (energy : Integrable (fun x => (X x^2+Y x^2)/2) μ)
    (mass : (∫ x, (X x^2+Y x^2)/2 ∂μ) = P)
    (test : work = A/2 * ∫ x, phase x*((e*X x+f*Y x)*(f*X x-e*Y x)) ∂μ) :
    work^2 ≤ m*a*P^2/2 := by
  have h : |∫ x, phase x*((e*X x+f*Y x)*(f*X x-e*Y x)) ∂μ| ≤ P :=
    abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) energy
      (bound.mono fun x hx => tensor_point unit hx (X x) (Y x))).trans_eq mass)
  rw [test,mul_pow]
  refine (mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2) (sq_nonneg _)).trans_eq ?_
  rw [div_pow,size]
  ring

/-- Weighted Cauchy on the finite correction only. The budget includes
both signs. The mean is free in the nonlinear term because m = 0. -/
theorem correction {ι : Type*} {s : Finset ι} {a m c work : ι → ℝ} {ε P W B : ℝ}
    (he : 0 < ε) (pos : ∀ i, 0 ≤ a i) (freq : ∀ i, 0 ≤ m i)
    (coeff : ∀ i, 0 ≤ c i) (raw : ∀ i ∈ s, work i ^ 2 ≤ m i*a i*P^2/2)
    (budget : ∑ i ∈ s, 2*m i*c i^2/(ε+c i) ≤ B^2)
    (storage : HasSum (fun i => (ε+c i)*a i) W) :
    (∑ i ∈ s, 2*c i*work i)^2 ≤ B^2*W*P^2 := by
  have mode (i : ι) (hi : i ∈ s) :
      (2*c i*work i)^2 ≤ 2*m i*c i^2/(ε+c i) * ((ε+c i)*a i*P^2) := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (raw i hi) (sq_nonneg _)).trans_eq ?_
    have hc := coeff i
    field_simp
  have aux (i : ι) : 0 ≤ (ε+c i)*a i := mul_nonneg (add_nonneg he.le (coeff i)) (pos i)
  have sum := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i _ => div_nonneg (mul_nonneg (mul_nonneg zero_le_two (freq i)) (sq_nonneg _))
      (add_nonneg he.le (coeff i)))
    (fun i _ => mul_nonneg (aux i) (sq_nonneg P)) mode
  rw [← Finset.sum_mul] at sum
  have part := (storage.summable.sum_le_tsum s (fun i _ => aux i)).trans_eq storage.tsum_eq
  rw [mul_assoc (B^2)]
  exact sum.trans (mul_le_mul budget (mul_le_mul_of_nonneg_right part (sq_nonneg P))
    (mul_nonneg (Finset.sum_nonneg fun i _ => aux i) (sq_nonneg P)) (sq_nonneg B))

/-- The budget need only be checked at the largest correction. -/
theorem correction_mono {m ε c C : ℝ} (hm : 0 ≤ m) (he : 0 < ε)
    (hc : 0 ≤ c) (order : c ≤ C) :
    2*m*c^2/(ε+c) ≤ 2*m*C^2/(ε+C) := by
  have hC := hc.trans order
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*m) (sub_nonneg.mpr order))
    (show 0 ≤ ε*(C+c)+C*c by positivity)
  linarith only [h]

/-- Reciprocal Schur factors for an unordered edge. The amplitudes x,y
are the square roots of the modal masses, also for an edge at zero. -/
theorem edge_price {d a b : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    2*d*x*y ≤ a/b*d*x^2 + b/a*d*y^2 := by
  field_simp
  linarith only [mul_nonneg hd (sq_nonneg (a*x-b*y))]

/-- For p=k+q write m=|k|², n=|p|², r=|q|², d=k×p, j=k·p.
Outside the correction disk both weights are ε. The vorticity
multiplier then costs at most ε per unit of base vorticity. -/
theorem exterior {m n r d j ε : ℝ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    (he : 0 ≤ ε) (dot : r = m+n-2*j) (area : d^2+j^2 = m*n) :
    |d*((n-r)*ε + (r-m)*ε)| / (r*√(m*n)) ≤ ε := by
  have h : (d*(n-m))^2 ≤ (r*√(m*n))^2 := by
    rw [mul_pow r,sq_sqrt (mul_pos hm hn).le,dot]
    linarith only [congrArg (fun a => a*(n-m)^2) area,sq_nonneg (2*m*n-(m+n)*j)]
  rw [show d*((n-r)*ε + (r-m)*ε) = ε*(d*(n-m)) by ring,
    abs_mul,abs_of_nonneg he,div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ he
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

structure Regime where
  ε : ℝ
  cap : ℝ
  budget : ℝ
  rate : ℝ
  radius : ℝ
  q : ℝ
  penalty : ℝ
  penalty_pos : 0 < penalty
  positive : 0 < ε
  budget_pos : 0 ≤ budget
  radius_pos : 0 ≤ radius
  q_pos : 0 ≤ q
  absorb : q + budget*radius + cap^2/penalty ≤ rate

abbrev Mode := ℤ × ℤ

def freq (k : Mode) : ℝ := (k.1:ℝ)^2+(k.2:ℝ)^2

def cross (k q : Mode) : ℝ := (k.1:ℝ)*q.2-(k.2:ℝ)*q.1

/-- Signed linear transfer coefficient before taking the absolute value.
The two weights x,y include the full ordinary-energy part. An edge at
the mean involves only the nonzero endpoint's weight. -/
def transfer (k q : Mode) (x y : ℝ) :=
  let m := freq k
  let n := freq (k+q)
  let r := freq q
  if m = 0 then y else if n = 0 then x else
    cross k q * ((n-r)*x+(r-m)*y) / (r*√(m*n))

/-- ω bounds absolute base vorticity. σ sets the reciprocal prices. -/
def incident (σ ω : Mode → ℝ) (ε : ℝ) (c : Mode → ℝ) (k q : Mode) :=
  σ k / σ (k+q) * ω q * transfer k q (ε+c k) (ε+c (k+q))

theorem exterior_incident {σ ω c : Mode → ℝ} {ε : ℝ} {k q : Mode}
    (he : 0 ≤ ε) (hk : 0 < freq k) (hp : 0 < freq (k+q)) (hq : 0 < freq q)
    (left : c k = 0) (right : c (k+q) = 0) (same : σ k = σ (k+q))
    (pos : 0 < σ k) : |incident σ ω ε c k q| ≤ |ω q| * ε := by
  let j : ℝ := (k.1:ℝ)*(k+q).1+(k.2:ℝ)*(k+q).2
  have dot : freq q = freq k+freq (k+q)-2*j := by
    simp [freq,j]
    ring
  have area : cross k q ^ 2 + j^2 = freq k*freq (k+q) := by
    simp [cross,freq,j]
    ring
  simp only [incident,left,right,add_zero,← same,div_self pos.ne',one_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simp only [transfer,if_neg hk.ne',if_neg hp.ne',abs_div,
    abs_of_pos (mul_pos hq (sqrt_pos.mpr (mul_pos hk hp)))]
  exact exterior hk hp hq he dot area

/-- At an exterior row near the support boundary, directly price only
the shifts into the correction disk. The total vorticity charge may
include those shifts as well. -/
theorem crossing_row {σ ω c : Mode → ℝ} {ε rate : ℝ} {k : Mode} {s : Finset Mode}
    (inside : Mode → Prop) [DecidablePred inside]
    (he : 0 ≤ ε) (hk : 0 < freq k) (left : c k = 0) (pos : 0 < σ k)
    (neighbors : ∀ q ∈ s, ¬inside q →
      0 < freq (k+q) ∧ 0 < freq q ∧ c (k+q) = 0 ∧ σ k = σ (k+q))
    (heat : rate + (∑ q ∈ s, |ω q|)*ε +
      ∑ q ∈ s.filter inside, |incident σ ω ε c k q| ≤ 2*freq k*ε) :
    rate + ∑ q ∈ s, |incident σ ω ε c k q| ≤ 2*freq k*(ε+c k) := by
  rw [left,add_zero]
  rw [add_assoc,Finset.sum_mul,Finset.sum_filter,← Finset.sum_add_distrib] at heat
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum ?_)) heat
  intro q hq
  split_ifs with hin
  · exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) he)
  obtain ⟨p,r,right,same⟩ := neighbors q hq hin
  rw [add_zero]
  exact exterior_incident he hk p r left right same pos

/-- A whole exterior row can be certified using just the total base
vorticity and the frequency at the row. -/
theorem exterior_row {σ ω c : Mode → ℝ} {ε rate : ℝ} {k : Mode} {s : Finset Mode}
    (he : 0 ≤ ε) (hk : 0 < freq k) (left : c k = 0) (pos : 0 < σ k)
    (neighbors : ∀ q ∈ s, 0 < freq (k+q) ∧ 0 < freq q ∧ c (k+q) = 0 ∧ σ k = σ (k+q))
    (heat : rate + (∑ q ∈ s, |ω q|)*ε ≤ 2*freq k*ε) :
    rate + ∑ q ∈ s, |incident σ ω ε c k q| ≤ 2*freq k*(ε+c k) := by
  apply crossing_row (fun _ => False) he hk left pos (fun q hq _ => neighbors q hq)
  simpa using heat

/-- A slab fixes the vorticity bounds, the finite correction, and the
Schur factors. Each row is checked at both ends with the same slope.
Rows are required on the whole lattice, including shifts crossing the
support boundary. -/
structure Slab (z : Regime) (l u : ℝ) where
  base : Finset Mode
  support : Finset Mode
  σ : Mode → ℝ
  ω : Mode → ℝ
  left : Mode → ℝ
  right : Mode → ℝ
  slope : Mode → ℝ
  schur : ∀ k, 0 < σ k
  clock : ∀ k, (u-l)*slope k = right k - left k
  nonneg : ∀ k, 0 ≤ right k
  order : ∀ k, right k ≤ left k
  finite : ∀ k ∉ support, left k = 0
  maximum : ∀ k, z.ε + left k ≤ z.cap
  cost : ∑ k ∈ support, 2*freq k*left k^2/(z.ε+left k) ≤ z.budget^2
  first : ∀ k, slope k + z.rate + ∑ q ∈ base, |incident σ ω z.ε left k q| ≤
    2*freq k*(z.ε+left k)
  last : ∀ k, slope k + z.rate + ∑ q ∈ base, |incident σ ω z.ε right k q| ≤
    2*freq k*(z.ε+right k)

variable {z : Regime} {l u s v R W d : ℝ}

namespace Slab

variable (b : Slab z l u)

def coeff (s : ℝ) (k : Mode) :=
  let t := (s-l)/(u-l)
  (1-t)*b.left k + t*b.right k

private theorem fraction (hs : s ∈ Ioo l u) : (s-l)/(u-l) ∈ Icc (0:ℝ) 1 := by
  have h := sub_pos.mpr (hs.1.trans hs.2)
  exact ⟨div_nonneg (sub_nonneg.mpr hs.1.le) h.le,
    (div_le_one h).mpr (sub_le_sub hs.2.le le_rfl)⟩

theorem bounds (hs : s ∈ Ioo l u) (k : Mode) :
    0 ≤ b.coeff s k ∧ b.coeff s k ≤ b.left k := by
  obtain ⟨lo,hi⟩ := fraction hs
  have le := b.order k
  have pos := b.nonneg k
  unfold coeff
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (pos.trans le)) (mul_nonneg lo pos),
    by linarith only [mul_le_mul_of_nonneg_left le lo]⟩

theorem budget (hs : s ∈ Ioo l u) :
    ∑ k ∈ b.support, 2*freq k*b.coeff s k^2/(z.ε+b.coeff s k) ≤ z.budget^2 := by
  apply le_trans _ b.cost
  apply Finset.sum_le_sum
  intro k _
  obtain ⟨lo,hi⟩ := b.bounds hs k
  exact correction_mono (by unfold freq; positivity) z.positive lo hi

private theorem mix (s : ℝ) (k q : Mode) :
    incident b.σ b.ω z.ε (b.coeff s) k q =
      (1-(s-l)/(u-l))*incident b.σ b.ω z.ε b.left k q +
        (s-l)/(u-l)*incident b.σ b.ω z.ε b.right k q := by
  simp only [incident,transfer,coeff]
  split_ifs <;> ring

theorem row (hs : s ∈ Ioo l u) (k : Mode) :
    b.slope k + z.rate + ∑ q ∈ b.base, |incident b.σ b.ω z.ε (b.coeff s) k q| ≤
      2*freq k*(z.ε+b.coeff s k) := by
  let t := (s-l)/(u-l)
  have ht : t ∈ Icc (0:ℝ) 1 := fraction hs
  have pos := sub_nonneg.mpr ht.2
  have term (q : Mode) (_ : q ∈ b.base) :
      |incident b.σ b.ω z.ε (b.coeff s) k q| ≤
        (1-t)*|incident b.σ b.ω z.ε b.left k q| + t*|incident b.σ b.ω z.ε b.right k q| := by
    rw [b.mix]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul,abs_mul,abs_of_nonneg pos,abs_of_nonneg ht.1])
  have total := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at total
  refine (add_le_add le_rfl total).trans ?_
  dsimp only [coeff]
  linarith only [mul_le_mul_of_nonneg_left (b.first k) pos,
    mul_le_mul_of_nonneg_left (b.last k) ht.1]

end Slab

/-- Analytic inputs at an interior time. The projected stress uses the
full physical error (X,Y), including both constant components. The
polarization e,f and real phase in the test are allowed to vary by mode.
The linear term combines heat, the derivative of the weights, all
symmetrized edge prices, and signed residual work F (already doubled).
Here a and r are half the squared modal amplitudes of error and residual. -/
structure Slice (b : Slab z l u) (s v R W d : ℝ) where
  a : Mode → ℝ
  r : Mode → ℝ
  F : Mode → ℝ
  work : Mode → ℝ
  L : ℝ
  μ : Measure (ℝ × ℝ)
  X : ℝ × ℝ → ℝ
  Y : ℝ × ℝ → ℝ
  pos : ∀ k, 0 ≤ a k
  mass : HasSum a (v^2)
  storage : HasSum (fun k => (z.ε+b.coeff s k)*a k) W
  defect : ∀ k, 0 ≤ r k
  residual : HasSum r (R^2)
  pairing : ∀ k, F k ^ 2 ≤ 4*a k*r k
  energy : Integrable (fun x => (X x^2+Y x^2)/2) μ
  parseval : (∫ x, (X x^2+Y x^2)/2 ∂μ) = v^2
  projected : ∀ k ∈ b.support, ∃ (e f A : ℝ) (phase : ℝ × ℝ → ℝ),
    e^2+f^2 = 1 ∧ A^2 = 2*freq k*a k ∧ (∀ᵐ x ∂μ, |phase x| ≤ 1) ∧
    work k = A/2 * ∫ x, phase x*((e*X x+f*Y x)*(f*X x-e*Y x)) ∂μ
  linear : HasSum (fun k =>
    (b.slope k - 2*freq k*(z.ε+b.coeff s k) +
      ∑ q ∈ b.base, |incident b.σ b.ω z.ε (b.coeff s) k q|)*a k +
      (z.ε+b.coeff s k)*F k) L
  test : d ≤ L + ∑ k ∈ b.support, 2*b.coeff s k*work k

variable {b : Slab z l u}

private theorem residual_mode {a r w F M cost : ℝ} (hc : 0 < cost) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hw : 0 ≤ w) (cap : w ≤ M) (test : F^2 ≤ 4*a*r) :
    w*F ≤ M^2/cost*a + cost*r := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have h := mul_le_mul (pow_le_pow_left₀ hw cap 2) test (sq_nonneg F) (sq_nonneg M)
  have product : M^2/cost*a * (cost*r) = M^2*a*r := by field_simp
  linarith only [h,product,sq_nonneg (M^2/cost*a - cost*r)]

theorem Slice.linear_bound (p : Slice b s v R W d) (hs : s ∈ Ioo l u) :
    p.L ≤ (z.cap^2/z.penalty-z.rate)*v^2 + z.penalty*R^2 := by
  refine hasSum_le ?_ p.linear
    ((p.mass.mul_left (z.cap^2/z.penalty-z.rate)).add (p.residual.mul_left z.penalty))
  intro k
  have h := b.bounds hs k
  have cap := (add_le_add le_rfl h.2).trans (b.maximum k)
  have f := residual_mode z.penalty_pos (p.pos k) (p.defect k) (add_nonneg z.positive.le h.1)
    cap (p.pairing k)
  linarith only [f,mul_le_mul_of_nonneg_right (b.row hs k) (p.pos k)]

theorem differential (p : Slice b s v R W d) (hs : s ∈ Ioo l u) (small : W ≤ z.radius^2) :
    d + z.q*v^2 ≤ z.penalty*R^2 := by
  have raw (k : Mode) (hk : k ∈ b.support) : p.work k ^ 2 ≤ freq k*p.a k*(v^2)^2/2 := by
    obtain ⟨e,f,A,phase,unit,size,bound,test⟩ := p.projected k hk
    exact tensor unit size bound p.energy p.parseval test
  have h := correction z.positive p.pos (fun k => by unfold freq; positivity)
    (fun k => (b.bounds hs k).1) raw (b.budget hs) p.storage
  have cost : (∑ k ∈ b.support, 2*b.coeff s k*p.work k) ≤ z.budget*z.radius*v^2 := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg z.budget_pos z.radius_pos) (sq_nonneg _))
    rw [mul_pow,mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left small (sq_nonneg _)) (sq_nonneg _))
  linarith only [cost,p.test,p.linear_bound hs,mul_le_mul_of_nonneg_right z.absorb (sq_nonneg v)]

/-- H is storage, D is cumulative error energy and J is remaining
squared residual cost. No derivative at launch or at a slab join enters.
The common continuous storage must realize the weighted sums throughout
each open slab. -/
structure Tests (z : Regime) (T : ℝ) (H D J : ℝ → ℝ) : Prop where
  storage : ContinuousOn H (Icc 0 T)
  cumulative : ContinuousOn D (Icc 0 T)
  residual : ContinuousOn J (Icc 0 T)
  start : D 0 = 0
  final : 0 ≤ H T
  pos : ∀ t ∈ Icc 0 T, 0 ≤ D t ∧ 0 ≤ J t
  grid : ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = T ∧ Monotone t ∧
    ∀ i < n, ∃ B : Slab z (t i) (t (i+1)), ∀ s ∈ Ioo (t i) (t (i+1)),
      ∃ v R d, HasDerivAt H d s ∧ HasDerivAt D (v^2) s ∧ HasDerivAt J (-(R^2)) s ∧
        Nonempty (Slice B s v R (H s) d)

variable {T e r : ℝ} {H D J : ℝ → ℝ}

/-- First contact on successive slabs keeps the nonlinear work below
the preassigned allowance. -/
theorem path (h : Tests z T H D J) (small : H 0 + z.penalty*J 0 < z.radius^2) :
    z.q*D T ≤ H 0 + z.penalty*J 0 := by
  let f := fun s => H s + z.q*D s + z.penalty*J s
  have cont : ContinuousOn f (Icc 0 T) :=
    (h.storage.add (h.cumulative.const_mul z.q)).add (h.residual.const_mul z.penalty)
  obtain ⟨n,t,start,last,mono,tests⟩ := h.grid
  have time (i : ℕ) (hi : i ≤ n) : t i ∈ Icc 0 T :=
    ⟨start.symm.trans_le (mono (Nat.zero_le _)),(mono hi).trans_eq last⟩
  have bound (i : ℕ) (hi : i ≤ n) : f (t i) ≤ H 0 + z.penalty*J 0 := by
    induction i with
    | zero => simp [f,start,h.start]
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le hi)
      have sub : Icc (t i) (t (i+1)) ⊆ Icc 0 T :=
        Icc_subset_Icc (time i (Nat.le_of_succ_le hi)).1 (time _ hi).2
      refine le_trans (BranchPath.barrier (mono (Nat.le_succ _)) (cont.mono sub)
        (prev.trans_lt small) ?_) prev
      intro s hs low
      obtain ⟨B,slab⟩ := tests i hi
      obtain ⟨v,R,d,dh,dd,dj,⟨row⟩⟩ := slab s hs
      obtain ⟨pd,pj⟩ := h.pos s (sub (Ioo_subset_Icc_self hs))
      refine ⟨_,(dh.add (dd.const_mul z.q)).add (dj.const_mul z.penalty),?_⟩
      have cap : H s ≤ z.radius^2 := by
        unfold f at low
        linarith only [low,mul_nonneg z.q_pos pd,mul_nonneg z.penalty_pos.le pj]
      linarith only [differential row hs cap]
  have final := bound n le_rfl
  rw [last] at final
  have mem := time n le_rfl
  rw [last] at mem
  unfold f at final
  linarith only [final,h.final,mul_nonneg z.penalty_pos.le (h.pos T mem).2]

/-- The low masses include all drift and the trial mismatch. On the
disjoint high masses only ε is charged, with no enstrophy requirement. -/
theorem launch {ι : Type*} {low high c : ι → ℝ} {A B b : ℝ}
    (pos : ∀ i, 0 ≤ low i) (cap : ∀ i, z.ε+c i ≤ z.cap) (max_pos : 0 ≤ z.cap)
    (outside : ∀ i, c i*high i = 0)
    (resolved : HasSum low B) (size : B ≤ (b+e)^2) (tail : HasSum high (r^2))
    (storage : HasSum (fun i => (z.ε+c i)*(low i+high i)) A) :
    A ≤ z.cap*(b+e)^2 + z.ε*r^2 := by
  have h : A ≤ z.cap*B + z.ε*r^2 := by
    refine hasSum_le ?_ storage ((resolved.mul_left z.cap).add (tail.mul_left z.ε))
    intro i
    linarith only [outside i,mul_le_mul_of_nonneg_right (cap i) (pos i)]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left size max_pos) le_rfl)

def initial (z : Regime) (b e r : ℝ) :=
  z.cap*(b+e)^2 + z.ε*r^2 + z.penalty * 0.0000000000000001

theorem projection {b : ℝ} (h : Tests z T H D J)
    (launch : H 0 ≤ z.cap*(b+e)^2 + z.ε*r^2)
    (residual : J 0 ≤ 0.0000000000000001)
    (small : initial z b e r < z.radius^2) :
    z.q*D T ≤ initial z b e r := by
  have bound : H 0 + z.penalty*J 0 ≤ initial z b e r := by
    unfold initial
    linarith only [launch,mul_le_mul_of_nonneg_left residual z.penalty_pos.le]
  exact (path h (bound.trans_lt small)).trans bound

end
end Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.tensor_point' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.tensor_point

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.tensor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.tensor

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.correction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.correction

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.correction_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.correction_mono

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.edge_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.edge_price

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.exterior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.exterior

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.exterior_incident' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.exterior_incident

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.crossing_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.crossing_row

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.exterior_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.exterior_row

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.Slab.bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.Slab.bounds

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.Slab.budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.Slab.budget

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.Slab.row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.Slab.row

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.Slice.linear_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.Slice.linear_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.differential' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.differential

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.path' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.path

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.launch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.launch

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.projection
