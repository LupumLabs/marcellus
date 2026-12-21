import Navier.Analysis.ShearColumnNeighborhoodPath

/-!
# Velocity comparison with a nonvertical approximate base

All energies use half the normalized spatial average. The error includes
both constant components. Its cumulative energy D pays for the nonlinear
work in the price. Only continuity is needed at the launch and slab joins.
The tests on the open slabs are analytic inputs.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath

open Real Set Strain

set_option autoImplicit false
noncomputable section

variable {l u b g γ σ R A B : ℝ} {P D : ℝ → ℝ}

private theorem decrease {f : ℝ → ℝ} (time : l ≤ u)
    (cont : ContinuousOn f (Icc l u))
    (row : ∀ t ∈ Ioo l u, ∃ d, HasDerivAt f d t ∧ d ≤ 0) :
    f u ≤ f l := by
  have mono : AntitoneOn f (Icc l u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cont
    · rw [interior_Icc]
      exact fun t h => (row t h).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t h
    rw [(row t h).choose_spec.1.deriv]
    exact (row t h).choose_spec.2
  exact mono (left_mem_Icc.mpr time) (right_mem_Icc.mpr time) time

/-- σ bounds the spectral radius of the symmetric velocity gradient.
R bounds the energy norm of the residual. G is enstrophy and M bounds
the norm of the conserved difference of the means. -/
theorem relative {p G M v : ℝ}
    (en : p + 2*G ≤ 2*σ*v^2 + 2*R*v) (gap : v^2 ≤ G + M^2)
    (rate : 2*σ - 2 + γ ≤ g) (pos : 0 < γ) :
    p ≤ g*v^2 + (2*M^2 + R^2/γ) := by
  have cost : 2*R*v ≤ γ*v^2 + R^2/γ := by
    field_simp
    linarith only [sq_nonneg (γ*v-R)]
  linarith only [cost,en,gap,mul_le_mul_of_nonneg_right rate (sq_nonneg v)]

/-- Backward affine multiplier on one slab. A and B are its left and
right values. The recurrence can use rounded-up coefficients. -/
theorem ordinary_slab {z : ℝ} (time : l < u)
    (positive : 0 ≤ B) (order : B ≤ A) (rate : 0 ≤ g) (source : 0 ≤ z)
    (step : B + (u-l)*(1+g*A) ≤ A)
    (power : ContinuousOn P (Icc l u)) (spent : ContinuousOn D (Icc l u))
    (row : ∀ t ∈ Ioo l u, 0 ≤ P t ∧ ∃ p, HasDerivAt P p t ∧ HasDerivAt D (P t) t ∧
      p ≤ g*P t + z) :
    D u + B*P u ≤ D l + A*P l + (u-l)*A*z := by
  let a := fun t => B + (u-t)*((A-B)/(u-l))
  let f := fun t => D t + a t * P t - (t-l)*(A*z)
  have h : 0 < u-l := sub_pos.mpr time
  have slope : 1+g*A ≤ (A-B)/(u-l) := by
    rw [le_div_iff₀ h]
    linarith only [step]
  have c : 0 ≤ (A-B)/(u-l) := div_nonneg (sub_nonneg.mpr order) h.le
  have left : a l = A := by
    unfold a
    field_simp
    ring
  have right : a u = B := by simp [a]
  have cont : ContinuousOn a (Icc l u) := by unfold a; fun_prop
  have endpt : f u ≤ f l := by
    apply decrease time.le ((spent.add (cont.mul power)).sub (by fun_prop))
    intro t ht
    obtain ⟨pos,p,hp,hd,ineq⟩ := row t ht
    have da : HasDerivAt a (-(1:ℝ)*((A-B)/(u-l))) t :=
      (((hasDerivAt_id' t).const_sub u).mul_const _).const_add B
    refine ⟨_,(hd.add (da.mul hp)).sub (((hasDerivAt_id' t).sub_const l).mul_const (A*z)),?_⟩
    have lo : 0 ≤ a t := add_nonneg positive (mul_nonneg (sub_nonneg.mpr ht.2.le) c)
    have hi : a t ≤ A := (add_le_add_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ht.1.le u) c) B).trans_eq left
    linarith only [mul_le_mul_of_nonneg_left ineq lo,
      mul_le_mul_of_nonneg_right hi (add_nonneg (mul_nonneg rate pos) source),
      mul_le_mul_of_nonneg_right slope pos]
  unfold f at endpt
  rw [left,right] at endpt
  linarith only [endpt]

/-- Finite slab estimates telescope. A possible nonzero terminal
weight costs nothing. No monotonicity of the slab lengths is needed. -/
theorem telescope (n : ℕ) (t a z : ℕ → ℝ)
    (start : D (t 0) = 0) (last : 0 ≤ a n * P (t n))
    (step : ∀ i < n, D (t (i+1)) + a (i+1)*P (t (i+1)) ≤
      D (t i) + a i*P (t i) + z i) :
    D (t n) ≤ a 0 * P (t 0) + ∑ i ∈ Finset.range n, z i := by
  have all := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => sub_le_iff_le_add'.mpr (step i (Finset.mem_range.mp hi)))
  rw [Finset.sum_range_sub (fun i => D (t i) + a i*P (t i)),start] at all
  linarith only [all,last]

/-! ## A finite correction to the negative energy

Write m = |k|², a_k = |δ_k|²/2 and w_k = 1/m + c_k, omitting
1/m at zero. The storage is W = ∑ (w_k + ε) a_k. The c_k are
nonnegative, piecewise affine and supported on a fixed finite disk.
The high frequencies of the solution are never truncated.
-/

/-- For each unsigned edge the sum of both linear transfers is at
most 2 d x y, where x,y are square roots of the two modal masses.
The zero mode uses the Euclidean length of its two components. -/
theorem edge_price {d : ℝ} (hd : 0 ≤ d) (x y : ℝ) :
    2*d*x*y ≤ d*x^2 + d*y^2 := by
  linarith only [mul_nonneg hd (sq_nonneg (x-y))]

/-- At a mean interaction x is the amplitude of the mean. This
changes neither the sign nor the multiplicity of the two transfers. -/
theorem mean_price {d : ℝ} (hd : 0 ≤ d) (x y : ℝ) :
    2*d*x*y ≤ 10/17*d*x^2 + 17/10*d*y^2 := by
  linarith only [mul_nonneg hd (sq_nonneg (10*x-17*y))]

/-- Exterior edge with c=0 at both ends. Let p=k+q, m=|k|², n=|p|²,
r=|q|², d=k×q and j=k·p. Then 2d=(k+p)×q and n-m=(k+p)·q.
The coefficient below multiplies the absolute base vorticity at q. -/
theorem exterior {m n r d j : ℝ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    (dot : 2*j = m+n-r) (cs : j^2 ≤ m*n)
    (polar : (2*d)^2 + (n-m)^2 = (2*(m+n)-r)*r) :
    |d*((n-r)/m-(m-r)/n)| / (r*√(m*n)) ≤ 1/m + 1/n := by
  have hj : |j| ≤ √(m*n) := abs_le_sqrt cs
  have hd : |2*d*(n-m)| ≤ (m+n)*r := by
    rw [abs_le]
    constructor <;> linarith only [polar,sq_nonneg (2*d+(n-m)),sq_nonneg (2*d-(n-m)),
      sq_nonneg r]
  have id : d*((n-r)/m-(m-r)/n) = (2*d*(n-m))*j/(m*n) := by
    field_simp
    linarith only [congrArg (fun x => d*(n-m)*x) dot]
  rw [id,abs_div,abs_mul,abs_of_pos (mul_pos hm hn)]
  have bound := mul_le_mul hd hj (abs_nonneg _) (by positivity)
  field_simp
  rw [mul_comm n m]
  linarith only [bound]

/-- Collect the edge prices, heat and clock derivatives over the whole
lattice. The incident coefficients include all base shifts, even when
one endpoint is outside the support of the finite correction. -/
theorem linear_test {ι : Type*} {a w m c edge : ι → ℝ} {v L : ℝ}
    (pos : ∀ i, 0 ≤ a i) (mass : HasSum a (v^2))
    (lin : HasSum (fun i => (c i - 2*m i*w i + edge i)*a i) L)
    (row : ∀ i, c i + 1.5 + edge i ≤ 2*m i*w i) :
    L + 1.5*v^2 ≤ 0 := by
  have cmp := hasSum_le (fun i => mul_le_mul_of_nonneg_right
    (show c i - 2*m i*w i + edge i ≤ -1.5 by linarith only [row i]) (pos i))
    lin (mass.mul_left (-1.5))
  linarith only [cmp]

/-- A coefficient of δ ⊗ δ has size at most 2P by spatial Cauchy.
The raw bound is for a single mode's contribution to the undoubled
work. In particular the mode at zero costs nothing. -/
theorem correction {ι : Type*} {s : Finset ι} {a m c work : ι → ℝ} {P W : ℝ}
    (pos : ∀ i, 0 ≤ a i) (freq : ∀ i, 0 ≤ m i) (coeff : ∀ i, 0 ≤ c i)
    (raw : ∀ i, work i ^ 2 ≤ 2 * m i * a i * P^2)
    (budget : ∑ i ∈ s, 2*(m i*c i)^2/(1+m i*c i) ≤ 7.3^2)
    (storage : ∑ i ∈ s, (1/m i + c i)*a i ≤ W) :
    (∑ i ∈ s, c i*work i)^2 ≤ 7.3^2*W*P^2 := by
  have mode (i : ι) (_ : i ∈ s) :
      (c i*work i)^2 ≤ (2*(m i*c i)^2/(1+m i*c i)) * ((1/m i + c i)*a i*P^2) := by
    obtain hz | hp := (freq i).eq_or_lt
    · have zero : work i = 0 := by
        apply sq_eq_zero_iff.mp
        linarith only [raw i,sq_nonneg (work i),congrArg (fun x => 2*x*a i*P^2) hz]
      simp [zero,← hz]
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (raw i) (sq_nonneg _)).trans_eq ?_
    have hc := coeff i
    field_simp
  have aux (i : ι) : 0 ≤ (1/m i + c i)*a i :=
    mul_nonneg (add_nonneg (one_div_nonneg.mpr (freq i)) (coeff i)) (pos i)
  have sum := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i _ => div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      (add_nonneg zero_le_one (mul_nonneg (freq i) (coeff i))))
    (fun i _ => mul_nonneg (aux i) (sq_nonneg P)) mode
  rw [← Finset.sum_mul] at sum
  refine sum.trans ?_
  rw [mul_assoc ((7.3:ℝ)^2)]
  exact mul_le_mul budget (mul_le_mul_of_nonneg_right storage (sq_nonneg P))
    (mul_nonneg (Finset.sum_nonneg (fun i _ => aux i)) (sq_nonneg P)) (by norm_num)

structure Regime where
  ε : ℝ
  radius : ℝ
  young : ℝ
  q : ℝ
  positive : 0 ≤ ε
  radius_pos : 0 ≤ radius
  young_pos : 0 ≤ young
  q_pos : 0 ≤ q
  absorb : 3*radius^2 ≤ ε*young
  cost : q + young + 14.6*radius + 11*ε + 0.004 ≤ 1.5

def Regime.narrow : Regime :=
  ⟨0.001,0.01,0.3,1.036,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩

def Regime.wide : Regime :=
  ⟨0.004,0.0155,0.1802,1.045,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩

/-- Time slice of the velocity comparison. v is the velocity difference
norm and R the residual norm. The linear price L excludes the ordinary
ε-weighted energy, bounded separately by twice the strain. U comes from
the first negative test on the mean-free part. Advection by the constant
difference of the means is skew in this test. V includes the full products.
F is twice the residual work, estimated with the largest total weight. -/
structure Slice (g : Regime) (v R W d : ℝ) where
  G : ℝ
  U : ℝ
  V : ℝ
  L : ℝ
  F : ℝ
  enstrophy : 0 ≤ G
  test : d + 2*g.ε*G ≤ L + 11*g.ε*v^2 + U + 2*V + F
  linear : L + 1.5*v^2 ≤ 0
  strain : U^2 ≤ κ*G*W*v^2
  product : V^2 ≤ 7.3^2*W*(v^2)^2
  residual : F ≤ 2*2.79*R*v

/-- Both endpoints of a slab suffice for an incident row. The signed
affine edge coefficients already include the slab-wide vorticity caps
and the Schur factors. The same clock derivative c is used at both ends. -/
theorem affine_row {ι : Type*} {s : Finset ι} {a b : ι → ℝ} {c m x y t : ℝ}
    (time : t ∈ Icc (0:ℝ) 1)
    (left : c + 1.5 + ∑ i ∈ s, |a i| ≤ 2*m*x)
    (right : c + 1.5 + ∑ i ∈ s, |b i| ≤ 2*m*y) :
    c + 1.5 + ∑ i ∈ s, |(1-t)*a i+t*b i| ≤ 2*m*((1-t)*x+t*y) := by
  have pos := sub_nonneg.mpr time.2
  have term (i : ι) (_ : i ∈ s) :
      |(1-t)*a i+t*b i| ≤ (1-t)*|a i|+t*|b i| := by
    simpa only [abs_mul,abs_of_nonneg pos,abs_of_nonneg time.1] using
      abs_add_le ((1-t)*a i) (t*b i)
  have total := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at total
  linarith only [total,mul_le_mul_of_nonneg_left left pos,mul_le_mul_of_nonneg_left right time.1]

/-- Assemble a slice from the modal work bounds and the spatial
commutator test. The ordinary part of the test uses twice the maximum
strain at most 11. For S use the gradient of the fluctuation and
the gradient of its mean-free inverse Laplacian. Its work is undoubled
because the midpoint in the commutator introduces a factor one half. -/
theorem Slice.of_tests {Ω ι : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (S : Strain.Slice μ) {z : Regime} {v R W d L F : ℝ}
    {a w m c rate edge work : ι → ℝ} {s : Finset ι}
    (pos : ∀ i, 0 ≤ a i) (freq : ∀ i, 0 ≤ m i) (coeff : ∀ i, 0 ≤ c i)
    (mass : HasSum a (v^2))
    (lin : HasSum (fun i => (rate i - 2*m i*w i + edge i)*a i) L)
    (row : ∀ i, rate i + 1.5 + edge i ≤ 2*m i*w i)
    (raw : ∀ i, work i ^ 2 ≤ 2 * m i * a i * (v^2)^2)
    (budget : ∑ i ∈ s, 2*(m i*c i)^2/(1+m i*c i) ≤ 7.3^2)
    (storage : ∑ i ∈ s, (1/m i + c i)*a i ≤ W)
    (weak : S.energy ≤ W) (power : S.diss ≤ v^2)
    (test : d + 2*z.ε*S.rate ≤
      L + 11*z.ε*v^2 - S.work + 2*(∑ i ∈ s, c i*work i) + F)
    (residual : F ≤ 2*2.79*R*v) :
    Nonempty (Slice z v R W d) := by
  refine ⟨⟨S.rate,-S.work,_,L,F,S.rate_nonneg,?_,linear_test pos mass lin row,?_,
    correction pos freq coeff raw budget storage,residual⟩⟩
  · simpa only [sub_eq_add_neg] using test
  rw [neg_sq]
  have e : 0 ≤ S.energy := Finset.sum_nonneg (fun i _ => S.x_pos i)
  have p : 0 ≤ S.diss := Finset.sum_nonneg (fun i _ => S.y_pos i)
  have k := mul_nonneg κ_pos.le S.rate_nonneg
  exact S.work_sq.trans (mul_le_mul (mul_le_mul_of_nonneg_left weak k) power p
    (mul_nonneg k (e.trans weak)))

variable {v W d : ℝ}

theorem differential (z : Regime) (row : Slice z v R W d) (small : W ≤ z.radius^2) :
    d + z.q*v^2 ≤ 2000*R^2 := by
  have k : κ ≤ 24 := by
    unfold κ
    linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 3]
  have hp := row.enstrophy
  have h : row.U^2 ≤ 24*row.G*z.radius^2*v^2 := by
    refine row.strain.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left small (mul_nonneg κ_pos.le hp)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k hp) (sq_nonneg _))
  have hu : row.U ≤ z.young*v^2 + 2*z.ε*row.G := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg z.young_pos (sq_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two z.positive) hp))
    linarith only [h,sq_nonneg (z.young*v^2-2*z.ε*row.G),
      mul_le_mul_of_nonneg_right z.absorb (mul_nonneg hp (sq_nonneg v))]
  have hv : row.V ≤ 7.3*z.radius*v^2 := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) z.radius_pos) (sq_nonneg _))
    linarith only [row.product,mul_le_mul_of_nonneg_right small (sq_nonneg (v^2))]
  linarith only [hu,hv,row.test,row.linear,row.residual,
    mul_le_mul_of_nonneg_right z.cost (sq_nonneg v),sq_nonneg (v-697.5*R),sq_nonneg R]

theorem barrier {a : ℝ} {f : ℝ → ℝ} (time : l ≤ u)
    (cont : ContinuousOn f (Icc l u)) (small : f l < a)
    (row : ∀ t ∈ Ioo l u, f t < a → ∃ d, HasDerivAt f d t ∧ d ≤ 0) :
    f u ≤ f l := by
  have localBound (t : ℝ) (mem : t ∈ Icc l u)
      (before : ∀ s ∈ Ioo l t, f s < a) : f t ≤ f l :=
    decrease mem.1 (cont.mono (Icc_subset_Icc_right mem.2)) fun s h =>
      row s ⟨h.1,h.2.trans_le mem.2⟩ (before s h)
  apply localBound u (right_mem_Icc.mpr time)
  intro s hs
  by_contra! bad
  have closed : IsClosed {t ∈ Icc l u | a ≤ f t} :=
    isClosed_Icc.isClosed_le continuousOn_const cont
  obtain ⟨t,⟨mem,hit⟩,least⟩ :=
    (isCompact_Icc.of_isClosed_subset closed fun _ h => h.1).exists_isLeast
      ⟨s,⟨hs.1.le,hs.2.le⟩,bad⟩
  refine (not_lt.mpr hit) ((localBound t mem ?_).trans_lt small)
  intro v hv
  exact lt_of_not_ge fun h => hv.2.not_ge (least ⟨⟨hv.1.le,hv.2.le.trans mem.2⟩,h⟩)

/-- H is the storage W, D the cumulative velocity energy and J the
remaining integral of squared residual norms. The slab interiors
exclude every join, so derivatives may jump at all knots. -/
structure Tests (z : Regime) (T : ℝ) (H D J : ℝ → ℝ) : Prop where
  storage : ContinuousOn H (Icc 0 T)
  cumulative : ContinuousOn D (Icc 0 T)
  residual : ContinuousOn J (Icc 0 T)
  start : D 0 = 0
  final : 0 ≤ H T
  pos : ∀ t ∈ Icc 0 T, 0 ≤ D t ∧ 0 ≤ J t
  grid : ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = T ∧ Monotone t ∧
    ∀ i < n, ∀ s ∈ Ioo (t i) (t (i+1)), ∃ v R d, HasDerivAt H d s ∧
      HasDerivAt D (v^2) s ∧ HasDerivAt J (-(R^2)) s ∧ Nonempty (Slice z v R (H s) d)

variable {z : Regime} {T e r : ℝ} {H J : ℝ → ℝ} {N : ℕ}

theorem path (h : Tests z T H D J) (small : H 0 + 2000*J 0 < z.radius^2) :
    z.q*D T ≤ H 0 + 2000*J 0 := by
  let f := fun s => H s + z.q*D s + 2000*J s
  have cont : ContinuousOn f (Icc 0 T) :=
    (h.storage.add (h.cumulative.const_mul z.q)).add (h.residual.const_mul 2000)
  obtain ⟨n,t,start,last,mono,tests⟩ := h.grid
  have time (i : ℕ) (hi : i ≤ n) : t i ∈ Icc 0 T :=
    ⟨start.symm.trans_le (mono (Nat.zero_le _)),(mono hi).trans_eq last⟩
  have bound (i : ℕ) (hi : i ≤ n) : f (t i) ≤ H 0 + 2000*J 0 := by
    induction i with
    | zero => simp [f,start,h.start]
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le hi)
      have sub : Icc (t i) (t (i+1)) ⊆ Icc 0 T :=
        Icc_subset_Icc (time i (Nat.le_of_succ_le hi)).1 (time _ hi).2
      refine le_trans (barrier (mono (Nat.le_succ _)) (cont.mono sub) (prev.trans_lt small) ?_) prev
      intro s hs low
      obtain ⟨v,R,d,dh,dd,dj,⟨row⟩⟩ := tests i hi s hs
      obtain ⟨pd,pj⟩ := h.pos s (sub (Ioo_subset_Icc_self hs))
      refine ⟨_,(dh.add (dd.const_mul z.q)).add (dj.const_mul 2000),?_⟩
      have cap : H s ≤ z.radius^2 := by
        unfold f at low
        linarith only [low,mul_nonneg z.q_pos pd,pj]
      linarith only [differential z row cap]
  have final := bound n le_rfl
  rw [last] at final
  have mem := time n le_rfl
  rw [last] at mem
  unfold f at final
  linarith only [final,h.final,(h.pos T mem).2]

/-- At launch the trial error lies in the resolved disk. The mean
and both phases are charged at the same resolved price. Only the
unresolved part needs the lattice gap, and its enstrophy is unused. -/
theorem launch {ι : Type*} {a : ι → ℝ} {m : ι → ℕ}
    (mass : Summable a) (pos : ∀ i, 0 ≤ a i) (outside : ∀ i, N^2 < m i)
    (tail : r^2 = ∑' i, a i)
    (charge : H 0 ≤ 2.79*(b+e)^2 + z.ε*r^2 + ∑' i, a i / m i) :
    H 0 ≤ 2.79*(b+e)^2 + (z.ε + 1/((N:ℝ)^2+1))*r^2 := by
  have bound : (∑' i, a i / m i) ≤ r^2 / ((N:ℝ)^2+1) := by
    rw [tail,le_div_iff₀ (by positivity)]
    exact integer_gap mass pos outside
  simp only [div_eq_mul_inv] at charge bound ⊢
  linarith only [charge,bound]

def initial (z : Regime) (N : ℕ) (b e r : ℝ) :=
  2.79*(b+e)^2 + (z.ε + 1/((N:ℝ)^2+1))*r^2 + 0.0000000000002

theorem projection (h : Tests z T H D J)
    (launch : H 0 ≤ 2.79*(b+e)^2 + (z.ε + 1/((N:ℝ)^2+1))*r^2)
    (residual : J 0 ≤ 0.0000000000000001)
    (small : initial z N b e r < z.radius^2) :
    z.q*D T ≤ initial z N b e r := by
  have bound : H 0 + 2000*J 0 ≤ initial z N b e r := by
    unfold initial
    linarith only [launch,residual]
  exact (path h (bound.trans_lt small)).trans bound

end
end Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.relative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.relative

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.ordinary_slab' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.ordinary_slab

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.telescope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.telescope

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.edge_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.edge_price

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.mean_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.mean_price

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.exterior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.exterior

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.linear_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.linear_test

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.correction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.correction

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.differential' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.differential

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.path' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.path

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.launch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.launch

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.projection

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.affine_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.affine_row

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.Slice.of_tests' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.Slice.of_tests

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.barrier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.barrier
