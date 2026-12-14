import Navier.Analysis.ShearLongBoxEdge

/-!
# Sharp instantaneous energy growth on arbitrary real long boxes

Write h = 1/L. The pressure projection and base advection use the
physical frequency ha, just as diffusion and solenoidality do. As in
the cube Hill estimate, apply the result separately to the real and
imaginary parts. All sums are absolutely convergent on the form domain.
-/

namespace Navier.Shear.LongBox

set_option autoImplicit false
noncomputable section

def waveSq (h : ℝ) (k : Wave) : ℝ :=
  (h * k.1)^2 + (k.2.1 : ℝ)^2 + (k.2.2 : ℝ)^2

def divergence (h : ℝ) (k : Wave) (x : Mode) : ℝ :=
  h * k.1 * x.u + k.2.1 * x.v + k.2.2 * x.w

def project (h : ℝ) (k : Wave) (x : Mode) : Mode :=
  let p := divergence h k x / waveSq h k
  ⟨x.u - h * k.1 * p, x.v - k.2.1 * p, x.w - k.2.2 * p⟩

private def up : Wave ≃ Wave where
  toFun k := (k.1, k.2.1, k.2.2 + 1)
  invFun k := (k.1, k.2.1, k.2.2 - 1)
  left_inv k := by simp
  right_inv k := by simp

def forcing (h : ℝ) (f : Wave → Mode) (k : Wave) : Mode :=
  let l := f (up.symm k)
  let r := f (up k)
  let a := h * k.1
  ⟨6 * a * (l.u - r.u) + 6 * (l.w + r.w), 6 * a * (l.v - r.v), 6 * a * (l.w - r.w)⟩

/-- Mode pairing for the amplitude-twelve projected operator. -/
def rate (h : ℝ) (f : Wave → Mode) (k : Wave) : ℝ :=
  -waveSq h k * (f k).mass - Hill.pair (f k) (project h k (forcing h f k))

theorem rate_cube (f : Wave → Mode) (k : Wave) : rate 1 f k = Hill.rate f k := by
  obtain ⟨a,b,n⟩ := k
  norm_num [rate, Hill.rate, Hill.pair, rhs, project, forcing, up, waveSq, divergence,
    Shear.project, weight, Mode.mass, Mode.dot]
  ring

def cost (h : ℝ) (f : Wave → Mode) (k : Wave) : ℝ := (1 + waveSq h k) * (f k).mass

structure FormDomain (h : ℝ) (f : Wave → Mode) : Prop where
  finite : Summable (cost h f)
  solenoidal : ∀ k, divergence h k (f k) = 0
  mean : f (0,0,0) = ⟨0,0,0⟩

variable {h : ℝ} {f : Wave → Mode}

theorem FormDomain.mass (hf : FormDomain h f) : Summable fun k => (f k).mass :=
  .of_nonneg_of_le (fun _ => mass_nonneg _) (fun k =>
    le_mul_of_one_le_left (mass_nonneg _) (le_add_of_nonneg_right (by unfold waveSq; positivity)))
    hf.finite

private def flux (h : ℝ) (f : Wave → Mode) (k : Wave) : ℝ :=
  6 * (h * k.1) * Hill.pair (f k) (f (up k)) + 6 * (f (up k)).u * (f k).w

private theorem rate_eq (hf : FormDomain h f) (k : Wave) :
    rate h f k = -waveSq h k * (f k).mass + edge (f k) (f (up k)) +
      flux h f k - flux h f (up.symm k) := by
  have orth (x : Mode) : Hill.pair (f k) (project h k x) = Hill.pair (f k) x := by
    have hd := hf.solenoidal k
    unfold Hill.pair project
    unfold divergence at hd
    linear_combination -(divergence h k x / waveSq h k) * hd
  rw [rate, orth]
  simp only [flux, Equiv.apply_symm_apply, forcing, edge, Hill.pair]
  have hk : (up.symm k).1 = k.1 := rfl
  rw [hk]
  ring

private theorem flux_sum (hf : FormDomain h f) : Summable (flux h f) := by
  refine Summable.of_norm_bounded ((hf.finite.add (up.summable_iff.mpr hf.finite)).mul_left 6) ?_
  intro k
  have cross (x y : Mode) : |Hill.pair x y| ≤ (x.mass + y.mass) / 2 := by
    unfold Hill.pair Mode.mass
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (x.u+y.u), sq_nonneg (x.v+y.v),
      sq_nonneg (x.w+y.w), sq_nonneg (x.u-y.u), sq_nonneg (x.v-y.v), sq_nonneg (x.w-y.w)]
  have point (j : Wave) : (|(h * j.1 : ℝ)| + 1) * (f j).mass ≤ 2 * cost h f j := by
    rw [cost, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
    unfold waveSq
    have hs := sq_nonneg (|h * j.1| - 1)
    rw [sub_sq, sq_abs] at hs
    nlinarith only [hs, sq_nonneg (j.2.1 : ℝ), sq_nonneg (j.2.2 : ℝ), sq_nonneg (h * j.1)]
  have p : (|h * k.1| + 1) * (f (up k)).mass ≤ 2 * cost h f (up k) := point (up k)
  have m : |6 * (f (up k)).u * (f k).w| ≤ 3 * ((f k).mass + (f (up k)).mass) := by
    rw [abs_le]
    unfold Mode.mass
    constructor <;> nlinarith [sq_nonneg ((f (up k)).u + (f k).w),
      sq_nonneg ((f (up k)).u - (f k).w)]
  rw [Real.norm_eq_abs, flux]
  apply (abs_add_le _ _).trans
  rw [abs_mul (6 * _), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  change _ ≤ 6 * (cost h f k + cost h f (up k))
  linarith only [m, point k, p, mul_le_mul_of_nonneg_left (cross (f k) (f (up k)))
    (abs_nonneg (h * k.1))]

theorem FormDomain.rate_sum (hf : FormDomain h f) : Summable (rate h f) := by
  have visc : Summable (fun k => -waveSq h k * (f k).mass) := by
    refine (hf.mass.sub hf.finite).congr fun k => ?_
    simp only [cost]
    ring
  have stress : Summable (fun k => edge (f k) (f (up k))) := by
    refine Summable.of_norm_bounded ((hf.mass.add (up.summable_iff.mpr hf.mass)).mul_left 3) ?_
    intro k
    rw [Real.norm_eq_abs, abs_le]
    simp only [Function.comp_apply, Mode.mass, edge]
    constructor <;> nlinarith [sq_nonneg ((f k).u + (f (up k)).w),
      sq_nonneg ((f k).w + (f (up k)).u), sq_nonneg ((f k).u - (f (up k)).w),
      sq_nonneg ((f k).w - (f (up k)).u)]
  have hf' := flux_sum hf
  exact (((visc.add stress).add hf').sub (up.symm.summable_iff.mpr hf')).congr
    fun k => (rate_eq hf k).symm

/-- The entire horizontally constant chain has zero shear production. -/
private theorem vertical_zero (hf : FormDomain h f) (n : ℤ) : (f (0,0,n)).w = 0 := by
  by_cases hn : n = 0
  · simp [hn, hf.mean]
  have d := hf.solenoidal (0,0,n)
  simp [divergence, hn] at d
  exact d

def vertical (f : Wave → Mode) (k : Wave) : ℝ := drift k.2.1 k.2.2 (f k)

theorem FormDomain.vertical_sum (hf : FormDomain h f) : Summable (vertical f) :=
  .of_nonneg_of_le (fun _ => (drift_bounds _ _ _).1) (fun _ => (drift_bounds _ _ _).2) hf.mass

variable (p : Prices) {q : ℝ}

private def payment (f : Wave → Mode) (k : Wave) : ℝ :=
  if k.1 = 0 ∧ k.2.1 = 0 then 0 else -upCost p k.2.1 (-k.2.2) (f k)

private theorem payment_sum (hf : FormDomain h f) : Summable (payment p f) := by
  refine Summable.of_norm_bounded (hf.finite.mul_left 9) fun k => ?_
  rw [Real.norm_eq_abs, payment]
  have hm := mass_nonneg (f k)
  have hb := upCost_bound p k.2.1 (-k.2.2) (f k)
  rw [Int.cast_neg, neg_sq] at hb
  unfold cost waveSq
  split
  · rw [abs_zero]; positivity
  rw [abs_neg]
  linarith only [hb, mul_nonneg (sq_nonneg (h * k.1)) hm,
    mul_nonneg (sq_nonneg (k.2.1 : ℝ)) hm, mul_nonneg (sq_nonneg (k.2.2 : ℝ)) hm]

private theorem price (hh : 0 < h) (hf : FormDomain h f) (hq : q ≤ p.s - 7/2)
    (hhq : q ≤ h^2) (k : Wave) :
    -waveSq h k * (f k).mass + edge (f k) (f (up k)) ≤
      (p.s - q) * (f k).mass + (p.d - p.s) * vertical f k +
        payment p f k - payment p f (up k) := by
  obtain ⟨a,b,n⟩ := k
  have hm := mass_nonneg (f (a,b,n))
  change _ + edge _ (f (a,b,n+1)) ≤ _ + _ - payment p f (a,b,n+1)
  by_cases hz : a = 0 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := hz
    simp [edge, vertical_zero hf, payment, vertical, drift]
    rw [← neg_mul]
    apply mul_le_mul_of_nonneg_right _ hm
    have h0 : 0 ≤ waveSq h (0,0,n) := by unfold waveSq; positivity
    linarith only [h0, hq]
  have hu (m : ℤ) (h0 : m = 0) (hb : b = 0) : (f (a,b,m)).u = 0 := by
    have ha : a ≠ 0 := fun e => hz ⟨e,hb⟩
    subst b m
    simpa [divergence, ha, hh.ne'] using hf.solenoidal (a,0,0)
  have he := edge_bound p (h * a) b n (f (a,b,n)) (f (a,b,n+1)) (hu n) (hu (n+1))
    (hf.solenoidal (a,b,n)) (hf.solenoidal (a,b,n+1))
  have bound : (if b = 0 then p.s else 9 / 2) + (n : ℝ)^2 ≤
      waveSq h (a,b,n) + (p.s - q) := by
    simp only [waveSq]
    by_cases hb : b = 0
    · have ha : a ≠ 0 := fun e => hz ⟨e,hb⟩
      have ha' : (1:ℝ) ≤ (a:ℝ)^2 := by exact_mod_cast (show (1:ℤ) ≤ a^2 by
        have := sq_pos_of_ne_zero ha; omega)
      rw [if_pos hb, mul_pow]
      linarith only [mul_le_mul_of_nonneg_left ha' (sq_nonneg h), sq_nonneg (b:ℝ),
        hhq]
    have hb' : (1:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast (show (1:ℤ) ≤ b^2 by
      have := sq_pos_of_ne_zero hb; omega)
    rw [if_neg hb]
    linarith only [hq, hb', sq_nonneg (h * a)]
  simp only [payment, if_neg hz, reflect_cost, vertical]
  unfold allowance at he ⊢
  linarith only [he, mul_le_mul_of_nonneg_right bound hm]

/-- Joint bound for total mass and vertical drift mass. -/
theorem FormDomain.priced (hf : FormDomain h f) (hh : 0 < h) (hq : q ≤ p.s - 7/2)
    (hhq : q ≤ h^2) :
    (∑' k, rate h f k) ≤ (p.s - q) * (∑' k, (f k).mass) +
      (p.d - p.s) * ∑' k, vertical f k := by
  have flow := ((flux_sum hf).add (up.summable_iff.mpr (payment_sum p hf).neg)).hasSum
  have shifted := up.symm.hasSum_iff.mpr flow
  have point (k : Wave) : rate h f k ≤
      (p.s - q) * (f k).mass + (p.d - p.s) * vertical f k +
      (flux h f k + -payment p f (up k)) - (flux h f (up.symm k) + -payment p f k) := by
    rw [rate_eq hf]
    linarith only [price p hh hf hq hhq k]
  have budget := (hf.mass.hasSum.mul_left (p.s - q)).add (hf.vertical_sum.hasSum.mul_left (p.d - p.s))
  have P := (budget.add flow).sub shifted
  simp only [Function.comp_apply, Equiv.apply_symm_apply, add_sub_cancel_right] at P
  exact hasSum_le point hf.rate_sum.hasSum P

/-- Every finite box has a strict discount. No lower bound on the
physical streamwise spacing is needed for the uniform constant. -/
theorem FormDomain.growth (hf : FormDomain h f) (hh : 0 < h) :
    (∑' k, rate h f k) ≤ (sharp - min (1/4) (h^2)) * ∑' k, (f k).mass := by
  let same : Prices := ⟨sharp, sharp, by linarith [sharp_lower],
    by nlinarith [sharp_lower, sharp_eq], sharp_eq⟩
  have hq : min (1/4) (h^2) ≤ same.s - 7/2 :=
    (min_le_left _ _).trans (by dsimp [same]; linarith [sharp_lower])
  simpa [same] using hf.priced same hh hq (min_le_right _ _)

/-- Vary the price of the drift relative to the other modes. Choosing
the variation proportional to the signed mass imbalance yields a
quadratic stability estimate with no optimizer or limiting argument. -/
private theorem imbalance {M D R : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ D) (hle : D ≤ M)
    (hR : R ≤ sharp * M) (cap : ∀ r : Prices, R ≤ r.s * M + (r.d - r.s) * D) :
    ((2 * sharp + 1) * D - (sharp + 1) * M)^2 ≤ 120 * M * (sharp * M - R) := by
  rcases hm.eq_or_lt with h | h
  · have := hd.antisymm (hle.trans_eq h.symm)
    simp [← h, ← this]
  let W := (2 * sharp + 1) * D - (sharp + 1) * M
  let t := W / (20 * M)
  have hs : sharp ≤ 4 := by nlinarith [sharp_eq, sharp_lower]
  have limits : -(1/4) ≤ t ∧ t ≤ 1/4 := by
    unfold t W
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith only [hm, hd, mul_le_mul_of_nonneg_right hs hm,
      mul_nonneg (show 0 ≤ 2 * sharp + 1 by linarith [sharp_lower]) hd,
      mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * sharp + 1 by linarith [sharp_lower])]
  have lo : 7/2 ≤ sharp + t := by linarith [sharp_lower, limits.1]
  have hi : sharp + t ≤ 9/2 := by linarith [limits.2]
  have hp : 0 < sharp + t + 1 := by linarith
  let r : Prices := ⟨sharp + t, 18 / (sharp + t + 1), lo, hi, div_mul_cancel₀ _ hp.ne'⟩
  have budget := mul_le_mul_of_nonneg_left (cap r) hp.le
  have link := r.link
  dsimp only [r] at budget link
  have quad : 0 ≤ (sharp + t + 1) * (sharp * M - R) - t * W + t^2 * (M - D) := by
    unfold W
    linarith only [budget, congrArg (fun z => z * D) link, congrArg (fun z => z * D) sharp_eq]
  have ident : t * (20 * M) = W := div_mul_cancel₀ _ (by positivity)
  have bound : 19 * M * t^2 ≤ 11/2 * (sharp * M - R) := by
    linarith only [quad, congrArg (fun z => t * z) ident, mul_nonneg (sq_nonneg t) hd,
      mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hR)]
  change W^2 ≤ _
  rw [← ident]
  linarith only [mul_le_mul_of_nonneg_left bound hm, mul_nonneg hm (sub_nonneg.mpr hR)]

/-- A near optimizer must place a fixed fraction of its energy in
vertical drift. Here D counts only the w components at (a,0,0).
The complete mean vanishes. -/
theorem FormDomain.concentration (hf : FormDomain h f) (hh : 0 < h) :
    let M := ∑' k, (f k).mass
    let D := ∑' k, vertical f k
    let R := ∑' k, rate h f k
    ((2 * sharp + 1) * D - (sharp + 1) * M)^2 ≤ 120 * M * (sharp * M - R) := by
  have hm : 0 ≤ ∑' k, (f k).mass := tsum_nonneg (fun k => mass_nonneg (f k))
  have hd : 0 ≤ ∑' k, vertical f k := tsum_nonneg fun _ => (drift_bounds _ _ _).1
  apply imbalance hm hd
    (hf.vertical_sum.tsum_le_tsum (fun _ => (drift_bounds _ _ _).2) hf.mass)
  · exact (hf.growth hh).trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hm)
  intro r
  simpa only [sub_zero] using hf.priced r hh (sub_nonneg.mpr r.lo) (sq_nonneg h)

end
end Navier.Shear.LongBox

/-- info: 'Navier.Shear.LongBox.rate_cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.LongBox.rate_cube

/-- info: 'Navier.Shear.LongBox.FormDomain.growth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.LongBox.FormDomain.growth

/-- info: 'Navier.Shear.LongBox.FormDomain.concentration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.LongBox.FormDomain.concentration
