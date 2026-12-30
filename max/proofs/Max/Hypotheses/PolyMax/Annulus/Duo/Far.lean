import Max.Hypotheses.PolyMax.Annulus.Duo.Dipole

/-! # The far equilibrium of a nearly neutral strong pair

Far from the sites the weak sources act as their total charge at the first
strong site. Add that charge to the first strong charge. Suppose the
modified pair has opposite signs and its first charge is strictly the
stronger, by a small margin. Its axial zero then lies far beyond the second
site. Recovery from the second site, averaged with the identity, contracts
on the ball around that zero of half its distance, at a rate set by the
margin. The margin has no lower bound, so every error is measured against
it. Equal opposite strong charges with nonzero total charge are an
instance, in one of the two orders of the strong labels.
-/

namespace Max.Hypotheses.PolyMax.Annulus

open Electrostatics Finset Metric Conditioned.WeakSite Sheet
open Dominant (step)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b i : Fin n} {M : ℝ} {x : Space}

namespace Duo

private theorem trim {K r μ : ℝ} (hK : 0 < K) (hr : 0 < r) (hμ : 0 < μ) :
    7/2 * (32 / (K * r) / μ) * r = 112 / K / μ := by
  field_simp
  ring

private theorem unwind {ρ N K : ℝ} (ex : 0 < ρ - 1) (hN : 0 ≤ N)
    (le : ρ / (ρ - 1) * N ≤ K / (ρ - 1)) : N ≤ K := by
  rw [div_mul_eq_mul_div, div_le_div_iff₀ ex ex] at le
  exact (le_mul_of_one_le_left hN (by linarith only [ex])).trans (le_of_mul_le_mul_right le ex)

/-- A first strength of at most 1 + δ times the second gives a distance
ratio of at most 1 + δ. -/
theorem ratio_le {ca cb δ : ℝ} (hb : cb ≠ 0) (hδ : 0 ≤ δ) (le : |ca| ≤ (1 + δ) * |cb|) :
    ratio ca cb ≤ 1 + δ := by
  have pb := abs_pos.mpr hb
  rw [ratio, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ pb]
  linarith only [le, mul_nonneg hδ pb.le, mul_nonneg (mul_nonneg hδ hδ) pb.le]

/-- A shift of at most the distance over 3200 changes the derivative of a
source by at most 512 times the strength times the shift over the fourth
power of the distance. -/
theorem derivative_shift (c : ℝ) {z e : Space} (hz : z ≠ 0) (far : 3200 * ‖e‖ ≤ ‖z‖)
    (w : Space) :
    ‖derivative c (z + e) w - derivative c z w‖ ≤ 512 * (|c| / ‖z‖^4) * ‖e‖ * ‖w‖ := by
  by_cases hc : c = 0
  · simp [hc, derivative_apply]
  have pz := norm_pos_iff.mpr hz
  have he := norm_nonneg e
  have low : ‖z‖ / 2 ≤ ‖z + e‖ := by
    have t := norm_sub_norm_le z (z + e)
    rw [sub_add_cancel_left, norm_neg] at t
    linarith only [t, far, he]
  have pv : 0 < ‖z + e‖ := lt_of_lt_of_le (by positivity) low
  have hv : z + e ≠ 0 := norm_pos_iff.mp pv
  have shift := source_shift c hz (e := e) (by linarith only [far, he])
  have bal : Poised c (-c) z (z + e) (32 * ‖e‖ / ‖z‖) := by
    refine ⟨hc, neg_ne_zero.mpr hc, hz, hv, by positivity, ?_, ?_⟩
    · rw [div_le_div_iff₀ pz (by norm_num)]
      linarith only [far]
    · have e₁ : source c z + source (-c) (z + e) = -(source c (z + e) - source c z) := by
        simp only [source, neg_div, neg_smul]
        abel
      rw [e₁, norm_neg]
      exact shift.trans_eq (by ring)
  have t := bal.transfer w
  have flip : derivative (-c) (z + e) ((c * ‖z + e‖^3 / (-c * ‖z‖^3)) • w) =
      (‖z + e‖^3 / ‖z‖^3) • derivative c (z + e) w := by
    rw [map_smul, derivative_apply, derivative_apply,
      show c * ‖z + e‖^3 / (-c * ‖z‖^3) = -(‖z + e‖^3 / ‖z‖^3) by
        rw [neg_mul, div_neg, mul_div_mul_left _ _ hc]]
    module
  rw [flip] at t
  have cube : (‖z‖ / 2)^3 ≤ ‖z + e‖^3 := pow_le_pow_left₀ (by positivity) low 3
  have up : ‖derivative c (z + e) w‖ ≤ 32 * (|c| / ‖z‖^3) * ‖w‖ := by
    apply (derivative_upper c hv w).trans
    have inv : |c| / ‖z + e‖^3 ≤ 8 * (|c| / ‖z‖^3) := by
      rw [show 8 * (|c| / ‖z‖^3) = |c| / (‖z‖ / 2)^3 by field_simp; ring]
      exact div_le_div_of_nonneg_left (abs_nonneg c) (by positivity) cube
    calc
      _ ≤ 4 * (8 * (|c| / ‖z‖^3) * ‖w‖) := by gcongr
      _ = _ := by ring
  have lam : |1 - ‖z + e‖^3 / ‖z‖^3| ≤ 4 * (‖e‖ / ‖z‖) := by
    obtain ⟨t, ht⟩ : ∃ t, t = ‖z + e‖ / ‖z‖ := ⟨_, rfl⟩
    have t0 : 0 ≤ t := ht ▸ div_nonneg (norm_nonneg _) pz.le
    have near : |t - 1| ≤ ‖e‖ / ‖z‖ := by
      have d := abs_norm_sub_norm_le (z + e) z
      rw [add_sub_cancel_left] at d
      rw [ht, show ‖z + e‖ / ‖z‖ - 1 = (‖z + e‖ - ‖z‖) / ‖z‖ by field_simp, abs_div,
        abs_of_pos pz]
      gcongr
    have small : ‖e‖ / ‖z‖ ≤ 1/3200 := by
      rw [div_le_div_iff₀ pz (by norm_num)]
      linarith only [far]
    have top : t ≤ 11/10 := by linarith only [(abs_le.mp near).2, small]
    have sq : t^2 ≤ 11/10 * t := by linarith only [mul_nonneg t0 (sub_nonneg.mpr top)]
    have pos : 0 ≤ t^2 + t + 1 := by positivity
    rw [show ‖z + e‖^3 / ‖z‖^3 = t^3 by rw [ht, div_pow],
      show 1 - t^3 = (1 - t) * (t^2 + t + 1) by ring, abs_mul, abs_of_nonneg pos,
      abs_sub_comm]
    calc
      _ ≤ ‖e‖ / ‖z‖ * 4 := mul_le_mul near (by linarith only [sq, top]) pos (by positivity)
      _ = _ := by ring
  rw [show derivative c (z + e) w - derivative c z w =
    (1 - ‖z + e‖^3 / ‖z‖^3) • derivative c (z + e) w -
      (derivative c z w - (‖z + e‖^3 / ‖z‖^3) • derivative c (z + e) w) by module]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 4 * (‖e‖ / ‖z‖) * (32 * (|c| / ‖z‖^3) * ‖w‖) +
        12 * (32 * ‖e‖ / ‖z‖) * (|c| / ‖z‖^3) * ‖w‖ :=
      add_le_add (mul_le_mul lam up (norm_nonneg _) (by positivity)) t
    _ = _ := by ring

/-- A vector e is close to minus the ratio of the cubic weights times w, up
to δ times the cubic weight of the stronger source. With a margin μ for the
two charges, the norm of w + e is at most 2 (1 - μ/8) times that of w,
provided ε and δ are small against the margin. -/
theorem Poised.damp {ca cb μ ε δ : ℝ} {u v w e : Space} (bal : Poised ca cb u v ε)
    (strong : |cb| ≤ |ca|) (pos : 0 ≤ μ) (unit : μ ≤ 1)
    (margin : μ ≤ ratio ca cb + polarity (like ca cb)) (hδ : 0 ≤ δ)
    (close : |cb| / ‖v‖^3 * ‖e + (ca * ‖v‖^3 / (cb * ‖u‖^3)) • w‖ ≤
      δ * (|ca| / ‖u‖^3) * ‖w‖)
    (small : 2 * ε + δ * (1 + 2 * ε) ≤ μ/4) :
    ‖w + e‖ ≤ 2 * (1 - μ/8) * ‖w‖ := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ca * ‖v‖^3 / (cb * ‖u‖^3) := ⟨_, rfl⟩
  rw [← hκ] at close
  have pv : 0 < ‖v‖ := norm_pos_iff.mpr bal.right
  have pB : 0 < |cb| / ‖v‖^3 := div_pos (abs_pos.mpr bal.active) (pow_pos pv 3)
  have nw := norm_nonneg w
  have he := bal.nonneg
  have sl : |ca| / ‖u‖^3 ≤ (1 + 2 * ε) * (|cb| / ‖v‖^3) := bal.slopes strong
  have b₁ : |cb| / ‖v‖^3 * ‖e + κ • w‖ ≤ |cb| / ‖v‖^3 * (δ * (1 + 2 * ε) * ‖w‖) := by
    apply close.trans
    calc
      _ ≤ δ * ((1 + 2 * ε) * (|cb| / ‖v‖^3)) * ‖w‖ := by gcongr
      _ = _ := by ring
  have b₂ : ‖e + κ • w‖ ≤ δ * (1 + 2 * ε) * ‖w‖ := le_of_mul_le_mul_left b₁ pB
  have r : |1 - κ| ≤ 2 - μ/2 + 2 * ε := hκ ▸ bal.rate strong pos unit margin
  have r' := mul_le_mul_of_nonneg_right r nw
  have s' := mul_le_mul_of_nonneg_right small nw
  rw [show w + e = (1 - κ) • w + (e + κ • w) by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  linarith only [r', b₂, s']

/-- At one point the recovered displacement nearly balances a source of
charge ca at displacement u, and the derivative of the target is close to
minus the derivative of that source. With a margin μ for the two charges,
the derivative of the recovery there plus the identity has norm at most
2 (1 - μ/8), provided both relative errors are small against the margin. -/
theorem twist {ca μ ε ε₁ : ℝ} {u : Space} {L : Space →L[ℝ] Space}
    (active : q i ≠ 0) (ne : target p q i x ≠ 0) (d : HasFDerivAt (target p q i) L x)
    (bal : Poised ca (q i) u (step p q i x) ε) (strong : |q i| ≤ |ca|)
    (pos : 0 ≤ μ) (unit : μ ≤ 1)
    (margin : μ ≤ ratio ca (q i) + polarity (like ca (q i))) (pos₁ : 0 ≤ ε₁)
    (slope : ∀ w, ‖L w + derivative ca u w‖ ≤ ε₁ * (|ca| / ‖u‖^3) * ‖w‖)
    (small : 2 * ε + (12 * ε + ε₁) * (1 + 2 * ε) ≤ μ/4) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (step p q i) D x ∧
      ∀ w, ‖w + D w‖ ≤ 2 * (1 - μ/8) * ‖w‖ := by
  obtain ⟨diff, id⟩ := step_identity active ne d
  refine ⟨_, diff.hasFDerivAt, fun w => ?_⟩
  let D := fderiv ℝ (step p q i) x
  let s := step p q i x
  let κ := ca * ‖s‖^3 / (q i * ‖u‖^3)
  have he := bal.nonneg
  have e : derivative (q i) s (D w) = L w := id w
  have key : derivative (q i) s (D w + κ • w) =
      (L w + derivative ca u w) - (derivative ca u w - derivative (q i) s (κ • w)) := by
    rw [map_add, e]
    abel
  have t : ‖derivative ca u w - derivative (q i) s (κ • w)‖ ≤
      12 * ε * (|ca| / ‖u‖^3) * ‖w‖ := bal.transfer w
  have low : |q i| / ‖s‖^3 * ‖D w + κ • w‖ ≤ ‖derivative (q i) s (D w + κ • w)‖ :=
    derivative_lower (q i) bal.right (D w + κ • w)
  have close : |q i| / ‖s‖^3 * ‖D w + κ • w‖ ≤ (12 * ε + ε₁) * (|ca| / ‖u‖^3) * ‖w‖ := by
    apply low.trans
    rw [key]
    apply (norm_sub_le _ _).trans
    exact (add_le_add (slope w) t).trans_eq (by ring)
  exact bal.damp strong pos unit margin (by linarith only [he, pos₁]) close small

/-- The first strong charge with the total weak charge added to it. -/
def lead (q : Fin n → ℝ) (a b : Fin n) : ℝ := q a + ∑ j ∈ (univ.erase a).erase b, q j

/-- The zero for opposite signs of the strong pair once the first carries the
weak charge. It is a zero of that pair only when the modified first charge
is strictly the stronger. -/
def pole (p : Fin n → Space) (q : Fin n → ℝ) (a b : Fin n) : Space :=
  p a + (ratio (lead q a b) (q b) / (ratio (lead q a b) (q b) - 1)) • (p b - p a)

/-- The ball around that zero of half its distance from the first strong site. -/
def halo (p : Fin n → Space) (q : Fin n → ℝ) (a b : Fin n) : Set Space :=
  closedBall (pole p q a b) (dist (pole p q a b) (p a) / 2)

/-- Two strong labels whose charges have opposite signs once the first
carries the total weak charge. The first is then strictly the stronger, by
at most the relative margin 1/M^8 in the distance ratio. The other charges
are weaker than the second by the factor M^47. -/
structure Far (p : Fin n → Space) (q : Fin n → ℝ) (a b : Fin n) (M : ℝ) : Prop where
  large : 4 ≤ M
  size : (n : ℝ) ≤ M
  sep : ∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)
  diam : ∀ i j, dist (p i) (p j) ≤ M
  distinct : a ≠ b
  active : q b ≠ 0
  weak : ∀ i, i ≠ a → i ≠ b → M^47 * |q i| ≤ |q b|
  differ : lead q a b * q b < 0
  strict : |q b| < |lead q a b|
  thin : ratio (lead q a b) (q b) ≤ 1 + 1/M^8

namespace Far

variable (h : Far p q a b M)

include h

theorem pos : 0 < M := by linarith only [h.large]

private theorem big {k : ℕ} {c : ℝ} (hc : c ≤ 4^k) : c ≤ M^k :=
  hc.trans (pow_le_pow_left₀ (by norm_num) h.large k)

private theorem m45 : 4000 * M ≤ M^45 := by
  have g := mul_le_mul_of_nonneg_right (h.big (k := 44) (c := 4000) (by norm_num)) h.pos.le
  rwa [show M^44 * M = M^45 by ring] at g

theorem strong : |q b| ≤ |lead q a b| := h.strict.le

theorem leading : lead q a b ≠ 0 := abs_pos.mp ((abs_pos.mpr h.active).trans h.strict)

/-- The distance ratio of the modified pair exceeds one. -/
theorem excess : 0 < ratio (lead q a b) (q b) - 1 := by
  have qb := abs_pos.mpr h.active
  have one : 1 < ratio (lead q a b) (q b) := by
    rw [ratio, Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ qb, one_mul]
    exact h.strict
  linarith only [one]

theorem opp : polarity (like (lead q a b) (q b)) = -1 := by
  rw [show like (lead q a b) (q b) = false from decide_eq_false (not_lt.mpr h.differ.le)]
  simp [polarity]

theorem margin : ratio (lead q a b) (q b) - 1 ≤
    ratio (lead q a b) (q b) + polarity (like (lead q a b) (q b)) := by
  rw [h.opp]
  exact le_of_eq (sub_eq_add_neg _ _)

/-- The margin times the distance of the pole from the first strong site is
at least 4/M. -/
theorem reach : 4/M ≤ (ratio (lead q a b) (q b) - 1) * dist (pole p q a b) (p a) := by
  have hm := h.pos
  have ex := h.excess
  have e : dist (pole p q a b) (p a) =
      ratio (lead q a b) (q b) / (ratio (lead q a b) (q b) - 1) * ‖p b - p a‖ := by
    rw [dist_eq_norm, pole, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (by linarith only [ex]) ex)]
  have gap : 4/M ≤ ‖p b - p a‖ := by
    rw [← dist_eq_norm, div_le_iff₀' hm]
    exact h.sep b a h.distinct.symm
  have grow : ‖p b - p a‖ ≤ ratio (lead q a b) (q b) * ‖p b - p a‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith only [ex])
  rw [e, show (ratio (lead q a b) (q b) - 1) *
      (ratio (lead q a b) (q b) / (ratio (lead q a b) (q b) - 1) * ‖p b - p a‖) =
      ratio (lead q a b) (q b) / (ratio (lead q a b) (q b) - 1) *
        (ratio (lead q a b) (q b) - 1) * ‖p b - p a‖ by ring, div_mul_cancel₀ _ ex.ne']
  exact gap.trans grow

/-- The pole is at least 4 M^7 from the first strong site. -/
theorem remote : 4 * M^7 ≤ dist (pole p q a b) (p a) := by
  have hm := h.pos
  have thin : ratio (lead q a b) (q b) - 1 ≤ 1/M^8 := by linarith only [h.thin]
  have r := h.reach.trans (mul_le_mul_of_nonneg_right thin dist_nonneg)
  rw [div_le_iff₀ hm, show 1/M^8 * dist (pole p q a b) (p a) * M =
    dist (pole p q a b) (p a) * M / M^8 by ring, le_div_iff₀ (pow_pos hm 8)] at r
  refine le_of_mul_le_mul_right ?_ hm
  rw [show 4 * M^7 * M = 4 * M^8 by ring]
  exact r

/-- At least twice the bound away from the first strong site, the weak
sources act as their total charge placed there, up to a term that decays
like the inverse cube of the distance. -/
theorem far_field (far : 2 * M ≤ dist x (p a)) :
    ‖∑ j ∈ (univ.erase a).erase b, source (q j) (x - p j) -
      source (∑ j ∈ (univ.erase a).erase b, q j) (x - p a)‖ ≤
        32 / M^45 * (|q b| / ‖x - p a‖^3) := by
  have hm := h.pos
  let T := (univ.erase a).erase b
  have sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b := fun j hj =>
    ⟨(mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1⟩
  have pu : 0 < ‖x - p a‖ := by
    rw [← dist_eq_norm]
    linarith only [far, hm]
  have shift : source (∑ j ∈ T, q j) (x - p a) = ∑ j ∈ T, source (q j) (x - p a) := by
    simp only [source]
    rw [sum_div, sum_smul]
  have e : ∑ j ∈ T, source (q j) (x - p j) - source (∑ j ∈ T, q j) (x - p a) =
      ∑ j ∈ T, (source (q j) (x - p j) - source (q j) (x - p a)) := by
    rw [shift, sum_sub_distrib]
  have each (j) (hj : j ∈ T) : ‖source (q j) (x - p j) - source (q j) (x - p a)‖ ≤
      32 / M^46 * (|q b| / ‖x - p a‖^3) := by
    have wk : |q j| ≤ |q b| / M^47 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h.weak j (sub j hj).1 (sub j hj).2]
    have d : ‖p a - p j‖ ≤ M := by
      rw [← dist_eq_norm]
      exact h.diam a j
    have reach : 2 * ‖p a - p j‖ ≤ ‖x - p a‖ := by
      rw [← dist_eq_norm x]
      linarith only [d, far]
    have s := source_shift (q j) (norm_pos_iff.mp pu) reach
    rw [show x - p a + (p a - p j) = x - p j by abel] at s
    apply s.trans
    calc
      _ ≤ 32 * (|q b| / M^47 / ‖x - p a‖^3) * M := by gcongr
      _ = _ := by field_simp
  have card : (T.card : ℝ) ≤ M :=
    le_trans (by exact_mod_cast (card_le_univ T).trans_eq (Fintype.card_fin n)) h.size
  change ‖∑ j ∈ T, source (q j) (x - p j) - source (∑ j ∈ T, q j) (x - p a)‖ ≤ _
  rw [e]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum each).trans
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ M * (32 / M^46 * (|q b| / ‖x - p a‖^3)) := by gcongr
    _ = _ := by field_simp

/-- The same for the derivatives, at least 3200 times the bound away and
with the inverse fourth power. -/
theorem far_slope (far : 3200 * M ≤ dist x (p a)) (w : Space) :
    ‖∑ j ∈ (univ.erase a).erase b, derivative (q j) (x - p j) w -
      derivative (∑ j ∈ (univ.erase a).erase b, q j) (x - p a) w‖ ≤
        512 / M^45 * (|q b| / ‖x - p a‖^4) * ‖w‖ := by
  have hm := h.pos
  let T := (univ.erase a).erase b
  have sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b := fun j hj =>
    ⟨(mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1⟩
  have pu : 0 < ‖x - p a‖ := by
    rw [← dist_eq_norm]
    linarith only [far, hm]
  have shift : derivative (∑ j ∈ T, q j) (x - p a) w =
      ∑ j ∈ T, derivative (q j) (x - p a) w :=
    map_sum (AddMonoidHom.mk' (fun c : ℝ => derivative c (x - p a) w) fun c₁ c₂ => by
      simp only [derivative_apply]
      module) (fun j => q j) T
  have e : ∑ j ∈ T, derivative (q j) (x - p j) w - derivative (∑ j ∈ T, q j) (x - p a) w =
      ∑ j ∈ T, (derivative (q j) (x - p j) w - derivative (q j) (x - p a) w) := by
    rw [shift, sum_sub_distrib]
  have each (j) (hj : j ∈ T) :
      ‖derivative (q j) (x - p j) w - derivative (q j) (x - p a) w‖ ≤
        512 / M^46 * (|q b| / ‖x - p a‖^4) * ‖w‖ := by
    have wk : |q j| ≤ |q b| / M^47 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h.weak j (sub j hj).1 (sub j hj).2]
    have d : ‖p a - p j‖ ≤ M := by
      rw [← dist_eq_norm]
      exact h.diam a j
    have reach : 3200 * ‖p a - p j‖ ≤ ‖x - p a‖ := by
      rw [← dist_eq_norm x]
      linarith only [d, far]
    have s := derivative_shift (q j) (norm_pos_iff.mp pu) reach w
    rw [show x - p a + (p a - p j) = x - p j by abel] at s
    apply s.trans
    calc
      _ ≤ 512 * (|q b| / M^47 / ‖x - p a‖^4) * M * ‖w‖ := by gcongr
      _ = _ := by field_simp
  have card : (T.card : ℝ) ≤ M :=
    le_trans (by exact_mod_cast (card_le_univ T).trans_eq (Fintype.card_fin n)) h.size
  change ‖∑ j ∈ T, derivative (q j) (x - p j) w -
    derivative (∑ j ∈ T, q j) (x - p a) w‖ ≤ _
  rw [e]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum each).trans
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ M * (512 / M^46 * (|q b| / ‖x - p a‖^4) * ‖w‖) := by gcongr
    _ = _ := by field_simp

private theorem eps_small (far : 2 * M ≤ dist x (p a)) :
    32 / (M^45 * ‖x - p a‖) ≤ 1/100 := by
  have hm := h.pos
  have u8 : 8 ≤ ‖x - p a‖ := by
    rw [← dist_eq_norm]
    linarith only [far, h.large]
  have prod := mul_le_mul (h.big (k := 45) (c := 400) (by norm_num)) u8 (by norm_num)
    (by positivity)
  rw [div_le_div_iff₀ (mul_pos (pow_pos hm 45) (by linarith only [u8])) (by norm_num)]
  linarith only [prod]

/-- Far away the first source with the modified charge stands for the first
source and the weak sources together. -/
private theorem core (far : 2 * M ≤ dist x (p a)) :
    ‖source (lead q a b) (x - p a) - (source (q a) (x - p a) +
      ∑ j ∈ (univ.erase a).erase b, source (q j) (x - p j))‖ ≤
        32 / (M^45 * ‖x - p a‖) * (|lead q a b| / ‖x - p a‖^2) := by
  have hm := h.pos
  have st := h.strong
  have split : source (lead q a b) (x - p a) = source (q a) (x - p a) +
      source (∑ j ∈ (univ.erase a).erase b, q j) (x - p a) := by
    simp only [lead, source, add_div, add_smul]
  have e : source (lead q a b) (x - p a) - (source (q a) (x - p a) +
      ∑ j ∈ (univ.erase a).erase b, source (q j) (x - p j)) =
      -(∑ j ∈ (univ.erase a).erase b, source (q j) (x - p j) -
        source (∑ j ∈ (univ.erase a).erase b, q j) (x - p a)) := by
    rw [split]
    abel
  rw [e, norm_neg]
  apply (h.far_field far).trans
  calc
    _ ≤ 32 / M^45 * (|lead q a b| / ‖x - p a‖^3) := by gcongr
    _ = _ := by ring

/-- A far equilibrium is nearly balanced for the modified pair. -/
theorem root_poised (root : Equilibrium p q x) (far : 2 * M ≤ dist x (p a)) :
    Poised (lead q a b) (q b) (x - p a) (x - p b) (32 / (M^45 * ‖x - p a‖)) := by
  have hm := h.pos
  have mb : b ∈ univ.erase a := mem_erase.mpr ⟨h.distinct.symm, mem_univ b⟩
  have z : ∑ j, source (q j) (x - p j) = 0 := by
    simpa only [field, weight, source, dist_eq_norm] using root.2
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ mb] at z
  have z' : source (q a) (x - p a) + ∑ j ∈ (univ.erase a).erase b, source (q j) (x - p j) =
      -source (q b) (x - p b) := eq_neg_of_add_eq_zero_left (by rw [← z]; abel)
  have c := h.core far
  rw [z', sub_neg_eq_add] at c
  exact ⟨h.leading, h.active, sub_ne_zero.mpr (root.1 a), sub_ne_zero.mpr (root.1 b),
    by positivity, h.eps_small far, c⟩

/-- Far away the recovered displacement nearly balances the modified first
source. -/
theorem step_poised (far : 2 * M ≤ dist x (p a)) : target p q b x ≠ 0 ∧
    Poised (lead q a b) (q b) (x - p a) (step p q b x) (32 / (M^45 * ‖x - p a‖)) := by
  have hm := h.pos
  have pu : 0 < ‖x - p a‖ := by
    rw [← dist_eq_norm]
    linarith only [far, hm]
  have ua : x - p a ≠ 0 := norm_pos_iff.mp pu
  have ma : a ∈ univ.erase b := mem_erase.mpr ⟨h.distinct, mem_univ a⟩
  have eq : target p q b x = -(source (q a) (x - p a) +
      ∑ j ∈ (univ.erase a).erase b, source (q j) (x - p j)) := by
    rw [target, ← add_sum_erase _ _ ma, erase_right_comm]
  have small := h.eps_small far
  have c := h.core far
  have pos : 0 < |lead q a b| / ‖x - p a‖^2 :=
    div_pos (abs_pos.mpr h.leading) (pow_pos pu 2)
  have ne : target p q b x ≠ 0 := by
    rw [eq, neg_ne_zero]
    intro z
    rw [z, sub_zero, norm_source _ ua] at c
    linarith only [c, mul_le_mul_of_nonneg_right small pos.le, pos]
  refine ⟨ne, h.leading, h.active, ua, step_ne h.active ne, by positivity, small, ?_⟩
  rw [step, source_inverse h.active ne, eq, ← sub_eq_add_neg]
  exact c

/-- Far away, where the relative error is small against the margin, recovery
from the second strong site averaged with the identity has a rate below one
by an eighth of the margin. -/
theorem step_deriv (far : 3200 * M ≤ dist x (p a))
    (eps : 32 / (M^45 * ‖x - p a‖) ≤ (ratio (lead q a b) (q b) - 1) / 250) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (step p q b) D x ∧
      ∀ w, ‖w + D w‖ ≤ 2 * (1 - (ratio (lead q a b) (q b) - 1)/8) * ‖w‖ := by
  have hm := h.pos
  have ex := h.excess
  have st := h.strong
  have far2 : 2 * M ≤ dist x (p a) := by linarith only [far, hm]
  have pu : 0 < ‖x - p a‖ := by
    rw [← dist_eq_norm]
    linarith only [far, hm]
  obtain ⟨ne, bal⟩ := h.step_poised far2
  have ma : a ∈ univ.erase b := mem_erase.mpr ⟨h.distinct, mem_univ a⟩
  have off (j) (_ : j ∈ univ.erase b) : x - p j ≠ 0 := by
    intro e
    have dj : dist x (p a) = dist (p j) (p a) := by rw [sub_eq_zero.mp e]
    linarith only [dj, h.diam j a, far, hm]
  have dsrc (j) (hj : j ∈ univ.erase b) :
      HasFDerivAt (fun z => source (q j) (z - p j)) (derivative (q j) (x - p j)) x := by
    exact (hasFDerivAt_source (q j) (off j hj)).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (p j))
  have dt : HasFDerivAt (target p q b) (-∑ j ∈ univ.erase b, derivative (q j) (x - p j)) x :=
    (HasFDerivAt.fun_sum dsrc).neg
  have slope (w : Space) : ‖(-∑ j ∈ univ.erase b, derivative (q j) (x - p j)) w +
      derivative (lead q a b) (x - p a) w‖ ≤
        16 * (32 / (M^45 * ‖x - p a‖)) * (|lead q a b| / ‖x - p a‖^3) * ‖w‖ := by
    have lin : derivative (lead q a b) (x - p a) w = derivative (q a) (x - p a) w +
        derivative (∑ j ∈ (univ.erase a).erase b, q j) (x - p a) w := by
      simp only [lead, derivative_apply]
      module
    have e : (-∑ j ∈ univ.erase b, derivative (q j) (x - p j)) w +
        derivative (lead q a b) (x - p a) w =
        -(∑ j ∈ (univ.erase a).erase b, derivative (q j) (x - p j) w -
          derivative (∑ j ∈ (univ.erase a).erase b, q j) (x - p a) w) := by
      rw [neg_apply, _root_.sum_apply, ← add_sum_erase _ _ ma, erase_right_comm, lin]
      abel
    rw [e, norm_neg]
    apply (h.far_slope far w).trans
    calc
      _ ≤ 512 / M^45 * (|lead q a b| / ‖x - p a‖^4) * ‖w‖ := by gcongr
      _ = _ := by ring
  have unit : ratio (lead q a b) (q b) - 1 ≤ 1 := by
    have one : 1/M^8 ≤ 1 :=
      (div_le_one (pow_pos hm 8)).mpr (one_le_pow₀ (by linarith only [h.large]))
    linarith only [h.thin, one]
  have he := bal.nonneg
  have grow : 28 * (32 / (M^45 * ‖x - p a‖)) * (1 + 2 * (32 / (M^45 * ‖x - p a‖))) ≤
      28 * (32 / (M^45 * ‖x - p a‖)) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [bal.small]) (by positivity)
  exact twist h.active ne dt bal st ex.le unit h.margin (by positivity) slope
    (by linarith only [grow, eps, he])

theorem halo_far (hx : x ∈ halo p q a b) : 2 * M^7 ≤ dist x (p a) := by
  have t := dist_triangle (pole p q a b) x (p a)
  have r := mem_closedBall.mp hx
  rw [dist_comm] at r
  linarith only [t, r, h.remote]

theorem halo_deep (hx : x ∈ halo p q a b) : 3200 * M ≤ dist x (p a) := by
  have hm := h.pos
  have m6 := mul_le_mul_of_nonneg_right (h.big (k := 6) (c := 1600) (by norm_num)) hm.le
  rw [show M^6 * M = M^7 by ring] at m6
  linarith only [h.halo_far hx, m6]

/-- On the ball the relative error is small against the margin. -/
theorem halo_eps (hx : x ∈ halo p q a b) :
    32 / (M^45 * ‖x - p a‖) ≤ (ratio (lead q a b) (q b) - 1) / 250 := by
  have hm := h.pos
  have ex := h.excess
  have t := dist_triangle (pole p q a b) x (p a)
  have r := mem_closedBall.mp hx
  rw [dist_comm] at r
  have far := h.halo_deep hx
  have pu : 0 < dist x (p a) := by linarith only [far, hm]
  have re := (div_le_iff₀' hm).mp h.reach
  have grow := mul_le_mul_of_nonneg_left (by linarith only [t, r] :
    dist (pole p q a b) (p a) / 2 ≤ dist x (p a))
    (mul_nonneg (by positivity : (0:ℝ) ≤ M/2) ex.le)
  have fine : 1 / ‖x - p a‖ ≤ M / 2 * (ratio (lead q a b) (q b) - 1) := by
    rw [← dist_eq_norm, div_le_iff₀ pu]
    linarith only [re, grow]
  have bm : 1/M^45 * M ≤ 1/4000 := by
    rw [show 1/M^45 * M = M / M^45 by ring, div_le_div_iff₀ (pow_pos hm 45) (by norm_num)]
    linarith only [h.m45]
  have a₁ := mul_le_mul_of_nonneg_left fine (by positivity : (0:ℝ) ≤ 32 * (1/M^45))
  have a₂ := mul_le_mul_of_nonneg_right bm ex.le
  rw [show 32 / (M^45 * ‖x - p a‖) = 32 * (1/M^45) * (1 / ‖x - p a‖) by ring]
  linarith only [a₁, a₂]

/-- Recovery from the second strong site, averaged with the identity,
contracts on the whole ball around the pole. -/
theorem damped :
    Damped p q b (halo p q a b) (1 - (ratio (lead q a b) (q b) - 1)/8) where
  active := h.active
  nonneg := by
    have hm := h.pos
    have one : 1/M^8 ≤ 1 :=
      (div_le_one (pow_pos hm 8)).mpr (one_le_pow₀ (by linarith only [h.large]))
    linarith only [h.thin, one]
  rate := by linarith only [h.excess]
  convex := convex_closedBall _ _
  closed := isClosed_closedBall
  off := fun x hx j _ e => by
    have dj : dist x (p a) ≤ M := by
      rw [e]
      exact h.diam j a
    linarith only [h.halo_deep hx, dj, h.pos]
  target_ne := fun x hx => (h.step_poised (by linarith only [h.halo_deep hx, h.pos])).1
  deriv := fun x hx => h.step_deriv (h.halo_deep hx) (h.halo_eps hx)

/-- At the pole the recovered displacement is almost the true one. -/
theorem center_step :
    ‖step p q b (pole p q a b) - (pole p q a b - p b)‖ ≤ 112 / M^45 := by
  have hm := h.pos
  have ex := h.excess
  obtain ⟨c, hc⟩ : ∃ c, c = pole p q a b := ⟨_, rfl⟩
  have mem : c ∈ halo p q a b := by
    rw [hc]
    exact mem_closedBall_self (by positivity)
  obtain ⟨-, bal⟩ := h.step_poised (x := c) (by linarith only [h.halo_deep mem, hm])
  have pu : 0 < ‖c - p a‖ := norm_pos_iff.mpr bal.left
  have fine : 40 * (32 / (M^45 * ‖c - p a‖)) ≤ ratio (lead q a b) (q b) - 1 := by
    linarith only [h.halo_eps mem, ex]
  have ua : c - p a =
      (ratio (lead q a b) (q b) / (ratio (lead q a b) (q b) - 1)) • (p b - p a) := by
    rw [hc, pole, add_sub_cancel_left]
  have near := bal.near h.strong ex fine h.margin
  have e₁ : (c - p a) - (ratio (lead q a b) (q b) / (ratio (lead q a b) (q b) - 1)) •
      ((c - p a) - step p q b c) =
      (ratio (lead q a b) (q b) / (ratio (lead q a b) (q b) - 1)) •
        (step p q b c - (c - p b)) := by
    calc
      _ = (ratio (lead q a b) (q b) / (ratio (lead q a b) (q b) - 1)) •
          (step p q b c - (c - p b)) + ((c - p a) -
            (ratio (lead q a b) (q b) / (ratio (lead q a b) (q b) - 1)) • (p b - p a)) := by
        module
      _ = _ := by rw [sub_eq_zero.mpr ua, add_zero]
  rw [h.opp, ← sub_eq_add_neg, trim (pow_pos hm 45) pu ex, e₁, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (by linarith only [ex]) ex)] at near
  rw [← hc]
  exact unwind ex (norm_nonneg _) near

theorem inside : Set.MapsTo (damp p q b) (halo p q a b) (halo p q a b) := by
  intro x hx
  have hm := h.pos
  have mem : pole p q a b ∈ halo p q a b := mem_closedBall_self (by positivity)
  have l := h.damped.lipschitz hx mem
  have t := dist_triangle (damp p q b x) (damp p q b (pole p q a b)) (pole p q a b)
  have c : dist (damp p q b (pole p q a b)) (pole p q a b) ≤ 1/2 * (112 / M^45) := by
    rw [dist_eq_norm, show damp p q b (pole p q a b) - pole p q a b =
      (1/2 : ℝ) • (step p q b (pole p q a b) - (pole p q a b - p b)) by rw [damp]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left h.center_step (by norm_num)
  have g : 1/2 * (112 / M^45) ≤ 1/16 * (4/M) := by
    rw [show 1/2 * (112 / M^45) = 56 / M^45 by ring, show 1/16 * (4/M) = 1/4 / M by ring,
      div_le_div_iff₀ (pow_pos hm 45) hm]
    linarith only [h.m45, hm]
  have r := mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) h.damped.nonneg
  refine mem_closedBall.mpr ?_
  linarith only [l, r, t, c, g, h.reach]

/-- A far equilibrium lies in the ball around the pole. -/
theorem root_mem (root : Equilibrium p q x) (far : 2 * M ≤ dist x (p a)) :
    x ∈ halo p q a b := by
  have hm := h.pos
  have ex := h.excess
  have bal := h.root_poised root far
  have pu : 0 < ‖x - p a‖ := norm_pos_iff.mpr bal.left
  have esc := bal.escape h.strong h.differ
  rw [show x - p a - (x - p b) = p b - p a by abel, add_mul,
    show 3 * (32 / (M^45 * ‖x - p a‖)) * ‖x - p a‖ = 96 / M^45 by field_simp; norm_num,
    ← dist_eq_norm (p b)] at esc
  have s96 : M * (96 / M^45) ≤ 2 := by
    rw [show M * (96 / M^45) = 96 * M / M^45 by ring, div_le_iff₀ (pow_pos hm 45)]
    linarith only [h.m45, hm, pow_pos hm 45]
  have low : 2 ≤ (ratio (lead q a b) (q b) - 1) * ‖x - p a‖ * M := by
    linarith only [mul_le_mul_of_nonneg_left esc hm.le, h.sep b a h.distinct.symm, s96]
  have fine : 40 * (32 / (M^45 * ‖x - p a‖)) ≤ ratio (lead q a b) (q b) - 1 := by
    rw [show 40 * (32 / (M^45 * ‖x - p a‖)) = 1280 / (M^45 * ‖x - p a‖) by ring,
      div_le_iff₀ (mul_pos (pow_pos hm 45) pu)]
    linarith only [mul_le_mul_of_nonneg_left low (pow_pos hm 44).le,
      h.big (k := 44) (c := 640) (by norm_num)]
  have near := bal.near h.strong ex fine h.margin
  rw [h.opp, ← sub_eq_add_neg, trim (pow_pos hm 45) pu ex,
    show x - p a - (x - p b) = p b - p a by abel] at near
  have dx : dist x (pole p q a b) = ‖x - p a -
      (ratio (lead q a b) (q b) / (ratio (lead q a b) (q b) - 1)) • (p b - p a)‖ := by
    rw [dist_eq_norm, pole, sub_add_eq_sub_sub]
  have s : 112 / M^45 ≤ 1/2 * (4/M) := by
    rw [show 1/2 * (4/M) = 2/M by ring, div_le_div_iff₀ (pow_pos hm 45) hm]
    linarith only [h.m45, hm]
  refine mem_closedBall.mpr ?_
  rw [dx]
  apply near.trans
  rw [div_le_iff₀ ex]
  linarith only [h.reach, s]

/-- Exactly one equilibrium at least twice the bound away from the first
strong site. It is regular. -/
theorem unique : ∃ z, Equilibrium p q z ∧ Nondegenerate p q z ∧ 2 * M ≤ dist z (p a) ∧
    ∀ y, Equilibrium p q y → 2 * M ≤ dist y (p a) → y = z := by
  have hm := h.pos
  obtain ⟨z, hz, root, only⟩ := h.damped.unique h.inside
    ⟨pole p q a b, mem_closedBall_self (by positivity)⟩
  exact ⟨z, root, h.damped.regular hz root, by linarith only [h.halo_deep hz, hm],
    fun y ry fy => only y (h.root_mem ry fy) ry⟩

end Far

namespace Wide

variable (h : Wide p q a b M)

include h

/-- With background weak balls and exactly one equilibrium outside them, the
count is the number of active weak labels plus one. -/
theorem count_outer
    (bg : ∀ i, i ≠ a → i ≠ b → Dominant.Background p q a i (M^2) (1/(2*M)))
    {z : Space} (rz : Equilibrium p q z) (oz : Outer p a b M z)
    (only : ∀ y, Equilibrium p q y → Outer p a b M y → y = z) :
    {x | Equilibrium p q x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) + 1 := by
  have all : {x | Equilibrium p q x} =
      insert z {x | Equilibrium p q x ∧ ¬ Outer p a b M x} := by
    ext y
    constructor
    · intro hy
      by_cases out : Outer p a b M y
      · exact Or.inl (only y hy out)
      · exact Or.inr ⟨hy, out⟩
    · rintro (rfl | ⟨hy, -⟩)
      · exact rz
      · exact hy
  have fresh : z ∉ {x | Equilibrium p q x ∧ ¬ Outer p a b M x} := fun m => m.2 oz
  rw [all, Set.encard_insert_of_notMem fresh, h.inner_count bg]

/-- With background weak balls and no equilibrium outside them, the count is
the number of active weak labels. -/
theorem count_inner
    (bg : ∀ i, i ≠ a → i ≠ b → Dominant.Background p q a i (M^2) (1/(2*M)))
    (none : ∀ y, Equilibrium p q y → ¬ Outer p a b M y) :
    {x | Equilibrium p q x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) := by
  rw [← h.inner_count bg]
  congr 1
  ext y
  exact ⟨fun root => ⟨root, none y root⟩, fun r => r.1⟩

omit h in
/-- An equilibrium in a background weak ball is regular. -/
theorem regular_inner
    (bg : ∀ i, i ≠ a → i ≠ b → Dominant.Background p q a i (M^2) (1/(2*M)))
    (hx : Equilibrium p q x) (inner : ¬ Outer p a b M x) : Nondegenerate p q x := by
  simp only [Outer, not_forall, not_le] at inner
  obtain ⟨i, ia, ib, lt⟩ := inner
  exact (bg i ia ib).regular (mem_closedBall.mpr lt.le) hx

/-- The total weak charge is small against the first strong charge. -/
theorem weak_total : |∑ j ∈ (univ.erase a).erase b, q j| ≤ |q a| / M^47 := by
  have hm := h.pos
  let T := (univ.erase a).erase b
  have each (j) (hj : j ∈ T) : |q j| ≤ |q a| / M^48 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h.weak j (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1]
  have card : (T.card : ℝ) ≤ M :=
    le_trans (by exact_mod_cast (card_le_univ T).trans_eq (Fintype.card_fin n)) h.size
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum each).trans
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ M * (|q a| / M^48) := by gcongr
    _ = _ := by field_simp

/-- A point at least twice the bound from a site is outside the weak balls. -/
theorem outer_of_far {z : Space} (c : Fin n) (far : 2 * M ≤ dist z (p c)) :
    Outer p a b M z := by
  intro j _ _
  have hm := h.pos
  have half : 1/(2*M) ≤ M := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [h.large]
  linarith only [dist_triangle z (p j) (p c), far, h.diam j c, half]

/-- Opposite strong charges, the first at most the factor 1 + 1/M^9 above
the second in absolute value, and a total charge of the sign of the first.
The first is the stronger once it carries the weak charge. -/
theorem far_left (differ : q a * q b < 0) (flat : |q a| ≤ (1 + 1/M^9) * |q b|)
    (pos : 0 < (∑ j, q j) * q a) : Far p q a b M := by
  have hm := h.pos
  have qb := abs_pos.mpr h.active
  have mb : b ∈ univ.erase a := mem_erase.mpr ⟨h.distinct.symm, mem_univ b⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j ∈ (univ.erase a).erase b, q j := ⟨_, rfl⟩
  have total : ∑ j, q j = q a + W + q b := by
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ mb, ← hW]
    ring
  have small : |W| ≤ |q a| * (1/M^47) := by
    rw [hW]
    exact h.weak_total.trans_eq (by ring)
  have le : lead q a b = q a + W := by rw [lead, hW]
  rw [total] at pos
  have x9 : 1/M^9 ≤ 1 :=
    (div_le_one (pow_pos hm 9)).mpr (one_le_pow₀ (by linarith only [h.large]))
  have qa2 : |q a| ≤ 2 * |q b| := by
    linarith only [flat, mul_le_mul_of_nonneg_right x9 qb.le]
  have tb : (q a + W + q b) * q b < 0 := by
    by_contra hn
    have a₁ := mul_nonneg (not_lt.mp hn) (mul_self_nonneg (q a))
    have a₂ := mul_neg_of_pos_of_neg pos differ
    linarith only [a₁, a₂]
  refine ⟨h.large, h.size, h.sep, h.diam, h.distinct, h.active, fun i ia ib => ?_, ?_, ?_, ?_⟩
  · have a₁ : 4 * (M^47 * |q i|) ≤ M * (M^47 * |q i|) :=
      mul_le_mul_of_nonneg_right h.large (by positivity)
    rw [show M * (M^47 * |q i|) = M^48 * |q i| by ring] at a₁
    linarith only [h.weak i ia ib, a₁, qa2, qb]
  · rw [le]
    linarith only [tb, mul_self_nonneg (q b)]
  · rw [le]
    apply sq_lt_sq.mp
    linarith only [mul_self_nonneg (q a + W + q b), tb]
  · rw [le]
    refine ratio_le h.active (by positivity) ?_
    have g47 := h.pow_gain (j := 9) (k := 38) (m := 47) rfl (c := 2) (by norm_num)
    have g9 := h.pow_gain (j := 8) (k := 1) (m := 9) rfl (c := 2) (by norm_num)
    rw [show (2:ℝ) / M^47 = 2 * (1/M^47) by ring] at g47
    rw [show (2:ℝ) / M^9 = 2 * (1/M^9) by ring] at g9
    have b₁ := mul_le_mul_of_nonneg_right qa2 (by positivity : (0:ℝ) ≤ 1/M^47)
    have b₂ := mul_le_mul_of_nonneg_left g47 qb.le
    have b₃ := mul_le_mul_of_nonneg_left g9 qb.le
    linarith only [abs_add_le (q a) W, small, flat, b₁, b₂, b₃]

/-- A total charge of the sign opposite to the first strong charge. The
second is the stronger once it carries the weak charge. -/
theorem far_right (neg : (∑ j, q j) * q a < 0) : Far p q b a M := by
  have hm := h.pos
  have qa := abs_pos.mpr h.leading
  have mb : b ∈ univ.erase a := mem_erase.mpr ⟨h.distinct.symm, mem_univ b⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j ∈ (univ.erase a).erase b, q j := ⟨_, rfl⟩
  have total : ∑ j, q j = q a + W + q b := by
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ mb, ← hW]
    ring
  have small : |W| ≤ |q a| * (1/M^47) := by
    rw [hW]
    exact h.weak_total.trans_eq (by ring)
  have le : lead q b a = q b + W := by rw [lead, erase_right_comm, hW]
  rw [total] at neg
  have gg := mul_le_mul_of_nonneg_left
    (h.pow_gain (j := 8) (k := 39) (m := 47) rfl (c := 1) (by norm_num)) qa.le
  refine ⟨h.large, h.size, h.sep, h.diam, h.distinct.symm, h.leading,
    fun i ib ia => ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [h.large])
      (by norm_num)) (abs_nonneg _)).trans (h.weak i ia ib)
  · rw [le]
    linarith only [neg, mul_self_pos.mpr h.leading]
  · rw [le]
    apply sq_lt_sq.mp
    linarith only [mul_self_nonneg (q a + W + q b), neg]
  · rw [le]
    refine ratio_le h.leading (by positivity) ?_
    linarith only [abs_add_le (q b) W, small, gg, h.upper]

/-- Equal opposite strong charges and nonzero total charge. Exactly one
equilibrium lies outside the weak balls. It is regular. -/
theorem dipole_outer (anti : q b = -q a) (charged : ∑ j, q j ≠ 0) :
    ∃ z, Equilibrium p q z ∧ Nondegenerate p q z ∧ Outer p a b M z ∧
      ∀ y, Equilibrium p q y → Outer p a b M y → y = z := by
  have hm := h.pos
  have big : M * 3 ≤ M^40 := by
    have g := mul_le_mul_of_nonneg_left
      ((by norm_num : (3:ℝ) ≤ 4^39).trans (pow_le_pow_left₀ (by norm_num) h.large 39)) hm.le
    rwa [show M * M^39 = M^40 by ring] at g
  have differ : q a * q b < 0 := by
    rw [anti, mul_neg, neg_lt_zero]
    exact mul_self_pos.mpr h.leading
  have p9 : 0 < 1/M^9 := by positivity
  have flat : |q a| ≤ (1 + 1/M^9) * |q b| := by
    rw [anti, abs_neg]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [p9])
  rcases lt_or_gt_of_ne (mul_ne_zero charged h.leading) with neg | pos
  · obtain ⟨z, rz, reg, fz, only⟩ := (h.far_right neg).unique
    refine ⟨z, rz, reg, h.outer_of_far b fz, fun y ry out => only y ry ?_⟩
    linarith only [h.dipole_far anti ry out, dist_triangle y (p b) (p a), h.diam b a, big]
  · obtain ⟨z, rz, reg, fz, only⟩ := (h.far_left differ flat pos).unique
    refine ⟨z, rz, reg, h.outer_of_far a fz, fun y ry out => only y ry ?_⟩
    linarith only [h.dipole_far anti ry out, big, hm]

end Wide

end Duo

/-- Equal strengths of opposite signs on the two strong labels and nonzero
total charge. The number of equilibria is the number of active weak labels
plus one. -/
theorem dipole_total (h : Duo.Wide p q a b M) (anti : q b = -q a) (charged : ∑ j, q j ≠ 0) :
    {x | Equilibrium p q x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) + 1 := by
  obtain ⟨z, rz, -, oz, only⟩ := h.dipole_outer anti charged
  exact h.count_outer (fun i ia ib => h.dipole_background anti ia ib) rz oz only

/-- Equal strengths of opposite signs on the two strong labels. Every
equilibrium is regular, whatever the total charge. -/
theorem dipole_all_regular (h : Duo.Wide p q a b M) (anti : q b = -q a)
    (hx : Equilibrium p q x) : Nondegenerate p q x := by
  by_cases charged : ∑ j, q j = 0
  · exact neutral_regular h anti charged hx
  by_cases out : Duo.Outer p a b M x
  · obtain ⟨z, -, reg, -, only⟩ := h.dipole_outer anti charged
    rw [only x hx out]
    exact reg
  · exact Duo.Wide.regular_inner (fun i ia ib => h.dipole_background anti ia ib) hx out

end
end Max.Hypotheses.PolyMax.Annulus
