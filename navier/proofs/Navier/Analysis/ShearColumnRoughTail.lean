import Navier.Analysis.ShearColumnRoughScale

/-!
# Failure of a uniform strong affine defect bound at zero base

At scale n use two square packets and both conjugates. On the output
square only cross interactions are possible. All have the same sign,
and each output receives at least n² such contributions. They remain
coherent up to time 1/(512 n²). The input is normalized in energy.
This construction uses the exact heat tangent at zero base. Stability
under a nonzero background would require a separate comparison.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough

open Pair Real Finset MeasureTheory

set_option autoImplicit false
noncomputable section

def box (x y : ℤ) (w : ℕ) : Finset Index := Ico x (x+w) ×ˢ Ico y (y+w)

def left (n : ℕ) := box 0 (8*n) (2*n)
def right (n : ℕ) := box (3*n) 0 (2*n)
def core (n : ℕ) := box 0 (8*n) n
def target (n : ℕ) := box (4*n) (9*n) n

def carriers (n : ℕ) :=
  let s := left n ∪ right n
  s ∪ s.image Neg.neg

def launch (n : ℕ) (a : ℝ) (p : Index) := if p ∈ carriers n then a else 0

variable {n : ℕ} {p m q : Index} {a t : ℝ}

theorem even (n : ℕ) (a : ℝ) (p : Index) : launch n a (-p) = launch n a p := by
  have flip (k : Index) : k ∈ carriers n → -k ∈ carriers n := by
    simp [carriers, neg_eq_iff_eq_neg]
    tauto
  rw [launch, launch, if_congr (show -p ∈ carriers n ↔ p ∈ carriers n from
    ⟨fun h => neg_neg p ▸ flip _ h, flip _⟩) rfl rfl]

theorem support (n : ℕ) (a : ℝ) : ∀ p ∉ carriers n, launch n a p = 0 :=
  fun _ hp => if_neg hp

private theorem count (x y : ℤ) (w : ℕ) : (box x y w).card = w^2 := by
  simp [box, Int.card_Ico, sq]

private theorem size (n : ℕ) : (carriers n).card ≤ 16 * n^2 := by
  have h : (left n ∪ right n).card ≤ 8*n^2 := by
    refine (card_union_le _ _).trans ?_
    rw [left, right, count, count]
    exact le_of_eq (by ring)
  exact (card_union_le _ _).trans ((add_le_add h (card_image_le.trans h)).trans
    (le_of_eq (by ring)))

private theorem parts : p ∈ carriers n ↔
    (p ∈ left n ∨ p ∈ right n) ∨ (-p ∈ left n ∨ -p ∈ right n) := by
  simp [carriers, neg_eq_iff_eq_neg, or_assoc]

private theorem bounds (hp : p ∈ carriers n) :
    (n:ℝ)^2 ≤ mass p ∧ mass p ≤ 200*(n:ℝ)^2 := by
  simp only [parts, left, right, box, mem_product, mem_Ico, Prod.fst_neg, Prod.snd_neg,
    Nat.cast_mul, Nat.cast_ofNat] at hp
  have hx : -10*(n:ℤ) ≤ p.1 ∧ p.1 ≤ 10*(n:ℤ) := by omega
  have hy : -10*(n:ℤ) ≤ p.2 ∧ p.2 ≤ 10*(n:ℤ) := by omega
  unfold mass
  norm_cast
  push_cast
  have hn : (0:ℤ) ≤ n := by omega
  constructor
  · have h : (n:ℤ) ≤ p.1 ∨ (n:ℤ) ≤ p.2 ∨ p.1 ≤ -(n:ℤ) ∨ p.2 ≤ -(n:ℤ) := by omega
    rcases h with h|h|h|h <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),
    mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)]

private theorem output (hq : q ∈ target n) :
    2*(n:ℝ)^2 ≤ mass q ∧ mass q ≤ 125*(n:ℝ)^2 := by
  simp only [target, box, mem_product, mem_Ico] at hq
  unfold mass
  norm_cast
  push_cast
  have hn : (0:ℤ) ≤ n := by omega
  constructor <;> nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]

private theorem cross (hq : q ∈ target n) (hp : p ∈ carriers n) (hm : q-p ∈ carriers n) :
    p ∈ left n ∧ q-p ∈ right n ∨ q-p ∈ left n ∧ p ∈ right n := by
  simp only [parts, left, right, target, box, mem_product, mem_Ico, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_sub, Prod.snd_sub, Nat.cast_mul, Nat.cast_ofNat] at *
  omega

private theorem many (hq : q ∈ target n) (hp : p ∈ core n) :
    p ∈ carriers n ∧ q-p ∈ carriers n := by
  simp only [parts, left, right, core, target, box, mem_product, mem_Ico, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_sub, Prod.snd_sub, Nat.cast_mul, Nat.cast_ofNat] at *
  omega

private theorem aligned (hp : p ∈ left n) (hm : m ∈ right n) :
    350*(n:ℝ)^4 ≤ weight p m ∧ mass p + mass m ≤ 256*(n:ℝ)^2 := by
  simp only [left, right, box, mem_product, mem_Ico, Nat.cast_mul, Nat.cast_ofNat] at hp hm
  have d : 20*(n:ℝ)^2 ≤ (p.2:ℝ)*m.1 - p.1*m.2 := by
    norm_cast
    push_cast
    have h := mul_le_mul hp.2.1 hm.1.1 (by omega) (by omega)
    have g := mul_le_mul hp.1.2.le hm.2.2.le hm.2.1 (by omega)
    linarith
  have f : 35*(n:ℝ)^2 ≤ mass p - mass m := by
    unfold mass
    norm_cast
    push_cast
    have hn : (0:ℤ) ≤ n := by omega
    nlinarith [hp.2.1, hm.1.1, hm.1.2, hm.2.1, hm.2.2, sq_nonneg p.1]
  constructor
  · unfold weight
    linarith only [mul_le_mul d f (by positivity) ((by positivity : 0 ≤ 20*(n:ℝ)^2).trans d)]
  unfold mass
  norm_cast
  push_cast
  have hn : (0:ℤ) ≤ n := by omega
  nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hm.1.1, hm.1.2, hm.2.1, hm.2.2]

private theorem coherent (hq : q ∈ target n) (hp : p ∈ carriers n) (hm : q-p ∈ carriers n)
    (ht : 0 ≤ t) (early : 512*(n:ℝ)^2*t ≤ 1) (a : ℝ) :
    125*(n:ℝ)^4*a^2 ≤ term (launch n a) t p (q-p) := by
  have h : 350*(n:ℝ)^4 ≤ weight p (q-p) ∧ mass p + mass (q-p) ≤ 256*(n:ℝ)^2 := by
    rcases cross hq hp hm with h|h
    · exact aligned h.1 h.2
    rw [show weight p (q-p) = weight (q-p) p by unfold weight; ring, add_comm]
    exact aligned h.1 h.2
  have e : 1/2 ≤ exp (-(mass p + mass (q-p)) * t) := by
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [early, mul_le_mul_of_nonneg_right h.2 ht]
  rw [term, launch, launch, if_pos hp, if_pos hm, ← sq]
  have d := mul_le_mul_of_nonneg_right h.1 (sq_nonneg a)
  have b := mul_le_mul d e (by norm_num) ((by positivity : 0 ≤ 350*(n:ℝ)^4*a^2).trans d)
  linarith only [b, show 0 ≤ (n:ℝ)^4*a^2 by positivity]

theorem mode_lower (hn : 0 < n) (hq : q ∈ target n) (ht : 0 ≤ t)
    (early : 512*(n:ℝ)^2*t ≤ 1) (a : ℝ) :
    (n:ℝ)^4*a^2 ≤ residual (heat (launch n a)) 1 t q := by
  have h : 0 < mass q := lt_of_lt_of_le (by positivity) (output hq).1
  rw [residual_eq (support n a), le_div_iff₀ h]
  calc
    _ ≤ (n:ℝ)^4*a^2 * (125*(n:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (output hq).2 (by positivity)
    _ = ∑ _p ∈ core n, 125*(n:ℝ)^4*a^2 := by
      rw [sum_const, core, count, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ ∑ p ∈ core n, term (launch n a) t p (q-p) := sum_le_sum fun _ hp =>
      coherent hq (many hq hp).1 (many hq hp).2 ht early a
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (fun _ hp => (many hq hp).1) ?_
      intro p hp _
      by_cases hm : q-p ∈ carriers n
      · exact le_trans (by positivity) (coherent hq hp hm ht early a)
      simp [term, support n a _ hm]

theorem instantaneous (hn : 0 < n) (ht : 0 ≤ t) (early : 512*(n:ℝ)^2*t ≤ 1) (a : ℝ) :
    (n:ℝ)^12*a^4 ≤ energy (residual (heat (launch n a)) 1 t) := by
  refine le_trans ?_ (energy_lower (residual_support (support n a) t) (target n))
  rw [show (n:ℝ)^12*a^4 = ∑ _q ∈ target n, 2*(n:ℝ)^2*((n:ℝ)^4*a^2)^2/2 by
    rw [sum_const, target, count, nsmul_eq_mul]; push_cast; ring]
  refine sum_le_sum fun q hq => div_le_div_of_nonneg_right ?_ (by norm_num)
  exact mul_le_mul (output hq).1 (pow_le_pow_left₀ (by positivity)
    (mode_lower hn hq ht early a) 2) (sq_nonneg _) (mass_nonneg q)

/-- The rate is quadratic in the frequency scale for the squared norm. -/
theorem integrated {T : ℝ} (hn : 0 < n) (hT : 1/(512*(n:ℝ)^2) ≤ T) (a : ℝ) :
    (n:ℝ)^10*a^4/512 ≤ strong (launch n a) T := by
  let b : ℝ := 1/(512*(n:ℝ)^2)
  have hb : 0 ≤ b := by unfold b; positivity
  have c := residual_continuous (support n a)
  have h := intervalIntegral.integral_mono_on (μ := volume) hb
    (intervalIntegrable_const (c := (n:ℝ)^12*a^4)) (c.intervalIntegrable 0 b)
    fun t ht => instantaneous hn ht.1 (by
      have g := (le_div_iff₀ (by positivity : 0 < 512*(n:ℝ)^2)).mp ht.2
      linarith only [g]) a
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  refine le_trans (le_trans (le_of_eq ?_) h) (intervalIntegral.integral_mono_interval
    le_rfl hb hT (Filter.Eventually.of_forall fun _ => energy_nonneg _) (c.intervalIntegrable 0 T))
  unfold b
  field_simp

private theorem scale_energy (n : ℕ) (a : ℝ) :
    energy (launch n a) = energy (launch n 1) * a^2 := by
  rw [energy_eq (support n a), energy_eq (support n 1), sum_mul]
  exact sum_congr rfl fun k hk => by simp only [launch, if_pos hk]; ring

private theorem launch_bounds (hn : 0 < n) :
    0 < energy (launch n 1) ∧ energy (launch n 1) ≤ 1600*(n:ℝ)^4 := by
  rw [energy_eq (support n 1)]
  constructor
  · have hp : ((0, 8*n) : Index) ∈ carriers n := by
      rw [parts]
      left
      left
      simp only [left, box, mem_product, mem_Ico, Nat.cast_mul, Nat.cast_ofNat]
      omega
    refine sum_pos (fun p h => ?_) ⟨_,hp⟩
    rw [launch, if_pos h]
    have pos := lt_of_lt_of_le (by positivity : 0 < (n:ℝ)^2) (bounds h).1
    positivity
  calc
    _ ≤ ∑ _p ∈ carriers n, 100*(n:ℝ)^2 := by
      refine sum_le_sum fun p hp => ?_
      rw [launch, if_pos hp]
      linarith only [(bounds hp).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have h : ((carriers n).card:ℝ) ≤ 16*(n:ℝ)^2 := by exact_mod_cast size n
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℝ))]

def normalized (n : ℕ) (r : ℝ) := launch n (r / √(energy (launch n 1)))

theorem normalized_energy (hn : 0 < n) (r : ℝ) : energy (normalized n r) = r^2 := by
  have h := (launch_bounds hn).1
  rw [normalized, scale_energy, div_pow, sq_sqrt h.le]
  field_simp

theorem growth {T : ℝ} (hn : 0 < n) (hT : 1/(512*(n:ℝ)^2) ≤ T) (r : ℝ) :
    (n:ℝ)^2*r^4/(512*1600^2) ≤ strong (normalized n r) T := by
  let a := r / √(energy (launch n 1))
  have h : r^2 ≤ 1600*(n:ℝ)^4*a^2 := by
    rw [← normalized_energy hn, normalized, scale_energy]
    exact mul_le_mul_of_nonneg_right (launch_bounds hn).2 (sq_nonneg a)
  refine le_trans ?_ (integrated hn hT a)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h 2)
    (sq_nonneg (n:ℝ))]

/-- The same family has a bounded squared weak momentum cost at every
scale. The entire sumset is included, even regenerated low modes. -/
theorem weak_uniform {T : ℝ} (hn : 0 < n) (hT : 0 ≤ T) (r : ℝ) :
    weak (normalized n r) T ≤ 200*r^4 := by
  have cut : outputs (carriers n) ⊆ box (-20*n) (-20*n) (40*n) := by
    intro q hq
    obtain ⟨⟨p,m⟩, h, rfl⟩ := mem_image.mp hq
    simp only [mem_product, parts, left, right, box, mem_Ico, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_add, Prod.snd_add, Nat.cast_mul, Nat.cast_ofNat] at h ⊢
    omega
  have count' : ((outputs (carriers n)).card:ℝ) ≤ (40*(n:ℝ))^2 := by
    have h := card_le_card cut
    rw [count] at h
    exact_mod_cast h
  have supp : ∀ k ∉ carriers n, normalized n r k = 0 := support _ _
  refine le_trans (weak_bound supp (fun _ hk => (bounds hk).1) (by positivity) hT) ?_
  rw [normalized_energy hn, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right count' (by positivity : 0 ≤ r^4)]

/-- For every positive duration, radius and finite proposed constant,
even a finite real stream supported strictly beyond any specified cutoff
violates the squared strong residual test. The affine family is heat
evolution of the launch. No field identity is a hypothesis. -/
theorem unbounded {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (R K : ℝ) :
    ∃ u : Index → ℝ, (∀ k, u (-k) = u k) ∧ (∃ s : Finset Index, ∀ k ∉ s, u k = 0) ∧
      (∀ k, u k ≠ 0 → R^2 < mass k) ∧ energy u = r^2 ∧
      (K * r^2)^2 < strong u T ∧ weak u T ≤ 200*r^4 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max (1/T) (R^2)) (512*1600^2*K^2))
  rw [max_lt_iff, max_lt_iff] at hn
  have pos : 0 < n := by exact_mod_cast lt_trans (by positivity : 0 < (1:ℝ)/T) hn.1.1
  have le : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have time : 1/(512*(n:ℝ)^2) ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hT).mp hn.1.1, mul_le_mul_of_nonneg_left le hT.le,
      show 0 ≤ (n:ℝ)*T by positivity]
  refine ⟨normalized n r, even _ _, ⟨carriers n, support _ _⟩, ?_, normalized_energy pos r,
    lt_of_lt_of_le ?_ (growth pos time r), weak_uniform pos hT.le r⟩
  · intro k hk
    have mem : k ∈ carriers n := by_contra fun h => hk (support n _ k h)
    exact lt_of_lt_of_le hn.1.2 (le.trans (bounds mem).1)
  rw [lt_div_iff₀ (by norm_num)]
  linarith only [mul_lt_mul_of_pos_right (lt_of_lt_of_le hn.2 le)
    (by positivity : 0 < r^4)]

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.mode_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.mode_lower

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.normalized_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.normalized_energy

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.growth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.growth

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.weak_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.weak_uniform

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.unbounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.unbounded
