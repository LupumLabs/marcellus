import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A common material agreement set bounds differences of conditional hit probabilities.
The readout indexing and the prior are shared across the two reports. -/

namespace Navier.SharedPriorContrast.AgreementEnvelope

set_option autoImplicit false

variable {A F : Type*} [DecidableEq A] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

structure Reports (A : Type*) [DecidableEq A] where
  left : Finset A
  right : Finset A
  shared : Finset A
  inLeft : shared ⊆ left
  inRight : shared ⊆ right

def mass (w : A → F) (s : Finset A) : F := ∑ i ∈ s, w i

def hit (w : A → F) (s : Finset A) (d : A → Bool) : F := ∑ i ∈ s, if d i then w i else 0

def Agrees (q : Reports A) (d e : A → Bool) : Prop := ∀ i ∈ q.shared, d i = e i

def Supported (q : Reports A) (w : A → F) : Prop := 0 < mass w q.left ∧ 0 < mass w q.right

def contrast (q : Reports A) (w : A → F) (d e : A → Bool) : F :=
  hit w q.left d / mass w q.left - hit w q.right e / mass w q.right

def envelope (q : Reports A) (w : A → F) : F :=
  1 - mass w q.shared / max (mass w q.left) (mass w q.right)

omit [DecidableEq A] in
theorem hit_nonneg (w : A → F) (hw : ∀ i, 0 ≤ w i) (s : Finset A) (d : A → Bool) :
    0 ≤ hit w s d := by
  apply Finset.sum_nonneg
  intro i _
  split <;> simp_all

omit [DecidableEq A] in
theorem hit_mono (w : A → F) (hw : ∀ i, 0 ≤ w i) {s t : Finset A} (h : s ⊆ t) (d : A → Bool) :
    hit w s d ≤ hit w t d := by
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro i _ _
  split <;> simp_all

omit [DecidableEq A] [LinearOrder F] [IsStrictOrderedRing F] in
theorem hit_partition (w : A → F) (s : Finset A) (d : A → Bool) :
    hit w s (fun i => !(d i)) + hit w s d = mass w s := by
  unfold hit mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : d i <;> simp [h]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem shared_hit (q : Reports A) (w : A → F) {d e : A → Bool} (he : Agrees q d e) :
    hit w q.shared d = hit w q.shared e := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [he i hi]

/-- Every fixed detector pair agreeing on the specified material obeys the oriented bound. -/
theorem upper (q : Reports A) (w : A → F) (hw : ∀ i, 0 ≤ w i) (hs : Supported q w)
    (d e : A → Bool) (he : Agrees q d e) : contrast q w d e ≤ envelope q w := by
  let m := max (mass w q.left) (mass w q.right)
  have lm : mass w q.left ≤ m := le_max_left _ _
  have rm : mass w q.right ≤ m := le_max_right _ _
  have hm : 0 < m := hs.1.trans_le lm
  have hfalse : hit w q.shared (fun i => !(d i))/m ≤
      hit w q.left (fun i => !(d i))/mass w q.left :=
    (div_le_div_of_nonneg_right (hit_mono w hw q.inLeft _) hm.le).trans
      (div_le_div_of_nonneg_left (hit_nonneg w hw _ _) hs.1 lm)
  have htrue : hit w q.shared d/m ≤ hit w q.right e/mass w q.right := by
    rw [shared_hit q w he]
    exact (div_le_div_of_nonneg_right (hit_mono w hw q.inRight _) hm.le).trans
      (div_le_div_of_nonneg_left (hit_nonneg w hw _ _) hs.2 rm)
  have hc : hit w q.shared (fun i => !(d i))/m + hit w q.shared d/m = mass w q.shared/m := by
    rw [← add_div, hit_partition]
  have hwhole : hit w q.left (fun i => !(d i))/mass w q.left +
      hit w q.left d/mass w q.left = 1 := by
    rw [← add_div, hit_partition, div_self hs.1.ne']
  change _ ≤ 1 - mass w q.shared/m
  unfold contrast
  linarith only [hfalse, htrue, hc, hwhole]

omit [IsStrictOrderedRing F] in
/-- Simultaneously complementing the two actual detectors reverses their contrast. -/
theorem contrast_complement (q : Reports A) (w : A → F) (hs : Supported q w) (d e : A → Bool) :
    contrast q w (fun i => !(d i)) (fun i => !(e i)) = -contrast q w d e := by
  unfold contrast
  rw [show hit w q.left (fun i => !(d i)) = mass w q.left - hit w q.left d from
        eq_sub_of_add_eq (hit_partition w _ d),
      show hit w q.right (fun i => !(e i)) = mass w q.right - hit w q.right e from
        eq_sub_of_add_eq (hit_partition w _ e),
      sub_div, sub_div, div_self hs.1.ne', div_self hs.2.ne']
  ring

theorem absolute_upper (q : Reports A) (w : A → F) (hw : ∀ i, 0 ≤ w i) (hs : Supported q w)
    (d e : A → Bool) (he : Agrees q d e) : |contrast q w d e| ≤ envelope q w := by
  apply abs_le.mpr
  refine ⟨?_, upper q w hw hs d e he⟩
  have hc := upper q w hw hs (fun i => !(d i)) (fun i => !(e i))
    (fun i hi => congrArg Bool.not (he i hi))
  rw [contrast_complement q w hs] at hc
  linarith

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem shared_indicator (w : A → F) {s c : Finset A} (h : c ⊆ s) :
    hit w s (fun i => decide (i ∈ c)) = mass w c := by
  unfold hit mass
  simp only [decide_eq_true_eq]
  have small : (∑ i ∈ c, if i ∈ c then w i else 0) = ∑ i ∈ c, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos hi]
  rw [← small]
  exact (Finset.sum_subset h (fun i _ hn => if_neg hn)).symm

omit [IsStrictOrderedRing F] in
/-- Boolean attainers choose the shared bit according to the two report masses. -/
theorem attainable (q : Reports A) (w : A → F) (hs : Supported q w) :
    ∃ d e, Agrees q d e ∧ contrast q w d e = envelope q w := by
  let sharedBit := fun i => decide (i ∈ q.shared)
  by_cases h : mass w q.left ≤ mass w q.right
  · refine ⟨fun _ => true, sharedBit, ?_, ?_⟩
    · intro i hi
      simp [sharedBit, hi]
    · unfold contrast envelope
      rw [max_eq_right h, shared_indicator w q.inRight]
      have ht : hit w q.left (fun _ => true) = mass w q.left := by simp [hit, mass]
      rw [ht, div_self hs.1.ne']
  · refine ⟨fun i => !(sharedBit i), fun _ => false, ?_, ?_⟩
    · intro i hi
      simp [sharedBit, hi]
    · have hwhole := hit_partition w q.left sharedBit
      rw [shared_indicator w q.inLeft] at hwhole
      unfold contrast envelope
      rw [max_eq_left (le_of_not_ge h), eq_sub_of_add_eq hwhole]
      simp only [hit, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_div, sub_zero]
      rw [sub_div, div_self hs.1.ne']

/-- The robust absolute envelope is attained by a Boolean pair at this fixed prior. -/
theorem absolute_attained (q : Reports A) (w : A → F) (hw : ∀ i, 0 ≤ w i) (hs : Supported q w) :
    ∃ d e, Agrees q d e ∧ |contrast q w d e| = envelope q w := by
  obtain ⟨d, e, he, value⟩ := attainable q w hs
  have nn := (abs_nonneg (contrast q w d e)).trans (absolute_upper q w hw hs d e he)
  exact ⟨d, e, he, by rw [value, abs_of_nonneg nn]⟩

/-- On a single positive law the robust absolute bound amounts to two linear prices on that law. -/
theorem robust_iff_linear (q : Reports A) (w : A → F) (hw : ∀ i, 0 ≤ w i) (hs : Supported q w)
    {ε : F} (hε : ε ≤ 1) :
    (∀ d e, Agrees q d e → |contrast q w d e| ≤ ε) ↔
    ((1-ε)*mass w q.left ≤ mass w q.shared ∧ (1-ε)*mass w q.right ≤ mass w q.shared) := by
  let m := max (mass w q.left) (mass w q.right)
  have hm : 0 < m := hs.1.trans_le (le_max_left _ _)
  constructor
  · intro h
    obtain ⟨d, e, agree, exactValue⟩ := attainable q w hs
    have he : envelope q w ≤ ε := exactValue ▸ (le_abs_self _).trans (h d e agree)
    change 1-mass w q.shared/m ≤ ε at he
    have hmax := (le_div_iff₀ hm).mp (show 1-ε ≤ mass w q.shared/m by linarith)
    exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hε)).trans hmax,
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hε)).trans hmax⟩
  · rintro ⟨hl, hr⟩ d e he
    apply (absolute_upper q w hw hs d e he).trans
    have hmax : (1-ε)*m ≤ mass w q.shared := by
      by_cases h : mass w q.left ≤ mass w q.right
      · simpa only [m, max_eq_right h] using hr
      · simpa only [m, max_eq_left (le_of_not_ge h)] using hl
    have hratio := (le_div_iff₀ hm).mpr hmax
    change 1-mass w q.shared/m ≤ ε
    linarith

def mix (w z : A → F) (t : F) (i : A) : F := (1-t)*w i+t*z i

omit [DecidableEq A] [LinearOrder F] [IsStrictOrderedRing F] in
theorem mass_mix (w z : A → F) (t : F) (s : Finset A) :
    mass (mix w z t) s = (1-t)*mass w s+t*mass z s := by
  simp [mass, mix, Finset.mul_sum, Finset.sum_add_distrib]

private theorem closed_price (a b : F) (hb : 0 ≤ b)
    (h : ∀ t : F, 0 < t → t ≤ 1 → 0 ≤ (1-t)*a+t*b) : 0 ≤ a := by
  by_contra! ha
  have den : 0 < 2*(b-a) := by linarith
  let t := -a/(2*(b-a))
  have ht : 0 < t := div_pos (neg_pos.mpr ha) den
  have hone : t ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
  have he : (1-t)*a+t*b = a/2 := by
    dsimp [t]
    field_simp [(show b-a ≠ 0 by linarith)]
    ring
  have hn := h t ht hone
  rw [he] at hn
  linarith

/-- Closure under mixing with one supported prior extends a linear price to every law,
including laws at which exactly one report vanishes. -/
private theorem extend_price (q : Reports A) (K : (A → F) → Prop)
    (nonnegative : ∀ w, K w → ∀ i, 0 ≤ w i) (z : A → F) (hz : K z) (hs : Supported q z)
    (closed : ∀ w, K w → ∀ t : F, 0 < t → t ≤ 1 → K (mix w z t))
    (ε : F) (s : Finset A)
    (price : ∀ w, K w → Supported q w → (1-ε)*mass w s ≤ mass w q.shared) :
    ∀ w, K w → (1-ε)*mass w s ≤ mass w q.shared := by
  intro w hw
  apply sub_nonneg.mp
  apply closed_price _ (mass z q.shared-(1-ε)*mass z s) (sub_nonneg.mpr (price z hz hs))
  intro t ht hone
  have supported (v : Finset A) (hv : 0 < mass z v) : 0 < mass (mix w z t) v := by
    rw [mass_mix]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hone)
      (Finset.sum_nonneg fun i _ => nonnegative w hw i)) (mul_pos ht hv)
  have he := price (mix w z t) (closed w hw t ht hone) ⟨supported _ hs.1, supported _ hs.2⟩
  rw [mass_mix, mass_mix] at he
  linarith only [he]

/-- Two linear inequalities on the original common law exactly characterize robust
absolute coverage for all agreement-respecting Boolean pairs. The common positive witness
is required. The mathematical bound on one installed fixed pair follows by specialization. -/
theorem uniform_iff_two_prices (q : Reports A) (K : (A → F) → Prop)
    (nonnegative : ∀ w, K w → ∀ i, 0 ≤ w i) (z : A → F) (hz : K z) (hs : Supported q z)
    (closed : ∀ w, K w → ∀ t : F, 0 < t → t ≤ 1 → K (mix w z t))
    {ε : F} (hε : ε ≤ 1) :
    (∀ d e, Agrees q d e → ∀ w, K w → Supported q w → |contrast q w d e| ≤ ε) ↔
    ((∀ w, K w → (1-ε)*mass w q.left ≤ mass w q.shared) ∧
     (∀ w, K w → (1-ε)*mass w q.right ≤ mass w q.shared)) := by
  constructor
  · intro h
    have price (w : A → F) (hw : K w) (hpos : Supported q w) :=
      (robust_iff_linear q w (nonnegative w hw) hpos hε).mp (fun d e he => h d e he w hw hpos)
    exact ⟨extend_price q K nonnegative z hz hs closed ε q.left (fun w hw hp => (price w hw hp).1),
      extend_price q K nonnegative z hz hs closed ε q.right (fun w hw hp => (price w hw hp).2)⟩
  · rintro ⟨hl, hr⟩ d e he w hw hpos
    exact (robust_iff_linear q w (nonnegative w hw) hpos hε).mpr ⟨hl w hw, hr w hw⟩ d e he

namespace Controls

/-- Coordinates 0,1,2 are exclusive left, shared, exclusive right material, respectively. -/
def reports : Reports (Fin 3) where
  left := {0, 1}
  right := {1, 2}
  shared := {1}
  inLeft := by decide
  inRight := by decide

def domain (p : F) : Prop := 1/2 ≤ p ∧ p ≤ 5/6

def prior (p : F) : Fin 3 → F := ![p-1/3, 1/3, 1-p]

def bit (b : Bool) : F := if b then 1 else 0

def rightReport (p : F) : F := 4/3-p

def denom (p : F) : F := p*rightReport p

/-- Oriented score for a fixed detector vector (a,o,b) with one shared overlap bit. -/
def score (p a o b : F) : F :=
  (((p-1/3)*a+(1/3)*o)*rightReport p-((1/3)*o+(1-p)*b)*p)/denom p

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem left_sum (f : Fin 3 → F) : (∑ i ∈ reports.left, f i) = f 0+f 1 := by
  change (∑ i ∈ {(0 : Fin 3), 1}, f i) = _
  rw [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({(1 : Fin 3)} : Finset (Fin 3))), Finset.sum_singleton]

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem right_sum (f : Fin 3 → F) : (∑ i ∈ reports.right, f i) = f 1+f 2 := by
  change (∑ i ∈ {(1 : Fin 3), 2}, f i) = _
  rw [Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({(2 : Fin 3)} : Finset (Fin 3))), Finset.sum_singleton]

private theorem report_masses (p : F) :
    mass (prior p) reports.left = p ∧ mass (prior p) reports.right = rightReport p := by
  unfold mass
  rw [left_sum, right_sum]
  dsimp [prior, rightReport]
  constructor <;> ring

theorem valid_prior {p : F} (hp : domain p) :
    (∀ i, 0 ≤ prior p i) ∧ (∑ i, prior p i) = 1 ∧ Supported reports (prior p) := by
  obtain ⟨lo, hi⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [prior] <;> linarith
  · simp [Fin.sum_univ_three, prior]
  · unfold Supported
    rw [(report_masses p).1, (report_masses p).2]
    unfold rightReport
    constructor <;> linarith

theorem denominator_pos {p : F} (hp : domain p) : 0 < denom p := by
  obtain ⟨lo, hi⟩ := hp
  exact mul_pos (by linarith) (by unfold rightReport; linarith)

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem weighted_bit (i : Fin 3) (w : Fin 3 → F) (d : Fin 3 → Bool) :
    (if d i then w i else 0) = w i*bit (d i) := by
  cases d i <;> simp [bit]

/-- Every pair agreeing on the overlap acts like one fixed three-bit material detector. -/
theorem actual_pair_score {p : F} (hp : domain p) (d e : Fin 3 → Bool) (agree : Agrees reports d e) :
    contrast reports (prior p) d e = score p (bit (d 0)) (bit (d 1)) (bit (e 2)) := by
  have h₀ : 0 < p := by linarith [hp.1]
  have h₁ : 0 < rightReport p := by unfold rightReport; linarith [hp.2]
  have overlap : d 1 = e 1 := agree 1 (by decide)
  unfold contrast hit
  simp_rw [weighted_bit]
  rw [left_sum, right_sum, (report_masses p).1, (report_masses p).2, ← overlap]
  rw [div_sub_div _ _ h₀.ne' h₁.ne']
  unfold score denom
  congr 1
  dsimp [prior]
  ring

theorem actual_score {p : F} (hp : domain p) (d : Fin 3 → Bool) :
    contrast reports (prior p) d d = score p (bit (d 0)) (bit (d 1)) (bit (d 2)) :=
  actual_pair_score hp d d (fun _ _ => rfl)

theorem score_monotone_extremes {p a o b : F} (hp : domain p) (ha : a ≤ 1) (hb : 0 ≤ b) :
    score p a o b ≤ score p 1 o 0 := by
  unfold score
  apply div_le_div_of_nonneg_right _ (denominator_pos hp).le
  obtain ⟨lo, hi⟩ := hp
  have hc : 0 ≤ (p-1/3)*rightReport p := mul_nonneg (by linarith) (by unfold rightReport; linarith)
  have hcb : 0 ≤ (1-p)*p := mul_nonneg (by linarith) (by linarith)
  nlinarith only [mul_nonneg hc (sub_nonneg.mpr ha), mul_nonneg hcb hb]

theorem bit_bounds (z : Bool) : 0 ≤ (bit z : F) ∧ (bit z : F) ≤ 1 := by
  cases z <;> norm_num [bit]

/-- Two pure detector policies, each with its immutable shared bit. -/
def detector (overlap : Bool) : Fin 3 → Bool := ![true, overlap, false]

theorem detector_score {p : F} (hp : domain p) (overlap : Bool) :
    contrast reports (prior p) (detector overlap) (detector overlap) = score p 1 (bit overlap) 0 := by
  rw [actual_score hp]
  change score p (bit true) (bit overlap) (bit false) = _
  rfl

private theorem pure_scores {p : F} (hp : domain p) :
    score p 1 0 0 = 1-(1/3)/p ∧ score p 1 1 0 = 1-(1/3)/rightReport p := by
  have h₀ : p ≠ 0 := by linarith [hp.1]
  have h₁ : rightReport p ≠ 0 := by unfold rightReport; linarith [hp.2]
  constructor
  · unfold score denom
    apply (div_eq_iff (mul_ne_zero h₀ h₁)).mpr
    rw [sub_mul (1 : F) (1/3/p) (p*rightReport p), ← mul_assoc (1/3/p) p _, div_mul_cancel₀ _ h₀]
    ring
  · unfold score denom
    apply (div_eq_iff (mul_ne_zero h₀ h₁)).mpr
    rw [sub_mul (1 : F) (1/3/rightReport p) (p*rightReport p),
      mul_left_comm (1/3/rightReport p) p _, div_mul_cancel₀ _ h₁]
    ring

private theorem three_scores (o : F) :
    score (1/2) 1 o 0 = 1/3+4*o/15 ∧ score (2/3) 1 o 0 = 1/2 ∧
    score (5/6) 1 o 0 = 3/5-4*o/15 := by
  unfold score denom rightReport
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The attained min over priors of the best detector is 1/2. The attained max over fixed
Boolean detectors of their worst prior is 1/3. Each choice of material prior is used in
both denominators of the same score. -/
theorem boolean_quantifiers :
    (∀ p : F, domain p → ∃ d, 1/2 ≤ contrast reports (prior p) d d) ∧
    (∀ d, contrast reports (prior (2/3 : F)) d d ≤ 1/2) ∧
    (∃ d, ∀ p : F, domain p → 1/3 ≤ contrast reports (prior p) d d) ∧
    (∀ d, ∃ p : F, domain p ∧ contrast reports (prior p) d d ≤ 1/3) := by
  have middle : domain (2/3 : F) := by norm_num [domain]
  have left : domain (1/2 : F) := by norm_num [domain]
  have right : domain (5/6 : F) := by norm_num [domain]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases low : p ≤ 2/3
    · refine ⟨detector true, ?_⟩
      rw [detector_score hp]
      change 1/2 ≤ score p 1 1 0
      rw [(pure_scores hp).2]
      have pos : 0 < rightReport p := by unfold rightReport; linarith [hp.2]
      have h := (div_le_iff₀ pos).mpr (show (1/3 : F) ≤ (1/2)*rightReport p by
        unfold rightReport; linarith)
      linarith
    · refine ⟨detector false, ?_⟩
      rw [detector_score hp]
      change 1/2 ≤ score p 1 0 0
      rw [(pure_scores hp).1]
      have pos : 0 < p := by linarith [hp.1]
      have h := (div_le_iff₀ pos).mpr (show (1/3 : F) ≤ (1/2)*p by linarith)
      linarith
  · intro d
    rw [actual_score middle]
    exact (score_monotone_extremes middle (bit_bounds (d 0)).2 (bit_bounds (d 2)).1).trans
      (three_scores (bit (d 1))).2.1.le
  · refine ⟨detector false, ?_⟩
    intro p hp
    rw [detector_score hp]
    change 1/3 ≤ score p 1 0 0
    rw [(pure_scores hp).1]
    have pos : 0 < p := by linarith [hp.1]
    have h := (div_le_iff₀ pos).mpr (show (1/3 : F) ≤ (2/3)*p by linarith [hp.1])
    linarith
  · intro d
    cases ho : d 1 with
    | false =>
      refine ⟨1/2, left, ?_⟩
      rw [actual_score left]
      apply (score_monotone_extremes left (bit_bounds (d 0)).2 (bit_bounds (d 2)).1).trans
      rw [(three_scores _).1, ho]
      norm_num [bit]
    | true =>
      refine ⟨5/6, right, ?_⟩
      rw [actual_score right]
      apply (score_monotone_extremes right (bit_bounds (d 0)).2 (bit_bounds (d 2)).1).trans
      rw [(three_scores _).2.2, ho]
      norm_num [bit]

/-- A randomized detector fixes three material probabilities before the law is known.
The fixed middle probability 1/2 attains the security value 7/15. -/
theorem randomized_quantifiers :
    (∀ p : F, domain p → 7/15 ≤ score p 1 (1/2) 0) ∧
    (∀ a o b : F, 0 ≤ a → a ≤ 1 → 0 ≤ o → o ≤ 1 → 0 ≤ b → b ≤ 1 →
      ∃ p : F, domain p ∧ score p a o b ≤ 7/15) := by
  constructor
  · intro p hp
    unfold score
    apply (le_div_iff₀ (denominator_pos hp)).mpr
    unfold denom rightReport
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
  · intro a o b ha₀ ha₁ ho₀ ho₁ hb₀ hb₁
    by_cases low : o ≤ 1/2
    · have hu : domain (1/2 : F) := by norm_num [domain]
      refine ⟨1/2, hu, (score_monotone_extremes hu ha₁ hb₀).trans ?_⟩
      rw [(three_scores _).1]
      linarith
    · have hu : domain (5/6 : F) := by norm_num [domain]
      refine ⟨5/6, hu, (score_monotone_extremes hu ha₁ hb₀).trans ?_⟩
      rw [(three_scores _).2.2]
      linarith

/-- Agreement on the overlap allows one material detector to represent this *fixed*
pair on every prior in the family. Its bits have no prior argument. -/
theorem fixed_representation (d e : Fin 3 → Bool) (he : Agrees reports d e) :
    ∃ g, ∀ p : F, domain p → contrast reports (prior p) d e = contrast reports (prior p) g g := by
  refine ⟨![d 0, d 1, e 2], ?_⟩
  intro p hp
  rw [actual_pair_score hp d e he, actual_score hp]
  rfl

theorem fixed_pair_adversary (d e : Fin 3 → Bool) (he : Agrees reports d e) :
    ∃ p : F, domain p ∧ contrast reports (prior p) d e ≤ 1/3 := by
  obtain ⟨g, hg⟩ := fixed_representation (F := F) d e he
  obtain ⟨p, hp, bound⟩ := (boolean_quantifiers (F := F)).2.2.2 g
  exact ⟨p, hp, (hg p hp).symm ▸ bound⟩

/-- The queries use exactly the same report and the same fixed detector. -/
def identical : Reports (Fin 3) where
  left := reports.left
  right := reports.left
  shared := reports.left
  inLeft := Finset.Subset.rfl
  inRight := Finset.Subset.rfl

private theorem left_fraction {p : F} (hp : domain p) :
    hit (prior p) reports.left (detector false) / mass (prior p) reports.left = 1-(1/3)/p := by
  have hp' : p ≠ 0 := by linarith [hp.1]
  rw [(report_masses p).1]
  unfold hit
  rw [left_sum]
  change ((p-1/3)+0)/p = _
  rw [add_zero, sub_div, div_self hp']

/-- A fixed identical report and fixed identical detector have zero contrast for every
shared law. Combining their fractions from opposite feasible endpoints fabricates 4/15. -/
theorem split_prior_control :
    (∀ p : F, domain p → contrast identical (prior p) (detector false) (detector false) = 0) ∧
    hit (prior (5/6 : F)) reports.left (detector false) / mass (prior (5/6 : F)) reports.left -
      hit (prior (1/2 : F)) reports.left (detector false) / mass (prior (1/2 : F)) reports.left = 4/15 := by
  constructor
  · intro p _
    simp [contrast, identical]
  · rw [left_fraction (by norm_num [domain]), left_fraction (by norm_num [domain])]
    norm_num

/-- At the positive central prior the robust envelope is 1/2 while the installed
always-false detector pair has contrast exactly zero. -/
theorem installed_gap :
    contrast reports (prior (2/3 : F)) (fun _ => false) (fun _ => false) = 0 ∧
    envelope reports (prior (2/3 : F)) = 1/2 := by
  constructor
  · simp [contrast, hit]
  · unfold envelope
    rw [(report_masses (2/3 : F)).1, (report_masses (2/3 : F)).2]
    norm_num [mass, reports, prior, rightReport]

/-- A law supported exclusively on the left-only atom makes every conditional comparison
vacuous while the zero-tolerance left price fails. -/
theorem unsupported_control :
    let w : Fin 3 → F := ![1, 0, 0]
    (∀ d e, Agrees reports d e → Supported reports w → |contrast reports w d e| ≤ 0) ∧
    ¬ (mass w reports.left ≤ mass w reports.shared) := by
  dsimp only
  have hr : mass (![1, 0, 0] : Fin 3 → F) reports.right = 0 := by
    unfold mass
    rw [right_sum]
    change (0 : F)+0 = 0
    exact zero_add _
  constructor
  · intro d e he hs
    exact False.elim ((hr ▸ hs.2).false)
  · unfold mass
    rw [left_sum]
    norm_num [reports]

end Controls

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.absolute_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms absolute_upper

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.attainable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms attainable

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.absolute_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms absolute_attained

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.robust_iff_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms robust_iff_linear

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.uniform_iff_two_prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_iff_two_prices

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.Controls.valid_prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.valid_prior

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.Controls.actual_pair_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.actual_pair_score

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.Controls.boolean_quantifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.boolean_quantifiers

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.Controls.randomized_quantifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.randomized_quantifiers

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.Controls.fixed_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.fixed_representation

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.Controls.fixed_pair_adversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.fixed_pair_adversary

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.Controls.split_prior_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.split_prior_control

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.Controls.installed_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.installed_gap

/-- info: 'Navier.SharedPriorContrast.AgreementEnvelope.Controls.unsupported_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.unsupported_control


end Navier.SharedPriorContrast.AgreementEnvelope
