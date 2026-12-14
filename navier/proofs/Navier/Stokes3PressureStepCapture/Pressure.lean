import Navier.Stokes3PressureStepCapture.Funs
import Navier.Stokes3ProjectionBoxCapture.Projection

/-! The exact signed Q48 arithmetic of one pressure shift. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3PressureStepCapture.cartesian.stokes3.certificate.observation.row
open Navier.Stokes3ProjectionBoxCapture (Endpoints endpoint Frequency Part Row word boxBound encloses rowPart)

namespace Navier.Stokes3PressureStepCapture

set_option autoImplicit false

abbrev Words := Array (Array I64 4#usize) 3#usize
abbrev Component := Array I128 4#usize

private theorem scaled_same : kernel.scaled =
    NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.scaled := rfl

private theorem divided_same : kernel.divided =
    NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.divided := rfl

private theorem word_read {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (j : Fin n.val) (same : i.val = j.val) : Array.index_usize a i = ok (word a j) := by
  have inside : i.val < a.length := by
    change i.val < a.val.length
    rw [a.length_eq, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec a i inside)
  refine called.trans (congrArg ok ?_)
  unfold word
  rw [value]
  congr

private theorem endpoint_read (x : Endpoints) (i : Usize) (j : Fin 2) (same : i.val = j.val) :
    Array.index_usize x i = ok (endpoint x j) := word_read x i j same

private theorem add128 (x y : I128) (fit : IScalar.inBounds .I128 (x.val + y.val)) :
    ∃ out, x + y = ok out ∧ out.val = x.val + y.val :=
  spec_imp_exists (IScalar.add_spec (by rw [IScalar.min]; exact fit.1) (by rw [IScalar.max]; omega))

private theorem mul128 (x y : I128) (fit : IScalar.inBounds .I128 (x.val * y.val)) :
    ∃ out, x * y = ok out ∧ out.val = x.val * y.val :=
  spec_imp_exists (IScalar.mul_spec (by rw [IScalar.min]; exact fit.1) (by rw [IScalar.max]; omega))

private theorem word_fit {v B : Int} (h : |v| ≤ B) (room : B < (2 : Int)^127) :
    IScalar.inBounds .I128 v := by
  have bounds := abs_le.mp h
  have lower : I128.min ≤ v := by rw [I128.min_eq]; linarith [bounds.1]
  have upper : v ≤ I128.max := by rw [I128.max_eq]; omega
  unfold IScalar.inBounds
  change -(2 : Int)^127 ≤ v ∧ v < (2 : Int)^127
  rw [I128.min_eq] at lower
  rw [I128.max_eq] at upper
  exact ⟨lower, by omega⟩

private theorem scale_bound {v g C : Int} (hv : |v| ≤ C) :
    |v * g| ≤ C * |g| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)

private theorem scale_box (x : Endpoints) (g : I128) {C : Int} (h : boxBound x C)
    (room : C * |g.val| < (2 : Int)^127) :
    ∃ out, kernel.scaled x g = ok out ∧ boxBound out (C * |g.val|) ∧
      ∀ r, encloses x r → encloses out (r * g.val) := by
  have loFit := word_fit (scale_bound (g := g.val) h.1) room
  have hiFit := word_fit (scale_bound (g := g.val) h.2) room
  rw [scaled_same]
  obtain ⟨out, called, lo, hi⟩ :=
    Navier.Stokes3RowIntervalCapture.scaled_returns x g loFit hiFit
  refine ⟨out, called, ?_, ?_⟩
  · unfold boxBound
    rw [lo, hi]
    split <;> exact ⟨scale_bound (by first | exact h.1 | exact h.2),
      scale_bound (by first | exact h.1 | exact h.2)⟩
  · intro r hr
    obtain ⟨out', called', h'⟩ :=
      Navier.Stokes3RowIntervalCapture.scaled_encloses x g loFit hiFit hr.1 hr.2
    have same : out' = out := Result.ok.inj (called'.symm.trans called)
    rw [same] at h'
    exact h'

private theorem add_box (x y : Endpoints) {C D : Int} (hx : boxBound x C) (hy : boxBound y D)
    (room : C + D < (2 : Int)^127) :
    ∃ out, kernel.add x y = ok out ∧ boxBound out (C + D) ∧
      ∀ r s, encloses x r → encloses y s → encloses out (r + s) := by
  have loBound := (abs_add_le (endpoint x 0).val (endpoint y 0).val).trans
    (add_le_add hx.1 hy.1)
  have hiBound := (abs_add_le (endpoint x 1).val (endpoint y 1).val).trans
    (add_le_add hx.2 hy.2)
  obtain ⟨lo, loCall, loVal⟩ := add128 (endpoint x 0) (endpoint y 0) (word_fit loBound room)
  obtain ⟨hi, hiCall, hiVal⟩ := add128 (endpoint x 1) (endpoint y 1) (word_fit hiBound room)
  refine ⟨Array.make 2#usize [lo, hi], ?_, ?_, ?_⟩
  · simp only [kernel.add, endpoint_read x 0#usize 0 rfl, endpoint_read y 0#usize 0 rfl,
      endpoint_read x 1#usize 1 rfl, endpoint_read y 1#usize 1 rfl, loCall, hiCall, bind_tc_ok]
  · change |lo.val| ≤ C + D ∧ |hi.val| ≤ C + D
    simpa only [loVal, hiVal] using And.intro loBound hiBound
  · intro r s hr hs
    change (lo.val : ℝ) ≤ r + s ∧ r + s ≤ (hi.val : ℝ)
    rw [loVal, hiVal, Int.cast_add, Int.cast_add]
    exact ⟨add_le_add hr.1 hs.1, add_le_add hr.2 hs.2⟩

private theorem quot_mul_lower (v D : Int) (pos : 0 < D) :
    v - D < v / D * D :=
  Int.lt_ediv_mul v pos

private theorem quotient_mul_abs (v D : Int) (pos : 0 < D) :
    |v / D| * D ≤ |v| + D := by
  have h₁ := Int.ediv_mul_le v (ne_of_gt pos)
  have h₂ := quot_mul_lower v D pos
  rw [← abs_of_pos pos, ← abs_mul, abs_le]
  rw [abs_of_pos pos]
  constructor
  · linarith [neg_abs_le v]
  · linarith [le_abs_self v]

private theorem divided_box (x : Endpoints) (d : I128) (positive : 0 < d.val)
    {B : Int} (hx : boxBound x B) :
    ∃ out, kernel.divided x d = ok out ∧ boxBound out ((B + d.val) / d.val) ∧
      ∀ r, encloses x r → encloses out (r / d.val) := by
  rw [divided_same]
  obtain ⟨out, called, lo, hi⟩ := Navier.Stokes3RowIntervalCapture.divided_returns x d positive
  refine ⟨out, called, ?_, ?_⟩
  · unfold boxBound
    rw [lo, hi, abs_neg]
    refine ⟨(Int.le_ediv_iff_mul_le positive).mpr ?_, (Int.le_ediv_iff_mul_le positive).mpr ?_⟩
    · exact (quotient_mul_abs _ _ positive).trans (add_le_add hx.1 (le_refl d.val))
    · exact (quotient_mul_abs _ _ positive).trans (by rw [abs_neg]; exact add_le_add hx.2 (le_refl d.val))
  · intro r hr
    obtain ⟨out', called', h'⟩ :=
      Navier.Stokes3RowIntervalCapture.divided_encloses x d positive hr.1 hr.2
    have same : out' = out := Result.ok.inj (called'.symm.trans called)
    rw [same] at h'
    exact h'

private def maxFrequency : Int := 2^20

private theorem square_bound {g : Int} (h : |g| ≤ maxFrequency) :
    0 ≤ g * g ∧ g * g ≤ maxFrequency * maxFrequency := by
  have hs := mul_self_le_mul_self (abs_nonneg g) h
  rw [abs_mul_abs_self] at hs
  exact ⟨mul_self_nonneg _, hs⟩

private theorem squared_returns (g : Frequency)
    (ha : |(word g (0 : Fin 3)).val| ≤ maxFrequency) (hb : |(word g (1 : Fin 3)).val| ≤ maxFrequency)
    (hc : |(word g (2 : Fin 3)).val| ≤ maxFrequency) :
    ∃ out, kernel.squared g = ok out ∧
      out.val = (word g (0 : Fin 3)).val^2 + (word g (1 : Fin 3)).val^2 + (word g (2 : Fin 3)).val^2 := by
  let a := word g (0 : Fin 3)
  let b := word g (1 : Fin 3)
  let c := word g (2 : Fin 3)
  obtain ⟨an, ab⟩ := square_bound ha
  obtain ⟨bn, bb⟩ := square_bound hb
  obtain ⟨cn, cb⟩ := square_bound hc
  have room : 3 * maxFrequency * maxFrequency < (2 : Int)^127 := by norm_num [maxFrequency]
  obtain ⟨asq, ac, av⟩ := mul128 a a (word_fit (B := maxFrequency * maxFrequency) (by rw [abs_of_nonneg an]; exact ab)
    (by norm_num [maxFrequency]))
  obtain ⟨bsq, bc, bv⟩ := mul128 b b (word_fit (B := maxFrequency * maxFrequency) (by rw [abs_of_nonneg bn]; exact bb)
    (by norm_num [maxFrequency]))
  obtain ⟨csq, cc, cv⟩ := mul128 c c (word_fit (B := maxFrequency * maxFrequency) (by rw [abs_of_nonneg cn]; exact cb)
    (by norm_num [maxFrequency]))
  obtain ⟨abSum, abCall, abVal⟩ := add128 asq bsq
    (word_fit (B := 2 * maxFrequency * maxFrequency)
      (by rw [av, bv, abs_of_nonneg (by linarith [mul_self_nonneg a.val, mul_self_nonneg b.val, mul_self_nonneg c.val])]; linarith [ab, bb]) (by norm_num [maxFrequency]))
  obtain ⟨out, outCall, outVal⟩ := add128 abSum csq
    (word_fit (B := 3 * maxFrequency * maxFrequency)
      (by rw [abVal, av, bv, cv, abs_of_nonneg (by linarith [mul_self_nonneg a.val, mul_self_nonneg b.val, mul_self_nonneg c.val])]; linarith [ab, bb, cb]) room)
  refine ⟨out, ?_, by rw [outVal, abVal, av, bv, cv]; simp only [sq, a, b, c]⟩
  simp only [kernel.squared, word_read g 0#usize (0 : Fin 3) rfl, word_read g 1#usize (1 : Fin 3) rfl,
    word_read g 2#usize (2 : Fin 3) rfl, ← show a = word g (0 : Fin 3) from rfl, ← show b = word g (1 : Fin 3) from rfl,
    ← show c = word g (2 : Fin 3) from rfl, ac, bc, cc, abCall, outCall, bind_tc_ok]

private theorem denom_pos (g : Frequency) (nonzero : ∃ i : Fin 3, (word g i).val ≠ 0) :
    0 < (word g (0 : Fin 3)).val^2 + (word g (1 : Fin 3)).val^2 + (word g (2 : Fin 3)).val^2 := by
  obtain ⟨i, hi⟩ := nonzero
  have h : 0 < (word g i).val^2 := sq_pos_of_ne_zero hi
  fin_cases i
  · change 0 < (word g (0 : Fin 3)).val^2 at h
    linarith [sq_nonneg (word g (1 : Fin 3)).val, sq_nonneg (word g (2 : Fin 3)).val]
  · change 0 < (word g (1 : Fin 3)).val^2 at h
    linarith [sq_nonneg (word g (0 : Fin 3)).val, sq_nonneg (word g (2 : Fin 3)).val]
  · change 0 < (word g (2 : Fin 3)).val^2 at h
    linarith [sq_nonneg (word g (0 : Fin 3)).val, sq_nonneg (word g (1 : Fin 3)).val]

private theorem lt_returns (a b : I128) :
    kernel.least a b = ok (if a.val < b.val then a else b) := by
  have h : a < b ↔ a.val < b.val := by rfl
  by_cases lt : a.val < b.val
  · simp only [kernel.least, if_pos (h.mpr lt), if_pos lt]
  · simp only [kernel.least, if_neg (mt h.mp lt), if_neg lt]

private theorem gt_returns (a b : I128) :
    kernel.greatest a b = ok (if a.val > b.val then a else b) := by
  have h : a > b ↔ a.val > b.val := by rfl
  by_cases gt : a.val > b.val
  · simp only [kernel.greatest, if_pos (h.mpr gt), if_pos gt]
  · simp only [kernel.greatest, if_neg (mt h.mp gt), if_neg gt]

private theorem lt_value (a b : I128) :
    (if a.val < b.val then a else b).val = min a.val b.val := by
  by_cases h : a.val < b.val
  · rw [if_pos h, min_eq_left h.le]
  · rw [if_neg h, min_eq_right (le_of_not_gt h)]

private theorem gt_value (a b : I128) :
    (if a.val > b.val then a else b).val = max a.val b.val := by
  by_cases h : a.val > b.val
  · rw [if_pos h, max_eq_left h.le]
  · rw [if_neg h, max_eq_right (le_of_not_gt h)]

private def cornerLower (a b c d : Int) : Int := min (min a b) (min c d)
private def cornerUpper (a b c d : Int) : Int := max (max a b) (max c d)

private theorem product_returns (x y : Endpoints) {C D : Int}
    (hx : boxBound x C) (hy : boxBound y D) (room : C * D < (2 : Int)^127) :
    ∃ out, kernel.product x y = ok out ∧ boxBound out (C * D) ∧
      (endpoint out 0).val = cornerLower
        ((endpoint x 0).val * (endpoint y 0).val) ((endpoint x 0).val * (endpoint y 1).val)
        ((endpoint x 1).val * (endpoint y 0).val) ((endpoint x 1).val * (endpoint y 1).val) ∧
      (endpoint out 1).val = cornerUpper
        ((endpoint x 0).val * (endpoint y 0).val) ((endpoint x 0).val * (endpoint y 1).val)
        ((endpoint x 1).val * (endpoint y 0).val) ((endpoint x 1).val * (endpoint y 1).val) := by
  have Cpos : 0 ≤ C := (abs_nonneg _).trans hx.1
  have fit {a b : I128} (ha : |a.val| ≤ C) (hb : |b.val| ≤ D) : |a.val * b.val| ≤ C * D := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) Cpos
  have ab := fit hx.1 hy.1
  have ac := fit hx.1 hy.2
  have db := fit hx.2 hy.1
  have dc := fit hx.2 hy.2
  obtain ⟨ll, llCall, llVal⟩ := mul128 (endpoint x 0) (endpoint y 0) (word_fit ab room)
  obtain ⟨lu, luCall, luVal⟩ := mul128 (endpoint x 0) (endpoint y 1) (word_fit ac room)
  obtain ⟨ul, ulCall, ulVal⟩ := mul128 (endpoint x 1) (endpoint y 0) (word_fit db room)
  obtain ⟨uu, uuCall, uuVal⟩ := mul128 (endpoint x 1) (endpoint y 1) (word_fit dc room)
  let lfirst := if ll.val < lu.val then ll else lu
  let lsecond := if ul.val < uu.val then ul else uu
  let lo := if lfirst.val < lsecond.val then lfirst else lsecond
  let ufirst := if ll.val > lu.val then ll else lu
  let usecond := if ul.val > uu.val then ul else uu
  let hi := if ufirst.val > usecond.val then ufirst else usecond
  have l1 : kernel.least ll lu = ok lfirst := lt_returns _ _
  have l2 : kernel.least ul uu = ok lsecond := lt_returns _ _
  have lc : kernel.least lfirst lsecond = ok lo := lt_returns _ _
  have u1 : kernel.greatest ll lu = ok ufirst := gt_returns _ _
  have u2 : kernel.greatest ul uu = ok usecond := gt_returns _ _
  have uc : kernel.greatest ufirst usecond = ok hi := gt_returns _ _
  have lov : lo.val = cornerLower ll.val lu.val ul.val uu.val := by
    unfold lo lfirst lsecond cornerLower
    rw [lt_value, lt_value, lt_value]
  have hiv : hi.val = cornerUpper ll.val lu.val ul.val uu.val := by
    unfold hi ufirst usecond cornerUpper
    rw [gt_value, gt_value, gt_value]
  refine ⟨Array.make 2#usize [lo, hi], ?_, ?_, ?_, ?_⟩
  · simp only [kernel.product, endpoint_read x 0#usize 0 rfl, endpoint_read x 1#usize 1 rfl,
      endpoint_read y 0#usize 0 rfl, endpoint_read y 1#usize 1 rfl, bind_tc_ok,
      llCall, luCall, ulCall, uuCall, l1, l2, lc, u1, u2, uc]
  · change |lo.val| ≤ C * D ∧ |hi.val| ≤ C * D
    rw [lov, hiv, llVal, luVal, ulVal, uuVal, abs_le, abs_le]
    unfold cornerLower cornerUpper
    have a := abs_le.mp ab
    have b := abs_le.mp ac
    have c := abs_le.mp db
    have d := abs_le.mp dc
    exact ⟨⟨le_min (le_min a.1 b.1) (le_min c.1 d.1), (min_le_left _ _).trans
      ((min_le_left _ _).trans a.2)⟩,
      ⟨a.1.trans ((le_max_left _ _).trans (le_max_left _ _)), max_le (max_le a.2 b.2) (max_le c.2 d.2)⟩⟩
  · change lo.val = _
    rw [lov, llVal, luVal, ulVal, uuVal]
  · change hi.val = _
    rw [hiv, llVal, luVal, ulVal, uuVal]

private theorem mul_one_interval (a b s z : ℝ) (lo : a ≤ s) (hi : s ≤ b) :
    min (a * z) (b * z) ≤ s * z ∧ s * z ≤ max (a * z) (b * z) := by
  by_cases zneg : z ≤ 0
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hi zneg),
      (mul_le_mul_of_nonpos_right lo zneg).trans (le_max_left _ _)⟩
  · have zp := le_of_not_ge zneg
    exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right lo zp),
      (mul_le_mul_of_nonneg_right hi zp).trans (le_max_right _ _)⟩

private theorem product_enclosure (a b c d s t : ℝ)
    (hs : a ≤ s ∧ s ≤ b) (ht : c ≤ t ∧ t ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ s*t ∧
      s*t ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have al : min (a*c) (a*d) ≤ a*t ∧ a*t ≤ max (a*c) (a*d) := by
    simpa only [mul_comm a] using mul_one_interval c d t a ht.1 ht.2
  have bl : min (b*c) (b*d) ≤ b*t ∧ b*t ≤ max (b*c) (b*d) := by
    simpa only [mul_comm b] using mul_one_interval c d t b ht.1 ht.2
  have cl := mul_one_interval a b s t hs.1 hs.2
  exact ⟨(min_le_min al.1 bl.1).trans cl.1, cl.2.trans (max_le_max al.2 bl.2)⟩

theorem product_box (x y : Endpoints) {C D : Int}
    (hx : boxBound x C) (hy : boxBound y D) (room : C * D < (2 : Int)^127) :
    ∃ out, kernel.product x y = ok out ∧ boxBound out (C * D) ∧
      ∀ s t, encloses x s → encloses y t → encloses out (s*t) := by
  obtain ⟨out, called, bounded, lo, hi⟩ := product_returns x y hx hy room
  refine ⟨out, called, bounded, ?_⟩
  intro s t hs ht
  have lower : ((endpoint out 0).val : ℝ) = min
      (min ((endpoint x 0).val * (endpoint y 0).val) ((endpoint x 0).val * (endpoint y 1).val))
      (min ((endpoint x 1).val * (endpoint y 0).val) ((endpoint x 1).val * (endpoint y 1).val)) := by
    exact_mod_cast lo
  have upper : ((endpoint out 1).val : ℝ) = max
      (max ((endpoint x 0).val * (endpoint y 0).val) ((endpoint x 0).val * (endpoint y 1).val))
      (max ((endpoint x 1).val * (endpoint y 0).val) ((endpoint x 1).val * (endpoint y 1).val)) := by
    exact_mod_cast hi
  unfold encloses
  rw [lower, upper]
  simpa only [Int.cast_min, Int.cast_max, Int.cast_mul] using product_enclosure _ _ _ _ _ _ hs ht

private def q48 : Int := 2^48
private def valueCap : Int := 2^56
private def termCap : Int := 6 * valueCap * maxFrequency^2 + 2 * maxFrequency
private def accCap : Int := 2^111

private theorem pressure_part_encloses (x : Part) (g : Frequency) (sinc : Endpoints) (divisor : I128)
    (hx : ∀ i : Fin 3, boxBound (word x i) valueCap)
    (hg : ∀ i : Fin 3, |(word g i).val| ≤ maxFrequency)
    (hs : boxBound sinc q48) (hd : q48 ≤ divisor.val) :
    ∃ out, kernel.pressure_part x g sinc divisor = ok out ∧
      boxBound out (3 * valueCap * maxFrequency + 1) ∧
      ∀ (v : Fin 3 → ℝ) (s : ℝ), (∀ i, encloses (word x i) (v i)) →
        encloses sinc s →
        encloses out (s * (v 0 * (word g (0 : Fin 3)).val + v 1 * (word g (1 : Fin 3)).val +
          v 2 * (word g (2 : Fin 3)).val) / divisor.val) := by
  let x₀ := word x (0 : Fin 3)
  let x₁ := word x (1 : Fin 3)
  let x₂ := word x (2 : Fin 3)
  let g₀ := word g (0 : Fin 3)
  let g₁ := word g (1 : Fin 3)
  let g₂ := word g (2 : Fin 3)
  let D := 3 * valueCap * maxFrequency
  have Dnonneg : 0 ≤ D := by norm_num [D, valueCap, maxFrequency]
  have maxTerm (i : Fin 3) : valueCap * |(word g i).val| ≤ valueCap * maxFrequency :=
    mul_le_mul_of_nonneg_left (hg i) (by norm_num [valueCap])
  have termRoom (i : Fin 3) : valueCap * |(word g i).val| < (2 : Int)^127 :=
    (maxTerm i).trans_lt (by norm_num [valueCap, maxFrequency])
  have dotRoom : D < (2 : Int)^127 := by norm_num [D, valueCap, maxFrequency]
  obtain ⟨p₀, p₀Call, p₀Bound, p₀Real⟩ := scale_box x₀ g₀ (hx 0) (termRoom 0)
  obtain ⟨p₁, p₁Call, p₁Bound, p₁Real⟩ := scale_box x₁ g₁ (hx 1) (termRoom 1)
  obtain ⟨p₂, p₂Call, p₂Bound, p₂Real⟩ := scale_box x₂ g₂ (hx 2) (termRoom 2)
  obtain ⟨p, pCall, pBound, pReal⟩ := add_box p₀ p₁ p₀Bound p₁Bound
    (by linarith [maxTerm 0, maxTerm 1, show 2 * (valueCap * maxFrequency) < (2 : Int)^127 by norm_num [valueCap, maxFrequency]])
  obtain ⟨dot, dotCall, dotBound, dotReal⟩ := add_box p p₂ pBound p₂Bound
    (by linarith [maxTerm 0, maxTerm 1, maxTerm 2])
  have dotFit : boxBound dot D := by
    have h : valueCap*|g₀.val| + valueCap*|g₁.val| + valueCap*|g₂.val| ≤ D := by
      unfold D
      linarith [maxTerm 0, maxTerm 1, maxTerm 2]
    exact ⟨dotBound.1.trans h, dotBound.2.trans h⟩
  have productRoom : q48 * D < (2 : Int)^127 := by norm_num [q48, D, valueCap, maxFrequency]
  obtain ⟨mul, mulCall, mulBound, mulReal⟩ := product_box sinc dot hs dotFit productRoom
  have pos : 0 < divisor.val := (show 0 < q48 by norm_num [q48]).trans_le hd
  obtain ⟨out, outCall, outBound, outReal⟩ := divided_box mul divisor pos mulBound
  have quot : (q48 * D + divisor.val) / divisor.val ≤ D + 1 := by
    apply Int.ediv_le_of_le_mul pos
    calc
      _ ≤ divisor.val * D + divisor.val := add_le_add (mul_le_mul_of_nonneg_right hd Dnonneg) (le_refl _)
      _ = _ := by ring
  refine ⟨out, ?_, ⟨outBound.1.trans quot, outBound.2.trans quot⟩, ?_⟩
  · simp only [kernel.pressure_part, word_read x 0#usize (0 : Fin 3) rfl,
      word_read x 1#usize (1 : Fin 3) rfl, word_read x 2#usize (2 : Fin 3) rfl,
      word_read g 0#usize (0 : Fin 3) rfl, word_read g 1#usize (1 : Fin 3) rfl,
      word_read g 2#usize (2 : Fin 3) rfl,
      ← show x₀ = word x (0 : Fin 3) from rfl, ← show x₁ = word x (1 : Fin 3) from rfl,
      ← show x₂ = word x (2 : Fin 3) from rfl, ← show g₀ = word g (0 : Fin 3) from rfl,
      ← show g₁ = word g (1 : Fin 3) from rfl, ← show g₂ = word g (2 : Fin 3) from rfl,
      bind_tc_ok, p₀Call, p₁Call, p₂Call, pCall, dotCall, mulCall, outCall]
  · intro v s hv h
    exact outReal _ (mulReal _ _ h
      (dotReal _ _ (pReal _ _ (p₀Real _ (hv (0 : Fin 3))) (p₁Real _ (hv (1 : Fin 3))))
        (p₂Real _ (hv (2 : Fin 3)))))

private def subbox (x : Component) (lo hi : Fin 4) : Endpoints :=
  Array.make 2#usize [word x lo, word x hi]

private abbrev reComponent (x : Component) : Endpoints := subbox x 0 1
private abbrev imComponent (x : Component) : Endpoints := subbox x 2 3

private def joinComponent (re im : Endpoints) : Component :=
  Array.make 4#usize [endpoint re 0, endpoint re 1, endpoint im 0, endpoint im 1]

private theorem join_re : ∀ re im, reComponent (joinComponent re im) = re := by
  intro re im
  apply Subtype.ext
  change [(endpoint re 0), (endpoint re 1)] = re.val
  have len : re.val.length = 2 := re.length_eq
  rcases he : re.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp [he] at len
  · simp [he] at len
  · simp [endpoint, Navier.Stokes3RowIntervalCapture.endpoint, he]
  · simp [he] at len

private theorem join_im : ∀ re im, imComponent (joinComponent re im) = im := by
  intro re im
  apply Subtype.ext
  change [(endpoint im 0), (endpoint im 1)] = im.val
  have len : im.val.length = 2 := im.length_eq
  rcases he : im.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp [he] at len
  · simp [he] at len
  · simp [endpoint, Navier.Stokes3RowIntervalCapture.endpoint, he]
  · simp [he] at len

private theorem accumulate_pressure_encloses (x : Component) (re im : Endpoints) (g : I128)
    {A : Int} (hA : A ≤ accCap) (hx : ∀ i : Fin 4, |(word x i).val| ≤ A)
    (hre : boxBound re (3 * valueCap * maxFrequency + 1))
    (him : boxBound im (3 * valueCap * maxFrequency + 1)) (hg : |g.val| ≤ maxFrequency) :
    ∃ out, kernel.accumulate_pressure x re im g = ok out ∧
      (∀ i : Fin 4, |(word out i).val| ≤ A + termCap) ∧
      ∀ ar ai tr ti, encloses (reComponent x) ar → encloses (imComponent x) ai →
        encloses re tr → encloses im ti →
        encloses (reComponent out) (ar + tr * (2 * g.val)) ∧
        encloses (imComponent out) (ai + ti * (2 * g.val)) := by
  let W := 3 * valueCap * maxFrequency + 1
  have factorBound : |(2 : Int) * g.val| ≤ 2 * maxFrequency := by
    rw [abs_mul, abs_of_pos (show (0 : Int) < 2 by decide)]
    exact mul_le_mul_of_nonneg_left hg (by decide)
  obtain ⟨factor, fCall, fVal⟩ := mul128 2#i128 g
    (word_fit (show |(2#i128 : I128).val * g.val| ≤ 2 * maxFrequency from factorBound)
      (by norm_num [maxFrequency]))
  change factor.val = 2 * g.val at fVal
  have room : W * |factor.val| ≤ termCap := by
    rw [fVal]
    calc
      _ ≤ W * (2 * maxFrequency) := mul_le_mul_of_nonneg_left factorBound (by norm_num [W, valueCap, maxFrequency])
      _ = termCap := by unfold W termCap; ring
  have scaleRoom := room.trans_lt (show termCap < (2 : Int)^127 by norm_num [termCap, valueCap, maxFrequency])
  have addRoom : A + W * |factor.val| < (2 : Int)^127 := by
    linarith [show accCap + termCap < (2 : Int)^127 by norm_num [accCap, termCap, valueCap, maxFrequency]]
  obtain ⟨r, rCall, rBound, rReal⟩ := scale_box re factor hre scaleRoom
  obtain ⟨s, sCall, sBound, sReal⟩ := scale_box im factor him scaleRoom
  have xr : boxBound (reComponent x) A := ⟨hx 0, hx 1⟩
  have xi : boxBound (imComponent x) A := ⟨hx 2, hx 3⟩
  obtain ⟨rr, rrCall, rrBound, rrReal⟩ := add_box (reComponent x) r xr rBound addRoom
  obtain ⟨ii, iiCall, iiBound, iiReal⟩ := add_box (imComponent x) s xi sBound addRoom
  refine ⟨joinComponent rr ii, ?_, ?_, ?_⟩
  · simp only [reComponent, imComponent, subbox] at rrCall iiCall
    simp only [kernel.accumulate_pressure, fCall, bind_tc_ok, word_read x 0#usize (0 : Fin 4) rfl,
      word_read x 1#usize (1 : Fin 4) rfl, word_read x 2#usize (2 : Fin 4) rfl,
      word_read x 3#usize (3 : Fin 4) rfl, rCall, sCall, rrCall, iiCall,
      endpoint_read rr 0#usize 0 rfl, endpoint_read rr 1#usize 1 rfl,
      endpoint_read ii 0#usize 0 rfl, endpoint_read ii 1#usize 1 rfl, joinComponent]
  · intro j
    have rhs : A + W * |factor.val| ≤ A + termCap := add_le_add (le_refl _) room
    fin_cases j
    · exact rrBound.1.trans rhs
    · exact rrBound.2.trans rhs
    · exact iiBound.1.trans rhs
    · exact iiBound.2.trans rhs
  · intro ar ai tr ti har hai htr hti
    have fReal : (factor.val : ℝ) = 2 * (g.val : ℝ) := by exact_mod_cast fVal
    rw [join_re, join_im, ← fReal]
    exact ⟨rrReal _ _ har (rReal _ htr), iiReal _ _ hai (sReal _ hti)⟩

private abbrev widen (v : I64) : I128 := core.convert.num.FromI128I64.from v

private def valuePart (x : Words) (lo hi : Fin 4) : Part :=
  let a := word x (0 : Fin 3)
  let b := word x (1 : Fin 3)
  let c := word x (2 : Fin 3)
  Array.make 3#usize [Array.make 2#usize [widen (word a lo), widen (word a hi)],
    Array.make 2#usize [widen (word b lo), widen (word b hi)],
    Array.make 2#usize [widen (word c lo), widen (word c hi)]]

private theorem value_admitted (x : Words) (lo hi : Fin 4)
    (hx : ∀ (i : Fin 3) (j : Fin 4), |(word (word x i) j).val| ≤ valueCap) :
    ∀ i : Fin 3, boxBound (word (valuePart x lo hi) i) valueCap := by
  intro i
  fin_cases i
  · change |(widen (word (word x (0 : Fin 3)) lo)).val| ≤ valueCap ∧
      |(widen (word (word x (0 : Fin 3)) hi)).val| ≤ valueCap
    simpa only [core.convert.num.FromI128I64.from_val_eq] using And.intro (hx 0 lo) (hx 0 hi)
  · change |(widen (word (word x (1 : Fin 3)) lo)).val| ≤ valueCap ∧
      |(widen (word (word x (1 : Fin 3)) hi)).val| ≤ valueCap
    simpa only [core.convert.num.FromI128I64.from_val_eq] using And.intro (hx 1 lo) (hx 1 hi)
  · change |(widen (word (word x (2 : Fin 3)) lo)).val| ≤ valueCap ∧
      |(widen (word (word x (2 : Fin 3)) hi)).val| ≤ valueCap
    simpa only [core.convert.num.FromI128I64.from_val_eq] using And.intro (hx 2 lo) (hx 2 hi)

private theorem one_returns : kernel.ONE = ok 281474976710656#i128 := by
  rw [kernel.ONE, kernel.FRACTION]
  rfl

private def frequencySquare (g : Frequency) : Int :=
  (word g (0 : Fin 3)).val^2 + (word g (1 : Fin 3)).val^2 + (word g (2 : Fin 3)).val^2

private theorem pressure_divisor (g : Frequency)
    (hg : ∀ i : Fin 3, |(word g i).val| ≤ maxFrequency)
    (hn : ∃ i : Fin 3, (word g i).val ≠ 0) :
    ∃ n d, kernel.squared g = ok n ∧ n * 281474976710656#i128 = ok d ∧
      d.val = frequencySquare g * q48 ∧ q48 ≤ d.val := by
  obtain ⟨n, nCall, nVal⟩ := squared_returns g (hg 0) (hg 1) (hg 2)
  have pos : 0 < n.val := by rw [nVal]; exact denom_pos g hn
  have nUpper : n.val ≤ 3 * maxFrequency^2 := by
    rw [nVal, pow_two, pow_two, pow_two]
    have ha := (square_bound (hg 0)).2
    have hb := (square_bound (hg 1)).2
    have hc := (square_bound (hg 2)).2
    rw [pow_two]
    linarith
  let q : I128 := 281474976710656#i128
  have qVal : q.val = q48 := rfl
  have qPos : 0 ≤ q.val := by rw [qVal]; norm_num [q48]
  have fit : |n.val * q.val| ≤ (3 * maxFrequency^2) * q48 := by
    rw [abs_of_nonneg (mul_nonneg pos.le qPos)]
    simpa only [qVal] using mul_le_mul_of_nonneg_right nUpper qPos
  obtain ⟨d, dCall, dVal⟩ := mul128 n q (word_fit fit (by norm_num [maxFrequency, q48]))
  refine ⟨n, d, nCall, dCall, ?_, ?_⟩
  · rw [dVal, qVal, nVal, frequencySquare]
  · rw [dVal, qVal]
    conv_lhs => rw [← one_mul q48]
    exact mul_le_mul_of_nonneg_right (by omega) (by norm_num [q48])

private theorem isZero (g : I128) : g = 0#i128 ↔ g.val = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    exact IScalar.eq_of_val_eq h

private def zeroWave (g : Frequency) : Prop :=
  (word g (0 : Fin 3)).val = 0 ∧ (word g (1 : Fin 3)).val = 0 ∧ (word g (2 : Fin 3)).val = 0

private def zeroSinc (s : Endpoints) : Prop :=
  (endpoint s 0).val = 0 ∧ (endpoint s 1).val = 0

private theorem skip_guard_eq (g : Frequency) (s : Endpoints) :
    ((((word g (0 : Fin 3) = 0#i128) && (word g (1 : Fin 3) = 0#i128)) &&
      (word g (2 : Fin 3) = 0#i128)) ||
      ((endpoint s 0 = 0#i128) && (endpoint s 1 = 0#i128))) = true ↔
      zeroWave g ∨ zeroSinc s := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, isZero, zeroWave, zeroSinc, and_assoc]

/-- The actual emitted short circuit leaves every accumulator word unchanged.
Both guards precede multiplication, division and the accumulator accesses. -/
theorem pressure_step_skips (x : Row) (v : Words) (s : Endpoints) (g : Frequency)
    (skip : ((word g (0 : Fin 3)).val = 0 ∧ (word g (1 : Fin 3)).val = 0 ∧
       (word g (2 : Fin 3)).val = 0) ∨ ((endpoint s 0).val = 0 ∧ (endpoint s 1).val = 0)) :
    kernel.pressure_step x v s g = ok x := by
  simp only [kernel.pressure_step, bind_tc_ok,
    word_read g 0#usize (0 : Fin 3) rfl, word_read g 1#usize (1 : Fin 3) rfl,
    word_read g 2#usize (2 : Fin 3) rfl,
    endpoint_read s 0#usize 0 rfl, endpoint_read s 1#usize 1 rfl,
    if_pos ((skip_guard_eq g s).mpr skip)]

/-- The pressure correction in raw Q48 coordinates. The sinc and complex
coefficient inputs are both scaled by Q48, so one Q48 factor divides out. -/
noncomputable def correction (g : Frequency) (s : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  s * (v 0 * (word g (0 : Fin 3)).val + v 1 * (word g (1 : Fin 3)).val +
    v 2 * (word g (2 : Fin 3)).val) / ((frequencySquare g : ℝ) * (2 : ℝ)^48) *
      (2 * (word g i).val)

private theorem zeroWave_correction (g : Frequency) (s : ℝ) (v : Fin 3 → ℝ) (i : Fin 3)
    (h : zeroWave g) : correction g s v i = 0 := by
  rcases h with ⟨a,b,c⟩
  simp [correction, frequencySquare, a, b, c]

private theorem zeroSinc_correction (g : Frequency) (s : Endpoints) (u : ℝ)
    (v : Fin 3 → ℝ) (i : Fin 3) (h : zeroSinc s) (hu : encloses s u) :
    correction g u v i = 0 := by
  rcases h with ⟨a,b⟩
  have h₀ : u = 0 := by
    have lower := hu.1
    have upper := hu.2
    rw [a, Int.cast_zero] at lower
    rw [b, Int.cast_zero] at upper
    exact le_antisymm upper lower
  simp [correction, h₀]

def coefficientRe (v : Words) : Part := valuePart v 0 1
def coefficientIm (v : Words) : Part := valuePart v 2 3

/-- The emitted step computes the interval extension of one signed normalized
pressure summand under the existing row word caps. This theorem permits any
enclosed sinc symbol and complex coefficient for the chosen shifted mode. -/
theorem pressure_step_encloses (x : Row) (v : Words) (sinc : Endpoints) (g : Frequency)
    {A : Int} (hA : A ≤ (2 : Int)^111)
    (hx : ∀ (i : Fin 3) (k : Fin 4), |(word (word x i) k).val| ≤ A)
    (hv : ∀ (i : Fin 3) (k : Fin 4), |(word (word v i) k).val| ≤ (2 : Int)^56)
    (hSinc : boxBound sinc ((2 : Int)^48))
    (hg : ∀ i : Fin 3, |(word g i).val| ≤ (2 : Int)^20) :
    ∃ out, kernel.pressure_step x v sinc g = ok out ∧
      (∀ (i : Fin 3) (k : Fin 4), |(word (word out i) k).val| ≤ A + termCap) ∧
      ∀ (ar ai vr vi : Fin 3 → ℝ) (s : ℝ),
        (∀ i : Fin 3, encloses (reComponent (word x i)) (ar i)) →
        (∀ i : Fin 3, encloses (imComponent (word x i)) (ai i)) →
        (∀ i : Fin 3, encloses (word (coefficientRe v) i) (vr i)) →
        (∀ i : Fin 3, encloses (word (coefficientIm v) i) (vi i)) →
        encloses sinc s →
        ∀ i : Fin 3, encloses (reComponent (word out i)) (ar i + correction g s vr i) ∧
          encloses (imComponent (word out i)) (ai i + correction g s vi i) := by
  by_cases skip : zeroWave g ∨ zeroSinc sinc
  · have capNonneg : 0 ≤ termCap := by norm_num [termCap, maxFrequency, valueCap]
    refine ⟨x, pressure_step_skips x v sinc g skip, fun i j => (hx i j).trans (by linarith), ?_⟩
    intro ar ai vr vi s har hai _ _ hs i
    have zero (q : Fin 3 → ℝ) : correction g s q i = 0 := by
      cases skip with
      | inl hz => exact zeroWave_correction g s q i hz
      | inr hz => exact zeroSinc_correction g sinc s q i hz hs
    rw [zero vr, zero vi, add_zero, add_zero]
    exact ⟨har i, hai i⟩
  have hn : ∃ i : Fin 3, (word g i).val ≠ 0 := by
    by_contra! h
    exact skip (.inl ⟨h 0, h 1, h 2⟩)
  have hSkip := mt (skip_guard_eq g sinc).mp skip
  obtain ⟨n, d, nCall, dCall, dVal, dLower⟩ := pressure_divisor g hg hn
  obtain ⟨re, reCall, reBound, reReal⟩ := pressure_part_encloses (coefficientRe v) g sinc d
    (value_admitted v 0 1 hv) hg hSinc dLower
  obtain ⟨im, imCall, imBound, imReal⟩ := pressure_part_encloses (coefficientIm v) g sinc d
    (value_admitted v 2 3 hv) hg hSinc dLower
  obtain ⟨a, aCall, aBound, aReal⟩ := accumulate_pressure_encloses
    (word x (0 : Fin 3)) re im (word g (0 : Fin 3)) hA (hx 0) reBound imBound (hg 0)
  obtain ⟨b, bCall, bBound, bReal⟩ := accumulate_pressure_encloses
    (word x (1 : Fin 3)) re im (word g (1 : Fin 3)) hA (hx 1) reBound imBound (hg 1)
  obtain ⟨c, cCall, cBound, cReal⟩ := accumulate_pressure_encloses
    (word x (2 : Fin 3)) re im (word g (2 : Fin 3)) hA (hx 2) reBound imBound (hg 2)
  refine ⟨Array.make 3#usize [a,b,c], ?_, ?_, ?_⟩
  · simp only [coefficientRe, coefficientIm, valuePart] at reCall imCall
    simp only [kernel.pressure_step, bind_tc_ok,
      word_read g 0#usize (0 : Fin 3) rfl, word_read g 1#usize (1 : Fin 3) rfl,
      word_read g 2#usize (2 : Fin 3) rfl,
      endpoint_read sinc 0#usize 0 rfl, endpoint_read sinc 1#usize 1 rfl, if_neg hSkip,
      nCall, one_returns, dCall,
      word_read v 0#usize (0 : Fin 3) rfl, word_read v 1#usize (1 : Fin 3) rfl,
      word_read v 2#usize (2 : Fin 3) rfl,
      word_read (word v (0 : Fin 3)) 0#usize (0 : Fin 4) rfl,
      word_read (word v (0 : Fin 3)) 1#usize (1 : Fin 4) rfl,
      word_read (word v (0 : Fin 3)) 2#usize (2 : Fin 4) rfl,
      word_read (word v (0 : Fin 3)) 3#usize (3 : Fin 4) rfl,
      word_read (word v (1 : Fin 3)) 0#usize (0 : Fin 4) rfl,
      word_read (word v (1 : Fin 3)) 1#usize (1 : Fin 4) rfl,
      word_read (word v (1 : Fin 3)) 2#usize (2 : Fin 4) rfl,
      word_read (word v (1 : Fin 3)) 3#usize (3 : Fin 4) rfl,
      word_read (word v (2 : Fin 3)) 0#usize (0 : Fin 4) rfl,
      word_read (word v (2 : Fin 3)) 1#usize (1 : Fin 4) rfl,
      word_read (word v (2 : Fin 3)) 2#usize (2 : Fin 4) rfl,
      word_read (word v (2 : Fin 3)) 3#usize (3 : Fin 4) rfl,
      lift, reCall, imCall,
      word_read x 0#usize (0 : Fin 3) rfl, word_read x 1#usize (1 : Fin 3) rfl,
      word_read x 2#usize (2 : Fin 3) rfl, aCall, bCall, cCall]
  · intro i j
    fin_cases i
    · exact aBound j
    · exact bBound j
    · exact cBound j
  · intro ar ai vr vi s har hai hr hi hs i
    have r := reReal vr s hr hs
    have t := imReal vi s hi hs
    have divisorReal : (d.val : ℝ) = (frequencySquare g : ℝ) * (2 : ℝ)^48 := by
      exact_mod_cast dVal
    rw [divisorReal] at r t
    unfold correction
    fin_cases i
    · exact aReal _ _ _ _ (har 0) (hai 0) r t
    · exact bReal _ _ _ _ (har 1) (hai 1) r t
    · exact cReal _ _ _ _ (har 2) (hai 2) r t

end Stokes3PressureStepCapture

/-- info: 'Navier.Stokes3PressureStepCapture.pressure_step_skips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3PressureStepCapture.pressure_step_skips

/-- info: 'Navier.Stokes3PressureStepCapture.pressure_step_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3PressureStepCapture.pressure_step_encloses
