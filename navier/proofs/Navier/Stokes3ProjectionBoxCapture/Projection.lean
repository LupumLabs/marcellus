import Navier.Stokes3ProjectionBoxCapture.Funs
import Navier.Stokes3RowIntervalCapture.Interval
import Mathlib.Tactic

/-! Source contact for the exact signed arithmetic of the admitted projection box. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ProjectionBoxCapture.cartesian.stokes3.certificate.observation.row

namespace Navier.Stokes3ProjectionBoxCapture

set_option autoImplicit false

abbrev Endpoints := Navier.Stokes3RowIntervalCapture.Endpoints
abbrev endpoint := Navier.Stokes3RowIntervalCapture.endpoint
abbrev Frequency := Array I128 3#usize
abbrev Part := Array Endpoints 3#usize
abbrev Row := Array (Array I128 4#usize) 3#usize

private theorem scaled_same : kernel.scaled =
    NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.scaled := rfl

private theorem divided_same : kernel.divided =
    NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.divided := rfl

def word {α : Type} {n : Usize} (a : Array α n) (i : Fin n.val) : α :=
  a.val[i.val]'(by rw [a.length_eq]; exact i.isLt)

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

private theorem sub128 (x y : I128) (fit : IScalar.inBounds .I128 (x.val - y.val)) :
    ∃ out, x - y = ok out ∧ out.val = x.val - y.val :=
  spec_imp_exists (IScalar.sub_spec (by rw [IScalar.min]; exact fit.1) (by rw [IScalar.max]; omega))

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

def boxBound (x : Endpoints) (B : Int) : Prop :=
  |(endpoint x 0).val| ≤ B ∧ |(endpoint x 1).val| ≤ B

/-- Membership of a real number in the integer endpoints, before dividing
by the common Q48 scale. -/
def encloses (x : Endpoints) (r : ℝ) : Prop :=
  (endpoint x 0).val ≤ r ∧ r ≤ (endpoint x 1).val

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

private theorem sub_box (x y : Endpoints) {C D : Int} (hx : boxBound x C) (hy : boxBound y D)
    (room : C + D < (2 : Int)^127) :
    ∃ out, kernel.subtract x y = ok out ∧ boxBound out (C + D) ∧
      ∀ r s, encloses x r → encloses y s → encloses out (r - s) := by
  have loBound := (abs_sub (endpoint x 0).val (endpoint y 1).val).trans
    (add_le_add hx.1 hy.2)
  have hiBound := (abs_sub (endpoint x 1).val (endpoint y 0).val).trans
    (add_le_add hx.2 hy.1)
  obtain ⟨lo, loCall, loVal⟩ := sub128 (endpoint x 0) (endpoint y 1) (word_fit loBound room)
  obtain ⟨hi, hiCall, hiVal⟩ := sub128 (endpoint x 1) (endpoint y 0) (word_fit hiBound room)
  refine ⟨Array.make 2#usize [lo, hi], ?_, ?_, ?_⟩
  · simp only [kernel.subtract, endpoint_read x 0#usize 0 rfl, endpoint_read y 1#usize 1 rfl,
      endpoint_read x 1#usize 1 rfl, endpoint_read y 0#usize 0 rfl, loCall, hiCall, bind_tc_ok]
  · change |lo.val| ≤ C + D ∧ |hi.val| ≤ C + D
    simpa only [loVal, hiVal] using And.intro loBound hiBound
  · intro r s hr hs
    change (lo.val : ℝ) ≤ r - s ∧ r - s ≤ (hi.val : ℝ)
    rw [loVal, hiVal, Int.cast_sub, Int.cast_sub]
    exact ⟨sub_le_sub hr.1 hs.2, sub_le_sub hr.2 hs.1⟩

private theorem absolute_returns (x : I128) (room : I128.min < x.val) :
    ∃ out, kernel.absolute x = ok out ∧ out.val = |x.val| := by
  obtain ⟨nx, called, value⟩ := spec_imp_exists (IScalar.neg_step x
    (by rw [IScalar.min_IScalarTy_I128_eq]; exact room.ne'))
  change (-. x) = ok nx at called
  have sign : x < 0#i128 ↔ x.val < 0 := by rfl
  by_cases h : x.val < 0
  · exact ⟨nx, by simp only [kernel.absolute, called, bind_tc_ok, if_pos (sign.mpr h)],
      by rw [value, abs_of_neg h]⟩
  · exact ⟨x, by simp only [kernel.absolute, called, bind_tc_ok, if_neg (mt sign.mp h)],
      by rw [abs_of_nonneg (le_of_not_gt h)]⟩

private theorem magnitude_box (x : Endpoints) {C : Int} (h : boxBound x C)
    (room : C < (2 : Int)^127) :
    ∃ out, kernel.magnitude x = ok out ∧ 0 ≤ out.val ∧ out.val ≤ C ∧
      ∀ r, encloses x r → |r| ≤ out.val := by
  have safe (e : Fin 2) (hb : |(endpoint x e).val| ≤ C) : I128.min < (endpoint x e).val := by
    rw [I128.min_eq]
    linarith [(abs_le.mp hb).1]
  obtain ⟨lo, loCall, loVal⟩ := absolute_returns (endpoint x 0) (safe 0 h.1)
  obtain ⟨hi, hiCall, hiVal⟩ := absolute_returns (endpoint x 1) (safe 1 h.2)
  have sign : lo > hi ↔ lo.val > hi.val := by rfl
  have contract (out : I128) (v : out.val = max |(endpoint x 0).val| |(endpoint x 1).val|) :
      0 ≤ out.val ∧ out.val ≤ C ∧ ∀ r, encloses x r → |r| ≤ out.val := by
    refine ⟨by rw [v]; exact (abs_nonneg _).trans (le_max_left _ _),
      by rw [v]; exact max_le h.1 h.2, ?_⟩
    intro r hr
    have ha : |((endpoint x 0).val : ℝ)| ≤ (out.val : ℝ) := by
      exact_mod_cast (show |(endpoint x 0).val| ≤ out.val by rw [v]; exact le_max_left _ _)
    have hb : |((endpoint x 1).val : ℝ)| ≤ (out.val : ℝ) := by
      exact_mod_cast (show |(endpoint x 1).val| ≤ out.val by rw [v]; exact le_max_right _ _)
    exact abs_le.mpr ⟨(abs_le.mp ha).1.trans hr.1, hr.2.trans (abs_le.mp hb).2⟩
  by_cases hlt : hi.val < lo.val
  · refine ⟨lo, ?_, contract lo ?_⟩
    · simp only [kernel.magnitude, endpoint_read x 0#usize 0 rfl, endpoint_read x 1#usize 1 rfl,
        loCall, hiCall, bind_tc_ok, kernel.greatest, if_pos (sign.mpr hlt)]
    · rw [← loVal, ← hiVal, max_eq_left hlt.le]
  · refine ⟨hi, ?_, contract hi ?_⟩
    · simp only [kernel.magnitude, endpoint_read x 0#usize 0 rfl, endpoint_read x 1#usize 1 rfl,
        loCall, hiCall, bind_tc_ok, kernel.greatest, if_neg (mt sign.mp hlt)]
    · rw [← loVal, ← hiVal, max_eq_right (le_of_not_gt hlt)]

private def cap : Int := 2^59
private def maxFrequency : Int := 2^20
private def projectionCap : Int := 3 * cap + maxFrequency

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

private theorem freq_cross (a b c : Int) :
    |a| * (|a| + |b| + |c|) ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith only [sq_nonneg (|a| - |b|), sq_nonneg (|a| - |c|),
    sq_abs a, sq_abs b, sq_abs c, sq_nonneg b, sq_nonneg c]

private theorem square_bound {g : Int} (h : |g| ≤ maxFrequency) :
    0 ≤ g * g ∧ g * g ≤ maxFrequency * maxFrequency := by
  have hs := mul_self_le_mul_self (abs_nonneg g) h
  rw [abs_mul_abs_self] at hs
  exact ⟨mul_self_nonneg _, hs⟩

private theorem mul_quotient_bound {A D g : Int} (hD : 0 < D)
    (hg : |g| ≤ maxFrequency) (cross : |g| * A ≤ 2 * D) :
    (cap * A + D) / D * |g| ≤ 2 * cap + maxFrequency := by
  have hq := Int.ediv_mul_le (cap * A + D) (ne_of_gt hD)
  apply Int.le_of_mul_le_mul_right _ hD
  calc
    ((cap * A + D) / D * |g|) * D
      = ((cap * A + D) / D * D) * |g| := by ring
    _ ≤ (cap * A + D) * |g| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    _ = cap * (|g| * A) + |g| * D := by ring
    _ ≤ cap * (2 * D) + maxFrequency * D :=
      add_le_add (mul_le_mul_of_nonneg_left cross (by norm_num [cap]))
        (mul_le_mul_of_nonneg_right hg hD.le)
    _ = (2 * cap + maxFrequency) * D := by ring

private theorem three_squares {u v w : Int} (hu : |u| ≤ maxFrequency)
    (hv : |v| ≤ maxFrequency) (hw : |w| ≤ maxFrequency) :
    0 ≤ u * u + v * v + w * w ∧ u * u + v * v + w * w < (2 : Int)^42 := by
  obtain ⟨un, ub⟩ := square_bound hu
  obtain ⟨vn, vb⟩ := square_bound hv
  obtain ⟨wn, wb⟩ := square_bound hw
  exact ⟨by omega, by norm_num [maxFrequency] at ub vb wb ⊢; omega⟩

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

/-- Squared exact projection of one real triple, in the raw coordinate units. -/
noncomputable def partSquare (a b c u v w : ℝ) : ℝ :=
  let t := (a * u + b * v + c * w) / (u^2 + v^2 + w^2)
  (a - t * u)^2 + (b - t * v)^2 + (c - t * w)^2

private theorem multiply_projected
    (x t : Endpoints) (g : I128) {Q : Int} (hx : boxBound x cap)
    (ht : boxBound t Q) (hfit : Q * |g.val| ≤ 2 * cap + maxFrequency) :
    ∃ product diff m, kernel.scaled t g = ok product ∧ kernel.subtract x product = ok diff ∧
      kernel.magnitude diff = ok m ∧
      0 ≤ m.val ∧ m.val ≤ projectionCap ∧
      ∀ r q, encloses x r → encloses t q → |r - q * g.val| ≤ m.val := by
  obtain ⟨product, pCall, pBound, pReal⟩ := scale_box t g ht
    (hfit.trans_lt (by norm_num [cap, maxFrequency]))
  obtain ⟨diff, dCall, dBound, dReal⟩ := sub_box x product hx pBound
    (by linarith [show cap + (2 * cap + maxFrequency) < (2 : Int)^127 by norm_num [cap, maxFrequency]])
  have bounds : boxBound diff projectionCap := by
    constructor
    · exact dBound.1.trans (by unfold projectionCap; linarith)
    · exact dBound.2.trans (by unfold projectionCap; linarith)
  obtain ⟨m, mCall, mNonneg, mBound, mReal⟩ := magnitude_box diff bounds
    (by norm_num [projectionCap, cap, maxFrequency])
  exact ⟨product, diff, m, pCall, dCall, mCall, mNonneg, mBound,
    fun r q hr hq => mReal _ (dReal r _ hr (pReal q hq))⟩

private theorem square_sum (a b c : I128)
    (ha : 0 ≤ a.val ∧ a.val ≤ projectionCap)
    (hb : 0 ≤ b.val ∧ b.val ≤ projectionCap)
    (hc : 0 ≤ c.val ∧ c.val ≤ projectionCap) :
    ∃ out, (do
      let aa ← a * a
      let bb ← b * b
      let ab ← aa + bb
      let cc ← c * c
      ab + cc) = ok out ∧
      out.val = a.val^2 + b.val^2 + c.val^2 ∧
      0 ≤ out.val ∧ out.val ≤ 3 * projectionCap^2 := by
  have bound (m : I128) (h : 0 ≤ m.val ∧ m.val ≤ projectionCap) :
      0 ≤ m.val * m.val ∧ m.val * m.val ≤ projectionCap^2 := by
    exact ⟨mul_self_nonneg _, by rw [sq]; exact mul_self_le_mul_self h.1 h.2⟩
  have fit (m : I128) (h : 0 ≤ m.val ∧ m.val ≤ projectionCap) :=
    word_fit (show |m.val * m.val| ≤ projectionCap^2 by
      rw [abs_of_nonneg (bound m h).1]; exact (bound m h).2)
      (by norm_num [projectionCap, cap, maxFrequency])
  obtain ⟨aa, aaCall, aaVal⟩ := mul128 a a (fit _ ha)
  obtain ⟨bb, bbCall, bbVal⟩ := mul128 b b (fit _ hb)
  obtain ⟨cc, ccCall, ccVal⟩ := mul128 c c (fit _ hc)
  have abBound : 0 ≤ aa.val + bb.val ∧ aa.val + bb.val ≤ 2 * projectionCap^2 := by
    rw [aaVal, bbVal]
    constructor <;> linarith [(bound a ha).1, (bound b hb).1, (bound a ha).2, (bound b hb).2]
  obtain ⟨ab, abCall, abVal⟩ := add128 aa bb (word_fit (B := 2 * projectionCap^2) (by rw [abs_of_nonneg abBound.1]; exact abBound.2)
    (by norm_num [projectionCap, cap, maxFrequency]))
  have sumBound : 0 ≤ ab.val + cc.val ∧ ab.val + cc.val ≤ 3 * projectionCap^2 := by
    rw [abVal, ccVal]
    constructor <;> linarith [abBound.1, abBound.2, (bound c hc).1, (bound c hc).2]
  obtain ⟨out, outCall, outVal⟩ := add128 ab cc (word_fit (B := 3 * projectionCap^2) (by rw [abs_of_nonneg sumBound.1]; exact sumBound.2)
    (by norm_num [projectionCap, cap, maxFrequency]))
  exact ⟨out, by simp only [aaCall, bbCall, abCall, ccCall, outCall, bind_tc_ok],
    by simp only [outVal, abVal, aaVal, bbVal, ccVal, sq], outVal ▸ sumBound.1,
    outVal ▸ sumBound.2⟩

private theorem projected_part_square_encloses (x : Part) (g : Frequency) (d : I128)
    (hx : ∀ i : Fin 3, boxBound (word x i) cap)
    (hg : ∀ i : Fin 3, |(word g i).val| ≤ maxFrequency)
    (positive : 0 < d.val)
    (hd : d.val = (word g (0 : Fin 3)).val^2 + (word g (1 : Fin 3)).val^2 + (word g (2 : Fin 3)).val^2) :
    ∃ out, kernel.projected_part_square x g d = ok out ∧ 0 ≤ out.val ∧ out.val ≤ 3 * projectionCap^2 ∧
      ∀ a b c, encloses (word x (0 : Fin 3)) a → encloses (word x (1 : Fin 3)) b →
        encloses (word x (2 : Fin 3)) c →
        partSquare a b c (word g (0 : Fin 3)).val (word g (1 : Fin 3)).val (word g (2 : Fin 3)).val ≤ out.val := by
  let x₀ := word x (0 : Fin 3)
  let x₁ := word x (1 : Fin 3)
  let x₂ := word x (2 : Fin 3)
  let g₀ := word g (0 : Fin 3)
  let g₁ := word g (1 : Fin 3)
  let g₂ := word g (2 : Fin 3)
  let A := |g₀.val| + |g₁.val| + |g₂.val|
  let Q := (cap * A + d.val) / d.val
  have h₀ : |g₀.val| ≤ maxFrequency := hg 0
  have h₁ : |g₁.val| ≤ maxFrequency := hg 1
  have h₂ : |g₂.val| ≤ maxFrequency := hg 2
  have capNonneg : 0 ≤ cap := by norm_num [cap]
  have dotRoom : 3 * (cap * maxFrequency) < (2 : Int)^127 := by norm_num [cap, maxFrequency]
  have maxTerm (i : Fin 3) : cap * |(word g i).val| ≤ cap * maxFrequency :=
    mul_le_mul_of_nonneg_left (hg i) capNonneg
  have termRoom (i : Fin 3) : cap * |(word g i).val| < (2 : Int)^127 := by
    exact (maxTerm i).trans_lt (by norm_num [cap, maxFrequency])
  obtain ⟨p₀, p₀Call, p₀Bound, p₀Real⟩ := scale_box x₀ g₀ (hx 0) (termRoom 0)
  obtain ⟨p₁, p₁Call, p₁Bound, p₁Real⟩ := scale_box x₁ g₁ (hx 1) (termRoom 1)
  obtain ⟨p₂, p₂Call, p₂Bound, p₂Real⟩ := scale_box x₂ g₂ (hx 2) (termRoom 2)
  obtain ⟨s, sCall, sBound, sReal⟩ := add_box p₀ p₁ p₀Bound p₁Bound
    (by linarith [maxTerm 0, maxTerm 1, show 2 * (cap * maxFrequency) < (2 : Int)^127 by norm_num [cap, maxFrequency]])
  obtain ⟨dot, dotCall, dotBound, dotReal⟩ := add_box s p₂ sBound p₂Bound
    (by linarith [maxTerm 0, maxTerm 1, maxTerm 2])
  have dotFit : boxBound dot (cap * A) := by
    unfold A
    rw [mul_add, mul_add]
    exact dotBound
  obtain ⟨t, tCall, tBound, tReal⟩ := divided_box dot d positive dotFit
  have cross₀ : |g₀.val| * A ≤ 2 * d.val := by
    unfold A
    rw [hd]
    exact freq_cross _ _ _
  have cross₁ : |g₁.val| * A ≤ 2 * d.val := by
    unfold A
    rw [hd]
    linarith [freq_cross g₁.val g₀.val g₂.val, mul_comm |g₁.val| (|g₀.val| + |g₁.val| + |g₂.val|),
      show |g₀.val| + |g₁.val| + |g₂.val| = |g₁.val| + |g₀.val| + |g₂.val| by ring]
  have cross₂ : |g₂.val| * A ≤ 2 * d.val := by
    unfold A
    rw [hd]
    convert freq_cross g₂.val g₁.val g₀.val using 1 <;> ring
  obtain ⟨_, _, m₀, scale₀Call, sub₀Call, m₀Call, m₀Pos, m₀Bound, m₀Real⟩ :=
    multiply_projected x₀ t g₀ (hx 0) tBound (mul_quotient_bound positive h₀ cross₀)
  obtain ⟨_, _, m₁, scale₁Call, sub₁Call, m₁Call, m₁Pos, m₁Bound, m₁Real⟩ :=
    multiply_projected x₁ t g₁ (hx 1) tBound (mul_quotient_bound positive h₁ cross₁)
  obtain ⟨_, _, m₂, scale₂Call, sub₂Call, m₂Call, m₂Pos, m₂Bound, m₂Real⟩ :=
    multiply_projected x₂ t g₂ (hx 2) tBound (mul_quotient_bound positive h₂ cross₂)
  obtain ⟨out, called, value, nonneg, upper⟩ := square_sum m₀ m₁ m₂
    ⟨m₀Pos, m₀Bound⟩ ⟨m₁Pos, m₁Bound⟩ ⟨m₂Pos, m₂Bound⟩
  refine ⟨out, ?_, nonneg, upper, ?_⟩
  · simp only [kernel.projected_part_square, word_read x 0#usize (0 : Fin 3) rfl,
      word_read x 1#usize (1 : Fin 3) rfl, word_read x 2#usize (2 : Fin 3) rfl,
      word_read g 0#usize (0 : Fin 3) rfl, word_read g 1#usize (1 : Fin 3) rfl,
      word_read g 2#usize (2 : Fin 3) rfl,
      ← show x₀ = word x (0 : Fin 3) from rfl, ← show x₁ = word x (1 : Fin 3) from rfl,
      ← show x₂ = word x (2 : Fin 3) from rfl, ← show g₀ = word g (0 : Fin 3) from rfl,
      ← show g₁ = word g (1 : Fin 3) from rfl, ← show g₂ = word g (2 : Fin 3) from rfl,
      bind_tc_ok, p₀Call, p₁Call, p₂Call, sCall, dotCall, tCall,
      scale₀Call, sub₀Call, m₀Call, scale₁Call, sub₁Call, m₁Call, scale₂Call, sub₂Call, m₂Call, called]
  · intro a b c ha hb hc
    have hq := tReal _ (dotReal _ _ (sReal _ _ (p₀Real _ ha) (p₁Real _ hb)) (p₂Real _ hc))
    have h₀ := m₀Real _ _ ha hq
    have h₁ := m₁Real _ _ hb hq
    have h₂ := m₂Real _ _ hc hq
    have dReal : (d.val : ℝ) = (g₀.val : ℝ)^2 + (g₁.val : ℝ)^2 + (g₂.val : ℝ)^2 := by
      exact_mod_cast hd
    rw [dReal] at h₀ h₁ h₂
    have sq {r : ℝ} {m : Int} (h : |r| ≤ m) : r^2 ≤ (m : ℝ)^2 := by
      rw [← sq_abs r, pow_two, pow_two]
      exact mul_self_le_mul_self (abs_nonneg _) h
    unfold partSquare
    have vReal : (out.val : ℝ) = (m₀.val : ℝ)^2 + (m₁.val : ℝ)^2 + (m₂.val : ℝ)^2 := by exact_mod_cast value
    rw [vReal]
    exact add_le_add (add_le_add (sq h₀) (sq h₁)) (sq h₂)

/-- One real three-dimensional sub-box of the interleaved complex row. -/
def rowPart (x : Row) (lo hi : Fin 4) : Part :=
  let a := word x (0 : Fin 3)
  let b := word x (1 : Fin 3)
  let c := word x (2 : Fin 3)
  Array.make 3#usize [Array.make 2#usize [word a lo, word a hi],
    Array.make 2#usize [word b lo, word b hi], Array.make 2#usize [word c lo, word c hi]]

private theorem rowPart_admitted (x : Row) (lo hi : Fin 4)
    (hx : ∀ (i : Fin 3) (j : Fin 4), |(word (word x i) j).val| ≤ cap) :
    ∀ i : Fin 3, boxBound (word (rowPart x lo hi) i) cap := by
  intro i
  fin_cases i
  · exact ⟨hx 0 lo, hx 0 hi⟩
  · exact ⟨hx 1 lo, hx 1 hi⟩
  · exact ⟨hx 2 lo, hx 2 hi⟩

abbrev realPart (x : Row) : Part := rowPart x 0 1
abbrev imagPart (x : Row) : Part := rowPart x 2 3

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

/-- The actual emitted projection square succeeds for the checked raw
endpoints and nonzero integer physical frequency. Its exact return is a
simultaneous upper of the squared Leray norms of the real and imaginary
parts in raw Q48 units. The upper also admits the existing integer root. -/
theorem projected_square_encloses (x : Row) (g : Frequency)
    (hx : ∀ (i : Fin 3) (j : Fin 4), |(word (word x i) j).val| ≤ (2 : Int)^59)
    (hg : ∀ i : Fin 3, |(word g i).val| ≤ (2 : Int)^20)
    (nonzero : ∃ i : Fin 3, (word g i).val ≠ 0) :
    ∃ out, kernel.projected_square x g = ok out ∧ 0 ≤ out.val ∧
      out.val < ((2 : Int)^62 - 1)^2 ∧
      ∀ (r s : Fin 3 → ℝ), (∀ i, encloses (word (realPart x) i) (r i)) →
        (∀ i, encloses (word (imagPart x) i) (s i)) →
        partSquare (r 0) (r 1) (r 2) (word g (0 : Fin 3)).val (word g (1 : Fin 3)).val (word g (2 : Fin 3)).val +
        partSquare (s 0) (s 1) (s 2) (word g (0 : Fin 3)).val (word g (1 : Fin 3)).val (word g (2 : Fin 3)).val ≤
          out.val := by
  obtain ⟨d, dCall, dVal⟩ := squared_returns g (hg 0) (hg 1) (hg 2)
  have dPos : 0 < d.val := by rw [dVal]; exact denom_pos g nonzero
  obtain ⟨rOut, rCall, rPos, rUpper, rBound⟩ :=
    projected_part_square_encloses (realPart x) g d (rowPart_admitted x 0 1 hx) hg dPos dVal
  obtain ⟨sOut, sCall, sPos, sUpper, sBound⟩ :=
    projected_part_square_encloses (imagPart x) g d (rowPart_admitted x 2 3 hx) hg dPos dVal
  have room : 6 * projectionCap^2 < ((2 : Int)^62 - 1)^2 := by norm_num [projectionCap, cap, maxFrequency]
  have fit : IScalar.inBounds .I128 (rOut.val + sOut.val) := by
    apply word_fit (B := 6 * projectionCap^2)
    · rw [abs_of_nonneg (add_nonneg rPos sPos)]
      linarith
    · exact room.trans (by norm_num)
  obtain ⟨out, outCall, outVal⟩ := add128 rOut sOut fit
  refine ⟨out, ?_, outVal ▸ add_nonneg rPos sPos, ?_, ?_⟩
  · simp only [realPart, imagPart, rowPart] at rCall sCall
    simp only [kernel.projected_square, dCall, bind_tc_ok,
      word_read x 0#usize (0 : Fin 3) rfl, word_read x 1#usize (1 : Fin 3) rfl,
      word_read x 2#usize (2 : Fin 3) rfl,
      word_read (word x (0 : Fin 3)) 0#usize (0 : Fin 4) rfl,
      word_read (word x (0 : Fin 3)) 1#usize (1 : Fin 4) rfl,
      word_read (word x (0 : Fin 3)) 2#usize (2 : Fin 4) rfl,
      word_read (word x (0 : Fin 3)) 3#usize (3 : Fin 4) rfl,
      word_read (word x (1 : Fin 3)) 0#usize (0 : Fin 4) rfl,
      word_read (word x (1 : Fin 3)) 1#usize (1 : Fin 4) rfl,
      word_read (word x (1 : Fin 3)) 2#usize (2 : Fin 4) rfl,
      word_read (word x (1 : Fin 3)) 3#usize (3 : Fin 4) rfl,
      word_read (word x (2 : Fin 3)) 0#usize (0 : Fin 4) rfl,
      word_read (word x (2 : Fin 3)) 1#usize (1 : Fin 4) rfl,
      word_read (word x (2 : Fin 3)) 2#usize (2 : Fin 4) rfl,
      word_read (word x (2 : Fin 3)) 3#usize (3 : Fin 4) rfl, rCall, sCall, outCall]
  · rw [outVal]; linarith
  · intro r s hr hs
    rw [outVal, Int.cast_add]
    exact add_le_add (rBound _ _ _ (hr (0 : Fin 3)) (hr (1 : Fin 3)) (hr (2 : Fin 3))) (sBound _ _ _ (hs (0 : Fin 3)) (hs (1 : Fin 3)) (hs (2 : Fin 3)))

/-- The emitted projection and ceiling-root calls give the raw Q48 norm upper. -/
theorem projected_norm_encloses (x : Row) (g : Frequency)
    (hx : ∀ (i : Fin 3) (j : Fin 4), |(word (word x i) j).val| ≤ (2 : Int)^59)
    (hg : ∀ i : Fin 3, |(word g i).val| ≤ (2 : Int)^20)
    (nonzero : ∃ i : Fin 3, (word g i).val ≠ 0) :
    ∃ out : I128,
      (do
        let square ← kernel.projected_square x g
        NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.root_ceil square) = ok out ∧
      0 ≤ out.val ∧
      ∀ (r s : Fin 3 → ℝ), (∀ i, encloses (word (realPart x) i) (r i)) →
        (∀ i, encloses (word (imagPart x) i) (s i)) →
        √(partSquare (r 0) (r 1) (r 2) (word g (0 : Fin 3)).val (word g (1 : Fin 3)).val (word g (2 : Fin 3)).val +
          partSquare (s 0) (s 1) (s 2) (word g (0 : Fin 3)).val (word g (1 : Fin 3)).val (word g (2 : Fin 3)).val) ≤
          out.val := by
  obtain ⟨square, squareCall, squareNonneg, fit, enclosure⟩ := projected_square_encloses x g hx hg nonzero
  have room : square.val < (2 : Int)^126 := fit.trans (by norm_num)
  obtain ⟨out, rootCall, outNonneg, sqLe, _⟩ :=
    Navier.Stokes3RowIntervalCapture.root_ceil_returns square squareNonneg room
  refine ⟨out, by simp only [squareCall, bind_tc_ok, rootCall], outNonneg, ?_⟩
  intro r s hr hs
  have rootBound : (square.val : ℝ) ≤ (out.val : ℝ) ^ 2 := by exact_mod_cast sqLe
  calc
    _ ≤ √((out.val : ℝ) ^ 2) := Real.sqrt_le_sqrt ((enclosure r s hr hs).trans rootBound)
    _ = _ := Real.sqrt_sq (by exact_mod_cast outNonneg)

end Stokes3ProjectionBoxCapture

/-- info: 'Navier.Stokes3ProjectionBoxCapture.projected_square_encloses' depends on axioms: [propext,
    Classical.choice,
    Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProjectionBoxCapture.projected_square_encloses

/-- info: 'Navier.Stokes3ProjectionBoxCapture.projected_norm_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProjectionBoxCapture.projected_norm_encloses
