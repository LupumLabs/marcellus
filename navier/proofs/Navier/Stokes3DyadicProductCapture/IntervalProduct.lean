import Navier.Stokes3DyadicProductCapture.WordOrder

open Aeneas Aeneas.Std Result

namespace NavierStokes3DyadicProductCapture

open NavierStokes3DyadicShiftCapture (NormalizedWord value)

open cartesian.stokes3.certificate
open cartesian.stokes3.certificate.dyadic

/-- The two endpoint word invariants, independent of the represented interval. -/
def NormalizedEndpoints (x : Enclosure) : Prop :=
  NormalizedWord x.lo.mantissa x.lo.exponent ∧ NormalizedWord x.hi.mantissa x.hi.exponent

/-- A rational value lies between the actual endpoint words. -/
def Contains (x : Enclosure) (z : ℚ) : Prop :=
  value x.lo ≤ z ∧ z ≤ value x.hi

private theorem bounds_two {a b c d x y : ℚ} (ax : a ≤ x) (xb : x ≤ b)
    (cy : c ≤ y) (yd : y ≤ d) :
    (if 0 ≤ a then
      if 0 ≤ c then a * c ≤ x * y ∧ x * y ≤ b * d
      else if d ≤ 0 then b * c ≤ x * y ∧ x * y ≤ a * d
      else b * c ≤ x * y ∧ x * y ≤ b * d
    else if b ≤ 0 then
      if 0 ≤ c then a * d ≤ x * y ∧ x * y ≤ b * c
      else if d ≤ 0 then b * d ≤ x * y ∧ x * y ≤ a * c
      else a * d ≤ x * y ∧ x * y ≤ a * c
    else if 0 ≤ c then a * d ≤ x * y ∧ x * y ≤ b * d
    else if d ≤ 0 then b * c ≤ x * y ∧ x * y ≤ a * c
    else min (a * d) (b * c) ≤ x * y ∧ x * y ≤ max (a * c) (b * d)) := by
  have ab := ax.trans xb
  have cd := cy.trans yd
  by_cases an : 0 ≤ a
  · rw [if_pos an]
    have xp := an.trans ax
    have bp := an.trans ab
    by_cases cn : 0 ≤ c
    · rw [if_pos cn]
      exact ⟨mul_le_mul ax cy cn xp, mul_le_mul xb yd (cn.trans cy) bp⟩
    · rw [if_neg cn]
      by_cases dn : d ≤ 0
      · rw [if_pos dn]
        exact ⟨(mul_le_mul_of_nonneg_left cy bp).trans
            (mul_le_mul_of_nonpos_right xb (yd.trans dn)),
          (mul_le_mul_of_nonpos_right ax (yd.trans dn)).trans (mul_le_mul_of_nonneg_left yd an)⟩
      · rw [if_neg dn]
        exact ⟨(mul_le_mul_of_nonpos_right xb (le_of_not_ge cn)).trans
            (mul_le_mul_of_nonneg_left cy xp),
          (mul_le_mul_of_nonneg_left yd xp).trans
            (mul_le_mul_of_nonneg_right xb (le_of_not_ge dn))⟩
  · rw [if_neg an]
    have am := le_of_not_ge an
    by_cases bn : b ≤ 0
    · rw [if_pos bn]
      have xm := xb.trans bn
      by_cases cn : 0 ≤ c
      · rw [if_pos cn]
        exact ⟨(mul_le_mul_of_nonpos_left yd am).trans (mul_le_mul_of_nonneg_right ax (cn.trans cy)),
          (mul_le_mul_of_nonneg_right xb (cn.trans cy)).trans (mul_le_mul_of_nonpos_left cy bn)⟩
      · rw [if_neg cn]
        by_cases dn : d ≤ 0
        · rw [if_pos dn]
          exact ⟨(mul_le_mul_of_nonpos_left yd bn).trans (mul_le_mul_of_nonpos_right xb (yd.trans dn)),
            (mul_le_mul_of_nonpos_right ax (yd.trans dn)).trans (mul_le_mul_of_nonpos_left cy am)⟩
        · rw [if_neg dn]
          exact ⟨(mul_le_mul_of_nonneg_right ax (le_of_not_ge dn)).trans
                (mul_le_mul_of_nonpos_left yd xm),
            (mul_le_mul_of_nonpos_left cy xm).trans (mul_le_mul_of_nonpos_right ax (le_of_not_ge cn))⟩
    · rw [if_neg bn]
      have bp := le_of_not_ge bn
      by_cases cn : 0 ≤ c
      · rw [if_pos cn]
        exact ⟨(mul_le_mul_of_nonpos_left yd am).trans (mul_le_mul_of_nonneg_right ax (cn.trans cy)),
          (mul_le_mul_of_nonneg_right xb (cn.trans cy)).trans (mul_le_mul_of_nonneg_left yd bp)⟩
      · rw [if_neg cn]
        have cm := le_of_not_ge cn
        by_cases dn : d ≤ 0
        · rw [if_pos dn]
          exact ⟨(mul_le_mul_of_nonneg_left cy bp).trans (mul_le_mul_of_nonpos_right xb (yd.trans dn)),
            (mul_le_mul_of_nonpos_right ax (yd.trans dn)).trans (mul_le_mul_of_nonpos_left cy am)⟩
        · rw [if_neg dn]
          have dp := le_of_not_ge dn
          have lo1 : a * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg am dp
          have hi1 : 0 ≤ a * c := mul_nonneg_of_nonpos_of_nonpos am cm
          by_cases xp : 0 ≤ x <;> by_cases yp : 0 ≤ y
          · exact ⟨(min_le_left _ _).trans (lo1.trans (mul_nonneg xp yp)),
              ((mul_le_mul_of_nonneg_right xb yp).trans
                (mul_le_mul_of_nonneg_left yd bp)).trans (le_max_right _ _)⟩
          · exact ⟨(min_le_right _ _).trans ((mul_le_mul_of_nonpos_right xb cm).trans
                (mul_le_mul_of_nonneg_left cy xp)),
              (mul_nonpos_of_nonneg_of_nonpos xp (le_of_not_ge yp)).trans (hi1.trans (le_max_left _ _))⟩
          · exact ⟨(min_le_left _ _).trans ((mul_le_mul_of_nonneg_right ax dp).trans
                (mul_le_mul_of_nonpos_left yd (le_of_not_ge xp))),
              (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge xp) yp).trans (hi1.trans (le_max_left _ _))⟩
          · exact ⟨(min_le_left _ _).trans (lo1.trans
                (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge xp) (le_of_not_ge yp))),
              ((mul_le_mul_of_nonpos_left cy (le_of_not_ge xp)).trans
                (mul_le_mul_of_nonpos_right ax cm)).trans (le_max_left _ _)⟩

private abbrev ends :=
  Enclosure.multiply.closure.Insts.CoreOpsFunctionFnPairPairDyadicDyadicPairDyadicDyadicResultEnclosureCertificateRefusal.call
    ()
private abbrev nonnegativeCall :=
  Enclosure.multiply.closure_1.Insts.CoreOpsFunctionFnTupleDyadicBool.call ()
private abbrev nonpositiveCall :=
  Enclosure.multiply.closure_2.Insts.CoreOpsFunctionFnTupleDyadicBool.call ()

private theorem nonnegative_spec (x : dyadic.Dyadic) :
    nonnegativeCall x = ok (decide (0 ≤ value x)) := by
  unfold nonnegativeCall Enclosure.multiply.closure_1.Insts.CoreOpsFunctionFnTupleDyadicBool.call
    dyadic.Dyadic.is_negative
  simp only [bind_tc_ok, decide_eq_true_eq, IScalar.lt_equiv]
  change ok (decide (¬ x.mantissa.val < 0)) = _
  simp only [not_lt, ← value_nonnegative_iff]

private theorem nonpositive_spec (x : dyadic.Dyadic) :
    nonpositiveCall x = ok (decide (value x ≤ 0)) := by
  unfold nonpositiveCall Enclosure.multiply.closure_2.Insts.CoreOpsFunctionFnTupleDyadicBool.call
    dyadic.Dyadic.is_positive
  change (do let b ← ok (decide ((0#i128) < x.mantissa))
             ok (decide (¬ b = true))) = _
  simp only [bind_tc_ok, decide_eq_true_eq, IScalar.lt_equiv]
  change ok (decide (¬ 0 < x.mantissa.val)) = _
  simp only [not_lt, ← value_nonpositive_iff]

private abbrev Normal (x : dyadic.Dyadic) := NormalizedWord x.mantissa x.exponent

private theorem ends_success (a b c d : dyadic.Dyadic) (out : Enclosure)
    (an : Normal a) (bn : Normal b) (cn : Normal c) (dn : Normal d)
    (called : ends ((a, b), (c, d)) = ok (.Ok out)) :
    NormalizedEndpoints out ∧ value out.lo ≤ value a * value b ∧ value c * value d ≤ value out.hi := by
  obtain ⟨l, lc, _⟩ := multiply_dyadic_returns a b .Down an bn
  change dyadic.Dyadic.multiply a b .Down = ok l at lc
  obtain ⟨h, hc, _⟩ := multiply_dyadic_returns c d .Up cn dn
  change dyadic.Dyadic.multiply c d .Up = ok h at hc
  cases l with
  | Err er =>
    simp [ends, Enclosure.multiply.closure.Insts.CoreOpsFunctionFnPairPairDyadicDyadicPairDyadicDyadicResultEnclosureCertificateRefusal.call,
      lc, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
  | Ok lo =>
    obtain ⟨loN, loV⟩ := multiply_dyadic_outward an bn lc
    cases h with
    | Err er =>
      simp [ends, Enclosure.multiply.closure.Insts.CoreOpsFunctionFnPairPairDyadicDyadicPairDyadicDyadicResultEnclosureCertificateRefusal.call,
        lc, hc, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    | Ok hi =>
      obtain ⟨hiN, hiV⟩ := multiply_dyadic_outward cn dn hc
      simp [ends, Enclosure.multiply.closure.Insts.CoreOpsFunctionFnPairPairDyadicDyadicPairDyadicDyadicResultEnclosureCertificateRefusal.call,
        lc, hc, core.result.Result.Insts.CoreOpsTry.branch] at called
      subst out
      exact ⟨⟨loN, hiN⟩, loV, hiV⟩

private theorem preserve_bounds {lo hi trueLo trueHi z : ℚ}
    (l : lo ≤ trueLo) (h : trueHi ≤ hi) (zlo : trueLo ≤ z) (zhi : z ≤ trueHi) :
    lo ≤ z ∧ z ≤ hi := ⟨l.trans zlo, zhi.trans h⟩

private abbrev bothCross (a b c d : dyadic.Dyadic) :
    Result (core.result.Result Enclosure CertificateRefusal) := do
  let r ← dyadic.Dyadic.multiply a d .Down
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue l₁ =>
    let r ← dyadic.Dyadic.multiply b c .Down
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | .Continue l₂ =>
      let l ← Aeneas.Std.core.cmp.Ord.min.trait_default dyadic.Dyadic.Insts.CoreCmpOrd l₁ l₂
      let r ← dyadic.Dyadic.multiply a c .Up
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue h₁ =>
        let r ← dyadic.Dyadic.multiply b d .Up
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue h₂ =>
          let h ← NavierStokes3DyadicProductCapture.core.cmp.Ord.max.default
            dyadic.Dyadic.Insts.CoreCmpOrd h₁ h₂
          ok (core.result.Result.Ok { lo := l, hi := h })
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Enclosure
            (core.convert.FromSame CertificateRefusal) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Enclosure
          (core.convert.FromSame CertificateRefusal) residual
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Enclosure
        (core.convert.FromSame CertificateRefusal) residual
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Enclosure
      (core.convert.FromSame CertificateRefusal) residual

private theorem both_cross_success (a b c d : dyadic.Dyadic) (out : Enclosure)
    (an : Normal a) (bn : Normal b) (cn : Normal c) (dn : Normal d)
    (called : bothCross a b c d = ok (.Ok out)) :
    NormalizedEndpoints out ∧ value out.lo ≤ min (value a * value d) (value b * value c) ∧
      max (value a * value c) (value b * value d) ≤ value out.hi := by
  obtain ⟨ad, adCall, _⟩ := multiply_dyadic_returns a d .Down an dn
  change dyadic.Dyadic.multiply a d .Down = ok ad at adCall
  cases ad with
  | Err er =>
    simp [bothCross, adCall, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
  | Ok ad =>
    obtain ⟨adN, adV⟩ := multiply_dyadic_outward an dn adCall
    obtain ⟨bc, bcCall, _⟩ := multiply_dyadic_returns b c .Down bn cn
    change dyadic.Dyadic.multiply b c .Down = ok bc at bcCall
    cases bc with
    | Err er =>
      simp [bothCross, adCall, bcCall, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    | Ok bc =>
      obtain ⟨bcN, bcV⟩ := multiply_dyadic_outward bn cn bcCall
      obtain ⟨lo, loCall, loN, loV⟩ := min_returns ad bc adN bcN
      change Aeneas.Std.core.cmp.Ord.min.trait_default dyadic.Dyadic.Insts.CoreCmpOrd ad bc =
        ok lo at loCall
      obtain ⟨ac, acCall, _⟩ := multiply_dyadic_returns a c .Up an cn
      change dyadic.Dyadic.multiply a c .Up = ok ac at acCall
      cases ac with
      | Err er =>
        simp [bothCross, adCall, bcCall, loCall, acCall, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
      | Ok ac =>
        obtain ⟨acN, acV⟩ := multiply_dyadic_outward an cn acCall
        obtain ⟨bd, bdCall, _⟩ := multiply_dyadic_returns b d .Up bn dn
        change dyadic.Dyadic.multiply b d .Up = ok bd at bdCall
        cases bd with
        | Err er =>
          simp [bothCross, adCall, bcCall, loCall, acCall, bdCall, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
        | Ok bd =>
          obtain ⟨bdN, bdV⟩ := multiply_dyadic_outward bn dn bdCall
          obtain ⟨hi, hiCall, hiN, hiV⟩ := max_returns ac bd acN bdN
          change NavierStokes3DyadicProductCapture.core.cmp.Ord.max.default
            dyadic.Dyadic.Insts.CoreCmpOrd ac bd = ok hi at hiCall
          simp [bothCross, adCall, bcCall, loCall, acCall, bdCall, hiCall,
            core.result.Result.Insts.CoreOpsTry.branch] at called
          subst out
          refine ⟨⟨loN, hiN⟩, ?_, ?_⟩
          · rw [loV]
            exact min_le_min adV bcV
          · rw [hiV]
            exact max_le_max acV bdV

/-- The actual interval multiply brackets every product of represented inputs. -/
theorem multiply_enclosure_outward {x y out : Enclosure} {r s : ℚ}
    (xn : NormalizedEndpoints x) (yn : NormalizedEndpoints y)
    (xr : Contains x r) (ys : Contains y s)
    (actual : capture_roots.multiply_enclosure x y = ok (.Ok out)) :
    NormalizedEndpoints out ∧ Contains out (r * s) := by
  have exactBounds := bounds_two xr.1 xr.2 ys.1 ys.2
  unfold capture_roots.multiply_enclosure Enclosure.multiply at actual
  simp only [nonnegative_spec, nonpositive_spec, bind_tc_ok, decide_eq_true_eq] at actual
  by_cases xa : 0 ≤ value x.lo
  · rw [if_pos xa] at actual exactBounds
    by_cases ya : 0 ≤ value y.lo
    · rw [if_pos ya] at actual exactBounds
      obtain ⟨norm, lo, hi⟩ := ends_success x.lo y.lo x.hi y.hi out xn.1 yn.1 xn.2 yn.2 actual
      exact ⟨norm, preserve_bounds lo hi exactBounds.1 exactBounds.2⟩
    · rw [if_neg ya] at actual exactBounds
      by_cases yb : value y.hi ≤ 0
      · rw [if_pos yb] at actual exactBounds
        obtain ⟨norm, lo, hi⟩ := ends_success x.hi y.lo x.lo y.hi out xn.2 yn.1 xn.1 yn.2 actual
        exact ⟨norm, preserve_bounds lo hi exactBounds.1 exactBounds.2⟩
      · rw [if_neg yb] at actual exactBounds
        obtain ⟨norm, lo, hi⟩ := ends_success x.hi y.lo x.hi y.hi out xn.2 yn.1 xn.2 yn.2 actual
        exact ⟨norm, preserve_bounds lo hi exactBounds.1 exactBounds.2⟩
  · rw [if_neg xa] at actual exactBounds
    by_cases xb : value x.hi ≤ 0
    · rw [if_pos xb] at actual exactBounds
      by_cases ya : 0 ≤ value y.lo
      · rw [if_pos ya] at actual exactBounds
        obtain ⟨norm, lo, hi⟩ := ends_success x.lo y.hi x.hi y.lo out xn.1 yn.2 xn.2 yn.1 actual
        exact ⟨norm, preserve_bounds lo hi exactBounds.1 exactBounds.2⟩
      · rw [if_neg ya] at actual exactBounds
        by_cases yb : value y.hi ≤ 0
        · rw [if_pos yb] at actual exactBounds
          obtain ⟨norm, lo, hi⟩ := ends_success x.hi y.hi x.lo y.lo out xn.2 yn.2 xn.1 yn.1 actual
          exact ⟨norm, preserve_bounds lo hi exactBounds.1 exactBounds.2⟩
        · rw [if_neg yb] at actual exactBounds
          obtain ⟨norm, lo, hi⟩ := ends_success x.lo y.hi x.lo y.lo out xn.1 yn.2 xn.1 yn.1 actual
          exact ⟨norm, preserve_bounds lo hi exactBounds.1 exactBounds.2⟩
    · rw [if_neg xb] at actual exactBounds
      by_cases ya : 0 ≤ value y.lo
      · rw [if_pos ya] at actual exactBounds
        obtain ⟨norm, lo, hi⟩ := ends_success x.lo y.hi x.hi y.hi out xn.1 yn.2 xn.2 yn.2 actual
        exact ⟨norm, preserve_bounds lo hi exactBounds.1 exactBounds.2⟩
      · rw [if_neg ya] at actual exactBounds
        by_cases yb : value y.hi ≤ 0
        · rw [if_pos yb] at actual exactBounds
          obtain ⟨norm, lo, hi⟩ := ends_success x.hi y.lo x.lo y.lo out xn.2 yn.1 xn.1 yn.1 actual
          exact ⟨norm, preserve_bounds lo hi exactBounds.1 exactBounds.2⟩
        · rw [if_neg yb] at actual exactBounds
          obtain ⟨norm, lo, hi⟩ := both_cross_success x.lo x.hi y.lo y.hi out xn.1 xn.2 yn.1 yn.2 actual
          exact ⟨norm, preserve_bounds lo hi exactBounds.1 exactBounds.2⟩

/-- info: 'NavierStokes3DyadicProductCapture.multiply_enclosure_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiply_enclosure_outward

end NavierStokes3DyadicProductCapture
