import Max.Arithmetic.FourLogProducer
import Max.Arithmetic.MaxArithClosureRefinement

/-! Acceptance of the Charon/Aeneas four-log verifier over exact integers. -/

namespace Max.Arithmetic.FourLogDescentRefinement

open Aeneas Aeneas.Std Result MaxArithClosureSource
open FourLogMinors FourLogReduction
open FourLogProjection FourLogDescent MaxArithClosureRefinement CubeProjectionAndThreeLogSchedule

set_option autoImplicit false

def vector (z : Array I128 4#usize) : Vector4 :=
  fun i => (z.val[i.val]?.getD 0#i128).val

def caps (h : Array U128 4#usize) : Fin 4 → ℕ :=
  fun i => (h.val[i.val]?.getD 0#u128).val

private lemma index {α : Type} [Inhabited α] (z : Array α 4#usize)
    (i : Usize) (hi : i.val < 4) :
    Array.index_usize z i = ok (z.val[i.val]?.getD default) := by
  have hlen : i.val < z.val.length := by simpa [Array.length_eq] using hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

-- In a successful trace each checked computation must have produced a value.
private lemma some_step {α β : Type} {op : Result (Option α)} {k : Option α → Result β} {y : β}
    (h : (op >>= k) = ok y) (hn : k none ≠ ok y) :
    ∃ x, op = ok (some x) ∧ k (some x) = ok y := by
  cases op with
  | ok o =>
    cases o with
    | none => exact (hn h).elim
    | some x => exact ⟨x, rfl, h⟩
  | fail _ => cases h
  | div => cases h

private lemma signed (n : ℤ) {z : I128}
    (h : Option.ofResult (IScalar.tryMk .I128 n) = some z) : z.val = n := by
  have spec := IScalar.tryMk_eq .I128 n
  cases he : IScalar.tryMk .I128 n <;> rw [he] at h spec <;> cases h
  exact spec.1

private lemma magnitude (x : I128) :
    ∃ u, diophantine_reduce.abs_i128_u128 x = ok u ∧ u.val = x.val.natAbs := by
  obtain ⟨u, hu, hv⟩ := diophantine_abs_i128_u128_spec x
  exact ⟨u, hu, Int.ofNat.inj (hv.trans (Int.natCast_natAbs _).symm)⟩

private lemma pair_sound {x u y v z : I128} (h : four_log.pair x u y v = ok (some z)) :
    z.val = x.val * u.val + y.val * v.val := by
  unfold four_log.pair at h
  obtain ⟨a, ha, h⟩ := some_step h (by simp)
  obtain ⟨b, hb, h⟩ := some_step h (by simp)
  have h₁ := signed (x.val * u.val) (z := a) (Result.ok.inj ha)
  have h₂ := signed (y.val * v.val) (z := b) (Result.ok.inj hb)
  rw [← h₁, ← h₂]
  exact signed _ (Result.ok.inj h)

private lemma height_pair_sound {x y : I128} {j k z : U128}
    (h : four_log.height_pair x j y k = ok (some z)) :
    z.val = x.val.natAbs * j.val + y.val.natAbs * k.val := by
  obtain ⟨u, hu, hv⟩ := magnitude x
  obtain ⟨v, hw, ht⟩ := magnitude y
  simp only [four_log.height_pair, hu, hw, bind_tc_ok] at h
  obtain ⟨a, ha, h⟩ := some_step h (by simp)
  obtain ⟨b, hb, h⟩ := some_step h (by simp)
  rw [← hv, ← ht, ← u128_checked_mul_some (x := u) (y := j) (z := a) (Result.ok.inj ha),
    ← u128_checked_mul_some (x := v) (y := k) (z := b) (Result.ok.inj hb)]
  exact u128_checked_add_some (Result.ok.inj h)

private lemma dot_sound {a b : Array I128 4#usize} {z : I128}
    (h : four_log.dot a b = ok (some z)) : z.val = dot (vector a) (vector b) := by
  simp only [four_log.dot, index _ 0#usize (by decide), index _ 1#usize (by decide),
    index _ 2#usize (by decide), index _ 3#usize (by decide), bind_tc_ok] at h
  obtain ⟨lo, hlo, h⟩ := some_step h (by simp)
  obtain ⟨hi, hhi, h⟩ := some_step h (by simp)
  rw [signed (lo.val + hi.val) (z := z) (Result.ok.inj h), pair_sound hlo, pair_sound hhi]
  rfl

private lemma height_sound {a : Array I128 4#usize} {b : Array U128 4#usize} {z : U128}
    (h : four_log.height a b = ok (some z)) : z.val = cost (caps b) (vector a) := by
  simp only [four_log.height, index _ 0#usize (by decide), index _ 1#usize (by decide),
    index _ 2#usize (by decide), index _ 3#usize (by decide), bind_tc_ok] at h
  obtain ⟨lo, hlo, h⟩ := some_step h (by simp)
  obtain ⟨hi, hhi, h⟩ := some_step h (by simp)
  rw [u128_checked_add_some (x := lo) (y := hi) (z := z) (Result.ok.inj h),
    height_pair_sound hlo, height_pair_sound hhi]
  rfl

private lemma guard_passed {α : Type} {p : Prop} [Decidable p] {bad next y : α}
    (h : (if p then bad else next) = y) (hne : bad ≠ y) : ¬p ∧ next = y := by
  split at h
  · exact (hne h).elim
  · exact ⟨by assumption, h⟩

private lemma reconstruction_sound {w : four_log.FourLogTerms} {c : Array I128 4#usize}
    (h : four_log.reconstructs w c = ok (some true)) :
    vector c = combine (vector w.u) (vector w.v) w.x.val w.y.val := by
  simp only [four_log.reconstructs, index _ 0#usize (by decide), index _ 1#usize (by decide),
    index _ 2#usize (by decide), index _ 3#usize (by decide), bind_tc_ok, bne_iff_ne] at h
  obtain ⟨c₀, h₀, h⟩ := some_step h (by simp)
  obtain ⟨e₀, h⟩ := guard_passed h (by simp)
  obtain ⟨c₁, h₁, h⟩ := some_step h (by simp)
  obtain ⟨e₁, h⟩ := guard_passed h (by simp)
  obtain ⟨c₂, h₂, h⟩ := some_step h (by simp)
  obtain ⟨e₂, h⟩ := guard_passed h (by simp)
  obtain ⟨c₃, h₃, h⟩ := some_step h (by simp)
  simp only [ne_eq, not_not] at e₀ e₁ e₂
  simp only [Result.ok.injEq, Option.some.injEq, decide_eq_true_eq] at h
  subst c₀ c₁ c₂ c₃
  funext i
  fin_cases i
  · exact pair_sound h₀
  · exact pair_sound h₁
  · exact pair_sound h₂
  · exact pair_sound h₃

/-- The input identities and exact arithmetic behind the sealed Rust result. -/
structure Identity (c : Array I128 4#usize) (w : four_log.FourLogTerms)
    (budget : four_log.FourLogBudget) (out : four_log.VerifiedFourLogIdentity) : Prop where
  relation : out.relation = c
  terms : out.terms = w
  limits : out.budget = budget
  reconstruct : vector c = combine (vector w.u) (vector w.v) w.x.val w.y.val
  x_pos : 0 < w.x.val.natAbs
  y_pos : 0 < w.y.val.natAbs
  x_le : w.x.val.natAbs ≤ budget.max_exponent.val
  y_le : w.y.val.natAbs ≤ budget.max_exponent.val
  primitive : Nat.Coprime w.x.val.natAbs w.y.val.natAbs
  first : out.u_height.val = cost (caps budget.base_heights) (vector w.u)
  second : out.v_height.val = cost (caps budget.base_heights) (vector w.v)
  product : out.u_height.val * out.v_height.val ≤ budget.max_height_product.val

private theorem check_sound {c : Array I128 4#usize} {w : four_log.FourLogTerms}
    {budget : four_log.FourLogBudget} {out : four_log.VerifiedFourLogIdentity}
    {e : four_log.Evidence}
    (h : four_log.check c w budget e = ok (CertVerdict.Accept out)) :
    Identity c w budget out ∧ four_log.check_rank w e = ok (some true) := by
  obtain ⟨x, hx, hxv⟩ := magnitude w.x
  obtain ⟨y, hy, hyv⟩ := magnitude w.y
  obtain ⟨g, hg, hgv⟩ := gcd_u128_spec x y
  simp only [four_log.check, hx, hy, hg, bind_tc_ok, bne_iff_ne] at h
  obtain ⟨hx₀, h⟩ := guard_passed h (by simp)
  obtain ⟨hy₀, h⟩ := guard_passed h (by simp)
  obtain ⟨hxcap, h⟩ := guard_passed h (by simp)
  obtain ⟨hycap, h⟩ := guard_passed h (by simp)
  obtain ⟨hg₁, h⟩ := guard_passed h (by simp)
  obtain ⟨b, hb, h⟩ := some_step h (by simp)
  cases b with
  | false => cases h
  | true =>
    obtain ⟨valid, he, h⟩ := some_step h (by simp)
    cases valid with
    | false => cases h
    | true =>
      obtain ⟨hu, hhu, h⟩ := some_step h (by simp)
      obtain ⟨hv, hhv, h⟩ := some_step h (by simp)
      obtain ⟨product, hprod, h⟩ := some_step h (by simp)
      obtain ⟨hcap, h⟩ := guard_passed h (by simp)
      simp only [Result.ok.injEq, CertVerdict.Accept.injEq] at h
      subst out
      simp only [ne_eq, not_not] at hg₁
      subst g
      refine ⟨⟨rfl, rfl, rfl, reconstruction_sound hb,
        ?_, ?_, ?_, ?_, ?_, height_sound hhu, height_sound hhv, ?_⟩, he⟩
      · rw [← hxv]
        exact Nat.pos_of_ne_zero (fun he => hx₀ (UScalar.eq_of_val_eq he))
      · rw [← hyv]
        exact Nat.pos_of_ne_zero (fun he => hy₀ (UScalar.eq_of_val_eq he))
      · rw [← hxv]
        exact le_of_not_gt hxcap
      · rw [← hyv]
        exact le_of_not_gt hycap
      · rw [← hxv, ← hyv]
        exact hgv.symm
      · change hu.val * hv.val ≤ _
        rw [← u128_checked_mul_some (x := hu) (y := hv) (z := product) (Result.ok.inj hprod)]
        exact le_of_not_gt hcap

/-- Applying the checked descent to actual bases requires their height caps
at a common scale. No factor from raising the original relation is needed. -/
theorem Identity.transfer {c : Array I128 4#usize} {w : four_log.FourLogTerms}
    {budget : four_log.FourLogBudget} {out : four_log.VerifiedFourLogIdentity}
    (h : Identity c w budget out) (S : RealLogSpec) {g : Fin 4 → ℚ} (hg : ∀ i, g i ≠ 0)
    {scale : ℝ} (hs : 0 ≤ scale)
    (hc : ∀ i, scale * ratHeight S (g i) ≤ caps budget.base_heights i) :
    monomial g (vector c) = monomial g (vector w.u) ^ w.x.val * monomial g (vector w.v) ^ w.y.val ∧
    (scale * ratHeight S (monomial g (vector w.u))) *
      (scale * ratHeight S (monomial g (vector w.v))) ≤ budget.max_height_product.val := by
  refine ⟨by rw [h.reconstruct, power_identity hg], ?_⟩
  have hu := height_le S hg hs hc (vector w.u)
  have hv := height_le S hg hs hc (vector w.v)
  rw [← h.first] at hu
  rw [← h.second] at hv
  refine (mul_le_mul hu hv (mul_nonneg hs (ratHeight_nonneg S _)) (by positivity)).trans ?_
  exact_mod_cast h.product

private lemma minor_sound {w : four_log.FourLogTerms} {i j : Usize} {d : U128}
    (h : four_log.minor w i j = ok (some d)) (hi : i.val < 4) (hj : j.val < 4) :
    d.val = (minor (vector w.u) (vector w.v) ⟨i.val, hi⟩ ⟨j.val, hj⟩).natAbs := by
  simp only [four_log.minor, index _ i hi, index _ j hj, bind_tc_ok] at h
  obtain ⟨a, ha, h⟩ := some_step h (by simp)
  obtain ⟨b, hb, h⟩ := some_step h (by simp)
  obtain ⟨z, hz, h⟩ := some_step h (by simp)
  obtain ⟨t, ht, hv⟩ := magnitude z
  simp only [ht, bind_tc_ok, Result.ok.injEq, Option.some.injEq] at h
  subst d
  rw [hv, signed (a.val - b.val) (z := z) (Result.ok.inj hz),
    signed _ (z := a) (Result.ok.inj ha), signed _ (z := b) (Result.ok.inj hb)]
  rfl

private lemma primitive_minors_sound {w : four_log.FourLogTerms}
    (h : four_log.primitive_minors w = ok (some true)) :
    content (vector w.u) (vector w.v) = 1 := by
  unfold four_log.primitive_minors at h
  obtain ⟨d01, h01, h⟩ := some_step h (by simp)
  obtain ⟨d02, h02, h⟩ := some_step h (by simp)
  obtain ⟨d03, h03, h⟩ := some_step h (by simp)
  obtain ⟨d12, h12, h⟩ := some_step h (by simp)
  obtain ⟨d13, h13, h⟩ := some_step h (by simp)
  obtain ⟨d23, h23, h⟩ := some_step h (by simp)
  obtain ⟨a, ha, ea⟩ := gcd_u128_spec d01 d02
  obtain ⟨b, hb, eb⟩ := gcd_u128_spec a d03
  obtain ⟨c, hc, ec⟩ := gcd_u128_spec d12 d13
  obtain ⟨d, hd, ed⟩ := gcd_u128_spec c d23
  obtain ⟨g, hg, eg⟩ := gcd_u128_spec b d
  simp only [ha, hb, hc, hd, hg, bind_tc_ok, Result.ok.injEq, Option.some.injEq,
    decide_eq_true_eq] at h
  rw [h, eb, ed, ea, ec, minor_sound h01 (by decide) (by decide),
    minor_sound h02 (by decide) (by decide), minor_sound h03 (by decide) (by decide),
    minor_sound h12 (by decide) (by decide), minor_sound h13 (by decide) (by decide),
    minor_sound h23 (by decide) (by decide)] at eg
  exact eg.symm

private lemma dual_sound {w : four_log.FourLogTerms} {a b : Array I128 4#usize}
    (h : four_log.left_inverse w a b = ok (some true)) :
    FourLogDescent.LeftInverse (vector w.u) (vector w.v) (vector a) (vector b) := by
  unfold four_log.left_inverse at h
  obtain ⟨uu, huu, h⟩ := some_step h (by simp)
  obtain ⟨uv, huv, h⟩ := some_step h (by simp)
  obtain ⟨vu, hvu, h⟩ := some_step h (by simp)
  obtain ⟨vv, hvv, h⟩ := some_step h (by simp)
  split_ifs at h <;> simp at h
  subst uu uv vu vv
  exact ⟨(dot_sound huu).symm, (dot_sound huv).symm, (dot_sound hvu).symm, (dot_sound hvv).symm⟩

/-- The chosen pivot witnesses rank, with no assumption on the index of the span. -/
theorem verify_four_log_identity_sound {c : Array I128 4#usize} {w : four_log.FourLogTerms}
    {budget : four_log.FourLogBudget} {out : four_log.VerifiedFourLogIdentity} {i j : Usize}
    (h : four_log.verify_four_log_identity c w budget i j =
      ok (CertVerdict.Accept out)) :
    Identity c w budget out ∧ i.val < j.val ∧ ∃ (hi : i.val < 4) (hj : j.val < 4),
      minor (vector w.u) (vector w.v) ⟨i.val, hi⟩ ⟨j.val, hj⟩ ≠ 0 := by
  unfold four_log.verify_four_log_identity at h
  obtain ⟨id, hr⟩ := check_sound h
  simp only [four_log.check_rank] at hr
  obtain ⟨hij, hr⟩ := guard_passed hr (by simp)
  obtain ⟨hj, hr⟩ := guard_passed hr (by simp)
  obtain ⟨d, hd, hr⟩ := some_step hr (by simp)
  have hlt : i.val < j.val := lt_of_not_ge hij
  have hj' : j.val < 4 := lt_of_not_ge hj
  have hi := hlt.trans hj'
  refine ⟨id, hlt, hi, hj', ?_⟩
  simp only [Result.ok.injEq, Option.some.injEq, bne_iff_ne] at hr
  intro hz
  apply hr
  apply UScalar.eq_of_val_eq
  rw [minor_sound hd hi hj', hz]
  rfl

/-- The same saturation guarantee is available from either certificate. -/
structure Plane (c : Array I128 4#usize) (w : four_log.FourLogTerms)
    (budget : four_log.FourLogBudget) (p : four_log.VerifiedFourLogPlane) : Prop
    extends Identity c w budget p.identity where
  inverse : ∃ a b, FourLogDescent.LeftInverse (vector w.u) (vector w.v) a b

theorem verify_four_log_plane_sound {c : Array I128 4#usize} {w : four_log.FourLogTerms}
    {budget : four_log.FourLogBudget} {out : four_log.VerifiedFourLogPlane}
    (h : four_log.verify_four_log_plane c w budget = ok (CertVerdict.Accept out)) :
    Plane c w budget out := by
  unfold four_log.verify_four_log_plane at h
  cases hc : four_log.check c w budget .Minors with
  | ok v =>
    cases v <;> simp [hc] at h
    subst out
    obtain ⟨id, hr⟩ := check_sound hc
    exact ⟨id, content_eq_one_iff.mp (primitive_minors_sound hr)⟩
  | fail _ | div => simp [hc] at h

def terms (w : four_log.FourLogWitness) : four_log.FourLogTerms := ⟨w.u, w.v, w.x, w.y⟩

structure Accepted (c : Array I128 4#usize) (w : four_log.FourLogWitness)
    (budget : four_log.FourLogBudget) (out : four_log.VerifiedFourLogDescent) : Prop
    extends Identity c (terms w) budget out.plane.identity where
  witness : out.witness = w
  inverse : FourLogDescent.LeftInverse (vector w.u) (vector w.v) (vector w.dual_u) (vector w.dual_v)

theorem verify_four_log_descent_sound {c : Array I128 4#usize} {w : four_log.FourLogWitness}
    {budget : four_log.FourLogBudget} {out : four_log.VerifiedFourLogDescent}
    (h : four_log.verify_four_log_descent c w budget = ok (CertVerdict.Accept out)) :
    Accepted c w budget out := by
  unfold four_log.verify_four_log_descent at h
  cases hc : four_log.check c (terms w) budget (.Dual w.dual_u w.dual_v) with
  | ok v =>
    cases v <;> simp [terms] at hc <;> simp [hc] at h
    subst out
    obtain ⟨id, hr⟩ := check_sound hc
    exact ⟨id, rfl, dual_sound hr⟩
  | fail _ | div => simp [terms] at hc; simp [hc] at h

theorem Accepted.plane {c : Array I128 4#usize} {w : four_log.FourLogWitness}
    {budget : four_log.FourLogBudget} {out : four_log.VerifiedFourLogDescent}
    (h : Accepted c w budget out) : Plane c (terms w) budget out.plane :=
  ⟨h.toIdentity, _, _, h.inverse⟩

theorem Accepted.transfer {c : Array I128 4#usize} {w : four_log.FourLogWitness}
    {budget : four_log.FourLogBudget} {out : four_log.VerifiedFourLogDescent}
    (h : Accepted c w budget out) (S : RealLogSpec) {g : Fin 4 → ℚ} (hg : ∀ i, g i ≠ 0)
    {scale : ℝ} (hs : 0 ≤ scale)
    (hc : ∀ i, scale * ratHeight S (g i) ≤ caps budget.base_heights i) :
    monomial g (vector c) = monomial g (vector w.u) ^ w.x.val * monomial g (vector w.v) ^ w.y.val ∧
    (scale * ratHeight S (monomial g (vector w.u))) *
      (scale * ratHeight S (monomial g (vector w.v))) ≤ budget.max_height_product.val := by
  exact h.toIdentity.transfer S hg hs hc

private lemma neighbor_sound {w : four_log.FourLogTerms} {hs : Array U128 4#usize}
    {sign : I128} {z : U128} (h : four_log.neighbor w hs sign = ok (some z)) :
    z.val = cost (caps hs) (combine (vector w.u) (vector w.v) 1 sign.val) := by
  simp only [four_log.neighbor, index _ 0#usize (by decide), index _ 1#usize (by decide),
    index _ 2#usize (by decide), index _ 3#usize (by decide), bind_tc_ok] at h
  obtain ⟨a, ha, h⟩ := some_step h (by simp)
  obtain ⟨b, hb, h⟩ := some_step h (by simp)
  obtain ⟨c, hc, h⟩ := some_step h (by simp)
  obtain ⟨d, hd, h⟩ := some_step h (by simp)
  rw [height_sound h]
  congr 1
  funext i
  fin_cases i
  · exact pair_sound ha
  · exact pair_sound hb
  · exact pair_sound hc
  · exact pair_sound hd

/-- The Rust parameter is sealed. Its logical counterpart needs evidence from
one of the two plane verifiers before the cached costs can be used. -/
theorem verify_four_log_reduction_sound {c : Array I128 4#usize} {w : four_log.FourLogTerms}
    {budget : four_log.FourLogBudget} {p : four_log.VerifiedFourLogPlane}
    {out : four_log.ReducedFourLogPlane} (hp : Plane c w budget p)
    (h : four_log.verify_four_log_reduction p = ok (CertVerdict.Accept out)) :
    out.plane = p ∧ (∀ i, 0 < caps budget.base_heights i) ∧
      Reduced (caps budget.base_heights) (vector w.u) (vector w.v) ∧
      max w.x.val.natAbs w.y.val.natAbs ≤ supNorm (vector c) := by
  simp only [four_log.verify_four_log_reduction, hp.terms, hp.limits,
    index _ 0#usize (by decide), index _ 1#usize (by decide), index _ 2#usize (by decide),
    index _ 3#usize (by decide), bind_tc_ok] at h
  obtain ⟨h₀, h⟩ := guard_passed h (by simp)
  obtain ⟨h₁, h⟩ := guard_passed h (by simp)
  obtain ⟨h₂, h⟩ := guard_passed h (by simp)
  obtain ⟨h₃, h⟩ := guard_passed h (by simp)
  obtain ⟨hord, h⟩ := guard_passed h (by simp)
  obtain ⟨u, hu, h⟩ := some_step h (by simp)
  obtain ⟨v, hv, h⟩ := some_step h (by simp)
  obtain ⟨hplus, h⟩ := guard_passed h (by simp)
  obtain ⟨hminus, h⟩ := guard_passed h (by simp)
  simp only [Result.ok.injEq, CertVerdict.Accept.injEq] at h
  subst out
  have positive : ∀ i, 0 < caps budget.base_heights i := by
    intro i
    apply Nat.pos_of_ne_zero
    fin_cases i
    · exact fun he => h₀ (UScalar.eq_of_val_eq he)
    · exact fun he => h₁ (UScalar.eq_of_val_eq he)
    · exact fun he => h₂ (UScalar.eq_of_val_eq he)
    · exact fun he => h₃ (UScalar.eq_of_val_eq he)
  have hr : Reduced (caps budget.base_heights) (vector w.u) (vector w.v) := by
    have hpos : combine (vector w.u) (vector w.v) 1 (1#i128).val = vector w.u + vector w.v := by
      funext i
      simp [combine]
    have hneg : combine (vector w.u) (vector w.v) 1 ((-1)#i128).val = vector w.u - vector w.v := by
      funext i
      simp [combine, sub_eq_add_neg]
    constructor
    · rw [← hp.first, ← hp.second]
      exact le_of_not_gt hord
    · rw [← hpos, ← neighbor_sound hu, ← hp.second]
      exact le_of_not_gt hplus
    · rw [← hneg, ← neighbor_sound hv, ← hp.second]
      exact le_of_not_gt hminus
  refine ⟨rfl, positive, hr, ?_⟩
  obtain ⟨a, b, hinv⟩ := hp.inverse
  have hne : vector w.u ≠ 0 := by
    intro hz
    have := hinv.au
    simp [hz, dot] at this
  rw [hp.reconstruct]
  exact hr.coefficient_le_supNorm positive hne _ _

/-- An accepted identity already bounds the weighted area by the word-sized budget.
This says nothing about intermediate signed products in a minor computation. -/
theorem Identity.area_le_budget {c : Array I128 4#usize} {w : four_log.FourLogTerms}
    {budget : four_log.FourLogBudget} {out : four_log.VerifiedFourLogIdentity}
    (h : Identity c w budget out) :
    FourLogGeometry.area (caps budget.base_heights) (vector w.u) (vector w.v) ≤
      budget.max_height_product.val := by
  apply FourLogGeometry.area_le_product.trans
  rw [← h.first, ← h.second]
  exact h.product

/-- After reduction the cached product is within a factor of two of an invariant
of the weighted plane. The crossed bound uses the actual reconstructed relation. -/
theorem verify_four_log_reduction_geometry {c : Array I128 4#usize} {w : four_log.FourLogTerms}
    {budget : four_log.FourLogBudget} {p : four_log.VerifiedFourLogPlane}
    {out : four_log.ReducedFourLogPlane} (hp : Plane c w budget p)
    (h : four_log.verify_four_log_reduction p = ok (CertVerdict.Accept out)) :
    let H := caps budget.base_heights
    let S := FourLogGeometry.area H (vector w.u) (vector w.v)
    let A := out.plane.identity.u_height.val
    let B := out.plane.identity.v_height.val
    S ≤ A * B ∧ A * B ≤ 2 * S ∧
      16 * (w.x.val.natAbs * A + w.y.val.natAbs * B) * S ≤
        25 * A * B * cost H (vector c) := by
  obtain ⟨he, _, hr, _⟩ := verify_four_log_reduction_sound hp h
  dsimp only
  rw [he, hp.first, hp.second, hp.reconstruct]
  exact ⟨FourLogGeometry.area_le_product, FourLogGeometry.product_le_twice_area hr,
    FourLogGeometry.crossed_bound hr _ _⟩

/-- Interpret Rust words as exact producer inputs before changing the basis. -/
def exactTerms (w : four_log.FourLogTerms) : FourLogProducer.Terms :=
  ⟨vector w.u, vector w.v, w.x.val, w.y.val⟩

/-- Either Rust plane certificate gives an exact reduction in at most 66 swaps.
The new coordinates may be axial. Recheck word sizes and the exponent cap
before replaying them through the two-log verifier. -/
theorem Plane.reduce {c : Array I128 4#usize} {w : four_log.FourLogTerms}
    {budget : four_log.FourLogBudget} {p : four_log.VerifiedFourLogPlane}
    (hp : Plane c w budget p) (positive : ∀ i, 0 < caps budget.base_heights i) :
    let H := caps budget.base_heights
    let result := FourLogProducer.reduce H (exactTerms w)
    let t := result.terms
    result.swaps ≤ 66 ∧ Reduced H t.u t.v ∧ content t.u t.v = 1 ∧
      t.relation = vector c ∧ Int.gcd t.x t.y = 1 ∧
      max t.x.natAbs t.y.natAbs ≤ supNorm (vector c) ∧
      t.product H ≤ budget.max_height_product.val := by
  let H := caps budget.base_heights
  let s := exactTerms w
  have eq : s.relation = vector c := hp.reconstruct.symm
  have cap : s.product H ≤ budget.max_height_product.val := by
    change cost _ (vector w.u) * cost _ (vector w.v) ≤ _
    rw [← hp.first, ← hp.second]
    exact hp.product
  obtain ⟨hs, hr, hg, he⟩ := FourLogProducer.reduce_saturated H s
    (content_eq_one_iff.mpr hp.inverse) positive
  rw [eq] at he
  refine ⟨FourLogProducer.swaps_le_of_product (bits := 64) (by decide)
    (cap.trans_lt budget.max_height_product.hBounds), (FourLogProducer.reduce_spec H s).2,
    hs, hr.trans eq, hg.trans hp.primitive, he, (FourLogProducer.product_iff H s _).mpr ?_⟩
  refine ⟨1, 0, 0, 1, by decide, ?_⟩
  rw [show combine s.u s.v 1 0 = s.u by funext i; simp [combine],
      show combine s.u s.v 0 1 = s.v by funext i; simp [combine]]
  exact cap

/-- An accepted reduction is fixed by the producer. Its cached product is
bounded sharply by the largest absolute weighted minor. -/
theorem verify_four_log_reduction_fixed {c : Array I128 4#usize} {w : four_log.FourLogTerms}
    {budget : four_log.FourLogBudget} {p : four_log.VerifiedFourLogPlane}
    {out : four_log.ReducedFourLogPlane} (hp : Plane c w budget p)
    (h : four_log.verify_four_log_reduction p = ok (CertVerdict.Accept out))
    {D : ℕ} (bound : ∀ i j, (FourLogGeometry.weightedMinor (caps budget.base_heights)
        (vector w.u) (vector w.v) i j).natAbs ≤ D) :
    FourLogProducer.reduce (caps budget.base_heights) (exactTerms w) = ⟨exactTerms w, 0⟩ ∧
      out.plane.identity.u_height.val * out.plane.identity.v_height.val ≤ 9 * D := by
  obtain ⟨he, _, red, _⟩ := verify_four_log_reduction_sound hp h
  rw [he, hp.first, hp.second]
  exact ⟨FourLogProducer.reduce_fixed red, FourLogExtremal.product_le_nine_mul red bound⟩

end Max.Arithmetic.FourLogDescentRefinement
