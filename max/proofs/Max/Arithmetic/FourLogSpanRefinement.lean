import Max.Arithmetic.FourLogSaturation
import Max.Arithmetic.FourLogSpanWords

/-!. Total replay of the rational span check on a four-log plane. -/

namespace Max.Arithmetic.FourLogSpanRefinement

open Aeneas Aeneas.Std Result ControlFlow WP MaxArithClosureSource
open CertVerdict FourLogMinors FourLogDescent FourLogSaturation
open FourLogDescentRefinement MaxArithClosureRefinement FourLogSpanWords

set_option autoImplicit false

variable (p q : Array I128 4#usize) (i j : Usize)

/-- A nonzero minor of the raw directions, at the supplied ordered indices. -/
def Pivot : Prop :=
  i.val < j.val ∧ ∃ (hi : i.val < 4) (hj : j.val < 4),
    minor (vector p) (vector q) ⟨i.val, hi⟩ ⟨j.val, hj⟩ ≠ 0

/-- The span verifier consumes the two columns stored in the plane. -/
def Valid (plane : four_log.VerifiedFourLogPlane) (p q : Array I128 4#usize) (i j : Usize) : Prop :=
  Pivot p q i j ∧ InPlane (vector p) (vector q) (vector plane.identity.terms.u) ∧
    InPlane (vector p) (vector q) (vector plane.identity.terms.v)

private def row (r s k : Fin 4) (z : Array I128 4#usize) : Prop :=
  minor (vector p) (vector q) r s * vector z k +
    minor (vector p) (vector q) s k * vector z r +
    minor (vector p) (vector q) k r * vector z s = 0

private instance (r s k : Fin 4) (z : Array I128 4#usize) : Decidable (row p q r s k z) := by
  unfold row
  infer_instance

variable (a : wide_uint.S384) (u v : Array I128 4#usize)
    (hi : i.val < 4) (hj : j.val < 4)
    (he : s384Val a = minor (vector p) (vector q) ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (ha : |s384Val a| ≤ 2 ^ 255)

include he ha in
private theorem step (k : Usize) (hk : k.val < 4) :
    ∃ c, four_log_span.contains_basis_loop.body p q i j a u v k = ok c ∧
      let test := row p q ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
      match c with
      | cont n => n.val = k.val + 1 ∧ test u ∧ test v
      | done o => o = some false ∧ ¬ (test u ∧ test v) := by
  have hfit : k.val + (1#usize).val ≤ Usize.max :=
    (Nat.succ_le_of_lt hk).trans (by scalar_tac)
  obtain ⟨n, hn, hnv⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) hfit)
  have hlt : k < 4#usize := hk
  simp only [four_log_span.contains_basis_loop.body, if_pos hlt, bne_iff_ne, hn, bind_tc_ok]
  by_cases hki : k = i
  · subst k
    refine ⟨cont n, by simp, hnv, ?_, ?_⟩ <;> unfold row minor <;> ring
  by_cases hkj : k = j
  · subst k
    refine ⟨cont n, by simp [hki], hnv, ?_, ?_⟩ <;> unfold row minor <;> ring
  obtain ⟨b, hb, eb, mb⟩ := minor_spec p q j k hj hk
  obtain ⟨c, hc, ec, mc⟩ := minor_spec p q k i hk hi
  have check (z : Array I128 4#usize) :
      four_log_span.vanishes a b c (z.val[k.val]?.getD 0#i128) (z.val[i.val]?.getD 0#i128)
        (z.val[j.val]?.getD 0#i128) =
        ok (some (decide (row p q ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ z))) := by
    rw [vanishes_spec a b c _ _ _ ha mb mc, he, eb, ec]
    rfl
  simp only [if_pos hki, if_pos hkj, hb, hc, bind_tc_ok, index _ k hk, index _ i hi,
    index _ j hj, check u, check v]
  let test := row p q ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
  by_cases h₁ : test u
  · by_cases h₂ : test v
    · exact ⟨cont n, by simp [test] at h₁ h₂; simp [h₁, h₂], hnv, h₁, h₂⟩
    · refine ⟨done (some false), ?_, rfl, fun h => h₂ h.2⟩
      unfold test at h₁ h₂
      simp [h₁, h₂]
  · refine ⟨done (some false), ?_, rfl, fun h => h₁ h.1⟩
    unfold test at h₁
    simp [h₁]

include he ha in
private theorem loop_spec (k : Usize) :
    ∃ b : Bool, four_log_span.contains_basis_loop p q i j a u v k = ok (some b) ∧
      (b = true ↔ ∀ l : Fin 4, k.val ≤ l.val →
        row p q ⟨i.val, hi⟩ ⟨j.val, hj⟩ l u ∧ row p q ⟨i.val, hi⟩ ⟨j.val, hj⟩ l v) := by
  by_cases hk : k.val < 4
  case neg =>
    refine ⟨true, ?_, iff_of_true rfl (fun l hl => False.elim (hk (hl.trans_lt l.isLt)))⟩
    change loop _ k = _
    rw [loop.eq_1]
    have hlt : ¬ k < 4#usize := hk
    simp only [four_log_span.contains_basis_loop.body, if_neg hlt]
  obtain ⟨c, hc, hs⟩ := step p q i j a u v hi hj he ha k hk
  cases c with
  | done o =>
    obtain ⟨rfl, h⟩ := hs
    refine ⟨false, ?_, iff_of_false (by decide) (fun H => h (H ⟨k.val, hk⟩ le_rfl))⟩
    change loop _ k = _
    rw [loop.eq_1]
    simp only [hc]
  | cont n =>
    obtain ⟨hn, h⟩ := hs
    obtain ⟨b, hb, hh⟩ := loop_spec n
    refine ⟨b, ?_, hh.trans ?_⟩
    · change loop _ k = _
      rw [loop.eq_1]
      simp only [hc]
      exact hb
    constructor
    · intro H l hl
      rcases hl.eq_or_lt with eq | lt
      · rwa [show l = ⟨k.val, hk⟩ from Fin.ext eq.symm]
      exact H l (by omega)
    · exact fun H l hl => H l (by omega)
termination_by 4 - k.val
decreasing_by omega

include he ha in
private theorem contains_spec (hne : s384Val a ≠ 0) :
    ∃ b : Bool, four_log_span.contains_basis p q i j a u v = ok (some b) ∧
      (b = true ↔ InPlane (vector p) (vector q) (vector u) ∧
        InPlane (vector p) (vector q) (vector v)) := by
  obtain ⟨b, hb, ht⟩ := loop_spec p q i j a u v hi hj he ha 0#usize
  rw [he] at hne
  refine ⟨b, hb, ht.trans ?_⟩
  rw [inPlane_iff hne, inPlane_iff hne]
  exact ⟨fun h => ⟨fun k => (h k (Nat.zero_le _)).1, fun k => (h k (Nat.zero_le _)).2⟩,
    fun h k _ => ⟨h.1 k, h.2 k⟩⟩

/-- Classification for arbitrary inputs to the extracted function. In particular
the signed 384-bit paths cannot produce an overflow or a failed computation. -/
theorem verify_four_log_span_spec (plane : four_log.VerifiedFourLogPlane)
    (p q : Array I128 4#usize) (i j : Usize) :
    (Valid plane p q i j ∧ four_log_span.verify_four_log_span plane p q i j =
      ok (Accept ⟨plane, p, q⟩)) ∨
    (¬ Valid plane p q i j ∧ four_log_span.verify_four_log_span plane p q i j = ok Reject) := by
  unfold four_log_span.verify_four_log_span
  by_cases hij : i ≥ j
  · exact .inr ⟨fun h => (not_lt.mpr hij) h.1.1, if_pos hij⟩
  rw [if_neg hij]
  by_cases hj' : j ≥ 4#usize
  · refine .inr ⟨?_, if_pos hj'⟩
    rintro ⟨⟨_, _, hj, _⟩, _⟩
    exact (not_lt.mpr hj') hj
  rw [if_neg hj']
  have hlt : i.val < j.val := lt_of_not_ge hij
  have hj : j.val < 4 := lt_of_not_ge hj'
  have hi := hlt.trans hj
  obtain ⟨a, ha, he, hb⟩ := minor_spec p q i j hi hj
  simp only [ha, bind_tc_ok, wide_uint.S384.impl.mag, is_zero_spec]
  by_cases hz : s384Val a = 0
  · refine .inr ⟨?_, by simp [hz]⟩
    rintro ⟨⟨_, _, _, hne⟩, _⟩
    exact hne (he.symm.trans hz)
  have hp : Pivot p q i j := ⟨hlt, hi, hj, fun h => hz (he.trans h)⟩
  obtain ⟨b, run, hmem⟩ := contains_spec p q i j a plane.identity.terms.u plane.identity.terms.v
    hi hj he hb hz
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte,
    four_log.VerifiedFourLogPlane.impl.identity, four_log.VerifiedFourLogIdentity.impl.terms,
    bind_tc_ok, run]
  cases b with
  | true => exact .inl ⟨⟨hp, hmem.mp rfl⟩, rfl⟩
  | false => exact .inr ⟨fun h => Bool.false_ne_true (hmem.mpr h.2), rfl⟩

variable {p q i j} {plane : four_log.VerifiedFourLogPlane}
    {out : four_log_span.VerifiedFourLogSpan}

theorem verify_four_log_span_accept_iff :
    four_log_span.verify_four_log_span plane p q i j = ok (Accept out) ↔
      out.plane = plane ∧ out.first = p ∧ out.second = q ∧ Valid plane p q i j := by
  rcases verify_four_log_span_spec plane p q i j with ⟨hv, hr⟩ | ⟨hv, hr⟩
  · rw [hr]
    constructor
    · intro h
      cases h
      exact ⟨rfl, rfl, rfl, hv⟩
    · rintro ⟨rfl, rfl, rfl, _⟩
      rfl
  · simp [hr, hv]

theorem verify_four_log_span_reject_iff :
    four_log_span.verify_four_log_span plane p q i j = ok Reject ↔ ¬ Valid plane p q i j := by
  rcases verify_four_log_span_spec plane p q i j with ⟨hv, hr⟩ | ⟨hv, hr⟩ <;> simp [hr, hv]

theorem verify_four_log_span_ne_overflow :
    four_log_span.verify_four_log_span plane p q i j ≠ ok Overflow := by
  rcases verify_four_log_span_spec plane p q i j with ⟨_, hr⟩ | ⟨_, hr⟩ <;> simp [hr]

variable {c : Array I128 4#usize} {w : four_log.FourLogTerms} {budget : four_log.FourLogBudget}

/-- Either original verifier supplies the saturation premise. The new check
identifies the entire integer lattice of the raw rational plane. -/
theorem verify_four_log_span_iff (hp : Plane c w budget plane) :
    four_log_span.verify_four_log_span plane p q i j = ok (Accept out) ↔
      out.plane = plane ∧ out.first = p ∧ out.second = q ∧ Pivot p q i j ∧
        Spans (vector p) (vector q) (vector w.u) (vector w.v) := by
  rw [verify_four_log_span_accept_iff, Valid, hp.terms]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun pivot => ?_
  constructor
  · obtain ⟨_, hi, hj, hne⟩ := pivot
    exact fun h => spans_of_content ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, hne⟩ h.1 h.2
      (content_eq_one_iff.mpr hp.inverse)
  · intro spans
    exact ⟨(spans _).mpr ⟨1, 0, by funext k; simp [combine]⟩,
      (spans _).mpr ⟨0, 1, by funext k; simp [combine]⟩⟩

/-- The returned evidence retains the original plane, the exact inputs and
the original relation in the intended rational span. -/
theorem verify_four_log_span_sound (hp : Plane c w budget plane)
    (h : four_log_span.verify_four_log_span plane p q i j = ok (Accept out)) :
    out.plane = plane ∧ out.first = p ∧ out.second = q ∧ Plane c w budget out.plane ∧
      Pivot p q i j ∧ Spans (vector p) (vector q) (vector w.u) (vector w.v) ∧
      InPlane (vector p) (vector q) (vector c) := by
  obtain ⟨he, hf, hs, pivot, spans⟩ := (verify_four_log_span_iff hp).mp h
  exact ⟨he, hf, hs, he.symm ▸ hp, pivot, spans, (spans _).mpr ⟨_, _, hp.reconstruct⟩⟩

/-- At least one ordered pivot is available exactly in rank two. -/
theorem exists_pivot_iff : (∃ i j, Pivot p q i j) ↔ Independent (vector p) (vector q) := by
  constructor
  · rintro ⟨i, j, _, hi, hj, h⟩
    exact ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, h⟩
  rintro ⟨r, s, h⟩
  let word (l : Fin 4) := Usize.ofNat l.val (by have := l.isLt; scalar_tac)
  have val (l : Fin 4) : (word l).val = l.val := UScalar.ofNatCore_val_eq _
  have ordered (l m : Fin 4) (hlt : l < m) (hne : minor (vector p) (vector q) l m ≠ 0) :
      Pivot p q (word l) (word m) := by
    rw [Pivot, val, val]
    exact ⟨hlt, l.isLt, m.isLt, hne⟩
  rcases lt_trichotomy r s with hlt | rfl | hlt
  · exact ⟨_, _, ordered r s hlt h⟩
  · simp [minor] at h
  · refine ⟨_, _, ordered s r hlt ?_⟩
    rwa [minor, ← neg_sub, neg_ne_zero]

private theorem rank_of_span (hp : Plane c w budget plane)
    (hs : Spans (vector p) (vector q) (vector w.u) (vector w.v)) :
    Independent (vector p) (vector q) := by
  have hu := (hs (vector w.u)).mpr ⟨1, 0, by funext k; simp [combine]⟩
  have hv := (hs (vector w.v)).mpr ⟨0, 1, by funext k; simp [combine]⟩
  obtain ⟨n, a, b, hn, hu⟩ := hu
  obtain ⟨m, d, e, hm, hv⟩ := hv
  have h₁ : combine (vector w.u) (vector w.v) n 0 = combine (vector p) (vector q) a b := by
    funext k
    simpa [combine] using hu k
  have h₂ : combine (vector w.u) (vector w.v) 0 m = combine (vector p) (vector q) d e := by
    funext k
    simpa [combine] using hv k
  have he := content_combine (vector w.u) (vector w.v) n 0 0 m
  rw [h₁, h₂, content_combine, content_eq_one_iff.mpr hp.inverse] at he
  unfold Independent
  by_contra! hz
  have hc : content (vector p) (vector q) = 0 := by simp [content, hz]
  simp [hc, hn, hm] at he

/-- A bad pivot rejects one attempt. Ranging over pivots is complete without
any separate independence assumption on the raw input directions. -/
theorem exists_accept_iff (hp : Plane c w budget plane) :
    (∃ i j out, four_log_span.verify_four_log_span plane p q i j = ok (Accept out)) ↔
      Spans (vector p) (vector q) (vector w.u) (vector w.v) := by
  constructor
  · rintro ⟨_, _, _, h⟩
    exact ((verify_four_log_span_iff hp).mp h).2.2.2.2
  · intro hs
    obtain ⟨i, j, hij⟩ := exists_pivot_iff.mpr (rank_of_span hp hs)
    exact ⟨i, j, ⟨plane, p, q⟩, (verify_four_log_span_iff hp).mpr ⟨rfl, rfl, rfl, hij, hs⟩⟩

end Max.Arithmetic.FourLogSpanRefinement
