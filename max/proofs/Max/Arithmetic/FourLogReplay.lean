import Max.Arithmetic.FourLogDescentRefinement
import Max.Arithmetic.FourLogWordBounds

/-!. Sufficient arithmetic bounds for replay of the six-minor verifier. -/

namespace Max.Arithmetic.FourLogReplay

open Aeneas Aeneas.Std Result MaxArithClosureSource
open FourLogProjection FourLogDescent FourLogMinors FourLogProducer
open FourLogDescentRefinement MaxArithClosureRefinement FourLogWidth

set_option autoImplicit false

private lemma index {α : Type} [Inhabited α] (z : Array α 4#usize)
    (i : Usize) (hi : i.val < 4) :
    Array.index_usize z i = ok (z.val[i.val]?.getD default) := by
  have hlen : i.val < z.val.length := by simpa [Array.length_eq] using hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

private lemma signed {n : ℤ} (h : fits n) :
    ∃ z : I128, Option.ofResult (IScalar.tryMk .I128 n) = some z ∧ z.val = n := by
  have hs := IScalar.tryMk_eq .I128 n
  cases he : IScalar.tryMk .I128 n <;> rw [he] at hs
  · exact ⟨_, rfl, hs.1⟩
  · exact (hs h).elim
  · exact hs.elim

private lemma unsigned {n : ℕ} (h : n < 2 ^ 128) :
    ∃ z : U128, Option.ofResult (UScalar.tryMk .U128 n) = some z ∧ z.val = n := by
  have hs := UScalar.tryMk_eq .U128 n
  cases he : UScalar.tryMk .U128 n <;> rw [he] at hs
  · exact ⟨_, rfl, hs.1⟩
  · exact (hs h).elim
  · exact hs.elim

private lemma magnitude (x : I128) :
    ∃ u, diophantine_reduce.abs_i128_u128 x = ok u ∧ u.val = x.val.natAbs := by
  obtain ⟨u, hu, hv⟩ := diophantine_abs_i128_u128_spec x
  exact ⟨u, hu, Int.ofNat.inj (hv.trans (Int.natCast_natAbs _).symm)⟩

private lemma imul (x y : I128) (h : fits (x.val * y.val)) :
    ∃ z, I128.checked_mul x y = some z ∧ z.val = x.val * y.val := signed h

private lemma umul (x y : U128) (h : x.val * y.val < 2 ^ 128) :
    ∃ z, U128.checked_mul x y = some z ∧ z.val = x.val * y.val := unsigned h

private lemma uadd (x y : U128) (h : x.val + y.val < 2 ^ 128) :
    ∃ z, U128.checked_add x y = some z ∧ z.val = x.val + y.val := unsigned h

private lemma pair (x u y v c : I128) (hx : fits (x.val * u.val)) (hy : fits (y.val * v.val))
    (he : c.val = x.val * u.val + y.val * v.val) :
    four_log.pair x u y v = ok (some c) := by
  obtain ⟨a, ha, va⟩ := imul x u hx
  obtain ⟨b, hb, vb⟩ := imul y v hy
  rw [← va, ← vb] at he
  obtain ⟨d, hd, vd⟩ := signed (show fits (a.val + b.val) by rw [← he]; exact c.hBounds)
  have hs : I128.checked_add a b = some c := by
    rw [← IScalar.eq_of_val_eq (vd.trans he.symm)]
    exact hd
  simp [four_log.pair, lift, ha, hb, hs]

variable {w : four_log.FourLogTerms} {H : Fin 4 → ℕ}

private lemma reconstructs (c : Array I128 4#usize)
    (he : vector c = (exactTerms w).relation) (safe : Safe H (exactTerms w)) :
    four_log.reconstructs w c = ok (some true) := by
  have hp (i : Usize) (hi : i.val < 4) := pair w.x (w.u.val[i.val]?.getD default) w.y
    (w.v.val[i.val]?.getD default) (c.val[i.val]?.getD default)
    (safe.left ⟨i.val, hi⟩) (safe.right ⟨i.val, hi⟩) (congrFun he ⟨i.val, hi⟩)
  simp only [four_log.reconstructs, index _ 0#usize (by decide), index _ 1#usize (by decide),
    index _ 2#usize (by decide), index _ 3#usize (by decide), bind_tc_ok,
    hp 0#usize (by decide), hp 1#usize (by decide), hp 2#usize (by decide),
    hp 3#usize (by decide), bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  simp

private lemma height_pair (x : I128) (j : U128) (y : I128) (k : U128)
    (h : x.val.natAbs * j.val + y.val.natAbs * k.val < 2 ^ 128) :
    ∃ z, four_log.height_pair x j y k = ok (some z) ∧
      z.val = x.val.natAbs * j.val + y.val.natAbs * k.val := by
  obtain ⟨a, ha, va⟩ := magnitude x
  obtain ⟨b, hb, vb⟩ := magnitude y
  rw [← va, ← vb] at h ⊢
  obtain ⟨u, hu, vu⟩ := umul a j (by omega)
  obtain ⟨v, hv, vv⟩ := umul b k (by omega)
  obtain ⟨s, hs, vs⟩ := uadd u v (by rw [vu, vv]; exact h)
  exact ⟨s, by simp [four_log.height_pair, lift, ha, hb, hu, hv, hs], by rw [vs, vu, vv]⟩

private lemma height (z : Array I128 4#usize) (h : Array U128 4#usize)
    (hc : cost (caps h) (vector z) < 2 ^ 128) :
    ∃ t, four_log.height z h = ok (some t) ∧ t.val = cost (caps h) (vector z) := by
  unfold cost at hc ⊢
  obtain ⟨a, ha, va⟩ := height_pair (z.val[0]?.getD default) (h.val[0]?.getD default)
    (z.val[1]?.getD default) (h.val[1]?.getD default) (lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain ⟨b, hb, vb⟩ := height_pair (z.val[2]?.getD default) (h.val[2]?.getD default)
    (z.val[3]?.getD default) (h.val[3]?.getD default) (lt_of_le_of_lt (Nat.le_add_left _ _) hc)
  obtain ⟨s, hs, vs⟩ := uadd a b (by rw [va, vb]; exact hc)
  refine ⟨s, ?_, by rw [vs, va, vb]; rfl⟩
  simp only [four_log.height, index _ 0#usize (by decide), index _ 1#usize (by decide),
    index _ 2#usize (by decide), index _ 3#usize (by decide), bind_tc_ok,
    UScalar.ofNatCore_val_eq, ha, hb, hs]

private lemma one_minor (safe : Safe H (exactTerms w)) (i j : Usize)
    (hi : i.val < 4) (hj : j.val < 4) (lt : i.val < j.val) :
    ∃ d, four_log.minor w i j = ok (some d) ∧
      d.val = (minor (vector w.u) (vector w.v) ⟨i.val, hi⟩ ⟨j.val, hj⟩).natAbs := by
  let r : Fin 4 := ⟨i.val, hi⟩
  let s : Fin 4 := ⟨j.val, hj⟩
  have hrs : r < s := lt
  obtain ⟨a, ha, va⟩ := imul (w.u.val[i.val]?.getD default) (w.v.val[j.val]?.getD default)
    (safe.cross r s hrs.ne)
  obtain ⟨b, hb, vb⟩ := imul (w.u.val[j.val]?.getD default) (w.v.val[i.val]?.getD default)
    (safe.cross s r hrs.ne')
  have he : a.val - b.val = minor (vector w.u) (vector w.v) r s := by rw [va, vb]; rfl
  obtain ⟨z, hz, vz⟩ := signed (show fits (a.val - b.val) by rw [he]; exact safe.det r s hrs)
  have hd : I128.checked_sub a b = some z := hz
  obtain ⟨d, hd', vd⟩ := magnitude z
  refine ⟨d, ?_, vd.trans (congrArg Int.natAbs (vz.trans he))⟩
  simp only [four_log.minor, index _ i hi, index _ j hj, lift, ha, hb, hd, hd', bind_tc_ok]

private lemma primitive (safe : Safe H (exactTerms w))
    (hs : content (exactTerms w).u (exactTerms w).v = 1) :
    four_log.primitive_minors w = ok (some true) := by
  obtain ⟨d01, h01, v01⟩ := one_minor safe 0#usize 1#usize (by decide) (by decide) (by decide)
  obtain ⟨d02, h02, v02⟩ := one_minor safe 0#usize 2#usize (by decide) (by decide) (by decide)
  obtain ⟨d03, h03, v03⟩ := one_minor safe 0#usize 3#usize (by decide) (by decide) (by decide)
  obtain ⟨d12, h12, v12⟩ := one_minor safe 1#usize 2#usize (by decide) (by decide) (by decide)
  obtain ⟨d13, h13, v13⟩ := one_minor safe 1#usize 3#usize (by decide) (by decide) (by decide)
  obtain ⟨d23, h23, v23⟩ := one_minor safe 2#usize 3#usize (by decide) (by decide) (by decide)
  obtain ⟨a, ha, va⟩ := gcd_u128_spec d01 d02
  obtain ⟨b, hb, vb⟩ := gcd_u128_spec a d03
  obtain ⟨c, hc, vc⟩ := gcd_u128_spec d12 d13
  obtain ⟨d, hd, vd⟩ := gcd_u128_spec c d23
  obtain ⟨g, hg, vg⟩ := gcd_u128_spec b d
  rw [vb, vd, va, vc, v01, v02, v03, v12, v13, v23] at vg
  have he : g = 1#u128 := UScalar.eq_of_val_eq (vg.trans hs)
  simp [four_log.primitive_minors, h01, h02, h03, h12, h13, h23, ha, hb, hc, hd, hg, he]

/-- Exact feasibility and explicit range bounds suffice for the extracted
verifier. Neither saturation nor word safety is inferred from the other. -/
theorem verify_four_log_plane_complete {c : Array I128 4#usize} {w : four_log.FourLogTerms}
    {budget : four_log.FourLogBudget}
    (relation : vector c = (exactTerms w).relation)
    (hx : (exactTerms w).x ≠ 0) (hy : (exactTerms w).y ≠ 0)
    (hg : Int.gcd (exactTerms w).x (exactTerms w).y = 1)
    (he : max (exactTerms w).x.natAbs (exactTerms w).y.natAbs ≤ budget.max_exponent.val)
    (hs : content (exactTerms w).u (exactTerms w).v = 1)
    (hp : (exactTerms w).product (caps budget.base_heights) ≤ budget.max_height_product.val)
    (safe : Safe (caps budget.base_heights) (exactTerms w)) :
    ∃ out, four_log.verify_four_log_plane c w budget =
      ok (CertVerdict.Accept out) := by
  have hr := reconstructs c relation safe
  have hm := primitive safe hs
  obtain ⟨x, h1, vx⟩ := magnitude w.x
  obtain ⟨y, h2, vy⟩ := magnitude w.y
  obtain ⟨g, h3, vg⟩ := gcd_u128_spec x y
  rw [vx, vy] at vg
  have gx : g = 1#u128 := UScalar.eq_of_val_eq (vg.trans hg)
  have hx0 : x ≠ 0#u128 := fun h =>
    (Int.natAbs_pos.mpr hx).ne' (vx.symm.trans (UScalar.val_eq_of_eq h))
  have hy0 : y ≠ 0#u128 := fun h =>
    (Int.natAbs_pos.mpr hy).ne' (vy.symm.trans (UScalar.val_eq_of_eq h))
  have hx1 : ¬budget.max_exponent.val < x.val := not_lt.mpr (vx.le.trans (max_le_iff.mp he).1)
  have hy1 : ¬budget.max_exponent.val < y.val := not_lt.mpr (vy.le.trans (max_le_iff.mp he).2)
  obtain ⟨a, ha, va⟩ := height w.u budget.base_heights safe.first
  obtain ⟨b, hb, vb⟩ := height w.v budget.base_heights safe.second
  have hcap : a.val * b.val ≤ budget.max_height_product.val := by rw [va, vb]; exact hp
  obtain ⟨p, hmul, vp⟩ := umul a b (hcap.trans_lt budget.max_height_product.hBounds)
  have hle : ¬budget.max_height_product.val < p.val := not_lt.mpr (vp.le.trans hcap)
  refine ⟨⟨⟨c, w, budget, a, b⟩⟩, ?_⟩
  simp [four_log.verify_four_log_plane, four_log.check, h1, h2, hx0, hy0, hx1, hy1, h3,
    gx, hr, four_log.check_rank, hm, ha, hb, lift, hmul, hle]

end Max.Arithmetic.FourLogReplay
