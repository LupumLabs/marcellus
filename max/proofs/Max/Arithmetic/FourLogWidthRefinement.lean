import Max.Arithmetic.FourLogDescentRefinement
import Max.Arithmetic.FourLogWidth

/-!. The exact budget threshold for the extracted word verifiers. -/

namespace Max.Arithmetic.FourLogWidthRefinement

open Aeneas Aeneas.Std Result MaxArithClosureSource
open FourLogWidth FourLogDescentRefinement MaxArithClosureRefinement
open FourLogProjection FourLogDescent FourLogMinors

set_option autoImplicit false

private lemma signed (n : ℤ) {z : I128}
    (h : Option.ofResult (IScalar.tryMk .I128 n) = some z) : z.val = n := by
  have spec := IScalar.tryMk_eq .I128 n
  cases he : IScalar.tryMk .I128 n <;> rw [he] at h spec <;> cases h
  exact spec.1

private lemma overflow {x u : I128} (h : x.val * u.val = 2 ^ 127) :
    I128.checked_mul x u = none := by
  cases hm : I128.checked_mul x u with
  | none => rfl
  | some z =>
    have hz : z.val = 2 ^ 127 := (signed _ hm).trans h
    exact (ne_of_lt (show z.val < 2 ^ 127 from z.hBounds.2) hz).elim

private lemma pair_overflow {x u y v : I128}
    (h : x.val * u.val = 2 ^ 127 ∨ y.val * v.val = 2 ^ 127) :
    four_log.pair x u y v = ok none := by
  rcases h with h | h
  · simp [four_log.pair, lift, overflow h]
  · cases hx : I128.checked_mul x u <;> simp [four_log.pair, lift, hx, overflow h]

private lemma pair_exact {x u y v c : I128} (he : c.val = x.val * u.val + y.val * v.val) :
    four_log.pair x u y v = ok none ∨ four_log.pair x u y v = ok (some c) := by
  unfold four_log.pair
  cases ha : I128.checked_mul x u with
  | none => exact .inl rfl
  | some a =>
    cases hb : I128.checked_mul y v with
    | none => exact .inl rfl
    | some b =>
      change ok (I128.checked_add a b) = _ ∨ ok (I128.checked_add a b) = _
      cases hz : I128.checked_add a b with
      | none => exact .inl rfl
      | some z =>
        right
        have hv : z.val = a.val + b.val := signed _ hz
        rw [signed _ (z := a) ha, signed _ (z := b) hb, ← he] at hv
        rw [IScalar.eq_of_val_eq hv]

private lemma index (z : Array I128 4#usize) (i : Usize) (hi : i.val < 4) :
    Array.index_usize z i = ok (z.val[i.val]?.getD 0#i128) := by
  have hlen : i.val < z.val.length := by simpa [Array.length_eq] using hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

variable {c : Array I128 4#usize} {w : four_log.FourLogTerms} {b : four_log.FourLogBudget}

private lemma reconstruction_overflow
    (he : vector c = combine (vector w.u) (vector w.v) w.x.val w.y.val)
    (hf : w.x.val * vector w.u 1 = 2 ^ 127 ∨ w.y.val * vector w.v 1 = 2 ^ 127) :
    four_log.reconstructs w c = ok none := by
  have h0 := pair_exact (x := w.x) (u := w.u.val[0]?.getD 0#i128) (y := w.y)
    (v := w.v.val[0]?.getD 0#i128) (c := c.val[0]?.getD 0#i128) (congrFun he 0)
  have h1 := pair_overflow (x := w.x) (u := w.u.val[1]?.getD 0#i128) (y := w.y)
    (v := w.v.val[1]?.getD 0#i128) hf
  simp only [four_log.reconstructs, index _ 0#usize (by decide),
    index _ 1#usize (by decide), bind_tc_ok, UScalar.ofNatCore_val_eq]
  rcases h0 with h0 | h0
  · rw [h0]; rfl
  · simp only [h0, bind_tc_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h1]

/-- Failure occurs before the verifier inspects the supplied rank evidence. -/
theorem check_overflow (e : four_log.Evidence)
    (hc : vector c = target N)
    (hu : InFamily N (vector w.u)) (hv : InFamily N (vector w.v))
    (hu0 : vector w.u ≠ 0) (hv0 : vector w.v ≠ 0)
    (he : vector c = combine (vector w.u) (vector w.v) w.x.val w.y.val)
    (cap : cost weights (vector w.u) * cost weights (vector w.v) < J + 3)
    (hx : 0 < w.x.val.natAbs) (hy : 0 < w.y.val.natAbs)
    (hx' : w.x.val.natAbs ≤ b.max_exponent.val) (hy' : w.y.val.natAbs ≤ b.max_exponent.val)
    (hg : Nat.Coprime w.x.val.natAbs w.y.val.natAbs) :
    four_log.check c w b e = ok CertVerdict.Overflow := by
  have hr := reconstruction_overflow he (i128_gap hu hv hu0 hv0 cap (hc.symm.trans he))
  obtain ⟨x, h1, h2⟩ := diophantine_abs_i128_u128_spec w.x
  obtain ⟨y, h3, h4⟩ := diophantine_abs_i128_u128_spec w.y
  obtain ⟨g, h5, h6⟩ := gcd_u128_spec x y
  have ex : x.val = w.x.val.natAbs := Int.ofNat.inj (h2.trans (Int.natCast_natAbs _).symm)
  have ey : y.val = w.y.val.natAbs := Int.ofNat.inj (h4.trans (Int.natCast_natAbs _).symm)
  rw [ex, ey, hg.gcd_eq_one] at h6
  have hx0 : x ≠ 0#u128 := fun h => hx.ne' (ex.symm.trans (UScalar.val_eq_of_eq h))
  have hy0 : y ≠ 0#u128 := fun h => hy.ne' (ey.symm.trans (UScalar.val_eq_of_eq h))
  have hx1 : ¬b.max_exponent.val < x.val := not_lt.mpr (show x.val ≤ _ from ex ▸ hx')
  have hy1 : ¬b.max_exponent.val < y.val := not_lt.mpr (show y.val ≤ _ from ey ▸ hy')
  have hg1 : g = 1#u128 := UScalar.eq_of_val_eq h6
  simp [four_log.check, h1, h3, hx0, hy0, hx1, hy1, h5, hg1, hr]

private lemma refused {out : four_log.VerifiedFourLogIdentity}
    (e : four_log.Evidence) (hc : vector c = target N)
    (hu : InFamily N (vector w.u)) (hv : InFamily N (vector w.v))
    (hu0 : vector w.u ≠ 0) (hv0 : vector w.v ≠ 0)
    (hh : caps b.base_heights = weights) (hj : b.max_height_product.val < J + 3)
    (h : Identity c w b out) :
    four_log.check c w b e = ok CertVerdict.Overflow := by
  refine check_overflow e hc hu hv hu0 hv0 h.reconstruct ?_
    h.x_pos h.y_pos h.x_le h.y_le h.primitive
  rw [← hh, ← h.first, ← h.second]
  exact h.product.trans_lt hj

private lemma refused_plane {p : four_log.VerifiedFourLogPlane}
    (e : four_log.Evidence) (hc : vector c = target N)
    (hu : InFamily N (vector w.u)) (hv : InFamily N (vector w.v))
    (hh : caps b.base_heights = weights) (hj : b.max_height_product.val < J + 3)
    (h : Plane c w b p) :
    four_log.check c w b e = ok CertVerdict.Overflow := by
  obtain ⟨_, _, hi⟩ := h.inverse
  refine refused e hc hu hv ?_ ?_ hh hj h.toIdentity
  · intro hz; have := hi.au; simp [hz, dot] at this
  · intro hz; have := hi.bv; simp [hz, dot] at this

/-- Even a single nonzero minor as rank evidence cannot rescue the budget. -/
theorem no_pivot (hc : vector c = target N)
    (hu : InFamily N (vector w.u)) (hv : InFamily N (vector w.v))
    (hh : caps b.base_heights = weights) (hj : b.max_height_product.val < J + 3)
    (i j : Usize) (out : four_log.VerifiedFourLogIdentity) :
    four_log.verify_four_log_identity c w b i j ≠ ok (CertVerdict.Accept out) := by
  intro h
  obtain ⟨id, _, _, _, hn⟩ := verify_four_log_identity_sound h
  have hu0 : vector w.u ≠ 0 := by intro hz; simp [hz, minor] at hn
  have hv0 : vector w.v ≠ 0 := by intro hz; simp [hz, minor] at hn
  have ho := refused (.Pivot i j) hc hu hv hu0 hv0 hh hj id
  simp [four_log.verify_four_log_identity, ho] at h

theorem no_minors (hc : vector c = target N)
    (hu : InFamily N (vector w.u)) (hv : InFamily N (vector w.v))
    (hh : caps b.base_heights = weights) (hj : b.max_height_product.val < J + 3)
    (out : four_log.VerifiedFourLogPlane) :
    four_log.verify_four_log_plane c w b ≠ ok (CertVerdict.Accept out) := by
  intro h
  have ho := refused_plane .Minors hc hu hv hh hj (verify_four_log_plane_sound h)
  simp [four_log.verify_four_log_plane, ho] at h

theorem no_dual {s : four_log.FourLogWitness} (hc : vector c = target N)
    (hu : InFamily N (vector s.u)) (hv : InFamily N (vector s.v))
    (hh : caps b.base_heights = weights) (hj : b.max_height_product.val < J + 3)
    (out : four_log.VerifiedFourLogDescent) :
    four_log.verify_four_log_descent c s b ≠ ok (CertVerdict.Accept out) := by
  intro h
  have ho := refused_plane (.Dual s.dual_u s.dual_v) hc hu hv hh hj
    (verify_four_log_descent_sound h).plane
  simp [four_log.verify_four_log_descent] at h
  simp [terms] at ho
  simp [ho] at h

private theorem gcd_lt (a b : U128) : Nat.gcd a.val b.val < 2 ^ 128 := by
  obtain ⟨g, _, hg⟩ := gcd_u128_spec a b
  rw [← hg]
  exact g.hBounds

private theorem gcd_exact (a b : U128) :
    diophantine_reduce.gcd_u128 a b =
      ok (UScalar.ofNatCore (ty := .U128) (Nat.gcd a.val b.val) (gcd_lt a b)) := by
  obtain ⟨g, hg, he⟩ := gcd_u128_spec a b
  exact hg.trans (congrArg ok (UScalar.eq_of_val_eq he))

def relation : Array I128 4#usize :=
  ⟨[(-2)#i128, IScalar.ofInt (2 * N - 3 : ℤ), 6#i128, 0#i128], by decide⟩

def budget (j : U128) : four_log.FourLogBudget :=
  ⟨⟨[1#u128, 1#u128, 1#u128, 1#u128], by decide⟩, 3#u128, j⟩

def witness : four_log.FourLogWitness :=
  ⟨⟨[0#i128, 1#i128, (-2)#i128, 0#i128], by decide⟩,
   ⟨[1#i128, IScalar.ofInt (1 - N : ℤ), (-2)#i128, 0#i128], by decide⟩,
   ⟨[IScalar.ofInt (N - 1 : ℤ), 1#i128, 0#i128, 0#i128], by decide⟩,
   ⟨[1#i128, 0#i128, 0#i128, 0#i128], by decide⟩, (-1)#i128, (-2)#i128⟩

def out (j : U128) : four_log.VerifiedFourLogIdentity :=
  ⟨relation, terms witness, budget j, 3#u128, UScalar.ofNat (N + 2)⟩

private theorem check_shear (j : U128) (hj : J + 3 ≤ j.val) (e : four_log.Evidence)
    (he : four_log.check_rank (terms witness) e = ok (some true)) :
    four_log.check relation (terms witness) (budget j) e =
      ok (CertVerdict.Accept (out j)) := by
  simp only [four_log.check, gcd_exact, he]
  change (if (UScalar.ofNat (J + 3) : U128) > j then ok CertVerdict.Reject
    else ok (CertVerdict.Accept (out j))) = _
  exact if_neg (not_lt.mpr (show (UScalar.ofNat (J + 3) : U128) ≤ j from hj))

theorem inputs (j : U128) :
    vector relation = target N ∧ caps (budget j).base_heights = weights ∧
    (budget j).max_exponent.val = 3 ∧ (budget j).max_height_product.val = j.val := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> funext i <;> fin_cases i <;> rfl

/-- Replacing the transverse column by its sum with the axis costs exactly
three extra units and changes the exponents to -1 and -2. -/
theorem shear :
    InFamily N (vector witness.u) ∧ InFamily N (vector witness.v) ∧
    (exactTerms (terms witness)).product weights = J + 3 := by
  refine ⟨⟨1, 1, 0, by decide, by decide⟩, ⟨1, 1, 1, by decide, by decide⟩, by decide⟩

theorem shear_accepts (j : U128) (hj : J + 3 ≤ j.val) :
    four_log.verify_four_log_identity relation (terms witness) (budget j) 0#usize 1#usize =
        ok (CertVerdict.Accept (out j)) ∧
    four_log.verify_four_log_plane relation (terms witness) (budget j) =
        ok (CertVerdict.Accept ⟨out j⟩) ∧
    four_log.verify_four_log_descent relation witness (budget j) =
        ok (CertVerdict.Accept ⟨⟨out j⟩, witness⟩) := by
  have hp := check_shear j hj (.Pivot 0#usize 1#usize) rfl
  have hm := check_shear j hj .Minors (by
    simp only [four_log.check_rank, four_log.primitive_minors, gcd_exact]
    rfl)
  have hd := check_shear j hj (.Dual witness.dual_u witness.dual_v) rfl
  refine ⟨hp, ?_, ?_⟩
  · simp [four_log.verify_four_log_plane, hm]
  · simp [terms] at hd
    simp [four_log.verify_four_log_descent, hd]

/-- The three actual Rust interfaces have the same least feasible budget
for this plane and relation. -/
theorem threshold (j : U128) :
    ((∃ w : four_log.FourLogTerms, ∃ i k a,
      InFamily N (vector w.u) ∧ InFamily N (vector w.v) ∧
      four_log.verify_four_log_identity relation w (budget j) i k =
        ok (CertVerdict.Accept a)) ↔ J + 3 ≤ j.val) ∧
    ((∃ w : four_log.FourLogTerms, ∃ p,
      InFamily N (vector w.u) ∧ InFamily N (vector w.v) ∧
      four_log.verify_four_log_plane relation w (budget j) =
        ok (CertVerdict.Accept p)) ↔ J + 3 ≤ j.val) ∧
    ((∃ s : four_log.FourLogWitness, ∃ d,
      InFamily N (vector s.u) ∧ InFamily N (vector s.v) ∧
      four_log.verify_four_log_descent relation s (budget j) =
        ok (CertVerdict.Accept d)) ↔ J + 3 ≤ j.val) := by
  obtain ⟨hc, hh, _, _⟩ := inputs j
  obtain ⟨hu, hv, _⟩ := shear
  refine ⟨⟨?_, fun hj => ⟨terms witness, _, _, _, hu, hv, (shear_accepts j hj).1⟩⟩,
    ⟨?_, fun hj => ⟨terms witness, _, hu, hv, (shear_accepts j hj).2.1⟩⟩,
    ⟨?_, fun hj => ⟨witness, _, hu, hv, (shear_accepts j hj).2.2⟩⟩⟩
  · rintro ⟨w, i, k, a, hw, hw', ha⟩
    exact le_of_not_gt fun hj => no_pivot (w := w) hc hw hw' hh hj i k a ha
  · rintro ⟨w, p, hw, hw', hp⟩
    exact le_of_not_gt fun hj => no_minors (w := w) hc hw hw' hh hj p hp
  · rintro ⟨s, d, hs, hs', hd⟩
    exact le_of_not_gt fun hj => no_dual (s := s) hc hs hs' hh hj d hd

end Max.Arithmetic.FourLogWidthRefinement
