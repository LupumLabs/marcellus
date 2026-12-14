import Navier.Stokes3Analytic.DefectFastLoop
import Navier.Stokes3Analytic.DefectRefSound

/-! The fast slots of `DefectFast.lean` are exact on a bucket of pairs.

The decoded limbs are the record's `y` (`ms_getD`, `yl_getD`, `y_val`, `y_small`, the mantissas by
`sval_rdI64`); the entries of `dvec` are `dd`, with small limbs (`dvecLoop_toList`, `dvec_getD`,
`dent_val`, from `dot4_val` and the preflight's wave bound `WaveOk`); a window sum of the loop is
`convL` (`conv_window`); so for a bucket whose pairs are the list `hs` packed, `slotZ` over its
`dvec` is `(zL c hs j 0, zL c hs j 1, zL c hs j 2)` (`slotZ_zL`, from `slotZ_eq` of
`DefectFastLoop.lean`). -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Finset SchurReplay

/-! ### Small facts -/

theorem readI64_range (B : ByteArray) (o : ℕ) :
    -9223372036854775808 ≤ readI64 B o ∧ readI64 B o < 9223372036854775808 := by
  rw [← sval_rdI64]; exact sval_range _

theorem b6_range (k : ℕ) : 0 ≤ b6 k ∧ b6 k ≤ 20 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [b6]

theorem toNat_mkPair (pq : ℕ × ℕ) (h1 : pq.1 < 4294967296) (h2 : pq.2 < 4294967296) :
    (mkPair pq).p.toNat = pq.1 ∧ (mkPair pq).q.toNat = pq.2 := by
  simp only [mkPair, Nat.toUInt32_eq, UInt32.toNat_ofNat']
  exact ⟨Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2⟩

theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) {i : ℕ} (d : α) (h : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos h]; rfl

theorem sum_range_getD {α : Type*} [Inhabited α] (A : Array α) (g : α → ℤ) :
    ∑ t ∈ range A.size, g (A.getD t default) = (A.toList.map g).sum := by
  rcases A with ⟨L⟩
  simp only [List.size_toArray]
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L x ih =>
    rw [List.length_append, List.length_singleton, sum_range_succ, List.map_append,
      List.sum_append]
    have e : ∀ t ∈ range L.length, g ((List.toArray (L ++ [x])).getD t default) =
        g ((List.toArray L).getD t default) := fun t ht => by
      have ht := mem_range.1 ht
      simp [Array.getD_eq_getD_getElem?, List.getElem?_append_left ht]
    rw [sum_congr rfl e, ih]
    simp [Array.getD_eq_getD_getElem?]

theorem toList_map_range {α β : Type*} [Inhabited α] (A : Array α) (f : α → β) :
    A.toList.map f = (List.range A.size).map fun o => f (A.getD o default) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range, Array.getD_eq_getD_getElem?, Array.getElem_toList]
    have : n < A.size := by simpa using h1
    simp [this]

/-! ### The window of the convolution -/

/-- `sum_(i, k < 7, i + k = j) f i k` is the window `j - 6 <= i <= min j 6`. -/
theorem conv_window (f : ℕ → ℕ → ℤ) {j : ℕ} (hj : j ≤ 12) :
    sumR 7 (fun i => sumR 7 fun k => if i + k = j then f i k else 0) =
      ∑ i ∈ Ico (j - 6) (min j 6 + 1), f i (j - i) := by
  rw [sumR_eq]
  simp only [sumR_eq]
  interval_cases j <;> simp [sum_range_succ, sum_Ico_succ_top]

namespace BRecord

variable (R : BRecord)

/-! ### The decoded cell -/

theorem mant_abs (c k r a : ℕ) : |R.mant c k r a| ≤ 9223372036854775808 := by
  unfold mant; have := readI64_range R.bytes (R.ctrl + 8 * (3 * ((6 * c + k) * R.R + r) + a))
  rw [abs_le]; constructor <;> linarith

theorem y_abs (c i k a : ℕ) : |R.y c i k a| ≤ 184467440737095516160 := by
  unfold y
  have hs : |R.sgn i| = 1 := by unfold sgn; split_ifs <;> simp
  have hb := b6_range k
  rw [abs_mul, hs, one_mul, abs_mul, abs_of_nonneg hb.1]
  calc b6 k * |R.mant c k (R.base i) a| ≤ 20 * 9223372036854775808 :=
        mul_le_mul hb.2 (R.mant_abs _ _ _ _) (abs_nonneg _) (by norm_num)
    _ = 184467440737095516160 := by norm_num

theorem base_lt {i : ℕ} (hi : i < 2 * R.R) : R.base i < R.R := by unfold base; split_ifs <;> omega

theorem ms_getD {B : ByteArray} (hB : R.bytes = B) (c : ℕ) {r a k : ℕ} (hr : r < R.R) (ha : a < 3)
    (hk : k < 7) : (decodeCell B R c).ms.getD (21 * r + 7 * a + k) 0 = R.mant c k r a := by
  simp only [decodeCell]
  rw [getD_ofFn _ _ (by omega)]
  simp only [mantW]
  have e1 : (21 * r + 7 * a + k) % 7 = k := by omega
  have e2 : (21 * r + 7 * a + k) / 21 = r := by omega
  have e3 : (21 * r + 7 * a + k) / 7 % 3 = a := by omega
  rw [e1, e2, e3, sval_rdI64, mant, hB]

theorem yl_getD {B : ByteArray} (hB : R.bytes = B) (c : ℕ) {b i k : ℕ} (hb : b < 3)
    (hi : i < 2 * R.R) (hk : k < 7) :
    (yLimbs R (decodeCell B R c).ms b).getD (7 * i + k) default = split3 (R.y c i k b) := by
  unfold yLimbs
  rw [getD_ofFn _ _ (by omega)]
  have e1 : (7 * i + k) / 7 = i := by omega
  have e2 : (7 * i + k) % 7 = k := by omega
  simp only [e1, e2]
  rw [R.ms_getD hB c (R.base_lt hi) hb hk]
  rfl

theorem y_small (c i k b : ℕ) : (split3 (R.y c i k b)).Small :=
  split3_small ((R.y_abs c i k b).trans (by norm_num))

theorem y_val (c i k b : ℕ) : (split3 (R.y c i k b)).val = R.y c i k b :=
  split3_val (lt_of_le_of_lt (R.y_abs c i k b) (by norm_num))

/-- The cell's limb rows, component by component. -/
theorem cell_y {B : ByteArray} (hB : R.bytes = B) (c : ℕ) {i k : ℕ} (hi : i < 2 * R.R) (hk : k < 7) :
    (decodeCell B R c).y0.getD (7 * i + k) default = split3 (R.y c i k 0) ∧
    (decodeCell B R c).y1.getD (7 * i + k) default = split3 (R.y c i k 1) ∧
    (decodeCell B R c).y2.getD (7 * i + k) default = split3 (R.y c i k 2) :=
  ⟨R.yl_getD hB c (by norm_num) hi hk, R.yl_getD hB c (by norm_num) hi hk,
    R.yl_getD hB c (by norm_num) hi hk⟩

/-! ### The `d` limbs -/

/-- The wave bound of the preflight. -/
def WaveOk : Prop := ∀ r < R.R, ∀ b < 3, 3 * (cmp (wave (R.row r)) b).natAbs < 268435456

theorem wave_sig_natAbs (q b : ℕ) :
    (cmp (wave (R.sig q)) b).natAbs = (cmp (wave (R.row (R.base q))) b).natAbs := by
  unfold sig base
  split_ifs
  · rfl
  · rcases b with _ | _ | b <;> simp [cmp, wave, neg3, Int.natAbs_mul]

theorem wave_sig_bound (hW : R.WaveOk) {q : ℕ} (hq : q < 2 * R.R) {b : ℕ} (hb : b < 3) :
    3 * |cmp (wave (R.sig q)) b| < 268435456 := by
  have := hW _ (R.base_lt hq) b hb
  rw [← R.wave_sig_natAbs] at this
  have e : ((cmp (wave (R.sig q)) b).natAbs : ℤ) = |cmp (wave (R.sig q)) b| := Int.natCast_natAbs _
  omega

theorem dent_val {B : ByteArray} (hB : R.bytes = B) (hW : R.WaveOk) (c : ℕ) {p q i : ℕ}
    (hp : p < 2 * R.R) (hq : q < 2 * R.R) (hi : i < 7) :
    (dent (mkW (wave (R.sig q))) (decodeCell B R c) (7 * p + i)).val = R.dd c p q i ∧
      (dent (mkW (wave (R.sig q))) (decodeCell B R c) (7 * p + i)).Small := by
  obtain ⟨e0, e1, e2⟩ := R.cell_y hB c hp hi
  have w0 := R.wave_sig_bound hW hq (b := 0) (by norm_num)
  have w1 := R.wave_sig_bound hW hq (b := 1) (by norm_num)
  have w2 := R.wave_sig_bound hW hq (b := 2) (by norm_num)
  simp only [cmp] at w0 w1 w2
  have sw : ∀ x : ℤ, 3 * |x| < 268435456 → sval (wrap x) = x := fun x hx =>
    sval_wrap (by linarith [neg_abs_le x, abs_nonneg x]) (by linarith [le_abs_self x, abs_nonneg x])
  have sb : ∀ x : ℤ, 3 * |x| < 268435456 → |sval (wrap x)| ≤ 268435456 := fun x hx => by
    rw [sw x hx]; linarith [abs_nonneg x]
  have hy : ∀ b, |R.y c p i b| ≤ 184467440737095516160 := fun b => R.y_abs c p i b
  have hval : (dent (mkW (wave (R.sig q))) (decodeCell B R c) (7 * p + i)).val = R.dd c p q i := by
    unfold dent
    rw [e0, e1, e2, dot4_val (n := mkW (wave (R.sig q))) (sb _ w0) (sb _ w1) (sb _ w2) (R.y_small _ _ _ _) (R.y_small _ _ _ _)
      (R.y_small _ _ _ _), R.y_val, R.y_val, R.y_val]
    simp only [mkW]
    rw [sw _ w0, sw _ w1, sw _ w2]
    rfl
  refine ⟨hval, ?_⟩
  unfold dent
  rw [e0, e1, e2]
  apply dot4_small
  rw [← e0, ← e1, ← e2]
  change |(dent (mkW (wave (R.sig q))) (decodeCell B R c) (7 * p + i)).val| ≤ _
  rw [hval]
  unfold dd dot3
  set w := wave (R.sig q)
  have t0 := mul_le_mul_of_nonneg_left (hy 0) (abs_nonneg w.1)
  have t1 := mul_le_mul_of_nonneg_left (hy 1) (abs_nonneg w.2.1)
  have t2 := mul_le_mul_of_nonneg_left (hy 2) (abs_nonneg w.2.2)
  have a1 := abs_add3_le (w.1 * R.y c p i 0) (w.2.1 * R.y c p i 1) (w.2.2 * R.y c p i 2)
  rw [abs_mul, abs_mul, abs_mul] at a1
  have k0 := abs_nonneg w.1
  have k1 := abs_nonneg w.2.1
  have k2 := abs_nonneg w.2.2
  nlinarith

end BRecord

/-! ### `dvec` -/

/-- The entry of pair `t`, limb `i`. -/
def dentPI (W : Array W3) (C : Cell) (P : Array PairE) (t i : ℕ) : D4 :=
  dent (W.getD (P.getD t default).q.toNat default) C (7 * (P.getD t default).p.toNat + i)

theorem dvecLoop_toList (W : Array W3) (C : Cell) (P : Array PairE) :
    ∀ n t (acc : Array D4), P.size - t = n → (dvecLoop W C P t acc).toList =
      acc.toList ++ (List.range' t (P.size - t)).flatMap fun t => (List.range 7).map (dentPI W C P t) := by
  intro n
  induction n with
  | zero =>
    intro t acc h
    rw [dvecLoop, if_neg (by omega), h]
    simp
  | succ n ih =>
    intro t acc h
    rw [dvecLoop, if_pos (by omega)]
    dsimp only
    rw [ih t.succ _ (by omega), h, List.range'_succ, show P.size - t.succ = n by omega]
    simp only [Array.toList_push, List.flatMap_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    rfl

theorem flatMap7_getElem? {α : Type*} (f : ℕ → ℕ → α) :
    ∀ n, ∀ t < n, ∀ i < 7,
      ((List.range n).flatMap fun t => (List.range 7).map (f t))[7 * t + i]? = some (f t i) := by
  have hl : ∀ n, ((List.range n).flatMap fun t => (List.range 7).map (f t)).length = 7 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ (n := n), List.flatMap_append]; simp [ih]; ring
  intro n
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    intro t ht i hi
    rw [List.range_succ (n := n), List.flatMap_append]
    by_cases htn : t < n
    · rw [List.getElem?_append_left (by rw [hl]; omega), ih t htn i hi]
    · have : t = n := by omega
      subst this
      rw [List.getElem?_append_right (by rw [hl]; omega), hl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_sub_cancel_left]
      simp [hi]

theorem dvec_getD (W : Array W3) (C : Cell) (P : Array PairE) {t i : ℕ} (ht : t < P.size)
    (hi : i < 7) : (dvec W C P).getD (7 * t + i) default = dentPI W C P t i := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, dvec,
    dvecLoop_toList W C P _ 0 _ rfl, Nat.sub_zero, ← List.range_eq_range']
  rw [show (Array.emptyWithCapacity (α := D4) (7 * P.size)).toList = [] from rfl, List.nil_append,
    flatMap7_getElem? _ _ t ht i hi]
  rfl

namespace BRecord

variable (R : BRecord)

/-- The words of the waves of the signed inputs. -/
def WavesOk (W : Array W3) : Prop := ∀ q < 2 * R.R, W.getD q default = mkW (wave (R.sig q))

/-- The pairs of a bucket are signed inputs. -/
def PairsIn (P : Array PairE) : Prop :=
  ∀ t < P.size, (P.getD t default).p.toNat < 2 * R.R ∧ (P.getD t default).q.toNat < 2 * R.R

/-- A loop step is `dd y`, with small limbs. -/
theorem term_eq {B : ByteArray} (hB : R.bytes = B) (hW : R.WaveOk) {W : Array W3}
    (hWs : R.WavesOk W) (c : ℕ) {P : Array PairE} (hP : R.PairsIn P) {j : ℕ} (hj : j ≤ 12)
    {t i : ℕ} (ht : t < P.size) (hlo : j - 6 ≤ i) (hhi : i ≤ min j 6) :
    let C := decodeCell B R c
    let D := dvec W C P
    let p := (P.getD t default).p.toNat
    let q := (P.getD t default).q.toNat
    (D.getD (7 * t + i) default).val = R.dd c p q i ∧ (D.getD (7 * t + i) default).Small ∧
      (C.y0.getD (7 * qq P t + j - i) default) = split3 (R.y c q (j - i) 0) ∧
      (C.y1.getD (7 * qq P t + j - i) default) = split3 (R.y c q (j - i) 1) ∧
      (C.y2.getD (7 * qq P t + j - i) default) = split3 (R.y c q (j - i) 2) := by
  intro C D p q
  obtain ⟨hp, hq⟩ := hP t ht
  have hi7 : i < 7 := by omega
  have hD : D.getD (7 * t + i) default = dent (mkW (wave (R.sig q))) C (7 * p + i) := by
    show (dvec W C P).getD (7 * t + i) default = _
    rw [dvec_getD W C P ht hi7, dentPI, hWs _ hq]
  have e : 7 * qq P t + j - i = 7 * q + (j - i) := by unfold qq; omega
  obtain ⟨y0, y1, y2⟩ := R.cell_y hB c hq (k := j - i) (by omega)
  rw [hD, e]
  exact ⟨(R.dent_val hB hW c hp hq hi7).1, (R.dent_val hB hW c hp hq hi7).2, y0, y1, y2⟩

/-- `slotZ` over a bucket of pairs `hs` is `zL` of `hs`, per component. -/
theorem slotZ_zL {B : ByteArray} (hB : R.bytes = B) (hW : R.WaveOk) {W : Array W3}
    (hWs : R.WavesOk W) (c : ℕ) {P : Array PairE} {hs : List (ℕ × ℕ)} (hP : R.PairsIn P)
    (hPs : P.toList = hs.map mkPair) (hsm : ∀ pq ∈ hs, pq.1 < 2 * R.R ∧ pq.2 < 2 * R.R)
    (h32 : 2 * R.R < 4294967296) {j : ℕ} (hj : j ≤ 12) :
    slotZ (dvec W (decodeCell B R c) P) (decodeCell B R c) P j =
      (R.zL c hs j 0, R.zL c hs j 1, R.zL c hs j 2) := by
  set C := decodeCell B R c
  set D := dvec W C P
  have HS : LoopSmall D P j C.y0 C.y1 C.y2 (j - 6) (min j 6) := by
    intro t ht i hlo hhi
    obtain ⟨_, sD, y0, y1, y2⟩ := R.term_eq hB hW hWs c hP hj ht hlo hhi
    exact ⟨sD, y0 ▸ R.y_small _ _ _ _, y1 ▸ R.y_small _ _ _ _, y2 ▸ R.y_small _ _ _ _⟩
  have hrow : ∀ (Y : Array L3) (a : ℕ), (∀ t < P.size, ∀ i, j - 6 ≤ i → i ≤ min j 6 →
      Y.getD (7 * qq P t + j - i) default = split3 (R.y c (P.getD t default).q.toNat (j - i) a)) →
      ∑ t ∈ range P.size, rowS D P j Y (j - 6) (min j 6) t = R.zL c hs j a := by
    intro Y a hY
    have e : ∀ t ∈ range P.size, rowS D P j Y (j - 6) (min j 6) t =
        R.convL c (P.getD t default).p.toNat (P.getD t default).q.toNat j a := by
      intro t ht
      have ht := mem_range.1 ht
      unfold rowS BRecord.convL
      rw [conv_window _ hj]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_Ico.1 hi
      obtain ⟨hd, -⟩ := R.term_eq hB hW hWs c hP hj ht hi.1 (by omega)
      rw [term, hd, hY t ht i hi.1 (by omega), R.y_val]
    have hsum := sum_range_getD P (fun e => R.convL c e.p.toNat e.q.toNat j a)
    rw [sum_congr rfl e, hsum, hPs, List.map_map, zL]
    congr 1
    refine List.map_congr_left fun pq hpq => ?_
    obtain ⟨h1, h2⟩ := hsm pq hpq
    obtain ⟨e1, e2⟩ := toNat_mkPair pq (by omega) (by omega)
    simp only [Function.comp_apply, e1, e2]
  rw [slotZ_eq D P C hj HS]
  refine Prod.ext (hrow C.y0 0 ?_) (Prod.ext (hrow C.y1 1 ?_) (hrow C.y2 2 ?_)) <;>
    intro t ht i hlo hhi
  · exact (R.term_eq hB hW hWs c hP hj ht hlo hhi).2.2.1
  · exact (R.term_eq hB hW hWs c hP hj ht hlo hhi).2.2.2.1
  · exact (R.term_eq hB hW hWs c hP hj ht hlo hhi).2.2.2.2

end BRecord

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.slotZ_zL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.slotZ_zL

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.dent_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.dent_val

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.conv_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.conv_window
