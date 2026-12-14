import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold.Box

/-! # Box threshold, measurable version (I2 a.e.)

On a bounded open interval take `H` bounded and measurable and `w` measurable with
`0 ≤ w ≤ 1`. If no measurable same-mass replacement `0 ≤ z ≤ 1` on a compact subinterval lowers
`∫ H (z - w)`, then a level `k` satisfies the clamp rule almost everywhere. The proof needs no
Lebesgue differentiation: if `H > p` on a positive-measure part of `{w > 0}` and `H < q < p` on a
positive-measure part of `{w < 1}`, moving the mass `c` from the first part, in proportion to `w`,
to the second, in proportion to `1 - w`, changes `∫ H (z - w)` by at most `c (q - p) < 0`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold

private theorem bounded_integrableOn {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hfin : volume s ≠ ⊤) (hf : Measurable f) {C : ℝ} (hC : ∀ t ∈ s, |f t| ≤ C) :
    IntegrableOn f s volume :=
  Measure.integrableOn_of_bounded (M := C) hfin hf.aestronglyMeasurable
    ((ae_restrict_iff' hs).mpr (ae_of_all _ fun t ht => by
      rw [Real.norm_eq_abs]; exact hC t ht))

private theorem bounded_intervalIntegrable {f : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : Measurable f) {C : ℝ} (hC : ∀ t ∈ Ioc α β, |f t| ≤ C) :
    IntervalIntegrable f volume α β :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).mpr
    (bounded_integrableOn measurableSet_Ioc measure_Ioc_lt_top.ne hf hC)

/-- Two sets of positive measure in `Ioo a b` keep positive measure in one `Ioc α β`
with `a < α < β < b`. -/
private theorem common_window {E F : Set ℝ} {a b : ℝ} (hE : E ⊆ Ioo a b) (hF : F ⊆ Ioo a b)
    (hE0 : 0 < volume E) (hF0 : 0 < volume F) :
    ∃ α β, a < α ∧ α < β ∧ β < b ∧ 0 < volume (E ∩ Ioc α β) ∧ 0 < volume (F ∩ Ioc α β) := by
  set K : ℕ → Set ℝ := fun n => Ioc (a + 1 / ((n : ℝ) + 1)) (b - 1 / ((n : ℝ) + 1))
  have mono : Monotone K := by
    intro n m hnm t ht
    have : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have lim : ∀ G ⊆ Ioo a b, 0 < volume G → ∀ᶠ n in atTop, 0 < volume (G ∩ K n) := by
    intro G hG h0
    have cover : ⋃ n, G ∩ K n = G := by
      refine Subset.antisymm (iUnion_subset fun n => inter_subset_left) fun t ht => ?_
      have gap : 0 < min (t - a) (b - t) :=
        lt_min (by linarith [(hG ht).1]) (by linarith [(hG ht).2])
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt gap
      exact mem_iUnion.mpr ⟨n, ht, by linarith [min_le_left (t - a) (b - t)],
        by linarith [min_le_right (t - a) (b - t)]⟩
    have t := tendsto_measure_iUnion_atTop (μ := volume) (s := fun n => G ∩ K n)
      (fun n m h => inter_subset_inter_right G (mono h))
    rw [cover] at t
    exact t.eventually (lt_mem_nhds h0)
  obtain ⟨n, hEn, hFn⟩ := ((lim E hE hE0).and (lim F hF hF0)).exists
  have pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨a + 1 / ((n : ℝ) + 1), b - 1 / ((n : ℝ) + 1), by linarith, ?_, by linarith, hEn, hFn⟩
  by_contra h
  have e : K n = ∅ := Ioc_eq_empty h
  rw [e, inter_empty, measure_empty] at hEn
  exact lt_irrefl 0 hEn

/-- No crossing: `H > p` on a positive-measure part of `{w > 0}` and `H < q < p` on a
positive-measure part of `{w < 1}` contradict the measurable box premise. -/
theorem box_no_crossing {a b C : ℝ} {H w : ℝ → ℝ} (hH : Measurable H)
    (hHC : ∀ t ∈ Ioo a b, |H t| ≤ C) (hw : Measurable w)
    (hw01 : ∀ t ∈ Ioo a b, 0 ≤ w t ∧ w t ≤ 1)
    (transfer : ∀ α β, α < β → Icc α β ⊆ Ioo a b → ∀ z : ℝ → ℝ, Measurable z →
      (∀ t ∈ Icc α β, 0 ≤ z t ∧ z t ≤ 1) → ∫ t in α..β, z t = ∫ t in α..β, w t →
      0 ≤ ∫ t in α..β, H t * (z t - w t))
    {p q : ℝ} (hqp : q < p) :
    volume (Ioo a b ∩ {t | 0 < w t} ∩ {t | p < H t}) = 0 ∨
      volume (Ioo a b ∩ {t | w t < 1} ∩ {t | H t < q}) = 0 := by
  by_contra hcon
  rw [not_or] at hcon
  set E := Ioo a b ∩ {t | 0 < w t} ∩ {t | p < H t}
  set F := Ioo a b ∩ {t | w t < 1} ∩ {t | H t < q}
  have hEm : MeasurableSet E :=
    (measurableSet_Ioo.inter (measurableSet_lt measurable_const hw)).inter
      (measurableSet_lt measurable_const hH)
  have hFm : MeasurableSet F :=
    (measurableSet_Ioo.inter (measurableSet_lt hw measurable_const)).inter
      (measurableSet_lt hH measurable_const)
  obtain ⟨α, β, aα, αβ, βb, hA, hB⟩ := common_window (E := E) (F := F)
    (fun t ht => ht.1.1) (fun t ht => ht.1.1) (pos_iff_ne_zero.mpr hcon.1)
    (pos_iff_ne_zero.mpr hcon.2)
  set A := E ∩ Ioc α β
  set B := F ∩ Ioc α β
  have hAm : MeasurableSet A := hEm.inter measurableSet_Ioc
  have hBm : MeasurableSet B := hFm.inter measurableSet_Ioc
  have sub : Icc α β ⊆ Ioo a b := Icc_subset_Ioo aα βb
  have hAfin : volume A ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have hBfin : volume B ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have disj : ∀ t, t ∈ A → t ∉ B := fun t tA tB => by
    have h1 : p < H t := tA.1.2
    have h2 : H t < q := tB.1.2
    linarith
  have wA : IntegrableOn w A volume := bounded_integrableOn hAm hAfin hw (C := 1)
    fun t ht => by rw [abs_of_nonneg (hw01 t ht.1.1.1).1]; exact (hw01 t ht.1.1.1).2
  have vB : IntegrableOn (fun t => 1 - w t) B volume :=
    bounded_integrableOn hBm hBfin (measurable_const.sub hw) (C := 1) fun t ht => by
      have := hw01 t ht.1.1.1
      rw [abs_of_nonneg (by linarith)]; linarith
  have HwA : IntegrableOn (fun t => H t * w t) A volume :=
    bounded_integrableOn hAm hAfin (hH.mul hw) (C := C) fun t ht => by
      have h := hw01 t ht.1.1.1
      rw [abs_mul, abs_of_nonneg h.1]
      have := hHC t ht.1.1.1
      nlinarith [abs_nonneg (H t)]
  have HvB : IntegrableOn (fun t => H t * (1 - w t)) B volume :=
    bounded_integrableOn hBm hBfin (hH.mul (measurable_const.sub hw)) (C := C) fun t ht => by
      have h := hw01 t ht.1.1.1
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - w t)]
      have := hHC t ht.1.1.1
      nlinarith [abs_nonneg (H t)]
  set mA := ∫ t in A, w t
  set mB := ∫ t in B, (1 - w t)
  have mApos : 0 < mA := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hAm).mpr
      (ae_of_all _ fun t ht => (hw01 t ht.1.1.1).1)) wA).mpr ?_
    have e : Function.support w ∩ A = A := inter_eq_right.mpr fun t (ht : t ∈ A) =>
      Function.mem_support.mpr (show 0 < w t from ht.1.1.2).ne'
    rwa [e]
  have mBpos : 0 < mB := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hBm).mpr
      (ae_of_all _ fun t ht => by
        simp only [Pi.zero_apply, sub_nonneg]; exact (hw01 t ht.1.1.1).2)) vB).mpr ?_
    have e : (Function.support fun t => 1 - w t) ∩ B = B := inter_eq_right.mpr
      fun t (ht : t ∈ B) => Function.mem_support.mpr
        (sub_ne_zero.mpr (show w t < 1 from ht.1.1.2).ne')
    rwa [e]
  set c := min mA mB
  have cpos : 0 < c := lt_min mApos mBpos
  set rA := c / mA
  set rB := c / mB
  have rA0 : 0 ≤ rA := (div_pos cpos mApos).le
  have rB0 : 0 ≤ rB := (div_pos cpos mBpos).le
  have rA1 : rA ≤ 1 := (div_le_one mApos).mpr (min_le_left _ _)
  have rB1 : rB ≤ 1 := (div_le_one mBpos).mpr (min_le_right _ _)
  set gA : ℝ → ℝ := A.indicator w
  set gB : ℝ → ℝ := B.indicator fun t => 1 - w t
  set z : ℝ → ℝ := fun t => w t - rA * gA t + rB * gB t
  have hz : Measurable z :=
    (hw.sub ((hw.indicator hAm).const_mul _)).add
      (((measurable_const.sub hw).indicator hBm).const_mul _)
  have band : ∀ t ∈ Icc α β, 0 ≤ z t ∧ z t ≤ 1 := by
    intro t ht
    have h := hw01 t (sub ht)
    by_cases tA : t ∈ A
    · have e : z t = w t * (1 - rA) := by
        simp only [z, gA, gB, indicator_of_mem tA, indicator_of_notMem (disj t tA)]; ring
      rw [e]
      constructor
      · exact mul_nonneg h.1 (by linarith)
      · nlinarith
    · by_cases tB : t ∈ B
      · have e : z t = w t + rB * (1 - w t) := by
          simp only [z, gA, gB, indicator_of_mem tB, indicator_of_notMem tA]; ring
        rw [e]
        constructor <;> nlinarith
      · have e : z t = w t := by
          simp only [z, gA, gB, indicator_of_notMem tA, indicator_of_notMem tB]; ring
        rw [e]; exact h
  have bnd : ∀ t ∈ Ioc α β, |w t| ≤ 1 := fun t ht => by
    have h := hw01 t (sub (Ioc_subset_Icc_self ht))
    rw [abs_of_nonneg h.1]; exact h.2
  have iw : IntervalIntegrable w volume α β := bounded_intervalIntegrable αβ.le hw bnd
  have igA : IntervalIntegrable gA volume α β :=
    bounded_intervalIntegrable αβ.le (hw.indicator hAm) (C := 1) fun t ht => by
      simp only [gA, indicator]
      split_ifs
      · exact bnd t ht
      · simp
  have igB : IntervalIntegrable gB volume α β :=
    bounded_intervalIntegrable αβ.le ((measurable_const.sub hw).indicator hBm) (C := 1)
      fun t ht => by
        simp only [gB, indicator]
        split_ifs
        · have h := hw01 t (sub (Ioc_subset_Icc_self ht))
          rw [abs_of_nonneg (by linarith)]; linarith
        · simp
  have intA : ∫ t in α..β, gA t = mA := by
    rw [intervalIntegral.integral_of_le αβ.le, setIntegral_indicator hAm,
      inter_eq_right.mpr inter_subset_right]
  have intB : ∫ t in α..β, gB t = mB := by
    rw [intervalIntegral.integral_of_le αβ.le, setIntegral_indicator hBm,
      inter_eq_right.mpr inter_subset_right]
  have mass : ∫ t in α..β, z t = ∫ t in α..β, w t := by
    simp only [z]
    rw [intervalIntegral.integral_add (iw.sub (igA.const_mul rA)) (igB.const_mul rB),
      intervalIntegral.integral_sub iw (igA.const_mul rA), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intA, intB]
    simp only [rA, rB]
    rw [div_mul_cancel₀ c mApos.ne', div_mul_cancel₀ c mBpos.ne']
    ring
  have key := transfer α β αβ sub z hz band mass
  have hHA : ∀ t, H t * gA t = A.indicator (fun s => H s * w s) t := fun t => by
    by_cases tA : t ∈ A
    · simp only [gA, indicator_of_mem tA]
    · simp only [gA, indicator_of_notMem tA, mul_zero]
  have hHB : ∀ t, H t * gB t = B.indicator (fun s => H s * (1 - w s)) t := fun t => by
    by_cases tB : t ∈ B
    · simp only [gB, indicator_of_mem tB]
    · simp only [gB, indicator_of_notMem tB, mul_zero]
  have iHA : IntervalIntegrable (fun t => H t * gA t) volume α β := by
    simp_rw [hHA]
    exact bounded_intervalIntegrable αβ.le ((hH.mul hw).indicator hAm) (C := C) fun t ht => by
      simp only [indicator]
      split_ifs with h
      · have hw' := hw01 t h.1.1.1
        rw [abs_mul, abs_of_nonneg hw'.1]
        have := hHC t h.1.1.1
        nlinarith [abs_nonneg (H t)]
      · simpa using (abs_nonneg (H α)).trans (hHC α (sub ⟨le_rfl, αβ.le⟩))
  have iHB : IntervalIntegrable (fun t => H t * gB t) volume α β := by
    simp_rw [hHB]
    exact bounded_intervalIntegrable αβ.le ((hH.mul (measurable_const.sub hw)).indicator hBm)
      (C := C) fun t ht => by
        simp only [indicator]
        split_ifs with h
        · have hw' := hw01 t h.1.1.1
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - w t)]
          have := hHC t h.1.1.1
          nlinarith [abs_nonneg (H t)]
        · simpa using (abs_nonneg (H α)).trans (hHC α (sub ⟨le_rfl, αβ.le⟩))
  have split : ∫ t in α..β, H t * (z t - w t) =
      rB * (∫ t in α..β, H t * gB t) - rA * ∫ t in α..β, H t * gA t := by
    have e : (fun t => H t * (z t - w t)) =
        fun t => rB * (H t * gB t) - rA * (H t * gA t) := by
      funext t; simp only [z]; ring
    rw [e, intervalIntegral.integral_sub (iHB.const_mul rB) (iHA.const_mul rA),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have XA : ∫ t in α..β, H t * gA t = ∫ t in A, H t * w t := by
    simp_rw [hHA]
    rw [intervalIntegral.integral_of_le αβ.le, setIntegral_indicator hAm,
      inter_eq_right.mpr inter_subset_right]
  have XB : ∫ t in α..β, H t * gB t = ∫ t in B, H t * (1 - w t) := by
    simp_rw [hHB]
    rw [intervalIntegral.integral_of_le αβ.le, setIntegral_indicator hBm,
      inter_eq_right.mpr inter_subset_right]
  have lowA : p * mA ≤ ∫ t in A, H t * w t := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (wA.const_mul p) HwA hAm fun t ht =>
      mul_le_mul_of_nonneg_right (show p < H t from ht.1.2).le (hw01 t ht.1.1.1).1
  have upB : ∫ t in B, H t * (1 - w t) ≤ q * mB := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on HvB (vB.const_mul q) hBm fun t ht =>
      mul_le_mul_of_nonneg_right (show H t < q from ht.1.2).le
        (by linarith [(hw01 t ht.1.1.1).2])
  rw [split, XA, XB] at key
  have e1 : rA * (p * mA) = c * p := by
    simp only [rA]; field_simp
  have e2 : rB * (q * mB) = c * q := by
    simp only [rB]; field_simp
  have h1 := mul_le_mul_of_nonneg_left lowA rA0
  have h2 := mul_le_mul_of_nonneg_left upB rB0
  rw [e1] at h1
  rw [e2] at h2
  nlinarith [mul_lt_mul_of_pos_left hqp cpos]

/-- I2, measurable version: the clamp rule holds almost everywhere. -/
theorem box_threshold_ae {a b C : ℝ} {H w : ℝ → ℝ} (hH : Measurable H)
    (hHC : ∀ t ∈ Ioo a b, |H t| ≤ C) (hw : Measurable w)
    (hw01 : ∀ t ∈ Ioo a b, 0 ≤ w t ∧ w t ≤ 1)
    (transfer : ∀ α β, α < β → Icc α β ⊆ Ioo a b → ∀ z : ℝ → ℝ, Measurable z →
      (∀ t ∈ Icc α β, 0 ≤ z t ∧ z t ≤ 1) → ∫ t in α..β, z t = ∫ t in α..β, w t →
      0 ≤ ∫ t in α..β, H t * (z t - w t)) :
    ∃ k : ℝ, (∀ᵐ t ∂volume, t ∈ Ioo a b → w t = 0 → k ≤ H t) ∧
      (∀ᵐ t ∂volume, t ∈ Ioo a b → 0 < w t → w t < 1 → H t = k) ∧
      ∀ᵐ t ∂volume, t ∈ Ioo a b → w t = 1 → H t ≤ k := by
  set S₀ := Ioo a b ∩ {t | 0 < w t}
  set S₁ := Ioo a b ∩ {t | w t < 1}
  have cross := fun {p q : ℝ} (h : q < p) => box_no_crossing hH hHC hw hw01 transfer h
  by_cases hS : volume S₀ = 0
  · refine ⟨-C, ae_of_all _ fun t ht _ => by linarith [neg_abs_le (H t), hHC t ht], ?_, ?_⟩
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with t ht hI hp _
      exact absurd ⟨hI, hp⟩ ht
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with t ht hI h1
      exact absurd ⟨hI, show 0 < w t by rw [h1]; norm_num⟩ ht
  set P := {p : ℝ | 0 < volume (S₀ ∩ {t | p < H t})}
  have Pne : P.Nonempty := by
    refine ⟨-C - 1, ?_⟩
    have e : S₀ ∩ {t | -C - 1 < H t} = S₀ := inter_eq_left.mpr fun t ht => by
      have := hHC t ht.1
      show -C - 1 < H t
      linarith [neg_abs_le (H t)]
    show 0 < volume (S₀ ∩ {t | -C - 1 < H t})
    rw [e]; exact pos_iff_ne_zero.mpr hS
  have Pbdd : BddAbove P := by
    refine ⟨C, fun p hp => ?_⟩
    by_contra h
    have e : S₀ ∩ {t | p < H t} = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro ht hlt
      linarith [le_abs_self (H t), hHC t ht.1, not_le.mp h]
    have hp' : 0 < volume (S₀ ∩ {t | p < H t}) := hp
    rw [e, measure_empty] at hp'
    exact lt_irrefl 0 hp'
  set k := sSup P
  have above : volume (S₀ ∩ {t | k < H t}) = 0 := by
    have e : S₀ ∩ {t | k < H t} = ⋃ n : ℕ, S₀ ∩ {t | k + 1 / ((n : ℝ) + 1) < H t} := by
      ext t
      simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion]
      constructor
      · rintro ⟨h0, hk⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hk)
        exact ⟨n, h0, by linarith⟩
      · rintro ⟨n, h0, hn⟩
        exact ⟨h0, by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                      linarith⟩
    rw [e]
    refine measure_iUnion_null fun n => ?_
    by_contra h
    have hmem : k + 1 / ((n : ℝ) + 1) ∈ P := pos_iff_ne_zero.mpr h
    have := le_csSup Pbdd hmem
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have below : volume (S₁ ∩ {t | H t < k}) = 0 := by
    have e : S₁ ∩ {t | H t < k} = ⋃ n : ℕ, S₁ ∩ {t | H t < k - 1 / ((n : ℝ) + 1)} := by
      ext t
      simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion]
      constructor
      · rintro ⟨h1, hk⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hk)
        exact ⟨n, h1, by linarith⟩
      · rintro ⟨n, h1, hn⟩
        exact ⟨h1, by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                      linarith⟩
    rw [e]
    refine measure_iUnion_null fun n => ?_
    have lt : k - 1 / ((n : ℝ) + 1) < k := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨p, hp, hlt⟩ := exists_lt_of_lt_csSup Pne lt
    rcases cross hlt with h | h
    · exact absurd h (pos_iff_ne_zero.mp hp)
    · exact h
  have ae₀ := measure_eq_zero_iff_ae_notMem.mp above
  have ae₁ := measure_eq_zero_iff_ae_notMem.mp below
  refine ⟨k, ?_, ?_, ?_⟩
  · filter_upwards [ae₁] with t ht hI h0
    exact not_lt.mp fun hlt => ht ⟨⟨hI, show w t < 1 by rw [h0]; norm_num⟩, hlt⟩
  · filter_upwards [ae₀, ae₁] with t h₀ h₁ hI hp hl
    exact le_antisymm (not_lt.mp fun hlt => h₀ ⟨⟨hI, hp⟩, hlt⟩)
      (not_lt.mp fun hlt => h₁ ⟨⟨hI, hl⟩, hlt⟩)
  · filter_upwards [ae₀] with t ht hI h1
    exact not_lt.mp fun hlt => ht ⟨⟨hI, show 0 < w t by rw [h1]; norm_num⟩, hlt⟩

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold
