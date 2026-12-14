import Max.Arithmetic.FourLogWordSearch

/-!. One affine family can realize a strict drop at every cap. -/

namespace Max.Arithmetic.FourLogCapProfile

open FourLogProjection FourLogDescent FourLogMinors FourLogProducer FourLogSaturation
open FourLogSeed FourLogReplay FourLogWidth

set_option autoImplicit false

def p : Vector4 := ![1, 0, 0, 0]
def q : Vector4 := ![0, 1, 0, 0]
def target (n : ℕ) : Vector4 := ![1, n, 0, 0]
def weights : Fin 4 → ℕ := fun _ => 1

/-- One shear of the coordinate basis, with the same signs and order at every cap. -/
def witness (n k : ℕ) : Terms := ⟨q, target (n - k), k, 1⟩

variable {n E k J : ℕ} {t : Terms}

theorem witness_shift (hn : k ≤ n) :
    witness n k = (witness n 0).shift (-(k : ℤ)) := by
  simp only [witness, Terms.shift, Terms.mk.injEq, Nat.sub_zero, mul_one, Nat.cast_zero,
    zero_sub, neg_neg, true_and, and_true]
  funext i
  fin_cases i <;> simp [combine, q, target]
  omega

private lemma in_plane (m : ℕ) : InPlane p q (target m) := by
  refine ⟨1, 1, m, one_ne_zero, ?_⟩
  intro i
  fin_cases i <;> simp [p, q, target, combine]

theorem witness_fits (hk : 0 < k) (hn : k ≤ n) :
    Fits p q (target n) k (witness n k) := by
  have hc : content q (target (n - k)) = 1 := by simp [content, minor, q, target]
  have hq : InPlane p q q := ⟨1, 0, 1, one_ne_zero, by simp [combine]⟩
  refine ⟨⟨spans_of_content (by decide) hq (in_plane _) hc, hc, ?_, ?_, one_ne_zero, ?_⟩, ?_⟩
  · funext i
    fin_cases i <;> simp [witness, Terms.relation, q, target, combine]
    omega
  · change (k : ℤ) ≠ 0
    omega
  · simp [witness]
  · simp [witness]; omega

theorem witness_product (n k : ℕ) : (witness n k).product weights = n - k + 1 := by
  simp [witness, Terms.product, cost, weights, target, q, add_comm]

private lemma tail {u : Vector4} (hu : InPlane p q u) : u 2 = 0 ∧ u 3 = 0 := by
  obtain ⟨d, x, y, hd, he⟩ := hu
  simpa [combine, p, q, hd] using And.intro (he 2) (he 3)

private lemma column {u : Vector4} (hu : u 0 ≠ 0)
    (he : ((n : ℤ) * u 0 - u 1).natAbs ≤ E) : n - E + 1 ≤ cost weights u := by
  have ht := Int.natAbs_add_le ((n : ℤ) * u 0 - u 1) (u 1)
  rw [sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at ht
  have hm := Nat.mul_le_mul_left n (Int.natAbs_pos.mpr hu)
  simp only [cost, weights, mul_one]
  omega

private lemma first_lower (ht : Fits p q (target n) E t) (hz : t.u 0 ≠ 0) :
    n - E + 1 ≤ t.product weights := by
  obtain ⟨⟨hs, hc, hr, _, _, _⟩, hb⟩ := ht
  obtain ⟨hu, hu'⟩ := tail ((hs t.u).mpr ⟨1, 0, by funext i; simp [combine]⟩)
  obtain ⟨hv, hv'⟩ := tail ((hs t.v).mpr ⟨0, 1, by funext i; simp [combine]⟩)
  simp [content, minor, hu, hu', hv, hv'] at hc
  have h0 : t.x * t.u 0 + t.y * t.v 0 = 1 := congrFun hr 0
  have h1 : t.x * t.u 1 + t.y * t.v 1 = (n : ℤ) := congrFun hr 1
  have sv : 1 ≤ cost weights t.v := by
    by_cases h : t.v 0 = 0 ∧ t.v 1 = 0
    · simp [h.1, h.2] at hc
    simp only [cost, weights, mul_one]
    omega
  have he : (n : ℤ) * t.u 0 - t.u 1 = t.y * (t.u 0 * t.v 1 - t.u 1 * t.v 0) := by
    calc
      _ = (t.x * t.u 1 + t.y * t.v 1) * t.u 0 -
          (t.x * t.u 0 + t.y * t.v 0) * t.u 1 := by rw [h1, h0, one_mul]
      _ = _ := by ring
  have hl : ((n : ℤ) * t.u 0 - t.u 1).natAbs ≤ E := by
    rw [he, Int.natAbs_mul, hc, mul_one]
    omega
  simpa [Terms.product] using Nat.mul_le_mul (column hz hl) sv

/-- Every exact competitor obeys the bound, before applying word checks. -/
theorem lower (ht : Fits p q (target n) E t) : n - E + 1 ≤ t.product weights := by
  by_cases hu : t.u 0 = 0
  · have hv : t.v 0 ≠ 0 := by
      have h0 : t.x * t.u 0 + t.y * t.v 0 = 1 := congrFun ht.1.relation 0
      intro hz
      simp [hu, hz] at h0
    rw [← swap_product]
    exact first_lower ht.swap hv
  exact first_lower ht hu

theorem target_fits (hw : n < 2 ^ 127) (i) : fits (target n i) := by
  fin_cases i <;> simp [target, fits]
  omega

theorem witness_word (hk : 0 < k) (hn : k ≤ n) (hw : n < 2 ^ 127) :
    WordFits p q (target n) weights k (witness n k) := by
  have hv := target_fits (show n - k < 2 ^ 127 by omega)
  refine ⟨witness_fits hk hn, ⟨?_, ?_, ?_, hv⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change fits (k : ℤ)
    unfold fits
    omega
  · exact (by decide : fits 1)
  · exact (by decide : ∀ i, fits (q i))
  · exact (by decide : cost weights q < 2 ^ 128)
  · simp [cost, weights, witness, target]
    omega
  · intro i
    fin_cases i <;> simp [witness, q, fits]
    omega
  · simpa [witness] using hv
  · intro i j _
    fin_cases i <;> simp [witness, q, hv, show fits 0 by decide]
  · intro i j _
    fin_cases i <;> fin_cases j <;> simp [minor, witness, q, target, fits]

/-- No width restriction for the mathematical profile. Truncating the subtraction
also covers every cap above the last strict decrease. -/
theorem exact_profile (hn : 0 < n) (he : 0 < E) :
    Optimum p q (target n) weights E (witness n (min E n)) ∧
      (witness n (min E n)).product weights = n - E + 1 := by
  obtain ⟨ht, hb⟩ := witness_fits (lt_min he hn) (min_le_right E n)
  have hp : (witness n (min E n)).product weights = n - E + 1 := by
    rw [witness_product]
    omega
  exact ⟨⟨⟨ht, hb.trans (min_le_left _ _)⟩, fun _ hu => hp.le.trans (lower hu)⟩, hp⟩

theorem word_profile (hn : 0 < n) (hw : n < 2 ^ 127) (he : 0 < E) :
    WordOptimum p q (target n) weights E (witness n (min E n)) ∧
      (witness n (min E n)).product weights = n - E + 1 ∧ n - E + 1 < 2 ^ 128 := by
  obtain ⟨ht, hp⟩ := exact_profile hn he
  have hr := (witness_word (lt_min he hn) (min_le_right E n) hw).2
  exact ⟨⟨⟨ht.fits, hr⟩, fun u hu => ht.minimum u hu.1⟩, hp, by omega⟩

theorem word_threshold (hn : 0 < n) (hw : n < 2 ^ 127) :
    WordFeasible p q (target n) weights E J ↔ 0 < E ∧ n - E + 1 ≤ J := by
  constructor
  · rintro ⟨t, ht, hj⟩
    have hx := ht.1.1.first
    have hb := ht.1.2
    exact ⟨by omega, (lower ht.1).trans hj⟩
  · rintro ⟨he, hj⟩
    obtain ⟨ho, hp, _⟩ := word_profile hn hw he
    exact ⟨_, ho.fits, hp.le.trans hj⟩

/-- Both orders are optimal at every positive cap. An arbitrary selector
can change order at every step while using exactly the same affine run. -/
theorem tied_order (hn : 0 < n) (hw : n < 2 ^ 127) (he : 0 < E) :
    let w := witness n (min E n)
    WordOptimum p q (target n) weights E w ∧
    WordOptimum p q (target n) weights E w.swap ∧ w ≠ w.swap := by
  intro w
  have ho := (word_profile hn hw he).1
  have hs : Ordered w.swap := by
    intro i j _
    fin_cases i <;> fin_cases j <;> simp [w, witness, Terms.swap, minor, q, target, fits]
  refine ⟨ho, ⟨⟨ho.fits.1.swap, ho.fits.2.swap hs⟩, ?_⟩, ?_⟩
  · intro u hu
    rw [swap_product]
    exact ho.minimum u hu
  · intro eq
    have : (0 : ℤ) = 1 := congrArg (fun t => t.u 0) eq
    contradiction

/-- All optimal products drop, regardless of which tied witnesses are selected. -/
theorem strict_drop {F : ℕ} {u : Terms} (hef : E < F) (hfn : F ≤ n)
    (hw : n < 2 ^ 127) (ht : WordOptimum p q (target n) weights E t)
    (hu : WordOptimum p q (target n) weights F u) : u.product weights < t.product weights := by
  obtain ⟨ho, hp, _⟩ := word_profile (by omega : 0 < n) hw (by omega : 0 < F)
  have := hu.minimum _ ho.fits
  have := lower ht.fits.1
  omega

end Max.Arithmetic.FourLogCapProfile
