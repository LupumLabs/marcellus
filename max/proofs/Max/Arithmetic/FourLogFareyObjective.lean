import Max.Arithmetic.FourLogObjective
import Max.Arithmetic.FourLogFareySearch

/-!. Componentwise Farey pruning for the crossed logarithmic objective. -/

namespace Max.Arithmetic

open FourLogProjection FourLogDescent FourLogProducer FourLogReduction

set_option autoImplicit false

variable {h : Fin 4 → ℕ} {F σ r : ℝ}

namespace FourLogObjective

/-- Decreasing both exponent magnitudes and both costs preserves the
comparison even when either height floor is active. -/
theorem weighted_mono {s t : Terms} (hs : TwoLog s) (ht : TwoLog t)
    (hF : 0 < F) (hσ : 0 < σ) (hK : 2 ≤ r * σ)
    (hx : s.x.natAbs ≤ t.x.natAbs) (hy : s.y.natAbs ≤ t.y.natAbs)
    (hu : cost h s.u ≤ cost h t.u) (hv : cost h s.v ≤ cost h t.v) :
    weighted h F σ r s ≤ weighted h F σ r t := by
  have mono {u v : Vector4} (le : cost h u ≤ cost h v) : cap h F σ u ≤ cap h F σ v :=
    max_le_max le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast le) hF.le)
  have hU := cap_pos hσ h F s.u
  have hV := cap_pos hσ h F s.v
  have hA := cap_pos hσ h F t.u
  have hB := cap_pos hσ h F t.v
  have prod := mul_le_mul (mono hu) (mono hv) hV.le hA.le
  have mass : beta s (cap h F σ s.u) (cap h F σ s.v) *
      (cap h F σ s.u * cap h F σ s.v) ≤
      1 * (beta t (cap h F σ t.u) (cap h F σ t.v) * (cap h F σ t.u * cap h F σ t.v)) := by
    rw [one_mul, beta_mul s hU hV, beta_mul t hA hB]
    exact add_le_add (mul_le_mul (by exact_mod_cast hx) (mono hu) hU.le (by positivity))
      (mul_le_mul (by exact_mod_cast hy) (mono hv) hV.le (by positivity))
  simpa only [weighted, one_pow, one_mul] using
    compare hσ hK hs ht hU hV hA hB zero_lt_one (le_refl 1) (by simp) prod mass

end FourLogObjective

namespace Farey

open FourLogObjective FourLogSeed FourLogReplay

variable {p q c : Vector4} {E J : ℕ} (s : Seed p q c)

/-- One covered point works for all admissible logarithmic parameters.
It preserves the word checks and cannot increase the product budget. -/
theorem weighted_cover {t : Terms} (ht : WordFits p q c h E t) :
    ∃ l ∈ cover c s.mate, ∃ (k : ℤ) (b : Lift),
      let n := l.eval k
      let w := n.terms c s.mate b
      n.Bounded (min E (supNorm c)) ∧ WordFits p q c h (min E (supNorm c)) w ∧
      w.product h ≤ t.product h ∧
      ∀ {F σ r : ℝ}, 0 < F → 0 < σ → 2 ≤ r * σ → weighted h F σ r w ≤ weighted h F σ r t := by
  obtain ⟨n, hn, b, rfl⟩ := normalize s ht.1.1
  obtain ⟨v, hv, rep, ready, _, _, hx, hy, hu, hw⟩ := dominate_components hn ht.2
  obtain ⟨l, hl, k, rfl⟩ := represented rep
  have hit := Node.candidate s hv b
  have cap := le_min ((max_le_max hx hy).trans ht.1.2)
    ((Node.bounded_iff hv c s.mate b).mp (representative_bound s hv rep))
  refine ⟨l, hl, k, b, (Node.bounded_iff hv c s.mate b).mpr cap,
    ⟨⟨hit, cap⟩, ready⟩, Nat.mul_le_mul hu hw, ?_⟩
  intro F σ r hF hσ hK
  exact weighted_mono ⟨hit.first, hit.second⟩ ⟨ht.1.1.first, ht.1.1.second⟩ hF hσ hK hx hy hu hw

private lemma covered_fits {l : Line} {k : ℤ} {b : Lift} (hl : l ∈ cover c s.mate)
    (hb : (l.eval k).Bounded (min E (supNorm c))) (ok : Ready h ((l.eval k).terms c s.mate b)) :
    WordFits p q c h E ((l.eval k).terms c s.mate b) := by
  have hn : (l.eval k).Adj := ⟨hb.1.1, hb.2.1, cover_unimodular hl k⟩
  have cap := (Node.bounded_iff hn c s.mate b).mp hb
  exact ⟨⟨Node.candidate s hn b, cap.trans (min_le_left _ _)⟩, ok⟩

/-- Both budgets can be tested on the full covered lines. The parameter
ranges over all admissible integers, including interior points. -/
theorem weighted_iff {D : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hK : 2 ≤ r * σ) :
    (∃ t, WordFits p q c h E t ∧ t.product h ≤ J ∧ weighted h F σ r t ≤ D) ↔
    ∃ l ∈ cover c s.mate, ∃ (k : ℤ) (b : Lift),
      let n := l.eval k
      let w := n.terms c s.mate b
      n.Bounded (min E (supNorm c)) ∧ Ready h w ∧ w.product h ≤ J ∧ weighted h F σ r w ≤ D := by
  constructor
  · rintro ⟨t, ht, hj, hd⟩
    obtain ⟨l, hl, k, b, hb, fit, prod, obj⟩ := weighted_cover s ht
    exact ⟨l, hl, k, b, hb, fit.2, prod.trans hj, (obj hF hσ hK).trans hd⟩
  · rintro ⟨l, hl, k, b, hb, ok, hj, hd⟩
    exact ⟨_, covered_fits s hl hb ok, hj, hd⟩

/-- A logarithmic lower bound under the product budget is universal
exactly when it holds on each covered line. -/
theorem weighted_lower_iff {D : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hK : 2 ≤ r * σ) :
    (∀ t, WordFits p q c h E t → t.product h ≤ J → D ≤ weighted h F σ r t) ↔
    ∀ l ∈ cover c s.mate, ∀ (k : ℤ) (b : Lift),
      let n := l.eval k
      let w := n.terms c s.mate b
      n.Bounded (min E (supNorm c)) → Ready h w → w.product h ≤ J → D ≤ weighted h F σ r w := by
  constructor
  · intro all l hl k b
    dsimp only
    intro hb ok hj
    exact all _ (covered_fits s hl hb ok) hj
  · intro lines t ht hj
    obtain ⟨l, hl, k, b, hb, fit, prod, obj⟩ := weighted_cover s ht
    exact (lines l hl k b hb fit.2 (prod.trans hj)).trans (obj hF hσ hK)

end Farey

end Max.Arithmetic
