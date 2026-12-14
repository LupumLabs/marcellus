import Mhd.Kyp.Hall.Locality.LocalAttainment
import Mhd.Kyp.Hall.Locality.RateMix

/-!
# Recovering strict performance at a fixed radius

Translation averaging puts a weak witness in the same linear family
as a strict one. Mixing their rate-scaled offsets preserves that family.
A positive share of the strict witness suffices at any larger rate.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle Recovery

variable {m R : ℕ} {l q L : ℝ}

private theorem mix_mem (w : Weights l q L) {B D : Storage m}
    (hb : B ∈ radiusFamily m R) (hd : D ∈ radiusFamily m R) :
    w.mix B D ∈ radiusFamily m R := by
  have hi : (1 : Storage m) ∈ radiusFamily m R := by
    refine ⟨fun i j h => ?_,fun x hx => by simpa,fun x y _ _ => by simp⟩
    have hn : i ≠ j := by rintro rfl; simp [distance] at h
    exact Matrix.one_apply_ne hn
  let V := radiusFamily m R
  exact V.add_mem (V.add_mem (V.smul_mem _ hb) (V.smul_mem _ hd)) (V.smul_mem _ hi)

theorem Recovery.Weights.mix_performance [NeZero (2*m)] (w : Weights l q L)
    (B D : Storage m) (x : State m) (c : ℝ) :
    (1-w.share)*performance c l B x + w.share*performance c q D x ≤
      performance c L (w.mix B D) x := by
  let cost (A : Storage m) (i : Fin (2*m)) :=
    ((A *ᵥ x) (2,i)-6/5*x (2,i))^2 + ((A *ᵥ x) (3,i)-6/5*x (3,i))^2
  have ch (i : Index m) :
      ((w.mix B D *ᵥ x) i - 6/5*x i)^2 ≤
      (1-w.share)*((B *ᵥ x) i - 6/5*x i)^2 + w.share*((D *ᵥ x) i - 6/5*x i)^2 := by
    refine le_of_eq_of_le ?_ (w.penalty _ _)
    simp only [Weights.mix,add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have bound : ∑ i, cost (w.mix B D) i ≤
      (1-w.share)*(∑ i, cost B i) + w.share*(∑ i, cost D i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold cost
    linarith only [ch (2,i),ch (3,i)]
  have exchange : L*((w.mix B D *ᵥ x) ⬝ᵥ G c x) =
      (1-w.share)*l*((B *ᵥ x) ⬝ᵥ G c x) + w.share*q*((D *ᵥ x) ⬝ᵥ G c x) := by
    simp only [Weights.mix,add_mulVec,smul_mulVec,one_mulVec,add_dotProduct,
      smul_dotProduct,smul_eq_mul,generator_orthogonal,mul_zero,add_zero]
    rw [mul_add,← mul_assoc,← mul_assoc L w.right,w.left_eq,w.right_eq]
  unfold performance
  unfold cost at bound
  linarith only [bound,exchange]

/-- Both the weak and strict rates can come from site-dependent storage. -/
theorem local_strict_of_weak (hw : l ∈ localWeakRates m R)
    (ht : (localStrictRates m R).Nonempty) (hL : l < L) : L ∈ localStrictRates m R := by
  obtain ⟨hl,inst,B,hr,hs,hw⟩ := hw
  obtain ⟨A,ha,hp,hs',hw'⟩ := weak_average hr hs hw
  obtain ⟨q,_,_,D,hd,had,hst⟩ := ht
  let w := Weights.of_lt hl hL q
  have h : Strict 0 L (w.mix A D) := by
    intro x hx hn
    exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr w.below.le) (hw' x hx))
      (mul_pos w.positive (hst x hx hn))) (w.mix_performance A D x 0)
  obtain ⟨hr',hy⟩ := mix_mem w (m := m) (R := R) (B := A) (D := D)
    ⟨ha,hp,hs'⟩ ⟨hd,had.preserves,had.symmetric⟩
  exact ⟨hl.trans hL,inst,_,hr',h.weak.admissible_iff.mpr hy,h⟩

theorem local_weak_mono (hw : l ∈ localWeakRates m R) (hL : l ≤ L) :
    L ∈ localWeakRates m R := by
  rcases hL.eq_or_lt with rfl|hlL
  · exact hw
  obtain ⟨hl,inst,B,hr,hs,hw⟩ := hw
  obtain ⟨A,ha,hp,hs',hw'⟩ := weak_average hr hs hw
  let w := Weights.of_lt hl hlL l
  have hf : A ∈ radiusFamily m R := ⟨ha,hp,hs'⟩
  obtain ⟨hr',_,hs''⟩ := mix_mem w hf hf
  refine ⟨hl.trans hlL,inst,_,hr',hs'',fun x hx => ?_⟩
  have h := hw' x hx
  exact (add_nonneg (mul_nonneg (sub_nonneg.mpr w.below.le) h)
    (mul_nonneg w.positive.le h)).trans (w.mix_performance A A x 0)

end
end Mhd.Kyp.Hall.Model.Cycle
