import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixStabilizer
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixAvoid

/-! # The additive zero estimate in dimension three

On the first summand every nonzero linear form must take more than d
values. On the second, projection along any one direction must preserve
more than d² points. A nonzero polynomial of degree d vanishing on all
triple sums then forces at most d³ points in the last summand.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixAdditive

open MvPolynomial SixDegree SixPrime SixShift SixFactors

set_option autoImplicit false
noncomputable section

variable {f g : Poly} {A B C₀ : Finset Point} {x : Point} {J : Ideal Poly} {d e : ℕ}

/-- A subset larger than d survives projection along u, for every u. -/
def Spread (B : Finset Point) (d : ℕ) : Prop :=
  ∀ u : Point, ∃ s ⊆ B, d < s.card ∧
    ∀ a ∈ s, ∀ b ∈ s, ∀ t : ℚ, a - b = t • u → a = b

theorem wide_mono (h : Wide A d) (le : e ≤ d) : Wide A e :=
  fun c hc => le.trans_lt (h c hc)

theorem spread_mono (h : Spread B d) (le : e ≤ d) : Spread B e := by
  intro u
  obtain ⟨s, hs, big, inj⟩ := h u
  exact ⟨s, hs, le.trans_lt big, inj⟩

theorem flat (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (h : J ∈ (equations f g).minimalPrimes) (hx : J ≤ point x) :
    ∃ u : Point, ∀ v, moved v J = J → ∃ t : ℚ, v = t • u := by
  by_cases some : ∃ u, moved u J = J ∧ u ≠ 0
  · obtain ⟨u, hu, ne⟩ := some
    exact ⟨u, fun _ hv => SixStabilizer.scalar hf hg cop h.isPrime h.le hx hu hv ne⟩
  refine ⟨0, fun v hv => ⟨0, ?_⟩⟩
  rw [zero_smul]
  exact by_contra fun ne => some ⟨v, hv, ne⟩

/-- At least one translate of one of the equations cuts the chosen component. -/
theorem cut (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (h : J ∈ (equations f g).minimalPrimes) (hx : J ≤ point x)
    (hb : Spread B (f.totalDegree * g.totalDegree)) :
    ∃ b ∈ B, shift b f ∉ J ∨ shift b g ∉ J := by
  classical
  by_contra! all
  obtain ⟨u, hu⟩ := flat hf hg cop h hx
  obtain ⟨s, hs, big, inj⟩ := hb u
  have sep : Set.InjOn (fun b => moved b J) (s : Set Point) := by
    intro a ha b hbe eq
    obtain ⟨t, ht⟩ := hu _ (difference eq)
    exact inj a ha b hbe t ht
  have small := orbit hf hg cop h hx (s := s) (fun b key => all _ (hs key))
  rw [Finset.card_image_iff.mpr sep] at small
  exact big.not_ge small

theorem pair_bound (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (df : f.totalDegree ≤ d) (dg : g.totalDegree ≤ d) (hb : Spread B (d ^ 2)) (zero : 0 ∈ B)
    (zf : ∀ b ∈ B, ∀ c ∈ C₀, eval (c + b) f = 0)
    (zg : ∀ b ∈ B, ∀ c ∈ C₀, eval (c + b) g = 0) : C₀.card ≤ d ^ 3 := by
  have le : f.totalDegree * g.totalDegree ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul df dg
  rw [pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_right d le)
  apply SixCut.points hf hg cop
  · exact fun c hc => by simpa using zf 0 zero c hc
  · exact fun c hc => by simpa using zg 0 zero c hc
  rintro K h ⟨x, _, hx⟩
  obtain ⟨b, key, ne | ne⟩ := cut hf hg cop h hx (spread_mono hb le)
  · exact ⟨shift b f, ne, (SixTop.translation b f).le.trans df,
      fun c hc _ => by rw [eval_shift, zf _ key _ hc]⟩
  exact ⟨shift b g, ne, (SixTop.translation b g).le.trans dg,
    fun c hc _ => by rw [eval_shift, zg _ key _ hc]⟩

theorem bound (hf : f ≠ 0) (df : f.totalDegree ≤ d)
    (ha : Wide A d) (hb : Spread B (d ^ 2)) (za : 0 ∈ A) (zb : 0 ∈ B)
    (hz : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C₀, eval (c + b + a) f = 0) :
    C₀.card ≤ d ^ 3 := by
  obtain ⟨g, hg, cop, dg, zg⟩ := SixAvoid.pair hf (wide_mono ha df) za hz
  exact pair_bound hf hg cop df (dg.trans df) hb zb
    (fun b key c hc => by simpa using hz 0 za b key c hc) zg

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixAdditive
