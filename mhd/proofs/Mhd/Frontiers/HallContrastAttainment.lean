import Mhd.Frontiers.HallContrastClassification
import Mhd.Frontiers.HallRateRegion

/-!
# Attainment of the common Hall rate threshold

The squared rate enters linearly after introducing one scalar test
variable for the rank-one penalty. Blending a weak design with any strict
one thus gives strict feasibility at every larger rate. The slow block
tests give uniform storage margins, so compactness of the normalized
designs yields attainment even with the open storage interval.
-/

namespace Mhd.HallContrast
noncomputable section

variable {p q : Design} {c l m n t : ℝ}

theorem Common.two_lt (h : Common false c l) : 2 < l := by
  obtain ⟨p,hp⟩ := necessary h
  exact SplitDesign.Weak.two_lt (P := .common p) (c := c) hp h.1

/-- A positive weight on a strict design suffices as long as the
interpolated squared rate stays below the requested squared rate. -/
theorem Weak.mix_rate (hp : Weak p c (l^2)⁻¹) (hq : Strict q c (m^2)⁻¹)
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (ht : 0 < t) (ht' : t ≤ 1) (hr : (1-t)*l^2 + t*m^2 ≤ n^2) :
    Strict (blend p q t) c (n^2)⁻¹ :=
  SplitDesign.Weak.mix_rate (P := .common p) (Q := .common q) (c := c) hp hq hl hm hn ht ht' hr

theorem Weak.strict_above (hp : Weak p c (l^2)⁻¹) (hc : 0 ≤ c) (hl : 0 < l)
    (hln : l < n) : ∃ q, Strict q c (n^2)⁻¹ := by
  have h := penalized_lt_critical hc (inv_pos.mpr (sq_pos_of_pos hl)) hp
  obtain ⟨m,hm⟩ := (finite_strict_iff hc).mpr h
  obtain ⟨q,hq⟩ := necessary_strict hm
  obtain ⟨t,ht₀,ht₁,hr⟩ := SplitDesign.mix_weight hl hln m
  exact ⟨_,hp.mix_rate hq hl hm.1 (hl.trans hln) ht₀ ht₁ hr⟩

private theorem least_rate (hc : 0 ≤ c) (h : c < critical) :
    ∃ L, Common false c L ∧ ∀ l, Common false c l → L ≤ l := by
  obtain ⟨m,hm⟩ := (finite_weak_iff hc).mpr h
  obtain ⟨L,hL,hp,hmin⟩ := least_of_closed_region
    (F := fun c ε => ∃ p, Weak p c ε) SplitDesign.common_region_compact hc
    ⟨m,hm.two_lt.le,necessary hm⟩
  exact ⟨L,(weak_iff (by linarith only [hL])).mpr hp,
    fun l hl => hmin l hl.two_lt.le (necessary hl)⟩

theorem Common.strict_below (h : Common true c l) :
    ∃ m < l, Common true c m := by
  obtain ⟨p,hp⟩ := necessary_strict h
  obtain ⟨m,hml,hm,hs⟩ :=
    SplitDesign.Strict.lower_rate (P := .common p) (c := c) hp h.1
  exact ⟨m,hml,(strict_iff hm).mpr ⟨p,hs⟩⟩

/-- The weak and strict admissible rates have the same endpoint. Only
the weak convention admits storage exactly at the endpoint. -/
theorem rate_threshold_all (hc : 0 ≤ c) (h : c < critical) :
    ∃ L : ℝ, 2 < L ∧ (∀ l : ℝ, Common false c l ↔ L ≤ l) ∧
      (∀ l : ℝ, Common true c l ↔ L < l) := by
  obtain ⟨L,hL,hmin⟩ := least_rate hc h
  refine ⟨L,hL.two_lt,fun l => ⟨hmin l,hL.mono⟩,fun l => ⟨?_,?_⟩⟩
  · intro hs
    obtain ⟨m,hml,hm⟩ := hs.strict_below
    exact (hmin m hm.weak).trans_lt hml
  · intro hlt
    obtain ⟨p,hp⟩ := necessary hL
    exact (strict_iff (hL.1.trans hlt)).mpr (hp.strict_above hc hL.1 hlt)

/-- For contrasts at least 13/25 the numerical exclusion also applies
to the attained rate. -/
theorem rate_threshold (hc : 13/25 ≤ c) (h : c < critical) :
    ∃ L : ℝ, slowRate < L ∧ (∀ l : ℝ, Common false c l ↔ L ≤ l) ∧
      (∀ l : ℝ, Common true c l ↔ L < l) := by
  obtain ⟨L,_,hw,hs⟩ := rate_threshold_all (by linarith only [hc]) h
  refine ⟨L,?_,hw,hs⟩
  by_contra! hle
  obtain ⟨p,hp⟩ := necessary (((hw L).mpr le_rfl).mono hle)
  exact slow_excluded ⟨p,hp.interpolate (by norm_num) hc⟩

end
end Mhd.HallContrast
