import Mhd.Frontiers.HallLiveLocality
import Mhd.Frontiers.HallSplitThreshold

/-! Exact finite rates for nearest-neighbor storage symmetric on live
inputs. Requiring ambient symmetry gives the common threshold instead. -/

namespace Mhd.HallSixLayer.Locality
noncomputable section
open HallContrast

/-- The extension is linear on all inputs. Only live inputs are tested. -/
def Nearest (s : Bool) (c l : ℝ) : Prop :=
  0 < l ∧ ∃ B : State →ₗ[ℝ] State, RangeOne B ∧ Feasible s c l B

variable {c l : ℝ} {s : Bool}

theorem nearest_iff :
    Nearest s c l ↔ 0 < l ∧ ∃ P : SplitDesign,
      if s then P.Strict c (l^2)⁻¹ else P.Weak c (l^2)⁻¹ := by
  unfold Nearest
  refine and_congr_right fun hl => ?_
  rw [linear_iff,live_iff s c hl]
  constructor
  · rintro ⟨p,q,hp,hq,hz,hw⟩
    let P : SplitDesign := ⟨p,q.X,q.Y⟩
    have he : P.fast = q := by simp [P,SplitDesign.fast,hz,hw]
    rw [← he] at hq
    exact ⟨P,by cases s <;> exact ⟨hp.1,hp.2,hq⟩⟩
  · rintro ⟨P,h⟩
    refine ⟨P.slow,P.fast,?_,?_,rfl,rfl⟩
    · cases s <;> exact ⟨h.1,h.2.1⟩
    · cases s <;> exact h.2.2

theorem Nearest.weak (h : Nearest s c l) : Nearest false c l := by
  obtain ⟨hl,P,hp⟩ := nearest_iff.mp h
  exact nearest_iff.mpr ⟨hl,P,by cases s; exact hp; exact SplitDesign.Strict.weak hp⟩

theorem Nearest.rate_gap (h : Nearest s c l) : 3/8 ≤ l^2*(splitCritical-c) := by
  obtain ⟨hl,P,hp⟩ := nearest_iff.mp h.weak
  exact SplitDesign.Weak.rate_gap hp hl

theorem nearest_at_rate (hc : 0 ≤ c) (hl : 0 < l) (hg : 10^7 ≤ l^2*(splitCritical-c)) :
    Nearest true c l :=
  nearest_iff.mpr ⟨hl,split_strict_at_rate hc hl hg⟩

theorem finite_nearest_iff (s : Bool) (hc : 0 ≤ c) :
    (∃ l, Nearest s c l) ↔ c < splitCritical := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨hl,_,hp⟩ := nearest_iff.mp h.weak
    exact SplitDesign.Weak.lt_critical hp hl
  · intro hu
    obtain ⟨l,hl,hp⟩ := split_finite hc hu
    have h : Nearest true c l := nearest_iff.mpr ⟨hl,hp⟩
    exact ⟨l,by cases s; exact h.weak; exact h⟩

/-- Minimum over positive rates. Use the specification on the feasible interval. -/
def minimumRate (c : ℝ) := sInf {l | Nearest false c l}

theorem minimumRate_spec (hc : 0 ≤ c) (hu : c < splitCritical) :
    2 < minimumRate c ∧ (∀ l, Nearest false c l ↔ minimumRate c ≤ l) ∧
      (∀ l, Nearest true c l ↔ minimumRate c < l) := by
  obtain ⟨m,hm,Q,hq⟩ := split_finite hc hu
  obtain ⟨L,hL,⟨P,hp⟩,hmin⟩ := least_of_closed_region
    (F := fun c ε => ∃ P : SplitDesign, P.Weak c ε) SplitDesign.region_compact hc
    ⟨m,(hq.weak.two_lt hm).le,Q,hq.weak⟩
  have hl : 0 < L := by linarith only [hL]
  have least : IsLeast {l | Nearest false c l} L := by
    refine ⟨nearest_iff.mpr ⟨hl,P,hp⟩,?_⟩
    intro l h
    obtain ⟨hl,R,hr⟩ := nearest_iff.mp h
    exact hmin l (SplitDesign.Weak.two_lt hr hl).le ⟨R,hr⟩
  have above (l : ℝ) (h : L < l) : Nearest true c l := by
    obtain ⟨t,ht,ht',hb⟩ := SplitDesign.mix_weight hl h m
    exact nearest_iff.mpr ⟨hl.trans h,_,hp.mix_rate hq hl hm (hl.trans h) ht ht' hb⟩
  rw [minimumRate,least.csInf_eq]
  refine ⟨hp.two_lt hl,fun l => ⟨fun h => least.2 h,?_⟩,fun l => ⟨?_,above l⟩⟩
  · intro h
    rcases h.eq_or_lt with rfl|h
    · exact least.1
    · exact (above l h).weak
  · intro h
    obtain ⟨hr,R,hs⟩ := nearest_iff.mp h
    obtain ⟨n,hn,hn',hR⟩ := SplitDesign.Strict.lower_rate hs hr
    have h' : Nearest false c n := nearest_iff.mpr ⟨hn',R,hR.weak⟩
    exact (least.2 h').trans_lt hn

end
end Mhd.HallSixLayer.Locality
