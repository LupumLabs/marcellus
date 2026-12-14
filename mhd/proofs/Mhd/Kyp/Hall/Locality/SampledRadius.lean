import Mhd.Kyp.Hall.Locality.RadiusCost
import Mhd.Kyp.Hall.Locality.SampledConstruction
import Mhd.Kyp.Hall.Locality.SampledDual

/-!
# The physical radius up to two sites

At zero contrast, minimize the physical radius over all finite positive
rates. Both the weak and the strict minima are within two sites of twice
the least degree passing the sampled scalar test. The scalar degree can
equivalently be tested by the masses on subsets of the cosine grid.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Mhd.HallCycle

variable {m d R : ℕ}

/-- Arbitrary site dependence, no window and either sign of rate. -/
theorem necessary [NeZero (2*m)] (hm : 3 ≤ m) {B : Storage m} {l : ℝ}
    (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B) : 2*scalarDegree m ≤ R+2 := by
  have h : Passes m (R/2+1) := (passes_iff _ _).mpr fun _ => mass_gt_six hm hs hw hb
  have hd : scalarDegree m ≤ R/2+1 := Nat.sInf_le (s := {d | Passes m d}) h
  omega

theorem sufficient (hm : 3 ≤ m) (h : Passes m d) : (localStrictRates m (2*d)).Nonempty := by
  haveI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨a,ha,hs⟩ := h
  obtain ⟨l,B,hl,hB⟩ := strict_of_samples hm ha hs
  exact ⟨l,hl,inferInstance,B,hB⟩

/-- Any feasible weak radius becomes strictly feasible after increasing
it by at most two sites, allowing a change of rate. -/
theorem strict_at_two_more (hm : 3 ≤ m) (h : (localWeakRates m R).Nonempty) :
    (localStrictRates m (R+2)).Nonempty := by
  obtain ⟨_,_,_,_,hb,hs,hw⟩ := h
  have hd := necessary hm hs hw hb
  obtain ⟨l,hl,inst,B,hr,hB⟩ := sufficient hm (passes_min m)
  exact ⟨l,hl,inst,B,fun i j hij => hr i j (by omega),hB⟩

def weakRadius (m : ℕ) := sInf {R | (localWeakRates m R).Nonempty}
def strictRadius (m : ℕ) := sInf {R | (localStrictRates m R).Nonempty}

/-- Both minima are attained, with the same scalar bracket at every size. -/
theorem radius_bracket (hm : 3 ≤ m) :
    (localWeakRates m (weakRadius m)).Nonempty ∧
    (localStrictRates m (strictRadius m)).Nonempty ∧
    2*scalarDegree m ≤ weakRadius m + 2 ∧
    weakRadius m ≤ strictRadius m ∧ strictRadius m ≤ 2*scalarDegree m := by
  have h := sufficient hm (passes_min m)
  have st : (localStrictRates m (strictRadius m)).Nonempty :=
    Nat.sInf_mem (show {R | (localStrictRates m R).Nonempty}.Nonempty from ⟨_,h⟩)
  have wk := st.mono (local_subset _ _)
  have wh : (localWeakRates m (weakRadius m)).Nonempty :=
    Nat.sInf_mem (show {R | (localWeakRates m R).Nonempty}.Nonempty from ⟨_,wk⟩)
  refine ⟨wh,st,?_,Nat.sInf_le (s := {R | (localWeakRates m R).Nonempty}) wk,
    Nat.sInf_le (s := {R | (localStrictRates m R).Nonempty}) h⟩
  obtain ⟨_,_,_,_,hb,hs,hw⟩ := wh
  exact necessary hm hs hw hb

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
