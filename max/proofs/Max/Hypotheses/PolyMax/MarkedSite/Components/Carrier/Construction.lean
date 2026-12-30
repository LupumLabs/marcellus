import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Code
import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Rank

/-! # Finding three separating contacts

In a sample where two ratios to different companions cannot both
have finite image, at least one companion in the first contact has
a varying ratio to the marked site. Apply contact extraction to that
ratio and its reciprocal to obtain the next two sections.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open Electrostatics Electrostatics.SevenSystem Freezing Module Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {q : ι → ℝ}
  {i j : ι} {S : Set Space} {h : Form}

def ratios (p : ι → Space) (S : Set Space) (i j : ι) :=
  (fun x => dist x (p i)^2 / dist x (p j)^2) '' S

theorem reversed (many : (ratios p S i j).Infinite) : (ratios p S j i).Infinite := by
  intro fin
  refine many ((fin.image (fun v => v⁻¹)).subset ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,inv_div ..⟩

/-- At each site at most one other label may have finite ratio image. -/
def Spread (p : ι → Space) (S : Set Space) : Prop :=
  ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k →
    (ratios p S j i).Infinite ∨ (ratios p S k i).Infinite

private theorem partners {A : Finset ι} (size : 4 ≤ A.card) (hit : i ∈ A) :
    ∃ j k, j ∈ A ∧ k ∈ A ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  classical
  obtain ⟨j,hj,k,hk,jk⟩ := Finset.one_lt_card.mp
    (show 1 < (A.erase i).card by rw [Finset.card_erase_of_mem hit]; omega)
  obtain ⟨ji,hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨ki,hk⟩ := Finset.mem_erase.mp hk
  exact ⟨j,k,hj,hk,ji.symm,ki.symm,jk⟩

variable [Fintype ι]

private theorem contact_block (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ex : ∀ x ∈ S, Exceptional p q x ∧ Kelvin.potential p q x = 0)
    (cut : ∀ x ∈ S, value x h = 0) (many : (ratios p S i j).Infinite) :
    ∃ a b, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧ h ∈ block p i a b ∧ site (p j) ∉ block p i a b := by
  let e := stdOrthonormalBasis ℝ Space
  obtain ⟨r,hit,nr,null,A,charged,hi,miss,mem⟩ := contact_of_ratio e (equation e h) hp hq ex
    (fun x hx => by change pairing e _ h = 0; rw [pairing_encode,cut _ hx,Complex.ofReal_zero]) many
  obtain ⟨a,b,ha,hb,ia,ib,ab⟩ := partners charged.four hi
  have belong (k) (hk : k ∈ A) : site (p k) ∈ LinearMap.ker (pairing e r) := by
    rw [LinearMap.mem_ker,pairing_site]
    exact (mem _).mp hk
  have eq : block p i a b = LinearMap.ker (pairing e r) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [block,Submodule.span_le]
      rintro _ (rfl|rfl|rfl)
      · exact belong _ hi
      · exact belong _ ha
      · exact belong _ hb
    rw [block,rank_three (hp.ne ia) (hp.ne ib) (hp.ne ab)]
    exact rank_le nr null (hp.ne ia) ((mem _).mp hi) ((mem _).mp ha)
  refine ⟨a,b,ia,ib,ab,eq.symm ▸ (show h ∈ LinearMap.ker (pairing e r) from hit),?_⟩
  rw [eq,LinearMap.mem_ker,pairing_site]
  exact mt (mem _).mpr miss

private theorem size (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : ι)
    (inh : S.Nonempty) (ex : ∀ x ∈ S, Exceptional p q x ∧ Kelvin.potential p q x = 0) :
    4 ≤ (Finset.univ : Finset ι).card := by
  obtain ⟨x,hx⟩ := inh
  have sol := physical (stdOrthonormalBasis ℝ Space) (ex x hx).1 (ex x hx).2
  refine (support_four hp (sol.recover hq 1) ?_).trans (Finset.card_le_univ _)
  intro eq
  exact div_ne_zero (pow_ne_zero _ (mul_ne_zero one_ne_zero (sol.residues_ne hq i)))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hq i))) (congrFun eq i)

/-- The same marked label may be used for every carrier in the array. -/
theorem code (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : ι)
    (inh : S.Nonempty) (ex : ∀ x ∈ S, Exceptional p q x ∧ Kelvin.potential p q x = 0)
    (spread : Spread p S) (cut : ∀ x ∈ S, value x h = 0) :
    ∃ a, Code p i a h ∧ ∀ t, a t ≠ i := by
  obtain ⟨j,k,_,_,ij,ik,jk⟩ := partners (size hp hq i inh ex) (Finset.mem_univ i)
  have start : ∃ l, (ratios p S i l).Infinite :=
    (spread _ _ _ ij ik jk).elim (fun h => ⟨_,reversed h⟩) (fun h => ⟨_,reversed h⟩)
  obtain ⟨l,hl⟩ := start
  obtain ⟨a,b,ia,ib,ab,main,_⟩ := contact_block hp hq ex cut hl
  have step (u v : ι) (iu : i ≠ u) (iv : i ≠ v) (uv : u ≠ v)
      (main : h ∈ block p i u v) (inf : (ratios p S u i).Infinite) :
      ∃ a, Code p i a h ∧ ∀ t, a t ≠ i := by
    obtain ⟨c,d,ic,id,_,left,oml⟩ := contact_block hp hq ex cut (reversed inf)
    obtain ⟨f,g,_,_,_,right,omr⟩ := contact_block hp hq ex cut inf
    have fi : f ≠ i := by rintro rfl; exact omr (second p _ _ _)
    have gi : g ≠ i := by rintro rfl; exact omr (Submodule.subset_span (by simp))
    refine ⟨![u,v,c,d,f,g],⟨rank_three (hp.ne iu) (hp.ne iv) (hp.ne uv),main,left,right,oml,omr⟩,?_⟩
    intro t
    fin_cases t
    · exact iu.symm
    · exact iv.symm
    · exact ic.symm
    · exact id.symm
    · exact fi
    exact gi
  rcases spread _ _ _ ia ib ab with left|right
  · exact step a b ia ib ab main left
  exact step b a ib ia ab.symm (by rw [block,Set.pair_comm (site (p b))]; exact main) right

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier
