import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepeat
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCorridor

/-! # Repetition counts distinct retained roots on the same initial array -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepeatRoots

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge
open JointWeakDeleteSpine JointMixedNetwork JointMixedStar JointMixedScales
open JointMixedRepeat JointMixedMinority JointMixedScaleBudget JointMixedStationary
open JointMixedComponent JointMixedRegularTest
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n a l k : ℕ} [NeZero n] {B : ℕ → Type} {p : Fin n → Space} {q : Fin n → ℝ}
  {T : Finset Space} {I : Finset (Fin n)} {j : Fin n} {F : Finset (Edge n)}
  {e : Edge n} {x : Space} {P : Rule n B}

theorem initial (r : Ready p q)
    (h : AtScales p q j T I k (tests n a) F) (he : e ∈ F)
    (hx : x ∈ starts T e.2) (le : l ≤ a) : x ∈ small p q (bits n l) := by
  have root : Equilibrium p q x := by
    obtain ⟨_,m⟩ := Finset.mem_sigma.mp (h.mixed he)
    have start := (Finset.mem_filter.mp hx).2
    exact zero (show ((0:ℝ),x) ∈ JointMixedLocus.component p q e.1 j x from
      recover (Finset.mem_filter.mp m).1 start ▸ start)
  have pos := Nat.pos_of_ne_zero (NeZero.ne n)
  have det := JointMixedCorridor.thin h he (includes n le) (pow_pos pos _)
    (show ((0:ℝ),x) ∈ e.2 from (Finset.mem_filter.mp hx).2)
  have same : tol (10*n^l+86) = ((2:ℝ)^(bits n l))⁻¹/1024 := by
    rw [tol,show 10*n^l+86 = bits n l + 10 by unfold bits; omega,pow_add,mul_inv]
    norm_num [div_eq_mul_inv]
  refine ⟨Resolution.Barrier.root_mem ⟨e.1,r.prepared.active _⟩ root (by positivity),?_⟩
  simpa [probe,load,same] using det

theorem extract (r : Ready p q)
    (h : AtScales p q j T I k (tests n a) F)
    (d : JointMixedPatterns.Dense (hit p q T P a) (fee n a) F) :
    Repeated p q j T I k a P F := by
  refine ⟨h,?_⟩
  intro l le u hu e he x hx D b yes
  let t : JointMixedRepeat.Label n B := ⟨(l,u),e.1,D,cell p q (bits n l) x,b⟩
  have level : (l,u) ∈ levels a := by
    simp only [levels,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    unfold order at hu ⊢
    omega
  have high := d t e he ⟨level,rfl,x,hx,initial r h he hx le,rfl,yes⟩
  let A := F.filter (hit p q T P a t F)
  have choose_root (f : A) : ∃ y ∈ starts T f.val.2, y ∈ small p q (bits n l) ∧
      cell p q (bits n l) y = cell p q (bits n l) x ∧ P u (bits n l) e.1 D b y F := by
    obtain ⟨_,_,eq,y,hy,lo,reg,g⟩ := Finset.mem_filter.mp f.property
    change f.val.1 = e.1 at eq
    exact ⟨y,hy,lo,reg,eq ▸ g⟩
  choose y hy ok using choose_root
  have mem (f : A) : f.val ∈ F := (Finset.mem_filter.mp f.property).1
  have same (f : A) : f.val.1 = e.1 := (Finset.mem_filter.mp f.property).2.2.1
  have donor (f : A) : e.1 ∈ donors T (y f) F :=
    Finset.mem_image.mpr ⟨f.val,Finset.mem_filter.mpr ⟨mem f,hy f⟩,same f⟩
  let U := cohort p q T P F (bits n l) e.1 D b x
  have inside (f : A) : y f ∈ U := Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (hy f)).1,(ok f).1,(ok f).2.1,donor f,(ok f).2.2⟩
  have eq (f : A) : f.val.2 = JointMixedLocus.component p q e.1 j (y f) := by
    rw [← same f]
    exact recover (Finset.mem_filter.mp (Finset.mem_sigma.mp (h.mixed (mem f))).2).1
      (Finset.mem_filter.mp (hy f)).2
  have inj : Function.Injective (fun f : A => (⟨y f,inside f⟩ : U)) := by
    intro f g hfg
    have yfg : y f = y g := congrArg Subtype.val hfg
    have sameBlock := (eq f).trans ((congrArg (JointMixedLocus.component p q e.1 j) yfg).trans (eq g).symm)
    exact Subtype.ext (Sigma.ext ((same f).trans (same g).symm) (heq_of_eq sameBlock))
  exact high.trans_le (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepeatRoots
