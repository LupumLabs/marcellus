import Max.Hypotheses.PolyMax.Scratch.Diagonal.PatchAnalytic
import Max.Hypotheses.PolyMax.Scratch.Diagonal.GramLift

/-! # Moving a physical Gram witness into an arbitrary open patch

First choose a finite family of anchors inside the patch which spans
its rows against all off-site columns. On a fixed finite list of
columns, real analyticity then continues membership in this row space
to the full domain. Testing both prescribed and anchor columns gives
a common Gram factorization for the prescribed sample.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PatchGram

open Finset Filter Topology Submodule Barrier PatchAnalytic
set_option autoImplicit false
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
  {p : I → Space} {q : I → ℝ} {U : Set Space} {d : ℕ}

theorem continue_on (op : IsOpen U) (live : U.Nonempty)
    (F : Space → J → ℝ) (W : Submodule ℝ (J → ℝ))
    (analytic : ∀ x : Roots.Domain p, ∀ i, AnalyticAt ℝ (fun z => F z i) x.val)
    (local_rows : ∀ x : Roots.Domain p, x.val ∈ U → F x.val ∈ W) (x : Roots.Domain p) :
    F x.val ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  let b := Pi.basisFun ℝ J
  have eq : (fun z => f (F z)) = fun z => ∑ i, F z i * f (b i) := by
    funext z
    conv_lhs => rw [← b.sum_repr (F z)]
    simp only [map_sum,map_smul,smul_eq_mul,b,Pi.basisFun_repr]
  have h : AnalyticOnNhd ℝ (fun z => f (F z)) (Set.range p)ᶜ := by
    rw [eq]
    intro z hz
    exact analyticAt_fun_sum univ fun i _ =>
      (analytic ⟨z,fun k e => hz ⟨k,e.symm⟩⟩ i).fun_mul analyticAt_const
  obtain ⟨a,off,ha⟩ := ((Set.finite_range p).countable.dense_compl ℝ).exists_mem_open op live
  have zero : (fun z => f (F z)) =ᶠ[𝓝 a] fun _ => (0:ℝ) := by
    filter_upwards [op.mem_nhds ha,(Set.finite_range p).isClosed.isOpen_compl.mem_nhds off]
      with z hz away
    exact (mem_dualAnnihilator f).mp hf _ (local_rows ⟨z,fun k e => away ⟨k,e.symm⟩⟩ hz)
  apply h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (connected p).2 off zero
  rintro ⟨i,e⟩
  exact x.property i e.symm

def Region (p : I → Space) (U : Set Space) := {x : Roots.Domain p // x.val ∈ U}

def columns (b : Fin d → Region p U) (z : J → Roots.Domain p) :=
  Sum.elim (fun i => (b i).val) z

theorem interpolate (op : IsOpen U) (live : U.Nonempty) (z : J → Roots.Domain p)
    (b : Fin d → Region p U)
    (rows : ∀ x : Region p U, ∃ c : Fin d → ℝ, ∀ y,
      joint p q x.val y = ∑ i, c i * joint p q (b i).val y) (j : J) :
    ∃ c : Fin d → ℝ, ∀ y, joint p q (z j) (columns b z y) =
      ∑ i, c i * joint p q (b i).val (columns b z y) := by
  let F (a : Space) (y : Fin d ⊕ J) := full p q a (columns b z y).val
  let W := span ℝ (Set.range fun i => F (b i).val.val)
  have local_rows (x : Roots.Domain p) (hx : x.val ∈ U) : F x.val ∈ W := by
    obtain ⟨c,e⟩ := rows ⟨x,hx⟩
    refine (mem_span_range_iff_exists_fun ℝ).mpr ⟨c,?_⟩
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,F,PatchAnalytic.physical]
    exact (e _).symm
  have h := continue_on op live F W (p := p)
    (fun x y => analytic q (columns b z y) x.property) local_rows (z j)
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp h
  exact ⟨c,fun y => by simpa only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    PatchAnalytic.physical] using (congrFun hc y).symm⟩

theorem symmetry (p : I → Space) (q : I → ℝ) (x y : Roots.Domain p) :
    joint p q x y = joint p q y x := by
  classical
  rw [joint,joint,← SignedKernel.physical_eq,← SignedKernel.physical_eq,
    SignedKernel.exchange]

theorem gram (op : IsOpen U) (live : U.Nonempty) (q : I → ℝ) (z : J → Roots.Domain p) :
    ∃ d ≤ Partial.budget (Fintype.card I) (Fintype.card I) 3,
      ∃ x : Fin d → Roots.Domain p, Function.Injective x ∧ (∀ i, (x i).val ∈ U) ∧
      ∃ A : J → Fin d → ℝ, ∀ i j, joint p q (z i) (z j) =
        ∑ a, ∑ b, A i a * A j b * joint p q (x a) (x b) := by
  classical
  let h (a : Region p U) := a.val
  obtain ⟨d,le,b,inj,rows⟩ := GramSpan.anchors (Separation.precomp (Barrier.upper p q) h id)
  choose A hA using interpolate op live z b rows
  refine ⟨d,le,h ∘ b,Subtype.val_injective.comp inj,fun i => (b i).property,A,fun i j => ?_⟩
  have first : joint p q (z i) (z j) = ∑ a, A i a * joint p q (b a).val (z j) := hA i (.inr j)
  rw [first]
  refine sum_congr rfl fun a _ => ?_
  have second : joint p q (z j) (b a).val = ∑ l, A j l * joint p q (b l).val (b a).val :=
    hA j (.inl a)
  rw [symmetry,second,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [symmetry _ _ (b l).val,← mul_assoc]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PatchGram
