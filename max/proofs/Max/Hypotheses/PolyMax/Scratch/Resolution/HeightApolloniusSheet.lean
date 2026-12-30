import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusGraph
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCross

/-! # Analytic spatial sheets with the exact inverse

Keep the points where a fixed gradient minor and a prescribed guard
polynomial are nonzero. Every connected component admits one analytic
graph over the chosen coordinate. Near every graph point the image
includes all nearby common zeros of the two spatial polynomials.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSheet

open HeightApolloniusGraph HeightApolloniusJet HeightApolloniusCross
open MvPolynomial Set Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

def locus (P Q W : Poly) (k : Fin 3) : Set Point :=
  {x | eval x P = 0 ∧ eval x Q = 0 ∧ eval x (normal P Q k) ≠ 0 ∧ eval x W ≠ 0}

def sheet (P Q W : Poly) (k : Fin 3) (x : Point) :=
  connectedComponentIn (locus P Q W k) x

def proj (k : Fin 3) (x : Point) := x k

variable {P Q W : Poly} {k : Fin 3} {x : Point} {I : Set ℝ} {f : ℝ → Point}

theorem projected (k : Fin 3) : Continuous (proj k) := continuous_apply _

theorem through (hx : eval x P = 0) (hy : eval x Q = 0) (k : Fin 3) :
    evaluate (system P Q k) x = vertical (x k) := by
  ext i
  fin_cases i <;> simp [evaluate,system,vertical,Matrix.cons_val_two,hx,hy]

theorem vertical_at (t : ℝ) : ContDiffAt ℝ ω vertical t := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp [vertical,Matrix.cons_val_two] <;> fun_prop

theorem local_inverse (hx : x ∈ locus P Q W k) :
    ∃ f : ℝ → Point,
      (∀ᶠ t in 𝓝 (x k), AnalyticAt ℝ f t ∧ f t ∈ locus P Q W k ∧ f t k = t) ∧
      ∀ᶠ y in 𝓝 x, eval y P = 0 → eval y Q = 0 → f (y k) = y := by
  have live := hx.2.2.1
  obtain ⟨e,eq,src,inv⟩ := inverse (x := x) (F := system P Q k) (by rwa [det])
  have zero := through hx.1 hx.2.1 k
  have center : e x = vertical (x k) := by rw [eq,zero]
  rw [zero] at inv
  let g := e.symm ∘ vertical
  have at0 : g (x k) = x := by
    unfold g
    rw [Function.comp_apply,← center,e.left_inv src]
  have an : ContDiffAt ℝ ω g (x k) := inv.comp _ (vertical_at _)
  have open_test : ∀ᶠ y in 𝓝 x, eval y (normal P Q k) ≠ 0 ∧ eval y W ≠ 0 :=
    ((normal P Q k).continuous_eval.continuousAt.eventually_ne live).and
      (W.continuous_eval.continuousAt.eventually_ne hx.2.2.2)
  have target : vertical (x k) ∈ e.target := center ▸ e.map_source src
  rw [← at0] at open_test
  refine ⟨g,?_,?_⟩
  · filter_upwards [an.analyticAt.eventually_analyticAt,an.continuousAt.eventually open_test,
      (vertical_at (x k)).continuousAt.eventually (e.open_target.eventually_mem target)]
      with t a h ht
    have eqt : evaluate (system P Q k) (g t) = vertical t := by
      rw [← eq]; exact e.right_inv ht
    have v (i) := congrFun eqt i
    exact ⟨a,⟨v 0,v 1,h⟩,by simpa [evaluate,system,vertical,Matrix.cons_val_two] using v 2⟩
  filter_upwards [e.open_source.eventually_mem src] with y hy hp hq
  unfold g
  rw [Function.comp_apply,← through hp hq k,← eq,e.left_inv hy]

theorem local_graph (P Q W : Poly) (k : Fin 3) : Local (locus P Q W k) (proj k) := by
  intro x hx
  obtain ⟨f,near,left⟩ := local_inverse hx
  exact ⟨f,near.mono fun _ h => ⟨h.1.continuousAt,h.2⟩,
    left.mono fun _ h mem => h mem.1 mem.2.1⟩

structure Chart (P Q : Poly) (k : Fin 3) (I : Set ℝ) (f : ℝ → Point) : Prop where
  op : IsOpen I
  con : IsPreconnected I
  analytic : ∀ t ∈ I, AnalyticAt ℝ f t
  equations : ∀ t ∈ I, eval (f t) P = 0 ∧ eval (f t) Q = 0
  live : ∀ t ∈ I, eval (f t) (normal P Q k) ≠ 0
  right : ∀ t ∈ I, f t k = t
  recover : ∀ t ∈ I, ∀ᶠ y in 𝓝 (f t), eval y P = 0 → eval y Q = 0 → f (y k) = y

theorem chart (P Q W : Poly) (k : Fin 3) (x : Point) :
    ∃ I f, Chart P Q k I f ∧ (∀ t ∈ I, f t ∈ sheet P Q W k x) ∧
      ∀ y ∈ sheet P Q W k x, y k ∈ I ∧ f (y k) = y := by
  let K := sheet P Q W k x
  let J := proj k '' K
  have sub : K ⊆ locus P Q W k := connectedComponentIn_subset _ _
  obtain ⟨g,C,left⟩ := graph (local_graph P Q W k) (projected k) x
  have member (t) (h : t ∈ J) : g t ∈ locus P Q W k := sub (C.inside t h)
  refine ⟨J,g,⟨C.op,C.con,?_,fun t h => ⟨(member t h).1,(member t h).2.1⟩,
    fun t h => (member t h).2.2.1,C.right,?_⟩,C.inside,fun y h => ⟨⟨y,h,rfl⟩,left y h⟩⟩
  · intro t h
    obtain ⟨w,near,back⟩ := local_inverse (member t h)
    have e : g t k = t := C.right _ h
    rw [e] at near
    refine near.self_of_nhds.1.congr ?_
    filter_upwards [C.op.eventually_mem h,(C.cont _ h).eventually back] with s hs eq
    have mem := member s hs
    have e' : g s k = s := C.right _ hs
    simpa only [e'] using eq mem.1 mem.2.1
  intro t h
  have mem := member t h
  filter_upwards [neighborhood (local_graph P Q W k) (projected k) (C.inside t h),
    (normal P Q k).continuous_eval.continuousAt.eventually_ne mem.2.2.1,
    W.continuous_eval.continuousAt.eventually_ne mem.2.2.2] with y hy nz nw hp hq
  exact left y (hy ⟨hp,hq,nz,nw⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSheet
