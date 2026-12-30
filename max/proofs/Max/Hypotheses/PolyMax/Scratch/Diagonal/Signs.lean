import Max.Hypotheses.PolyMax.Scratch.Diagonal.Lines

/-! # Continuing a polynomial identity to the signed radii

Along a suitable line through one site, an absolute value becomes
analytic when the label at that site changes sign on the negative
half-line. The class below is closed under sums and products and
contains all coordinates and signed radii. If such a function vanishes
at every off-site observation with positive radii, it vanishes for all
sign choices. There is no analogous hypothesis just on root arrays.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Signs

open Finset Topology Filter
set_option autoImplicit false
noncomputable section

structure Point (I : Type*) where
  sheet : Finset I
  site : Space

variable {I : Type*} {p : I → Space}

def physical (x : Roots.Domain p) : Point I := ⟨∅,x.val⟩

variable [DecidableEq I]

def sign (s : Finset I) (i : I) : ℝ := if i ∈ s then -1 else 1

def radius (p : I → Space) (i : I) (x : Point I) := sign x.sheet i * ‖x.site-p i‖

/-- A signed sample passing through one site at parameter zero. -/
def branch (p : I → Space) (s : Finset I) (j : I) (v : Space) (t : ℝ) : Point I :=
  ⟨if t < 0 then insert j s else s,Lines.line p j v t⟩

structure Admits (p : I → Space) (F : Point I → ℝ) : Prop where
  cont : ∀ s, Continuous (fun x => F ⟨s,x⟩)
  line : ∀ s j, j ∉ s → ∀ v ∈ Lines.directions p j, ∀ t,
    AnalyticAt ℝ (fun u => F (branch p s j v u)) t

variable {F G : Point I → ℝ}

theorem const (a : ℝ) : Admits p (fun _ => a) :=
  ⟨fun _ => continuous_const,fun _ _ _ _ _ _ => analyticAt_const⟩

theorem add (h : Admits p F) (g : Admits p G) : Admits p (fun x => F x + G x) :=
  ⟨fun s => (h.cont s).add (g.cont s),fun s j hj v hv t =>
    (h.line s j hj v hv t).fun_add (g.line s j hj v hv t)⟩

theorem sub (h : Admits p F) (g : Admits p G) : Admits p (fun x => F x - G x) :=
  ⟨fun s => (h.cont s).sub (g.cont s),fun s j hj v hv t =>
    (h.line s j hj v hv t).fun_sub (g.line s j hj v hv t)⟩

theorem mul (h : Admits p F) (g : Admits p G) : Admits p (fun x => F x * G x) :=
  ⟨fun s => (h.cont s).mul (g.cont s),fun s j hj v hv t =>
    (h.line s j hj v hv t).fun_mul (g.line s j hj v hv t)⟩

theorem sum {J : Type*} (L : Finset J) {H : J → Point I → ℝ}
    (h : ∀ i ∈ L, Admits p (H i)) : Admits p (fun x => ∑ i ∈ L, H i x) :=
  ⟨fun s => continuous_finsetSum L fun i hi => (h i hi).cont s,
    fun s j hj v hv t => analyticAt_fun_sum L fun i hi => (h i hi).line s j hj v hv t⟩

theorem prod {J : Type*} (L : Finset J) {H : J → Point I → ℝ}
    (h : ∀ i ∈ L, Admits p (H i)) : Admits p (fun x => ∏ i ∈ L, H i x) :=
  ⟨fun s => continuous_finsetProd L fun i hi => (h i hi).cont s,
    fun s j hj v hv t => analyticAt_fun_prod L fun i hi => (h i hi).line s j hj v hv t⟩

theorem coord (k : Fin 3) : Admits p (fun x => x.site k) := by
  refine ⟨fun s => (EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous,?_⟩
  intro s j _ v _ t
  simp only [branch,Lines.line,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)

theorem radial (inj : Function.Injective p) (i : I) : Admits p (radius p i) := by
  refine ⟨fun s => ?_,?_⟩
  · change Continuous (fun x : Space => sign s i * ‖x-p i‖)
    fun_prop
  intro s j hj v hv t
  by_cases eq : i = j
  · subst i
    have id : (fun u => radius p j (branch p s j v u)) = fun u => u * ‖v‖ := by
      funext u
      by_cases neg : u < 0
      · simp [branch,radius,sign,Lines.line,neg,norm_smul,abs_of_neg neg]
      simp [branch,radius,sign,Lines.line,neg,hj,norm_smul,abs_of_nonneg (le_of_not_gt neg)]
    rw [id]
    exact analyticAt_id.fun_mul analyticAt_const
  have id : (fun u => radius p i (branch p s j v u)) =
      fun u => sign s i * ‖Lines.line p j v u-p i‖ := by
    funext u
    by_cases neg : u < 0 <;> simp [branch,radius,sign,eq,neg]
  rw [id]
  exact analyticAt_const.fun_mul (Lines.radius inj hv eq t)

theorem extend [Finite I] (h : Admits p F) (zero : ∀ x : Roots.Domain p, F (physical x) = 0) :
    ∀ x, F x = 0 := by
  rintro ⟨s,x⟩
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have eq : (fun y => F ⟨∅,y⟩) = fun _ => (0 : ℝ) := by
      apply Continuous.ext_on ((Set.finite_range p).countable.dense_compl ℝ)
        (h.cont ∅) continuous_const
      intro y hy
      exact zero ⟨y,fun i e => hy ⟨i,e.symm⟩⟩
    exact congrFun eq x
  | insert j s hj ih =>
    have all : (fun v => F ⟨insert j s,p j-v⟩) = fun _ => (0 : ℝ) := by
      apply Continuous.ext_on (Lines.dense p j)
        ((h.cont (insert j s)).comp (continuous_const.sub continuous_id)) continuous_const
      intro v hv
      have a : AnalyticOnNhd ℝ (fun u => F (branch p s j v u)) Set.univ :=
        fun t _ => h.line s j hj v hv t
      have e : (fun u => F (branch p s j v u)) = fun _ => (0 : ℝ) := by
        apply a.eq_of_eventuallyEq analyticOnNhd_const (z₀ := 1)
        filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with u hu
        simp only [branch,if_neg (not_lt_of_ge hu.le)]
        exact ih _
      change F ⟨insert j s,p j-v⟩ = 0
      simpa [branch,Lines.line,sub_eq_add_neg] using congrFun e (-1)
    simpa using congrFun all (p j-x)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Signs
