import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Sample

/-! # Universal carrier bound

Fix the sites only. Count all ordinary spheres and planes that, for
some choice of nonzero real strengths, contain infinitely many
equilibria outside the whole equilibrium lines and circles for that
choice. A single chart and a single marked label serve every choice.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {U : Set Space} {c : Space}

/-- Ordinary two-dimensional spheres and affine planes. -/
def IsCarrier (U : Set Space) : Prop :=
  (∃ o : Space, ∃ r : ℝ, 0 < r ∧ U = Metric.sphere o r) ∨
  (∃ v : Space, v ≠ 0 ∧ ∃ t : ℝ, U = {x | ⟪v,x⟫ = t})

theorem IsCarrier.form (shape : IsCarrier U) :
    ∃ h : Form, h ≠ 0 ∧ {x | value x h = 0} = U := by
  rcases shape with ⟨o,r,pos,rfl⟩|⟨v,nv,t,rfl⟩
  · refine ⟨(1,o,‖o‖^2-r^2),fun eq => one_ne_zero (congrArg Prod.fst eq),?_⟩
    ext x
    rw [mem_setOf_eq,Metric.mem_sphere,← sq_eq_sq₀ dist_nonneg pos.le,dist_comm,
      dist_eq_norm,norm_sub_sq_real]
    change 1 * ‖x‖^2 - 2 * ⟪o,x⟫ + (‖o‖^2-r^2) = 0 ↔ _
    constructor <;> intro e <;> linarith
  refine ⟨(0,v,2*t),fun eq => nv (congrArg (fun h : Form => h.2.1) eq),?_⟩
  ext x
  change 0 * ‖x‖^2 - 2 * ⟪v,x⟫ + 2*t = 0 ↔ ⟪v,x⟫ = t
  constructor <;> intro e <;> linarith

variable [Fintype ι]

/-- The existential quantifier over strengths lies inside the family. -/
def family (p : ι → Space) : Set (Set Space) :=
  {U | IsCarrier U ∧ ∃ q : ι → ℝ, (∀ i, q i ≠ 0) ∧ (U ∩ remainder p q).Infinite}

/-- All real site labels may simultaneously serve as markers.
The added center is optional in the encoding. -/
theorem codes (hp : Function.Injective p) (off : c ∉ range p) (mem : U ∈ family p) :
    ∃ h : Form, h ≠ 0 ∧ original c h = U ∧ ∀ i : ι,
      ∃ a, Code (augmented p c) (some i) a h ∧ ∀ t, a t ≠ some i := by
  obtain ⟨shape,q,hq,inf⟩ := mem
  obtain ⟨v,nv,eq⟩ := shape.form
  have eq' : original c (flip c v) = U := by rw [original,flip_flip,eq]
  refine ⟨flip c v,flip_ne c nv,eq',?_⟩
  rw [← eq'] at inf
  obtain ⟨W,S,inh,nz,spread,ex,cut⟩ := sample hp hq off inf
  have inj := augmented_injective hp off
  intro i
  by_cases zero : W none = 0
  · obtain ⟨a,co,avoid⟩ := code (inj.comp (Option.some_injective ι))
      (q := W ∘ some) nz i inh (fun _ hy => drop_center zero (ex _ hy))
      (drop_spread spread) cut
    exact ⟨some ∘ a,co.map,fun t => mt Option.some.inj (avoid t)⟩
  exact code inj (q := W) (by rintro (_|j); exact zero; exact nz j)
    (some i) inh ex spread cut

/-- A polynomial bound uniform in all strengths and all critical values.
The six labels avoid the marker even after augmenting by infinity. -/
theorem bound [Nonempty ι] (hp : Function.Injective p) :
    (family p).Finite ∧ (family p).ncard ≤ Fintype.card ι ^ 6 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨c,off⟩ := (finite_range p).exists_notMem
  let K := {j : Option ι // j ≠ some i}
  have card : Fintype.card K = Fintype.card ι := by
    apply Nat.succ.inj
    simpa only [Fintype.card_option] using Fintype.card_congr (Equiv.optionSubtypeNe (some i))
  rw [← card,← Fintype.card_fin 6,← Fintype.card_fun]
  refine count_codes (fun a : Fin 6 → K => Code (augmented p c) (some i) (Subtype.val ∘ a))
    (fun a b => a.scale b) _ (original_scale c) ?_
  intro U hU
  obtain ⟨h,nz,eq,witness⟩ := codes hp off hU
  obtain ⟨a,ha,avoid⟩ := witness i
  exact ⟨h,nz,eq,fun t => ⟨a t,avoid t⟩,ha⟩

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier
