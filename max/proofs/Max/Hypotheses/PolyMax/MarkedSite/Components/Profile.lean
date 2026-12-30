import Max.Hypotheses.PolyMax.MarkedSite.Components.Curve
import Max.Hypotheses.Electrostatics.CircleProfiles

/-! # The profile containing one marked charge

In the rational chart of a line or a circle, sites with proportional
squared distances have the same monic quadratic. Their forces cancel
independently. Removing all other charges therefore retains every
equilibrium on the curve.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : Option ι → Space} {q : Option ι → ℝ}
  {S : Set Space} {A : Finset ι}

/-- Restrict to the marked charge and a set of companions. -/
def keep {V : Type*} (A : Finset ι) (p : Option ι → V) : Option A → V :=
  p ∘ Option.map Subtype.val

theorem keep_injective (hp : Function.Injective p) (A : Finset ι) :
    Function.Injective (keep A p) := by
  apply hp.comp
  rintro (_|i) (_|j) h <;> simp_all only [Option.map_none,Option.map_some,Option.some.injEq,
    Option.some_ne_none,reduceCtorEq,Subtype.val_inj]

/-- The companion set is intrinsic to the curve, independent of its chart. -/
structure ProfileGroup (p : Option ι → Space) (q : Option ι → ℝ) (S : Set Space) (A : Finset ι) :
    Prop where
  shape : IsLine S ∨ IsCircle S
  infinite : S.Infinite
  size : 2 ≤ A.card
  companions : ∀ i, i ∈ A ↔ ∃ u : ℝ, ∀ x ∈ S,
    dist x (p (some i))^2 = u * dist x (p none)^2
  balanced : ∀ x ∈ S, Exceptional (keep A p) (keep A q) x
  away : ∀ x ∈ S, ∀ i, x ≠ p i

private theorem sum_layer {V : Type*} [AddCommMonoid V] (A : Finset ι) (f : Option ι → V) :
    ∑ i, keep A f i = ∑ i ∈ A.insertNone, f i := by
  rw [Fintype.sum_option,Finset.sum_insertNone,← Finset.sum_coe_sort A]
  rfl

variable [Fintype ι]

private theorem chart (shape : IsLine S ∨ IsCircle S)
    (inf : {x | x ∈ S ∧ Exceptional p q x}.Infinite) :
    ∃ C : ProfileChart p, C.Balanced q ∧ range C.path ⊆ S ∧
      ∀ x ∈ S, x ∈ range C.path ∨ ∀ i, dist x (p i) = C.scale i := by
  rcases shape with ⟨o,e,he,rfl⟩|circle
  · exact ⟨_,IsLine.recover he inf,Subset.rfl,fun _ h => .inl h⟩
  obtain ⟨F,eq,_,hb⟩ := circle.recover inf
  refine ⟨_,hb,?_,?_⟩
  · rw [eq]
    exact subset_insert _ _
  rw [eq]
  rintro _ (rfl | hx)
  · exact .inr fun i => rfl
  exact .inl hx

omit [Fintype ι] in
private theorem scale_ratio {C : ProfileChart p} {i : Option ι}
    (hi : C.key i = C.key none) {x : Space}
    (hx : x ∈ range C.path ∨ ∀ j, dist x (p j) = C.scale j) :
    dist x (p i) = C.scale i * (dist x (p none) / C.scale none) := by
  have ne := (C.scale_pos none).ne'
  rcases hx with ⟨t,rfl⟩|eq
  · apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (C.scale_pos i).le
      (div_nonneg dist_nonneg (C.scale_pos none).le))).mp
    apply mul_right_cancel₀ (C.den_pos t).ne'
    rw [C.metric t i,hi,mul_pow,div_pow,mul_assoc (C.scale i ^ 2),div_mul_eq_mul_div,C.metric]
    field_simp
  rw [eq,eq,div_self ne,mul_one]

omit [Fintype ι] in
private theorem key_of_ratio {C : ProfileChart p} {i : Option ι} {a : ℝ}
    (eq : ∀ t, dist (C.path t) (p i)^2 = a * dist (C.path t) (p none)^2) :
    C.key i = C.key none := by
  have poly (t : ℝ) :
      C.scale i ^ 2 * (t^2 - 2 * (C.key i).1 * t + (C.key i).2) =
        a * (C.scale none ^ 2 * (t^2 - 2 * (C.key none).1 * t + (C.key none).2)) := by
    rw [← C.metric,← C.metric,eq,mul_assoc]
  have same : C.scale i^2 = a * C.scale none^2 := by
    linear_combination (poly 1 + poly (-1))/2 - poly 0
  have ne := (pow_pos (C.scale_pos i) 2).ne'
  refine Prod.ext (mul_left_cancel₀ ne ?_) (mul_left_cancel₀ ne ?_)
  · linear_combination (poly (-1) - poly 1)/4 - (C.key none).1 * same
  linear_combination poly 0 - (C.key none).2 * same

private theorem keep_balanced {C : ProfileChart p} (hb : C.Balanced q)
    (eq : A.insertNone = C.layer (C.key none)) {x : Space} (away : ∀ i, x ≠ p i)
    (hx : x ∈ range C.path ∨ ∀ i, dist x (p i) = C.scale i) :
    Exceptional (keep A p) (keep A q) x := by
  let a := (dist x (p none) / C.scale none)^3
  have term (i) (hi : i ∈ C.layer (C.key none)) :
      weight p q x i = C.coeff q i / a := by
    rw [weight,scale_ratio (Finset.mem_filter.mp hi).2 hx,mul_pow,
      ProfileChart.coeff,div_div]
  obtain ⟨total,vec⟩ := hb _ (C.key_mem none)
  refine (exceptional_iff ..).mpr ⟨fun i => away _,?_,?_⟩
  · change ∑ i, keep A (weight p q x) i = 0
    rw [sum_layer,eq,Finset.sum_congr rfl term,← Finset.sum_div,total,zero_div]
  change ∑ i, keep A (fun j => weight p q x j • p j) i = 0
  rw [sum_layer,eq]
  refine Eq.trans (Finset.sum_congr rfl (g := fun i => a⁻¹ • (C.coeff q i • p i))
    (fun i hi => by rw [term _ hi,smul_smul,inv_mul_eq_div])) ?_
  rw [← Finset.smul_sum,vec,smul_zero]

/-- One intrinsic group for every whole curve meeting the exceptional locus
infinitely often. -/
theorem group (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (shape : IsLine S ∨ IsCircle S) (inf : {x | x ∈ S ∧ Exceptional p q x}.Infinite) :
    ∃ A, ProfileGroup p q S A := by
  classical
  obtain ⟨C,hb,sub,other⟩ := chart shape inf
  let A := (C.layer (C.key none)).eraseNone
  have hit : none ∈ C.layer (C.key none) := by simp [ProfileChart.layer]
  have eq : A.insertNone = C.layer (C.key none) := by
    rw [show A = _ from rfl,Finset.insertNone_eraseNone,Finset.insert_eq_of_mem hit]
  have away (x) (hx : x ∈ S) : ∀ i, x ≠ p i := by
    rcases other x hx with ⟨t,rfl⟩|dist
    · exact (hb.exceptional hp hq t).1.1
    exact fun i => dist_pos.mp ((dist i).symm ▸ C.scale_pos i)
  refine ⟨A,shape,inf.mono fun _ h => h.1,?_,?_,
    fun x hx => keep_balanced hb eq (away x hx) (other x hx),away⟩
  · unfold A
    rw [Finset.card_eraseNone_of_mem hit]
    have := hb.three_le hp hq (C.key_mem none)
    omega
  intro i
  simp only [A,Finset.mem_eraseNone,ProfileChart.layer,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hi
    refine ⟨C.scale (some i)^2 / C.scale none^2,fun x hx => ?_⟩
    rw [scale_ratio hi (other x hx),mul_pow,div_pow]
    ring
  rintro ⟨a,h⟩
  exact key_of_ratio (C := C) (a := a) fun t => h _ (sub (mem_range_self _))

end
end Max.Hypotheses.PolyMax.MarkedSite.Components
