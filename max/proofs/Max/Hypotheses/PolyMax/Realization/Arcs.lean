import Max.Hypotheses.PolyMax.Realization.Modes
import Max.Hypotheses.PolyMax.Planar.Geometry

/-! # Rational samples on two short coordinate arcs

Take distinct positive rational circle parameters tending to zero, so
both arcs approach the same pole without meeting. Use the last even
and odd degrees separately to allocate exactly four sites per degree.
Degree-one circle interpolation excludes a common affine plane.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Modes Finset Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private def parameter (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

private theorem tendsto_parameter :
    Tendsto (fun n => (parameter n : ℝ)) atTop (𝓝 0) := by
  simpa [parameter] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem parameter_injective : Function.Injective (fun n => (parameter n : ℝ)) := by
  intro i j e
  simpa [parameter, one_div] using e

private theorem point_rational (j : Fin 3) (t : ℚ) :
    ∃ v : Fin 3 → ℚ, ∀ k, (v k : ℝ) = point 1 j t k := by
  refine ⟨fun k => (1+t^2)⁻¹ * ((if k = 1 then 1-t^2 else 0) +
    (if k = j then 2*t else 0)), fun k => ?_⟩
  simp only [point, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  split_ifs <;> simp_all

private theorem arc {j : Fin 3} (ne : (1 : Fin 3) ≠ j) {b : ℝ} (cap : b < 1) (n : ℕ) :
    ∃ p : Fin n → Space, Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧
      (∀ i, OnPlane 1 j (p i)) ∧ (∀ i, 0 < p i j) ∧ (∀ i, b < p i 1) ∧
      ∀ i, ∃ v : Fin 3 → ℚ, ∀ k, (v k : ℝ) = p i k := by
  let f (t : ℝ) := (1+t^2)⁻¹ * (1-t^2)
  have cont : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have high := (cont.tendsto.comp tendsto_parameter).eventually
    (lt_mem_nhds (by simpa [f] using cap : b < f 0))
  obtain ⟨M, hM⟩ := eventually_atTop.mp high
  let t (i : Fin n) := (parameter (M+i.val) : ℝ)
  have inj : Function.Injective t :=
    fun _ _ h => Fin.ext (Nat.add_left_cancel (parameter_injective h))
  refine ⟨point 1 j ∘ t, (point_injective ne).comp inj, fun _ => unit ne _,
    fun _ => flat _ _ _, fun i => ?_, fun i => ?_, fun _ => point_rational j _⟩
  · have pos : 0 < t i := by simp [t, parameter]; positivity
    simp [point, ne.symm]
    positivity
  · simpa [point, ne, t, f] using hM (M+i.val) (Nat.le_add_right _ _)

/-- A plane through three distinct sites of a coordinate circle has
normal orthogonal to both coordinate axes in that circle. -/
theorem circle_normal_zero {ι : Type*} [Fintype ι] {p : ι → Space} {i j : Fin 3}
    (ne : i ≠ j) (inj : Function.Injective p) (unit : ∀ l, ‖p l‖ = 1)
    (flat : ∀ l, OnPlane i j (p l)) (size : 3 ≤ Fintype.card ι)
    {a : Space} {b : ℝ} (level : ∀ l, ⟪a,p l⟫ = b) : a i = 0 ∧ a j = 0 := by
  have phase (c : ℂ) : (c * HarmonicJet.plane i j (fun l => a l)).re = 0 := by
    obtain ⟨w, low, top⟩ := on_circle (d := 1) inj unit ne flat size c
    have zero : ∑ l, w l = 0 := by simpa using low a 0 (by decide)
    simpa [level, ← sum_mul, zero] using (top a).symm
  exact ⟨by simpa [HarmonicJet.plane_apply] using phase 1,
    by simpa [HarmonicJet.plane_apply] using phase Complex.I⟩

private theorem many {n N : ℕ} {p : Fin N → Space} {j : Fin 3}
    {g : Fin n → Fin N} (inj : Function.Injective g) (zero : ∀ i, p (g i) j = 0) :
    n ≤ Fintype.card {l // p l j = 0} := by
  let h (i : Fin n) : {l // p l j = 0} := ⟨g i, zero i⟩
  exact (Fintype.card_fin n).symm.le.trans (Fintype.card_le_of_injective h
    fun _ _ e => inj (congrArg Subtype.val e))

/-- Rational unit support inside any open cap about the second axis,
with enough samples on the two meridians for the alternating modes. -/
theorem arcs {D N : ℕ} (hd : 2 ≤ D) (size : 4*D ≤ N) {b : ℝ} (cap : b < 1) :
    ∃ p : Fin N → Space, Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧
      (¬ Coplanar ℝ (Set.range p)) ∧
      (∃ v : Fin N → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = p i j) ∧
      (∀ i, b < p i 1) ∧ (∀ i, p i 0 = 0 ∨ p i 2 = 0) ∧
      (∀ k ∈ Finset.Icc 2 D, 2*k+1 ≤ Fintype.card {l // p l (if Even k then 2 else 0) = 0}) := by
  let m := 4*(D/2)+1
  let n := N-m
  obtain ⟨u, hu, eu, fu, pu, cu, ru⟩ := arc (j := 0) (by decide) cap m
  obtain ⟨v, hv, ev, fv, _, cv, rv⟩ := arc (j := 2) (by decide) cap n
  let e : Fin m ⊕ Fin n ≃ Fin N := Fintype.equivFinOfCardEq (by simp; omega)
  let w := Sum.elim u v
  let p := w ∘ e.symm
  have uz (i) : u i 2 = 0 := fu i _ (by decide) (by decide)
  have vz (i) : v i 0 = 0 := fv i _ (by decide) (by decide)
  have inj : Function.Injective w := hu.sumElim hv fun i j h =>
    (pu i).ne' (by rw [h, vz])
  have left (i) : p (e (.inl i)) = u i := by simp [p, w]
  have right (i) : p (e (.inr i)) = v i := by simp [p, w]
  have each (i) : ‖p i‖ = 1 ∧ b < p i 1 ∧ (p i 0 = 0 ∨ p i 2 = 0) ∧
      ∃ y : Fin 3 → ℚ, ∀ j, (y j : ℝ) = p i j := by
    obtain ⟨l | l, rfl⟩ := e.surjective i
    · rw [left]
      exact ⟨eu _, cu _, Or.inr (uz _), ru _⟩
    · rw [right]
      exact ⟨ev _, cv _, Or.inl (vz _), rv _⟩
  choose y hy using fun i => (each i).2.2.2
  refine ⟨p, inj.comp e.symm.injective, fun i => (each i).1, ?_, ⟨y, hy⟩,
    fun i => (each i).2.1, fun i => (each i).2.2.1, ?_⟩
  · intro plane
    obtain ⟨a, ha, c, eq⟩ := Planar.normal plane
    have eq' (i) : ⟪a,p i⟫ = c := eq _ (Set.mem_range_self i)
    obtain ⟨a1,a0⟩ := circle_normal_zero (by decide) hu eu fu
      (by rw [Fintype.card_fin]; omega)
      (fun i => (by rw [← left i, eq'] : ⟪a,u i⟫ = c))
    obtain ⟨_,a2⟩ := circle_normal_zero (by decide) hv ev fv
      (by rw [Fintype.card_fin]; omega)
      (fun i => (by rw [← right i, eq'] : ⟪a,v i⟫ = c))
    have zero : a = 0 := by ext i; fin_cases i <;> assumption
    simp [zero] at ha
  · intro k hk
    obtain ⟨_, le⟩ := mem_Icc.mp hk
    by_cases even : Even k
    · rw [if_pos even]
      rw [Nat.even_iff] at even
      refine le_trans (by omega : 2*k+1 ≤ m) (many (e.injective.comp Sum.inl_injective) ?_)
      intro i
      rw [Function.comp_apply, left, uz]
    rw [if_neg even]
    rw [Nat.even_iff] at even
    refine le_trans (by omega : 2*k+1 ≤ n) (many (e.injective.comp Sum.inr_injective) ?_)
    intro i
    rw [Function.comp_apply, right, vz]

end
end Max.Hypotheses.PolyMax.Realization
