import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependOpen

/-! # Rationality of weights on independent rational generators

A rational linear functional on the reals need not be continuous. Apply
it entry by entry to the ten jet coordinates. If the functional kills 1,
the rational target disappears. Independence forces the functional to kill
every weight, which implies that each weight belongs to the rational line.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependWeights

open Jet DependGrid ConverseSigned Module Finset

set_option autoImplicit false
noncomputable section

abbrev Form := ℝ →ₗ[ℚ] ℝ

/-- Act on each entry, regarding the reals as a vector space over the rationals. -/
def single (L : Form) : Jet.One →ₗ[ℚ] Jet.One :=
  (L.prodMap L).prodMap (L.prodMap (L.prodMap L))

def applyBoth (L : Form) : Two →ₗ[ℚ] Two := (single L).prodMap (single L)

/-- Rational jet entries allow a rational linear form to act on just the weight. -/
def RationalJet (J : Two) : Prop :=
  ∀ (F : Form) (a : ℝ), applyBoth F (a • J) = F a • J

theorem mul_entry (F : Form) (a : ℝ) {r : ℝ} (hr : r ∈ K) : F (a * r) = F a * r := by
  obtain ⟨q, rfl⟩ := (DependGrid.mem_iff r).mp hr
  rw [mul_comm a, ← Rat.smul_def, map_smul, Rat.smul_def, mul_comm]

theorem atom_entry (F : Form) (a : ℝ) {z : V} (hz : Grid z) (h : radius z ∈ K) :
    single F (a • atom z) = F a • atom z := by
  have c := K.div_mem K.one_mem (K.pow_mem h 3)
  have d := K.div_mem K.one_mem (K.pow_mem h 5)
  ext <;> simp only [single, LinearMap.prodMap_apply, atom,
    outer, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · exact mul_entry F a (K.mul_mem c hz.1)
  · exact mul_entry F a (K.mul_mem c hz.2)
  · exact mul_entry F a (K.mul_mem d (K.pow_mem hz.1 2))
  · exact mul_entry F a (K.mul_mem d (K.mul_mem hz.1 hz.2))
  exact mul_entry F a (K.mul_mem d (K.pow_mem hz.2 2))

theorem source_rat {x y p : V} (hx : Grid x) (hy : Grid y) (hp : Good x y p) :
    RationalJet (source x y p) :=
  fun F a => Prod.ext (atom_entry F a (hp.1.sub hx) hp.2.1)
    (atom_entry F a (hp.1.sub hy) hp.2.2)

theorem RationalJet.scale {J : Two} {r : ℝ} (h : RationalJet J) (hr : r ∈ K) :
    RationalJet (r • J) := by
  intro F a
  rw [smul_smul, h, mul_entry F a hr, smul_smul]

theorem polarity_mem (a b p : V) : polarity a b p ∈ K := by
  unfold polarity
  split <;> simp

theorem round_rat : RationalJet (roundJet, roundJet) := by
  intro F a
  ext <;> simp [applyBoth, single, roundJet]

theorem rational_of_forall {w : ℝ} (h : ∀ F : Form, F 1 = 0 → F w = 0) : w ∈ K := by
  have mem : w ∈ Submodule.span ℚ ({(1 : ℝ)} : Set ℝ) := by
    by_contra no
    obtain ⟨F,ne,le⟩ := Submodule.exists_le_ker_of_notMem no
    have h1 : F 1 = 0 := le (Submodule.mem_span_singleton_self (1 : ℝ))
    have hw := h ((Algebra.linearMap ℚ ℝ).comp F) (by simp [h1])
    exact ne (by simpa using hw)
  obtain ⟨r,eq⟩ := Submodule.mem_span_singleton.mp mem
  rw [Rat.smul_def, mul_one] at eq
  exact (DependGrid.mem_iff w).mpr ⟨r,eq⟩

/-- No invertible minor or rational choice of basis is needed. -/
theorem rational_weights {ι : Type*} {g : ι → Two} {s : Finset ι} {w : ι → ℝ} {J : Two}
    (indep : LinearIndepOn ℝ g s) (rat : ∀ i, RationalJet (g i))
    (target : RationalJet J) (eq : ∑ i ∈ s, w i • g i = J) :
    ∀ i ∈ s, w i ∈ K := by
  intro i hi
  apply rational_of_forall
  intro F h
  have zero : applyBoth F J = 0 := by simpa [h] using target F 1
  have dep : ∑ t : s, F (w t.val) • g t.val = 0 := by
    have e := congrArg (applyBoth F) eq
    rw [map_sum, zero] at e
    rw [← s.sum_attach] at e
    exact (sum_congr rfl (fun t _ => (rat t.val F (w t.val)).symm)).trans e
  have lin : LinearIndependent ℝ (fun t : s => g t.val) := indep
  exact Fintype.linearIndependent_iff.mp lin (fun t => F (w t.val)) dep ⟨i, hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependWeights
