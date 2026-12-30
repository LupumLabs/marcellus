import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeCanonical

/-! # Two slopes for each site

Normalize the observations to zero and e. Away from their line, a site z
has two horizontal displacements divided by the same signed height. Every
pair of distinct real numbers occurs. The mark line separates the observers
exactly when the two lists of slopes are oppositely ordered. The chart
omits axial sources, but both positivity and failure have the required
limit properties. In particular there is no generic rank assumption here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeSlope

open Jet ModeCanonical DependOpen DependRays Exclusion Limits Topology Filter

set_option autoImplicit false
noncomputable section

def mark (p q : ℝ) : V := (p - q)⁻¹ • (p,1)

def first (z : V) : ℝ := z.1 / z.2

def second (z : V) : ℝ := (z.1 - 1) / z.2

variable {p q r s : ℝ} {z a b : V}

theorem off (h : p ≠ q) : (mark p q).2 ≠ 0 := by
  simpa [mark] using sub_ne_zero.mpr h

theorem away (h : z.2 ≠ 0) : z ≠ 0 ∧ z ≠ e :=
  ⟨fun u => h (u ▸ rfl),fun u => h (u ▸ rfl)⟩

theorem move (h : p ≠ q) : mark p q - e = (p - q)⁻¹ • (q,1) := by
  have := sub_ne_zero.mpr h
  ext <;> simp [mark,e]
  field_simp
  ring

theorem invert (h : z.2 ≠ 0) :
    first z ≠ second z ∧ mark (first z) (second z) = z := by
  have eq : first z - second z = z.2⁻¹ := by
    unfold first second
    field_simp
    ring
  refine ⟨sub_ne_zero.mp (eq.trans_ne (inv_ne_zero h)), ?_⟩
  rw [mark, eq, inv_inv]
  ext <;> simp [first]
  field_simp

/-- The order test is independent of either height sign. -/
theorem opposite (ha : p ≠ q) (hb : r ≠ s) :
    (p - r) * (q - s) < 0 ↔ mark p q ≠ mark r s ∧ Opposite (mark p q) (mark r s) 0 e := by
  have det (x y w : V) : area (y - x) (w - x) = area (x - w) (y - w) := by
    simp [area]
    ring
  have eq : area (mark r s - mark p q) (0 - mark p q) *
      area (mark r s - mark p q) (e - mark p q) =
      ((p - q)⁻¹ * (r - s)⁻¹) ^ 2 * ((p - r) * (q - s)) := by
    rw [det _ _ 0, det _ _ e, sub_zero, sub_zero, move ha, move hb]
    simp only [area,mark,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have pos := sq_pos_of_ne_zero (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr ha))
    (inv_ne_zero (sub_ne_zero.mpr hb)))
  constructor
  · intro h
    have sign := eq.trans_lt (mul_neg_of_pos_of_neg pos h)
    have ne : mark p q ≠ mark r s := by
      intro h'
      rw [h',sub_self] at sign
      simp [area] at sign
    exact ⟨ne,(opposite_iff ne).mpr sign⟩
  rintro ⟨ne,h⟩
  exact neg_of_mul_neg_right (eq.symm.trans_lt ((opposite_iff ne).mp h)) pos.le

def lift (z : V) (t : ℝ) : V := (z.1,z.2 + t)

theorem limit (z : V) : ContinuousAt (lift z) 0 := by unfold lift; fun_prop

theorem nearby (z : V) : ∀ᶠ t in 𝓝[>] (0 : ℝ), (lift z t).2 ≠ 0 := by
  by_cases hz : z.2 = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [lift,hz] using (show 0 < t from ht).ne'
  exact (((limit z).snd.eventually_ne (by simpa [lift] using hz :
    (lift z 0).2 ≠ 0))).filter_mono nhdsWithin_le_nhds

/-- It suffices to test nonaxial sources. -/
theorem extend {L : Module.Dual ℝ Two}
    (h : ∀ p q, p ≠ q → 0 ≤ L (source 0 e (mark p q))) : Nonnegative 0 e L := by
  intro z hx hy
  have hz : lift z 0 = z := by simp [lift]
  have lim := ((L.continuous_of_finiteDimensional.tendsto _).comp
    (continuous_source hx hy).tendsto).comp
      ((show Tendsto (lift z) (𝓝 0) (𝓝 z) by simpa [hz] using (limit z).tendsto).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  apply ge_of_tendsto lim
  filter_upwards [nearby z] with t ht
  obtain ⟨ne,eq⟩ := invert ht
  simpa only [eq, Function.comp_apply] using h _ _ ne

/-- Exclude the omitted axial marks by openness of failure. -/
theorem failure (no : ¬Separates) :
    ∃ p q r s, p ≠ q ∧ r ≠ s ∧ (p - r) * (q - s) < 0 ∧
      Failure (mark p q) (mark r s) 0 e := by
  obtain ⟨a,b,f,_⟩ := standard no
  have base : Failure (lift a 0) (lift b 0) 0 e := by simpa [lift] using f
  have near := base.near (X := fun _ => 0) (Y := fun _ => e)
    (limit a) (limit b) continuousAt_const continuousAt_const
  obtain ⟨t,ha,hb,h⟩ := ((nearby a).and ((nearby b).and
    (near.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨u,ea⟩ := invert ha
  obtain ⟨v,eb⟩ := invert hb
  rw [← ea,← eb] at h
  exact ⟨_,_,_,_,u,v,(opposite u v).mpr ⟨h.ne,h.opp⟩,h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeSlope
