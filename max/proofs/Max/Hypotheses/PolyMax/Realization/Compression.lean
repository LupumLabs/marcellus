import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.Electrostatics.SphereSampling

/-! # Simultaneous compression of a family of spherical formulas

A dependence among evaluation functionals gives a linear change of weights
that deletes one site. For a family of nonnegative inputs, the site can
be chosen on a set frequent in the parameter filter. The linear map then
preserves moments on *all* inputs, including signed ones.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics SpherePolynomial Filter Topology Module
set_option autoImplicit false
noncomputable section

namespace Compression

variable {m D : ℕ}

private theorem relation {p : Fin m → Space} (unit : ∀ i, ‖p i‖ = 1)
    (many : (D+1)^2 < m) :
    ∃ v : Fin m → ℝ, (∃ j, 0 < v j) ∧
      ∀ f ∈ space Space D, ∑ i, v i * f (p i) = 0 := by
  have dim : finrank ℝ Space = 3 := by simp [Space]
  haveI := (restrictions_dimension dim D).1
  let L (i : Fin m) : Dual ℝ (restrictions Space D) :=
    (LinearMap.proj ⟨p i,unit i⟩).domRestrict (restrictions Space D)
  have dep : ¬LinearIndependent ℝ L := by
    intro h
    have bound := h.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, restrictions_finrank dim, Fintype.card_fin] at bound
    exact many.not_ge bound
  obtain ⟨v,zero,j,hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  have moments (f : Space → ℝ) (hf : f ∈ space Space D) :
      ∑ i, v i * f (p i) = 0 := by
    let g : restrictions Space D := ⟨fun a => f a.val,f,hf,rfl⟩
    have h := LinearMap.congr_fun zero g
    rw [LinearMap.sum_apply] at h
    exact h
  rcases lt_or_gt_of_ne hj with h | h
  · refine ⟨-v, ⟨j,neg_pos.mpr h⟩, fun f hf => ?_⟩
    simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,moments f hf,neg_zero]
  · exact ⟨v,⟨j,h⟩,moments⟩

private def delete (v : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun w j := w (i.succAbove j) - w i / v i * v (i.succAbove j)
  map_add' w w' := by ext; simp only [Pi.add_apply,add_div]; ring
  map_smul' c w := by ext; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private theorem preserve {p : Fin (m+1) → Space} {v : Fin (m+1) → ℝ}
    {i : Fin (m+1)} (hi : 0 < v i) {f : Space → ℝ}
    (zero : ∑ j, v j * f (p j) = 0) (w : Fin (m+1) → ℝ) :
    ∑ j, delete v i w j * f (p (i.succAbove j)) = ∑ j, w j * f (p j) := by
  let g (j : Fin (m+1)) := (w j - w i / v i * v j) * f (p j)
  have same : ∑ j, g j = ∑ j, w j * f (p j) := by
    simp only [g,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,zero,
      mul_zero, sub_zero]
  have vanish : g i = 0 := by simp [g,div_mul_cancel₀ _ hi.ne']
  rw [Fin.sum_univ_succAbove g i, vanish,zero_add] at same
  exact same

private theorem choose_index {v : Fin (m+1) → ℝ} (some_pos : ∃ j, 0 < v j)
    {w : Fin (m+1) → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∃ i, 0 < v i ∧ ∀ j, 0 ≤ delete v i w j := by
  let S := Finset.univ.filter fun i => 0 < v i
  have mem (i) : i ∈ S ↔ 0 < v i := by simp [S]
  obtain ⟨i,hi,least⟩ := Finset.exists_min_image S (fun i => w i / v i)
    (some_pos.imp fun j => (mem j).mpr)
  have hp := (mem i).mp hi
  refine ⟨i,hp,fun j => sub_nonneg.mpr ?_⟩
  by_cases hj : 0 < v (i.succAbove j)
  · exact (le_div_iff₀ hj).mp (least _ ((mem _).mpr hj))
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hw i) hp.le)
      (le_of_not_gt hj)).trans (hw _)

/-- A fixed subarray and a fixed change of weights work frequently
along any filter admitting frequently nonnegative weights. -/
theorem support {N : ℕ} {p : Fin m → Space} (unit : ∀ i, ‖p i‖ = 1)
    (size : (D+1)^2 ≤ N) (enough : N ≤ m)
    {α : Type*} {l : Filter α} (q : α → Fin m → ℝ)
    (pos : ∃ᶠ t in l, ∀ i, 0 ≤ q t i) :
    ∃ (e : Fin N ↪ Fin m) (A : (Fin m → ℝ) →ₗ[ℝ] (Fin N → ℝ)),
      (∀ w, ∀ f ∈ space Space D, ∑ i, A w i * f (p (e i)) = ∑ i, w i * f (p i)) ∧
      ∃ᶠ t in l, ∀ i, 0 ≤ A (q t) i := by
  induction enough with
  | refl => exact ⟨Function.Embedding.refl _,LinearMap.id,fun _ _ _ => rfl,pos⟩
  | @step m hm ih =>
    obtain ⟨v,hv,zero⟩ := relation unit (Nat.lt_succ_of_le (size.trans hm))
    have choice : ∃ᶠ t in l, ∃ i, 0 < v i ∧ ∀ j, 0 ≤ delete v i (q t) j :=
      pos.mono fun _ ht => choose_index hv ht
    obtain ⟨i,hit⟩ := frequently_exists.mp choice
    have hi := hit.exists.choose_spec.1
    let e : Fin m ↪ Fin (m+1) := ⟨i.succAbove, Fin.succAbove_right_injective⟩
    obtain ⟨r,A,eq,good⟩ := ih (p := p ∘ e) (fun j => unit (e j))
      (fun t => delete v i (q t)) (hit.mono fun _ h => h.2)
    refine ⟨r.trans e,A.comp (delete v i),?_,good⟩
    intro w f hf
    exact (eq _ _ hf).trans (preserve hi (zero _ hf) w)

end Compression

/-- Preserve moments through degree D on N distinct unit sites. The
weights of the output family are nonnegative arbitrarily close to zero. -/
theorem compress {m N D : ℕ} {p : Fin m → Space}
    (inj : Function.Injective p) (unit : ∀ i, ‖p i‖ = 1)
    (size : (D+1)^2 ≤ N) (enough : N ≤ m) (q : ℝ → Fin m → ℝ)
    (pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < q t i) :
    ∃ (u : Fin N → Space) (A : (Fin m → ℝ) →ₗ[ℝ] (Fin N → ℝ)),
      Function.Injective u ∧ (∀ i, ‖u i‖ = 1) ∧
      (∀ w, ∀ f ∈ space Space D, ∑ i, A w i * f (u i) = ∑ i, w i * f (p i)) ∧
      ∃ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ A (q t) i := by
  obtain ⟨e,A,eq,good⟩ := Compression.support unit size enough q
    (pos.frequently.mono fun _ ht i => (ht i).le)
  exact ⟨p ∘ e,A,inj.comp e.injective,fun i => unit _,eq,good⟩

end
end Max.Hypotheses.PolyMax.Realization
