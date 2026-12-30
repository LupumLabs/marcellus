import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyNetwork
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcRate

/-! # Exact projective separation for a finite family of observations

Two rows conflict even when different sites observe different columns.
This strict test survives duplicating an observer before an arbitrarily
small generic perturbation. It supplies no quantitative angle floor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyDirections

open Electrostatics Challenge Set Filter Topology StableTip CancelSplit Record

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {p : Fin n → Space} {v w : Space} {R F : Type*}
  {z : R → F → Space}

/-- Some two-by-two coordinate minor is nonzero. -/
def Apart (v w : Space) := ∃ a : Fin 3, v a • w ≠ w a • v

theorem Apart.ne (h : Apart v w) (t : ℝ) : w ≠ t • v := by
  obtain ⟨a,ne⟩ := h
  rintro rfl
  apply ne
  simp only [PiLp.smul_apply,smul_eq_mul,smul_smul,mul_comm]

theorem apart (hv : v ≠ 0) (hw : w ≠ 0) (no : ∀ t : ℝ, t ≠ 0 → w ≠ t • v) :
    Apart v w := by
  unfold Apart
  by_contra! all
  obtain ⟨a,ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra! e
    exact hv (by ext a; exact e a)
  let t := (v a)⁻¹ * w a
  have eq : w = t • v := by
    unfold t
    rw [← smul_smul,← all a,inv_smul_smul₀ ha]
  exact no t (fun h => hw (by rw [eq,h,zero_smul])) eq

theorem Apart.stable {T : Type*} [TopologicalSpace T] {u w : T → Space} {a : T}
    (h : Apart (u a) (w a)) (cu : ContinuousAt u a) (cw : ContinuousAt w a) :
    ∀ᶠ b in 𝓝 a, Apart (u b) (w b) := by
  obtain ⟨k,ne⟩ := h
  have c : Continuous (fun v : Space => v k) := by fun_prop
  have uv := (c.continuousAt.comp cu).smul cw
  have vu := (c.continuousAt.comp cw).smul cu
  exact ((uv.ne_iff_eventually_ne vu).mp ne).mono fun _ n => ⟨k,n⟩

def Separate (p : Fin n → Space) (z : R → F → Space) :=
  ∀ r s, r ≠ s → ∀ a b j k, Apart (z r a - p j) (z s b - p k)

theorem duplicate_site (h : Separate p z) (j : Fin n) : Separate (duplicate p j) z := by
  have copy (i : Fin (n+1)) : ∃ l, duplicate p j i = p l := by
    refine Fin.cases ⟨j,rfl⟩ (fun l => ⟨l,by simp [duplicate]⟩) i
  intro r s ne a b i k
  obtain ⟨l,e⟩ := copy i
  obtain ⟨m,f⟩ := copy k
  rw [e,f]
  exact h r s ne a b l m

theorem stable [Finite R] [Finite F] {T : Type*} [TopologicalSpace T] {a : T}
    {q : T → Fin n → Space} {f : T → R → F → Space}
    (h : Separate (q a) (f a)) (cq : ∀ j, ContinuousAt (fun b => q b j) a)
    (cf : ∀ r k, ContinuousAt (fun b => f b r k) a) :
    ∀ᶠ b in 𝓝 a, Separate (q b) (f b) := by
  apply eventually_all.mpr
  intro r
  apply eventually_all.mpr
  intro s
  by_cases ne : r ≠ s
  · have ok : ∀ᶠ b in 𝓝 a, ∀ u v j k, Apart (f b r u - q b j) (f b s v - q b k) :=
      eventually_all.mpr fun u => eventually_all.mpr fun v => eventually_all.mpr fun j =>
        eventually_all.mpr fun k => (h r s ne u v j k).stable
          ((cf r u).sub (cq j)) ((cf s v).sub (cq k))
    exact ok.mono fun _ b _ => b
  exact Eventually.of_forall fun _ k => (ne k).elim

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyDirections
