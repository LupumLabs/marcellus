import Max.Hypotheses.PolyMax.Annulus.Probe.Correction
import Max.Hypotheses.PolyMax.Annulus.Probe.Distances
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Family

/-! # A common reference fiber for small real Coulomb fields -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset Lift Electrostatics WeakCore ComplexDegree

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {M δ R ε : ℝ} {p : Fin n → Space} {q : Fin n → ℝ}
  {o : Fin n} {t : Fin 10 → ℕ} {x : Space}

structure Small (p : Fin n → Space) (q : Fin n → ℝ) (M ε : ℝ) (x : Space) : Prop where
  size : ‖x‖ ≤ 2*M
  off : ∀ i, x ≠ p i
  force : ‖field p q x‖ ≤ ε

/-- Embed the original charges, assigning zero to the ten probes. -/
def center (q : Fin n → ℝ) : Fin (n+10) → ℂ :=
  Fin.append (fun i => (q i:ℂ)) (fun _ => 0)

def Fits (v : Space) (t : Fin 10 → ℕ) (δ : ℝ) (z : Fin 10 → ℂ) (x : Space) : Prop :=
  ∀ i, ‖z i - (reading v x (t i):ℂ)‖ < δ

theorem locate (scale : Scale p o M) (frame : Frame p o M t)
    (peak : |q o| = 1) (cap : ∀ i, |q i| ≤ 1)
    (big : 1 < R) (pos : 0 < ε) (cost : M^14000*ε ≤ 1/(8*R))
    (resolution : 0 < δ) (small : δ ≤ 10 * (2*(M^14000)^100))
    (room : 1/R < (δ/(10 * (2*(M^14000)^100)))^(degree (n+10))) :
    ∃ s : Finset (Fin 10 → ℂ), s.card ≤ degree (n+10) ∧
      ∀ x, Small p q M ε x → ∃ z ∈ s, Fits (p o) t δ z x := by
  classical
  let r := Fin.append p (curve ∘ t)
  let a := center q
  have pc : ‖a (o.castAdd 10)‖ = 1 := by simp [a,center,peak]
  have cc (j) : ‖a j‖ ≤ 1 := by
    cases j using Fin.addCases <;> simp [a,center,cap]
  obtain ⟨b,ref,finish⟩ := near_good r a (ε := 1/(8*R)) (by positivity)
  let readout (w : Point (n+10)) (i : Fin 10) := ratio (o.castAdd 10) (Fin.natAdd n i) w
  refine ⟨((universal r).fiber b).image readout,
    card_image_le.trans ((universal r).card b),fun x hx => ?_⟩
  obtain ⟨d,bd,simple⟩ := frame.simple scale.large hx.size hx.off pos hx.force
  let actual := Fin.append (fun i => (q i:ℂ)) d
  have start (j) : ‖actual j - a j‖ ≤ 1/(8*R) := by
    cases j using Fin.addCases with
    | left i => simp [actual,a,center]; positivity
    | right i => simpa [actual,a,center] using (bd i).trans cost
  obtain ⟨w,hw,close⟩ := joint (h := universal r) (Fin.natAdd n : Fin 10 → Fin (n+10))
    frame.scale big pc cc start finish simple ref resolution (by simpa using small)
      (by simpa using room)
  refine ⟨readout w,mem_image_of_mem _ hw,fun i => ?_⟩
  have exactRead : ratio (o.castAdd 10) (Fin.natAdd n i) (physical r x) =
      (reading (p o) x (t i):ℂ) := by
    simp [ratio,r,reading,div_eq_mul_inv,mul_comm]
  rw [← exactRead]
  exact close i

theorem diameter (scale : Scale p o M) (frame : Frame p o M t)
    {z : Fin 10 → ℂ} {y : Space} (hx : Small p q M ε x) (hy : Small p q M ε y)
    (fx : Fits (p o) t δ z x) (fy : Fits (p o) t δ z y) :
    ‖x-y‖ ≤ M^1167 * (δ+δ) := by
  apply recover scale.large (scale.sites o) hx.size hy.size (hx.off o) (hy.off o)
    frame.inj frame.cap
  intro i
  have step := (norm_sub_le_norm_sub_add_norm_sub
    (reading (p o) x (t i):ℂ) (z i) (reading (p o) y (t i):ℂ)).trans
    (add_le_add ((norm_sub_rev _ _).le.trans (fx i).le) (fy i).le)
  rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at step

end
end Max.Hypotheses.PolyMax.Annulus.Probe
