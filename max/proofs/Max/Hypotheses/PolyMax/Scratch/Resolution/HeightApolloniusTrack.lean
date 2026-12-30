import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSubstitute

/-! # A scalar secant with a sample denominator

Fix an anchor y, a sample x and a multiplier M on the sample.
A track supplies one linear form per row, equal to the derivative at
coincident rows and giving the actual increment at every row.
Multiplying by M gives bounded filtration cost for each entry and
for the sampled values. Products permit different multipliers.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrack

open HeightApolloniusSpace HeightApolloniusCost

set_option autoImplicit false
noncomputable section

variable {I J : Type*}

structure Track (p : I → Space) (x : J → Space) (y : Space) (M : J → ℝ)
    (d : ℕ) (f : Space → ℝ) : Prop where
  weight : Cost p x d M
  value : Cost p x d (fun z => M z * f (x z))
  forms : ∃ L : J → Space →L[ℝ] ℝ,
    (∀ z, L z (x z - y) = f (x z) - f y) ∧
    (∀ z, x z = y → HasFDerivAt f (L z) y) ∧
    ∀ v : Space, Cost p x d (fun z => M z * L z v)

variable {p : I → Space} {x : J → Space} {y : Space} {M N : J → ℝ}
  {a b : ℕ} {f g : Space → ℝ}

theorem Track.raise (h : Track p x y M a f) (le : a ≤ b) : Track p x y M b f := by
  obtain ⟨L,r,d,w⟩ := h.forms
  exact ⟨enlarge h.weight le,enlarge h.value le,L,r,d,fun v => enlarge (w v) le⟩

theorem Track.adjust (h : Track p x y M a f) {U : J → ℝ} (mul : Cost p x b N)
    (eq : ∀ z, U z = M z * N z) : Track p x y U (a+b) f := by
  obtain ⟨L,r,d,w⟩ := h.forms
  refine ⟨change (times h.weight mul) (fun z => (eq z).symm),?_,L,r,d,?_⟩
  · exact change (times h.value mul) fun z => by rw [eq,mul_right_comm]
  intro v
  exact change (times (w v) mul) fun z => by rw [eq,mul_right_comm]

theorem Track.const (w : Cost p x a M) (c : ℝ) : Track p x y M a (fun _ => c) := by
  refine ⟨w,?_,fun _ => 0,by simp,fun _ _ => hasFDerivAt_const c y,?_⟩
  · exact change (HeightApolloniusCost.scale c w) fun _ => mul_comm ..
  intro v
  simpa using fixed (p := p) (x := x) (d := a) 0

theorem Track.add (hf : Track p x y M a f) (hg : Track p x y M a g) :
    Track p x y M a (fun t => f t + g t) := by
  obtain ⟨L,r,d,w⟩ := hf.forms
  obtain ⟨K,s,c,u⟩ := hg.forms
  refine ⟨hf.weight,change (plus hf.value hg.value) (fun _ => (mul_add ..).symm),
    fun z => L z + K z,?_,fun z e => (d z e).fun_add (c z e),?_⟩
  · intro z
    rw [_root_.add_apply,r,s]
    ring
  intro v
  exact change (plus (w v) (u v)) fun z => by rw [_root_.add_apply,mul_add]

theorem Track.sub (hf : Track p x y M a f) (hg : Track p x y M a g) :
    Track p x y M a (fun t => f t - g t) := by
  obtain ⟨L,r,d,w⟩ := hf.forms
  obtain ⟨K,s,c,u⟩ := hg.forms
  refine ⟨hf.weight,change (minus hf.value hg.value) (fun _ => (mul_sub ..).symm),
    fun z => L z - K z,?_,fun z e => (d z e).fun_sub (c z e),?_⟩
  · intro z
    rw [_root_.sub_apply,r,s]
    ring
  intro v
  exact change (minus (w v) (u v)) fun z => by rw [_root_.sub_apply,mul_sub]

theorem Track.mul (hf : Track p x y M a f) (hg : Track p x y N b g) :
    Track p x y (fun z => M z * N z) (a+b) (fun t => f t * g t) := by
  obtain ⟨L,r,d,w⟩ := hf.forms
  obtain ⟨K,s,c,u⟩ := hg.forms
  refine ⟨times hf.weight hg.weight,change (times hf.value hg.value) (fun z => by ring),
    fun z => f (x z) • K z + g y • L z,?_,?_,?_⟩
  · intro z
    rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,r,s,smul_eq_mul,smul_eq_mul]
    ring
  · intro z e
    dsimp only
    rw [e]
    exact (d z e).fun_mul (c z e)
  intro v
  refine change (plus (times hf.value (u v))
    (HeightApolloniusCost.scale (g y) (times (w v) hg.weight))) fun z => ?_
  rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem Track.inv (h : Track p x y M a f) (ok : f y ≠ 0) (all : ∀ z, f (x z) ≠ 0) :
    Track p x y (fun z => M z * f (x z)) a (fun t => (f t)⁻¹) := by
  obtain ⟨L,r,d,w⟩ := h.forms
  refine ⟨h.value,change h.weight (fun z => (mul_inv_cancel_right₀ (all z) _).symm),
    fun z => (-(f (x z)*f y)⁻¹) • L z,?_,?_,?_⟩
  · intro z
    rw [_root_.smul_apply,smul_eq_mul,r]
    field_simp [all z,ok]
    ring
  · intro z e
    dsimp only
    rw [e,← sq]
    exact (hasDerivAt_inv ok).comp_hasFDerivAt y (d z e)
  intro v
  refine change (HeightApolloniusCost.scale (-(f y)⁻¹) (w v)) fun z => ?_
  rw [_root_.smul_apply,smul_eq_mul]
  field_simp [all z,ok]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrack
