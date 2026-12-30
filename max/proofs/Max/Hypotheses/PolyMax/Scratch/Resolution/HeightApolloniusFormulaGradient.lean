import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaDiff

/-! # Degree of the cleared gradient on one physical sheet -/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaGradient

open HeightApolloniusFormula HeightApolloniusFormulaDiff

set_option autoImplicit false
noncomputable section

variable {b d : ℕ} {r : Fin b → Space} {f : Space → ℝ} {x : Space}

def grad (f : Space → ℝ) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => fderiv ℝ f x (unit i))

theorem smooth_grad (h : Built r d f) (off : Off r x) :
    DifferentiableAt ℝ (grad f) x := by
  refine (differentiableAt_piLp 2).mpr fun i => ?_
  have s := (smooth h off).fderiv_right (m := 1) (by simp)
  exact (s.clm_apply (contDiffAt_const (c := unit i))).differentiableAt (by simp)

theorem degree (h : Built r d f) (k : Fin 3) :
    ∃ g, Built r (b+d) g ∧ ∀ x, Off r x →
      g x = clear r x * fderiv ℝ f x (unit k) := by
  induction h with
  | const c =>
    refine ⟨_,fixed 0,fun x _ => ?_⟩
    rw [(hasFDerivAt_const c x).fderiv]
    simp
  | coord j =>
    let A : Space →L[ℝ] ℝ := EuclideanSpace.proj j
    refine ⟨_,((denominator r).scale (A (unit k))).raise (Nat.le_succ b),fun x _ => ?_⟩
    rw [show (fun t : Space => t j) = A from rfl,A.hasFDerivAt.fderiv,mul_comm]
  | radius i => exact single r i k
  | add hf hg left right =>
    obtain ⟨g,bg,eqg⟩ := left
    obtain ⟨l,bl,eql⟩ := right
    refine ⟨_,bg.add bl,fun x off => ?_⟩
    have step := (diff hf off).hasFDerivAt.fun_add (diff hg off).hasFDerivAt
    rw [eqg x off,eql x off,step.fderiv,_root_.add_apply,mul_add]
  | @mul d e f g hf hg left right =>
    obtain ⟨s,bs,eqs⟩ := left
    obtain ⟨t,bt,eqt⟩ := right
    have first := bs.mul hg
    have next := bt.mul hf
    rw [Nat.add_assoc] at first
    rw [Nat.add_assoc,Nat.add_comm e d] at next
    refine ⟨_,first.add next,fun x off => ?_⟩
    have step := (diff hf off).hasFDerivAt.fun_mul (diff hg off).hasFDerivAt
    rw [eqs x off,eqt x off,step.fderiv,_root_.add_apply,_root_.smul_apply,
      _root_.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  | raise _ le ih =>
    obtain ⟨s,bs,eq⟩ := ih
    exact ⟨s,bs.raise (Nat.add_le_add_left le b),eq⟩

theorem tilted (h : Built r d f) (c : Space) :
    ∃ H : Fin 3 → Space → ℝ, (∀ i, Built r (b+d) (H i)) ∧
      ∀ x, Off r x → ∀ i, H i x = clear r x * (grad f x i - c i) := by
  choose G bg eq using degree h
  refine ⟨fun i x => G i x - c i * clear r x,?_,?_⟩
  · exact fun i => (bg i).sub (((denominator r).scale (c i)).raise (Nat.le_add_right ..))
  intro x off i
  dsimp only
  rw [eq i x off,mul_sub,mul_comm (c i)]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaGradient
