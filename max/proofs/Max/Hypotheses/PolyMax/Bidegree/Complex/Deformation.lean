import Max.Hypotheses.PolyMax.Bidegree.Complex.Grid
import Max.Hypotheses.PolyMax.Bidegree.Model

/-! # A real quadratic family passing through a prescribed complex system

Put the model in the quadratic coefficient and add it to the real part of
the constant coefficient. At the imaginary unit these contributions cancel.
For all but finitely many real parameters the model controls the rank.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Complexification

open Filter ComplexRoots Signature

set_option autoImplicit false

noncomputable section

variable {α β ι : Type} {D : ι → Degree}

private theorem quadratic {D : α ⊕ β → Degree} {A B M : Point α β → α ⊕ β → ℝ}
    (a : ∀ i, (fun x => A x i) ∈ level α β (D i))
    (b : ∀ i, (fun x => B x i) ∈ level α β (D i))
    (m : ∀ i, (fun x => M x i) ∈ level α β (D i)) :
    ∃ L : ℂ → Vec (α ⊕ β) → Vec (α ⊕ β), Pencil L ∧
      (∀ t i, CPoly (fun z => L t z i)) ∧
      ∀ t x i, L t (embed x) i = A x i + t * B x i + t ^ 2 * M x i := by
  choose p hp ep using fun i => exists_extension (a i)
  choose q hq eq using fun i => exists_extension (b i)
  choose r hr er using fun i => exists_extension (m i)
  refine ⟨fun t z i => p i z + t * q i z + t^2 * r i z, ?_, ?_, ?_⟩
  · intro i
    have pull {f : Vec (α ⊕ β) → ℂ} (hf : CPoly f) :
        CPoly (fun z : Vec (Option (α ⊕ β)) => f (z ∘ some)) :=
      hf.comp (v := fun z => z ∘ some) (fun j => CPoly.coord (some j))
    exact ((pull (hp i)).add ((CPoly.coord none).mul (pull (hq i)))).add
      (((CPoly.coord none).pow 2).mul (pull (hr i)))
  · exact fun t i => ((hp i).add ((CPoly.const t).mul (hq i))).add
      ((CPoly.const (t^2)).mul (hr i))
  · intro t x i
    simp only [ep, eq, er]

private theorem real_degree {A B M : Point α β → ι → ℝ}
    (a : ∀ i, (fun x => A x i) ∈ level α β (D i))
    (b : ∀ i, (fun x => B x i) ∈ level α β (D i))
    (m : ∀ i, (fun x => M x i) ∈ level α β (D i)) (t : ℝ) :
    ∀ i, (fun x => (A x + t • B x + t^2 • M x) i) ∈ level α β (D i) :=
  fun i => (level α β (D i)).add_mem
    ((level α β (D i)).add_mem (a i) ((level α β (D i)).smul_mem t (b i)))
    ((level α β (D i)).smul_mem (t^2) (m i))

variable [Fintype α] [Fintype β]

/-- A polynomial pencil through `F` with the required upper bound for distinct
complex roots on a cofinite set of real parameters. -/
theorem deformation (J : Type) [Fintype J] (D : α ⊕ β → Degree)
    {F : Vec (α ⊕ β) → Vec (α ⊕ β)}
    (pol : ∀ i, CPoly (fun x => F x i))
    (re : ∀ i, (fun x => (F (embed x) i).re) ∈ level α β (D i))
    (im : ∀ i, (fun x => (F (embed x) i).im) ∈ level α β (D i)) :
    ∃ L : ℂ → Vec (α ⊕ β) → Vec (α ⊕ β), Pencil L ∧ L Complex.I = F ∧
      ∀ᶠ t : ℝ in cofinite, ∀ z : J → Vec (α ⊕ β), Function.Injective z →
        (∀ j, L t (z j) = 0) → Fintype.card J ≤ budget D (Fintype.card α) := by
  classical
  let v : α ⊕ β → ℝ := fun i => ((Fintype.equivFin _ i).val : ℝ)
  have distinct : Function.Injective v :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin _).injective)
  let rows := fun i => model (α := α) (β := β) (v i) (D i)
  let M := fun x i => (rows i).f x
  have degrees (i) : (rows i).d = D i := model_d _ _
  have m (i) : (fun x => M x i) ∈ level α β (D i) := by
    simpa only [degrees] using (rows i).mem
  let A := fun x i => (F (embed x) i).re + M x i
  let B := fun x i => (F (embed x) i).im
  have a (i) : (fun x => A x i) ∈ level α β (D i) :=
    (level α β (D i)).add_mem (re i) (m i)
  obtain ⟨L, pencil, lp, along⟩ := quadratic (A := A) (B := B) (M := M) a im m
  refine ⟨L, pencil, ?_, ?_⟩
  · funext z i
    refine congrFun (ext (lp Complex.I i) (pol i) ?_) z
    intro x
    rw [along, Complex.I_sq]
    dsimp only [A, B]
    rw [Complex.ofReal_add, neg_one_mul, mul_comm Complex.I, add_right_comm,
      add_neg_cancel_right, Complex.re_add_im]
  · obtain ⟨b, red⟩ := model_reduces (α := α) (β := β) distinct D (by simp)
    let h : Degree := (b,b) ⊔ ((1,1) ⊔ ((Fintype.card J,Fintype.card J) ⊔ Finset.univ.sup D))
    have big : (b,b) ≤ h := le_sup_left
    have large : (1,1) ≤ h := le_sup_left.trans le_sup_right
    have high : (Fintype.card J,Fintype.card J) ≤ h :=
      le_sup_left.trans (le_sup_right.trans le_sup_right)
    have fits (i) : D i ≤ h := (Finset.le_sup (f := D) (Finset.mem_univ i)).trans
      (le_sup_right.trans (le_sup_right.trans le_sup_right))
    have span := spans (M := rows) (F := A) (U := B) (red h big.1 big.2) degrees a im
    filter_upwards [span] with t ht
    intro z inj roots
    refine ht.complex_card (real_degree (A := A) (B := B) (M := M) a im m t)
      large high fits (lp t) ?_ inj roots
    intro x i
    rw [along]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, M]

end

end Max.Hypotheses.PolyMax.Bidegree.Complexification
