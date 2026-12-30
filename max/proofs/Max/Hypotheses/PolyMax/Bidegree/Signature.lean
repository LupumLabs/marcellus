import Max.Hypotheses.PolyMax.Bidegree.Arrangement
import Max.Hypotheses.PolyMax.Bidegree.Signature.Comparison
import Max.Hypotheses.PolyMax.Bidegree.Signature.Inertia

/-! # A signed two-block root bound

The leading model bounds the dimensions in two degree boxes. The large
box exhausts the complex solutions. An upper bound for the smaller rank
bounds both real indices, counting each conjugate pair once on both sides. -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Filter Topology

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {D : α ⊕ β → Degree} {H : Form α β} {e : Degree}
    {F U W : Point α β → α ⊕ β → ℝ}

variable {d : Degree} {k m : ℕ} {J : Type} [Fintype J] {x : J → Point α β}

/-- Every pair of admissible perturbations keeps the real roots in a
common compact set near zero. The set may depend on the perturbations. -/
def NoEscape {α β : Type} (D : α ⊕ β → Degree) (F : Point α β → α ⊕ β → ℝ) : Prop :=
  ∀ U W : Point α β → α ⊕ β → ℝ,
    (∀ i, (fun z => U z i) ∈ level α β (D i)) →
    (∀ i, (fun z => W z i) ∈ level α β (D i)) →
    ∃ K : Set (Point α β), IsCompact K ∧ ∀ᶠ r : ℝ in 𝓝 0, ∀ z,
      F z + r • U z + r^2 • W z = 0 → z ∈ K

omit [DecidableEq α] [DecidableEq β] in
private theorem large {M : α ⊕ β → Row α β} (red : Reduces (range M) m) (D : α ⊕ β → Degree)
    (d total : Degree) :
    ∃ h : Degree, ReducesAt (range M) h m ∧ (m+1,m+1) ≤ h ∧ d ≤ h ∧
      total ≤ h ∧ ∀ i, D i ≤ h := by
  obtain ⟨b,cover⟩ := red
  let h := ((b,b) : Degree) ⊔ ((m+1,m+1) ⊔ (d ⊔ (total ⊔ Finset.univ.sup D)))
  have big : ((b,b) : Degree) ≤ h := le_sup_left
  refine ⟨h,cover h big.1 big.2,le_sup_left.trans le_sup_right,?_,?_,?_⟩
  · exact le_sup_left.trans (le_sup_right.trans le_sup_right)
  · exact le_sup_left.trans (le_sup_right.trans (le_sup_right.trans le_sup_right))
  exact fun i => (Finset.le_sup (f := D) (Finset.mem_univ i)).trans
    (le_sup_right.trans (le_sup_right.trans (le_sup_right.trans le_sup_right)))

/-- Signed real roots cost only the excess of twice the truncated
dimension over the full two-block degree. -/
theorem discrepancy {t : α ⊕ β → ℝ} (distinct : Function.Injective t)
    (red : ReducesAt (range fun i => model (α := α) (β := β) (t i) (D i)) d k)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (tight : NoEscape D F)
    (degH : H ∈ level α β e)
    (split : ∀ a b : Degree, a+b+(Fintype.card α,Fintype.card β) ≤ e + ∑ i, D i →
      a ≤ d ∨ b ≤ d)
    (inj : Function.Injective x) (exactly : ∀ z, F z = 0 ↔ z ∈ range x)
    (simple : ∀ i, Function.Bijective (fderiv ℝ F (x i))) (nz : ∀ i, H (x i) ≠ 0) :
    |∑ i, if 0 < H (x i) * (jacobian F (x i)).det then (1:ℝ) else -1| ≤
      2*k - budget D (Fintype.card α) := by
  let M := fun i => model (α := α) (β := β) (t i) (D i)
  let W := fun z i => (M i).f z
  have degrees (i) : (M i).d = D i := model_d _ _
  have degW (i) : (fun z => W z i) ∈ level α β (D i) := by
    simpa only [degrees] using (M i).mem
  have full := model_reduces (α := α) (β := β) distinct D (by simp)
  obtain ⟨h,high,big,le,fits,rows_le⟩ := large full D d (e + ∑ i, D i)
  have large' : (1,1) ≤ h := le_trans (by constructor <;> simp) big
  obtain ⟨G⟩ := Grid.exists_grid α β h
  obtain ⟨A,y,degA,injA,regular⟩ := arrangement D
  let U := fun z => A z - F z - W z
  have degU (i) : (fun z => U z i) ∈ level α β (D i) :=
    (level α β (D i)).sub_mem ((level α β (D i)).sub_mem (degA i) (deg i)) (degW i)
  let L := fun (r : ℝ) z => F z + r • U z + r^2 • W z
  have eq : (fun z => F z + U z + W z) = A := by funext z; unfold U; abel
  obtain ⟨K,bound,diag,many⟩ := comparison G deg degU degW degH rows_le fits injA (by
    change ∀ i, (fun z => F z + U z + W z) (y i) = 0 ∧ _
    rw [eq]
    exact regular)
  obtain ⟨S,compact,close⟩ := tight U W degU degW
  have localSigns := stable_signs deg degU degW inj exactly simple degH nz compact close
  have good := ((many.and (spans red degrees deg degU)).and (spans high degrees deg degU))
  obtain ⟨r,⟨⟨w,lo⟩,hi⟩,z,injZ,allZ,signs⟩ := ((good.filter_mono
    (nhdsNE_le_cofinite 0)).and (localSigns.filter_mono nhdsWithin_le_nhds)).exists
  have reg : Diagonal G (L r) (K r) (budget D (Fintype.card α)) :=
    w.complete (rows deg degU degW r) hi big le_rfl
  have ans := reg.discrepancy (rows deg degU degW r) lo le (bound r) split
    large' rows_le fits injZ allZ
  have same (i) : 0 < K r (z i) (z i) ↔ 0 < H (x i) * (jacobian F (x i)).det := by
    rw [diag]
    exact (signs i).2
  simpa only [same] using ans

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
