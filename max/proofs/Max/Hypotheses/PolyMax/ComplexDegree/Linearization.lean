import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Differential
import Max.Hypotheses.PolyMax.Annulus.Equations

/-! # The field and spatial derivative as twelve linear observations -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Linearization

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

abbrev Entry := Fin 3 ⊕ (Fin 3 × Fin 3)

/-- A unit charge's force and derivative at a signed inverse distance.
Eliminating its radial tangent gives the fifth power. -/
def column (d : V) (r : ℂ) : Entry → ℂ :=
  Sum.elim (fun j => r^3 * d j) fun (j,k) =>
    (if k = j then r^3 else 0) - 3 * r^5 * d j * d k

variable {n : ℕ} {p : Fin n → Space} {a : Fin n → ℂ} {z : Lift.Point n}

def row (p : Fin n → Space) (z : Lift.Point n) (i : Fin n) :=
  column (pos z - embed (p i)) (invDist z i)

def jet (p : Fin n → Space) (a : Fin n → ℂ) (z : Lift.Point n) (l : Entry) :=
  ∑ i, a i * row p z i l

def Regular (J : Entry → ℂ) : Prop :=
  ∀ v : V, (∀ j, ∑ k, J (.inr (j,k)) * v k = 0) → v = 0

private def plain (p : Fin n → Space) (a : Fin n → ℂ) : Frame n :=
  ⟨fun _ => 1,fun i => embed (p i),a,fun _ => 1⟩

private theorem system (p : Fin n → Space) (a : Fin n → ℂ) :
    (plain p a).system = Lift.system p a := by
  funext z i
  cases i <;>
    simp only [Frame.system,plain,pack,Sum.elim_inl,Sum.elim_inr,Frame.force,Frame.delta,
      one_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Lift.system,quad_eq] <;> rfl

private def radial (p : Fin n → Space) (z : Lift.Point n) (v : V) (i : Fin n) :=
  -(invDist z i)^3 * ((pos z - embed (p i)) ⬝ᵥ v)

private theorem evaluate (d v : V) (r b : ℂ) (j : Fin 3) :
    ∑ k, b * column d r (.inr (j,k)) * v k =
      b * r^3 * v j + b * (3 * r^2 * (-r^3 * (d ⬝ᵥ v))) * d j := by
  simp only [column,Sum.elim_inr,mul_sub,sub_mul,mul_ite,ite_mul,mul_zero,zero_mul,
    sum_sub_distrib,sum_ite_eq',mem_univ,if_true,dotProduct]
  simp only [mul_assoc,← mul_sum]
  ring

private theorem derivative (p : Fin n → Space) (a : Fin n → ℂ)
    (z : Lift.Point n) (v : V) (j : Fin 3) :
    (∑ k, jet p a z (.inr (j,k)) * v k) =
      ((∑ i, (plain p a).mass i * invDist z i ^ 3 * (plain p a).rate i) • v +
        ∑ i, ((plain p a).mass i * (3 * invDist z i ^ 2 * radial p z v i)) •
          (plain p a).delta (pos z) i) j := by
  simp only [jet,row,sum_mul]
  rw [sum_comm]
  simp only [evaluate,plain,Frame.delta,one_smul,mul_one,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_apply,sum_mul,radial,sum_add_distrib]

private theorem tangent_iff (root : Lift.system p a z = 0) (v : V) (e : Fin n → ℂ) :
    (plain p a).Tangent (pos z) (invDist z) v e ↔
      e = radial p z v ∧ ∀ j, ∑ k, jet p a z (.inr (j,k)) * v k = 0 := by
  have inv (i) : (invDist z i)^2 * square (pos z - embed (p i)) = 1 := by
    rw [← quad_eq]
    exact sub_eq_zero.mp (congrFun root (.inr i))
  have aux (i) : radial p z v i * square ((plain p a).delta (pos z) i) +
      invDist z i * (plain p a).rate i * ((plain p a).delta (pos z) i ⬝ᵥ v) = 0 := by
    simp only [plain,Frame.delta,one_smul,mul_one,radial]
    linear_combination -invDist z i * ((pos z - embed (p i)) ⬝ᵥ v) * inv i
  constructor
  · intro t
    have eq : e = radial p z v := by
      funext i
      have nz : square ((plain p a).delta (pos z) i) ≠ 0 := by
        simp only [plain,Frame.delta,one_smul]
        exact right_ne_zero_of_mul ((inv i).trans_ne one_ne_zero)
      exact mul_right_cancel₀ nz (add_right_cancel ((t.aux i).trans (aux i).symm))
    subst e
    exact ⟨rfl,fun j => (derivative p a z v j).trans (congrFun t.force j)⟩
  rintro ⟨rfl,eq⟩
  exact ⟨funext fun j => (derivative p a z v j).symm.trans (eq j),aux⟩

theorem root_iff :
    Lift.system p a z = 0 ↔
      (∀ i, invDist z i ^ 2 * square (pos z - embed (p i)) = 1) ∧
      ∀ j, jet p a z (.inl j) = 0 := by
  rw [← system,Frame.root_iff,and_comm]
  simp only [plain,Frame.delta,one_smul,Frame.force,funext_iff,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Pi.zero_apply,jet,row,column,Sum.elim_inl,mul_assoc]

/-- The lift is simple exactly when the spatial derivative is injective. -/
theorem simple_iff (root : Lift.system p a z = 0) :
    Simple (Lift.system p a) z ↔ Regular (jet p a z) := by
  constructor
  · intro h v eq
    have tan := (tangent_iff root v _).mpr ⟨rfl,eq⟩
    have ker := tan.kernel
    rw [system] at ker
    have zero : pack v (radial p z v) = 0 :=
      h.regular (ker.trans (map_zero _).symm)
    exact congrArg pos zero
  intro reg
  rw [← system]
  refine Frame.simple (by rwa [system]) (Lift.active root) ?_
  intro v e tan
  obtain ⟨he,eq⟩ := (tangent_iff root v e).mp tan
  have hv := reg v eq
  exact ⟨hv,by rw [he,hv]; funext i; simp [radial]⟩

/-- The supports and even the numbers of charges can differ. -/
theorem transfer (h : Simple (Lift.system p a) z)
    {m : ℕ} {b : Fin m → ℂ} {r : Fin m → Space} {w : Lift.Point m}
    (aux : ∀ i, invDist w i ^ 2 * square (pos w - embed (r i)) = 1)
    (same : jet r b w = jet p a z) : Simple (Lift.system r b) w := by
  have root : Lift.system r b w = 0 :=
    root_iff.mpr ⟨aux,by rw [same]; exact (root_iff.mp h.root).2⟩
  rw [simple_iff root,same]
  exact (simple_iff h.root).mp h

end
end Max.Hypotheses.PolyMax.ComplexDegree.Linearization
