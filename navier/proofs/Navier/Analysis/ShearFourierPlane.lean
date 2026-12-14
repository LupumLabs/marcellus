import Navier.Analysis.ShearFourierSpace
import Navier.Analysis.ShearFlow

/-! # Restriction of absolutely convergent sums to the invariant plane -/

namespace Navier.Shear.Nonlinear.Fourier

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] {a : E}

theorem plane_sum (f : Wave → E) (h : HasSum f a) (hz : ∀ l, l.1 ≠ 0 → f l = 0) :
    HasSum (fun k : K => f (0,k)) a := by
  have inj : Function.Injective (fun k : K => ((0,k) : Wave)) :=
    fun _ _ eq => congrArg Prod.snd eq
  exact (inj.hasSum_iff (fun l hn => hz l fun he => hn ⟨l.2, by rw [← he]⟩)).mpr h

theorem plane_double (f : Wave × Wave → E) (h : HasSum f a)
    (hz : ∀ l m, f (l,m) ≠ 0 → l.1 = 0 ∧ m.1 = 0) :
    HasSum (fun r : K × K => f ((0,r.1),(0,r.2))) a := by
  let e : K × K → Wave × Wave := fun r => ((0,r.1),(0,r.2))
  have inj : Function.Injective e := fun _ _ eq =>
    congrArg (fun z : Wave × Wave => (z.1.2,z.2.2)) eq
  refine (inj.hasSum_iff ?_).mpr h
  rintro ⟨⟨a,k⟩,⟨b,j⟩⟩ hn
  by_contra ne
  obtain ⟨ha,hb⟩ := hz _ _ ne
  exact hn ⟨(k,j), by simp only [e]; simp_all⟩

/-- Group ordered input pairs by receiving mode. -/
def byOutput : K × K ≃ K × K where
  toFun r := (r.2, r.1 - r.2)
  invFun r := (r.1 + r.2, r.1)
  left_inv := by intro r; ext <;> simp
  right_inv := by intro r; ext <;> simp

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.plane_double' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.plane_double
