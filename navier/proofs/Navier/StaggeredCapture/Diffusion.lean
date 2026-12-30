import Navier.StaggeredCapture.Links

/-! From paired links to grid-wide work. A wall link has two contributions,
one for each end. An ordinary link dissipates just once. -/

namespace Navier.StaggeredCapture

open Finset

set_option autoImplicit false
noncomputable section

variable {A C : Type} [Fintype A] [Fintype C]

namespace Mesh

variable (m : Mesh A C) (e : A → C → Link) (k : ℝ) (x : C → ℝ)

def diffusion (i : C) : ℝ :=
  ∑ b, ((e b i).rightRate k (m.g b) (x (m.prev b i)) (x i) +
    (e b (m.next b i)).leftRate k (m.g b) (x i) (x (m.next b i)))

def linkSum (amount : Link → ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∑ b, ∑ i, amount (e b i) k (m.g b) (x (m.prev b i)) (x i)

/-- Collect the two contributions of each link at its owning index. -/
theorem diffusion_pairing (v : C → ℝ) :
    pairing v (m.diffusion e k x) =
      ∑ b, ∑ i, (v i * (e b i).rightRate k (m.g b) (x (m.prev b i)) (x i) +
        v (m.prev b i) * (e b i).leftRate k (m.g b) (x (m.prev b i)) (x i)) := by
  simp only [pairing, diffusion, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [mul_add, sum_add_distrib]
  congr 1
  apply Fintype.sum_equiv (m.next b)
  intro i
  simp only [prev, Equiv.symm_apply_apply]

theorem diffusion_mass :
    ∑ i, m.diffusion e k x i = m.linkSum e k x Link.mass := by
  simpa only [pairing, one_mul, Link.conserves, linkSum] using
    m.diffusion_pairing e k x (fun _ => 1)

theorem diffusion_work :
    pairing x (m.diffusion e k x) =
      m.linkSum e k x Link.power - m.linkSum e k x Link.loss := by
  rw [diffusion_pairing]
  simp only [Link.balance, sum_sub_distrib, linkSum]

theorem dissipation_nonneg (hk : 0 ≤ k) : 0 ≤ m.linkSum e k x Link.loss :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Link.loss_nonneg _ _ _ _ _ hk

end Mesh

namespace Walls

variable {m : Mesh A C} (w : Walls m)

/-- Each axis has independently chosen lower and upper conditions. -/
def scalarLinks (sides : A → Side × Side) (b : A) (i : C) : Link :=
  if w.cut b i then .walls (sides b).1 (sides b).2 else .pair

def scalarRate (sides : A → Side × Side) (k : ℝ) (u : A → C → ℝ) (c : C → ℝ) (i : C) : ℝ :=
  m.transport id u c i + m.diffusion (w.scalarLinks sides) k c i

/-- No solenoidal premise is needed for scalar mass. Both lower and upper
inward fluxes enter with positive sign, even at zero diffusivity. -/
theorem scalar_mass (sides : A → Side × Side) (k : ℝ) (u : A → C → ℝ) (c : C → ℝ) :
    ∑ i, w.scalarRate sides k u c i = m.linkSum (w.scalarLinks sides) k c Link.mass := by
  simp only [scalarRate, sum_add_distrib, Mesh.scalar_mass, zero_add, Mesh.diffusion_mass]

/-- Residual divergence has a signed contribution even in exact arithmetic. -/
theorem scalar_defect (sides : A → Side × Side) (k : ℝ) (u : A → C → ℝ) (c : C → ℝ) :
    pairing c (w.scalarRate sides k u c) =
      m.linkSum (w.scalarLinks sides) k c Link.power -
        m.linkSum (w.scalarLinks sides) k c Link.loss -
        (∑ i, c i * c i * m.divergence u i) / 2 := by
  have twice := m.skew_defect id (fun _ _ => rfl) u c c
  simp only [id_eq, add_self_div_two] at twice
  have adv : pairing c (m.transport id u c) = -(∑ i, c i * c i * m.divergence u i) / 2 := by
    rw [← twice]
    ring
  rw [← Mesh.diffusion_work]
  simp only [pairing, scalarRate, mul_add, sum_add_distrib] at adv ⊢
  rw [adv]
  ring

/-- Rate of one half the squared norm, with held-wall power and prescribed
flux separated from the nonnegative gradient loss. -/
theorem scalar_balance (sides : A → Side × Side) (k : ℝ) (u : A → C → ℝ)
    (sol : m.Solenoidal u) (c : C → ℝ) :
    pairing c (w.scalarRate sides k u c) =
      m.linkSum (w.scalarLinks sides) k c Link.power -
        m.linkSum (w.scalarLinks sides) k c Link.loss := by
  rw [scalar_defect]
  simp [show ∀ i, m.divergence u i = 0 from sol]

theorem scalar_dissipates (sides : A → Side × Side) (k : ℝ) (hk : 0 ≤ k)
    (u : A → C → ℝ) (sol : m.Solenoidal u) (c : C → ℝ) :
    pairing c (w.scalarRate sides k u c) ≤ m.linkSum (w.scalarLinks sides) k c Link.power := by
  rw [scalar_balance _ _ _ _ sol]
  exact sub_le_self _ (m.dissipation_nonneg _ _ _ hk)

end Walls
end
end Navier.StaggeredCapture
