import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryApprox

/-! # Positive arrays with simultaneous approximate fits

For each prescribed precision there is one positive array and one
set of m regular roots on which the constant test works for every
word of the prescribed code. The full set of equilibria has exactly
m+k(r+1) points and obeys the same exact polynomial obstruction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPacket

open HeightApolloniusBinaryRepeat HeightApolloniusBinaryLine HeightApolloniusBinaryPacked
open HeightApolloniusBinaryLineStrong HeightApolloniusBinaryStrong HeightApolloniusBinaryApprox
open HeightApolloniusBinaryError Electrostatics Filter Topology Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {k r m f : ℕ} {ε h : ℝ}

def roster (f m : ℕ) (h : ℝ) := univ.image (line ∘ middle f m h)

theorem marked (f m : ℕ) (h : ℝ) : sample f m h ⊆ roster f m h := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨i.natAdd f,mem_univ _,rfl⟩

theorem total (hp : 0 < h) : (roster f m h).card = f+m := by
  have lt := ordered (f := f) (m := m) hp
  rw [roster,card_image_of_injective _ (inj.comp lt.injective),card_univ,Fintype.card_fin]

structure Packet (k r m : ℕ) (ε : ℝ) (p : Fin (count k r m) → Space)
    (q : Fin (count k r m) → ℝ) (E T : Finset Space) : Prop where
  distinct : Function.Injective p
  pos : ∀ i, 0 < q i
  exact : ∀ y, Equilibrium p q y ↔ y ∈ E
  regular : ∀ y ∈ E, Nondegenerate p q y
  size : E.card = k*(r+1)+m
  marked : T ⊆ E
  kept : T.card = m
  strong : ∀ S : Finset Space, S ⊆ E → Strong p S r (cap k r) (code k r m)
  close : ∀ w ∈ code k r m, ∀ x ∈ T, Close p w 1 1 ε x

theorem realize (k r m : ℕ) (ep : 0 < ε) :
    ∃ p q E T, Packet k r m ε p q E T := by
  obtain ⟨h,pass,hp⟩ := ((uniform ep k r m).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h)).exists
  obtain ⟨dist,q,pos,all,reg,_⟩ := physical hp (k*(r+1)) m
  let E := roster (k*(r+1)) m h
  have law (y) : Equilibrium (sites k r m h) q y ↔ y ∈ E := by
    simpa only [sites,E,roster,mem_image,mem_univ,true_and,Function.comp_apply] using all y
  refine ⟨sites k r m h,q,E,rows k r m h,dist,pos,law,fun y hy => reg y ((law y).mpr hy),
    total hp,marked ..,size hp,?_,pass⟩
  intro S sub
  apply strong
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hy)
  exact ⟨_,rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPacket
