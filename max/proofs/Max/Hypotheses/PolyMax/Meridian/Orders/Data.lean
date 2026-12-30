import Max.Hypotheses.PolyMax.Meridian.Orders.Local

/-! # All meridian equilibria with physical orders

The normalized leading terms exclude accumulation at the poles, the
physical zeros and infinity. In particular the meridian count is finite
even for a neutral configuration with vanishing dipole.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Layers Winding Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a q : Fin n → ℝ}

open Orders in
structure Orders (a q : Fin n → ℝ) where
  roots : Finset ℂ
  mem_iff : ∀ z, z ∈ roots ↔ Equilibrium (axis ∘ a) q (embed z)
  order : ℂ → ℕ
  principal : ∀ z ∈ roots, ∃ H, Principal (field (axis ∘ a) q) (embed z) H (order z)
  infinity : ℕ
  lower : ∀ j < infinity, moment a q j = 0
  active : moment a q infinity ≠ 0

namespace Orders

private theorem isolated (ha : Function.Injective a) (nz : ∀ i, q i ≠ 0)
    (act : ∃ i, q i ≠ 0) (z : ℂ) : ∀ᶠ y in 𝓝[≠] z, forceC a q y ≠ 0 := by
  by_cases pole : ∃ i, z = (a i : ℂ)
  · obtain ⟨i,rfl⟩ := pole
    exact (pole_branch ha nz i).ne_zero.mono fun _ h => (div_ne_zero_iff.mp h).1
  have away := not_exists.mp pole
  by_cases zero : forceC a q z = 0
  · have eq : Equilibrium (axis ∘ a) q (embed z) :=
      ⟨embed_away.mpr away, field_zero.mpr zero⟩
    obtain ⟨H,k,_,h⟩ := exists_coulomb_principal (injective_axis.comp ha) act eq
    exact (root_branch away h).ne_zero.mono fun _ b => (div_ne_zero_iff.mp b).1
  exact ((continuousAt_forceC q away).eventually_ne zero).filter_mono nhdsWithin_le_nhds

private theorem finite [NeZero n] (ha : Function.Injective a) (nz : ∀ i, q i ≠ 0) :
    {z | Equilibrium (axis ∘ a) q (embed z)}.Finite := by
  have act : ∃ i, q i ≠ 0 := ⟨0,nz 0⟩
  obtain ⟨m,_,lower,active⟩ := exists_moment ha act
  obtain ⟨K, compact, far⟩ := mem_cocompact.mp (outer_branch lower active).ne_zero
  let U (z : ℂ) := {y | y ≠ z → forceC a q y ≠ 0}
  have near (z) : U z ∈ 𝓝 z := eventually_nhdsWithin_iff.mp (isolated ha nz act z)
  obtain ⟨T,_,cover⟩ := compact.elim_nhds_subcover U (fun z _ => near z)
  apply T.finite_toSet.subset
  intro z eq
  have zero := field_zero.mp (show Equilibrium (axis ∘ a) q (embed z) from eq).2
  have hz : z ∈ K := by
    by_contra h
    exact (div_ne_zero_iff.mp (far h)).1 zero
  obtain ⟨x,hx,b⟩ := Set.mem_iUnion₂.mp (cover hz)
  exact (show z = x by by_contra ne; exact b ne zero).symm ▸ hx

theorem exists_orders [NeZero n] (ha : Function.Injective a) (nz : ∀ i, q i ≠ 0) :
    Nonempty (Orders a q) := by
  classical
  have act : ∃ i, q i ≠ 0 := ⟨0,nz 0⟩
  let T := (finite ha nz).toFinset
  have mem (z) : z ∈ T ↔ Equilibrium (axis ∘ a) q (embed z) := Set.Finite.mem_toFinset _
  choose! H k _ princ using fun z hz =>
    exists_coulomb_principal (injective_axis.comp ha) act ((mem z).mp hz)
  obtain ⟨m,_,lower,active⟩ := exists_moment ha act
  exact ⟨⟨T,mem,k,fun z hz => ⟨H z,princ z hz⟩,m,lower,active⟩⟩

variable (S : Orders a q)

theorem first {z : ℂ} (hz : z ∈ S.roots) :
    (∀ j < S.order z, iteratedFDeriv ℝ j (field (axis ∘ a) q) (embed z) = 0) ∧
      iteratedFDeriv ℝ (S.order z) (field (axis ∘ a) q) (embed z) ≠ 0 := by
  obtain ⟨H,h⟩ := S.principal z hz
  exact first_jet h (analyticAt_field ((S.mem_iff z).mp hz).1 q)

theorem infinity_order :
    analyticOrderAt (Axial.atInfinity Finset.univ a q 2) 0 = (S.infinity : ℕ∞) :=
  (order_infinity_iff a q _).mpr ⟨S.lower,S.active⟩

end Orders
end
end Max.Hypotheses.PolyMax.Meridian
