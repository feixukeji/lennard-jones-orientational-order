import Order.VolumeCentres

/-! Lemma 8.2, using the same physical flow for the norm estimates and
the comparison of periods. The plane correction is obtained by exhaustion. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete

theorem finite_flow : Uniform D fun r _ =>
    ∀ j, r.Input j → solves r j (r.flow j) ∧
      ∀ t ∈ Icc (0:ℝ) 1, FiniteBounds r j (r.flow j t) := by
  intro w
  filter_upwards [minL_le w,sector_evolution w,flow_norms w,Volume.volume_sources w]
    with a lo evo norms vol
  intro n v c U hu j hi
  let r := run a U
  obtain ⟨sol,strong⟩ := evo n v c U hu j hi
  have compare := Volume.compare_volumes n v c hu hi (lo j) strong (vol n v c U hu j hi)
  have bound := norms n v c U hu j hi
  refine ⟨sol,fun t ht => ?_⟩
  obtain ⟨insert,first⟩ := compare t ht
  change FiniteBounds r j (r.flow j t)
  refine ⟨?_,?_,?_,insert,first⟩
  · rintro (_|p) hp
    · contradiction
    exact (bound p hp t ht).2.1 1 le_rfl (by decide)
  · rintro k hk h7 (_|p) hp
    · contradiction
    have h := (bound p hp t ht).2.2 k (by omega) h7
    rw [expense,ite_eq_right (by omega : k ≠ 1)] at h
    exact h
  rintro k hk h6 (_|p) hp
  · contradiction
  have h := (bound p hp t ht).2.1 k (by omega) h6
  rw [expense,ite_eq_right (by omega : k ≠ 1)] at h
  exact h

end Orient.Evo

namespace Orient
open Concrete Evo

theorem propagation : Propagation D := by
  apply propagation_of_finite
  intro w
  filter_upwards [finite_flow w] with a flow
  intro n v c U hu j hi _ _ _ _
  obtain ⟨s,b⟩ := flow n v c U hu j hi
  exact ⟨⟨_,s⟩,b⟩

theorem lemma82 : Uniform D fun r _ => ∀ j, r.Input j → r.Propagated j := by
  intro w
  filter_upwards [propagation w,Vib.free_uniform w,four_integrals w,lemma81 w]
    with a step free four incoming
  intro n v c U hu j hi
  exact step n v c U hu j hi (free n v c U hu j hi).2 (gates v hu j)
    (four n v c U hu j hi) (incoming n v c U hu j hi)

end Orient
