import Order.VolumeEnergyEstimates

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Thin Swap.End

private lemma large_period {a : Params} {j : ℕ} {p : Period}
    (num : Numeric a) (sc : Swap.LocalScale a) (hp : a.radius j ≤ p.L) :
    10+a.η ≤ p.L := by
  obtain ⟨one,_,_,far,_⟩ := Swap.period_bounds num sc hp
  linarith only [far,one,sc.2.1,mul_le_mul_of_nonneg_right (Swap.K_large a)
    (Nat.cast_nonneg (a.R j) : 0 ≤ (a.R j:ℝ))]

theorem volume_energy : Uniform D fun r _ =>
    ∀ j, r.Input j → volumeEnergy r j := by
  intro w
  filter_upwards [flow_norms w,sector_evolution w,Swap.local_scale w,Flow.Exponent.gas_fee w,
    Energy.fees w] with a norms evolve sc gf fees
  intro num v cold U hu j hi
  let r := run a U
  change volumeEnergy r j
  intro d hp hq t ht B bn ctl
  have bud : Budgets r j := ⟨fun _ => rfl,rfl⟩
  have gd : Energy.GasData r j d :=
    Energy.gas_data v cold bud fees (large_period num sc hp) (large_period num sc hq)
  have sol := (evolve num v cold U hu j hi).1
  have bounds (p : Period) (h : r.a.radius j ≤ p.L) : Flow.Exponent.Bounds r j p t :=
    Flow.Exponent.inputs num v cold sc gf hu sol h ht (norms num v cold U hu j hi p h t ht).1
  have left := bounds d.p hp
  have right := bounds d.q hq
  intro k x σ o ok u m I J F A aligned
  have tup := Energy.tuple ok
  dsimp only
  constructor
  · intro T
    rw [Energy.value_eq,Energy.value_eq,Energy.side_sub]
    exact Energy.value_est left.sc gd bn ctl tup m (Energy.vertex_change aligned F T)
  intro all del
  subst I
  obtain ⟨lreg,rreg⟩ := Energy.regions left.sc.eta tup aligned
  rw [Energy.op_eq left tup.left lreg del,Energy.op_eq right tup.right rreg del,
    Energy.side_sub]
  refine ⟨⟨Energy.side_bound left tup.left lreg o,Energy.side_bound right tup.right rreg o⟩,
    Energy.op_est left.sc gd bn ctl ok aligned,fun far => ⟨?_,?_⟩⟩
  · have eq := (tup.centre m o.1).2
    rw [← eq]
    exact Energy.side_far right (d.q.wrap_spec _).1 tup.right rreg (far.trans_eq eq.symm)
  exact fun _ hs => Energy.jump_est left.sc gd bn ctl ok aligned far hs

end Orient.Evo.Volume
