import Order.CommonChart

/-! Proposition 5.1, with one choice of constants for every stage. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient
open Concrete

theorem proposition51 : Uniform D fun r _ => ∀ j, r.Input j → r.Rare j := by
  obtain ⟨C,hc,rig⟩ := Rec.Fibre.Mesh.square_rigidity rigidity
  intro w
  filter_upwards [Rec.missing_chart w,Rec.Fibre.context Rigid.charts w,Vib.free_uniform w,
    Rec.shell_tuning w hc,Rec.large_R w,Rec.exit_tuning w,Vib.Pinned.analytic_precision w]
    with a missing ctxt free tuning large tune ha
  intro num v cold U hu j inp
  have sp := (free num v cold U hu j inp).2
  have ct := ctxt num v cold U hu j sp
  by_contra bad
  obtain ⟨p,X,hx,N,net,⟨i,c⟩,mem,dense,absent,Q,onP,low⟩ := missing num v cold U hu j inp bad
  have small := tune.2.1 _ (sp.1 j le_rfl).1
  exact absent (Rec.common_chart hc rig ct large hx net mem dense (tuning.1 i).1
    (tuning.1 i).2 tuning.2.1 small (ha.trans (by norm_num)) (tuning.2.2.2 j)
    Q onP (tuning.2.2.1 _ (Rec.band_nn ..) low))

theorem total : Total D := by
  intro _ _ w
  filter_upwards [proposition51 w] with a bound
  intro num v cold U hu j inp _ _ _ _ _ _
  exact bound num v cold U hu j inp

end Orient
