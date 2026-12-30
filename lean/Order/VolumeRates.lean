import Order.VolumeRatesCoefficient

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Swap.End

theorem matching_rates : Uniform D fun r _ => ∀ j, r.Input j → matchingRates r j := by
  intro w
  filter_upwards [Rates.data_event w] with a data
  intro n v c U hu j hi p q hp hq e b he z C B A rp rq f lab t
  have d := data n v c U hu j hi p q hp hq
  let s := Aligned.shift p z
  let E := Aligned.compare p q z e
  have fit (u : Period) (h : room u z (C ∪ B ∪ A)) :
      room u (p.fold z) (act s C ∪ act s B ∪ act s A) := by
    rw [← act_union,← act_union,← Aligned.shift_centre]
    exact (Aligned.room_act s).mpr h
  have hw : E (p.fold z) ∈ q.domain := by
    rw [Aligned.centre]
    exact q.fold_mem _
  have eq := Rates.coeff_central d (Aligned.orientation p q z he) (p.fold_mem z) hw
    (fit p rp) (fit q rq) (twist_label s false lab) t
  simp only [s,Aligned.centre,Aligned.compare_act,Aligned.down_shift,Aligned.label_shift,
    Aligned.label_compare] at eq
  exact eq

end Orient.Evo.Volume
