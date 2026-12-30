import Order.SeamFibre
import Order.StitchGeometry
import Orient.Swap.Loc.Embedding
import Order.SourceCountOld
import Order.SourceCountRefill

noncomputable section
open LJ LJ.Local Real MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}

theorem source_count (c : End.Context a U j p q ν)
    (ok : (run a U).ChannelOK j p ν) (size' : FillSize a j ((run a U).spacing j))
    (es : EdgeScale a ((run a U).spacing j)) :
    let r := run a U
    r.Zo j p ν ≤ integrate (a.topBit j+1) (polygon a j p ν) (fibreMass r j p q ν true false) := by
  intro r
  change integrate (a.topBit j+1) (polygon a j p ν) (fun A =>
    ENNReal.ofReal (r.old j p ν A * r.gamma j p ν A * exp (r.localH j p ν A))) ≤ _
  refine mass_mono fun A col => ?_
  by_cases h : 0 < r.old j p ν A * r.gamma j p ν A
  · have gn : 0 ≤ r.gamma j p ν A := (gamma_range (a := a) (U := U) j p ν A).1
    have old := pos_of_mul_pos_left h gn
    have pos := pos_of_mul_pos_right h old.le
    have le : r.old j p ν A ≤ 1 := old_le_one (a := a) (j := j) (l := r.spacing)
      (p := p) (ν := ν) (fun x hx => (ok.2.2.1 x hx).2) col
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left gn le) (exp_pos _).le)).trans
      (SourceCount.old_term c size' es col old pos)
  rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (exp_pos _).le)]
  exact bot_le

private lemma mass_mono_on {k : ℕ} {B : Set Plane} {f g : Cloud → ℝ≥0∞}
    (m : MeasurableSet B) (h : ∀ A, (∀ y ∈ A, y.1 ∈ B) → f A ≤ g A) :
    integrate k B f ≤ integrate k B g := by
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => m)] with x hx
  refine Finset.sum_le_sum fun σ _ => h _ ?_
  intro y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact hx i (Set.mem_univ i)

theorem refill_count (c : End.Context a U j p q ν) (sc : SpokeScale a) :
    let r := run a U
    integrate (a.topBit j+1) (polygon a j p ν) (fibreMass r j p q ν false false) ≤ r.Zn j p ν := by
  intro r
  have m : MeasurableSet (polygon a j p ν) :=
    Evo.Dyn.polygon_meas a j p (measurable_const (a := ν.1)) (fun _ => ν.2.1)
      (measurable_const (a := ν.2.2)) measurable_id
  change _ ≤ integrate (a.topBit j+1) (polygon a j p ν) (fun A =>
    ENNReal.ofReal (r.refill j p ν A * r.gamma j p ν A * exp (r.localH j p ν A)))
  exact mass_mono_on m fun A inside' => SourceCount.refill_term c sc (A := A)
    fun y hy => (inside' y hy).1

end Orient.Swap.Str
