import Order.ExitDiscs
import Order.ExitTuning
import Order.ColourWeight
import Orient.Evo.Dyn.Selection

noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Rec
open Concrete

def discSuccess (r : Run) (i : ℕ) (p : Period) (Y : Cloud) (x : Plane) :=
  ∀ z ∈ p.domain, sepDist p x z < discRadius r.a i → 1 ≤ r.prelim i p z Y

lemma exit_integral {a : Params} {U : Correction} {p : Period} {i : ℕ}
    (hk : 0 < a.κ) (hb : 0 < a.β) (hc : 0 < a.cz)
    (room : 2 * discRadius a i < p.L) (hR : 0 < a.R i)
    (Y : Cloud) (S : Finset Plane)
    (apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*discRadius a i ≤ sepDist p x y)
    (ok : ∀ x ∈ S, discSuccess (run a U) i p Y x) :
    S.card * (Real.pi*a.cz^2*a.κ*a.β/32) ≤ (run a U).exitRate i p Y := by
  let r := run a U
  let T := fun z => r.prelim i p z Y
  let f := fun z => a.κ*a.β*T z/(1+T z)
  have ht (z) : 0 ≤ T z := sum_nonneg fun _ _ => tsum_nonneg fun _ => le_max_left _ _
  have m : Measurable T := Evo.Dyn.prelim_meas a r.spacing i p measurable_id
    (Evo.Dyn.Many.const Y)
  have mf : Measurable f :=
    (m.const_mul (a.κ*a.β)).div ((measurable_const (a := (1:ℝ))).add m)
  have nn (z) : 0 ≤ f z :=
    div_nonneg (mul_nonneg (mul_pos hk hb).le (ht z)) (add_nonneg zero_le_one (ht z))
  have int : IntegrableOn f p.domain := by
    apply (integrableOn_const (C := a.κ*a.β) p.domain_lt_top.ne).integrable.mono_nonneg
      mf.aestronglyMeasurable (.of_forall nn)
    refine .of_forall fun z => (div_le_iff₀ (add_pos_of_pos_of_nonneg one_pos (ht z))).mpr ?_
    rw [mul_add,mul_one]
    exact le_add_of_nonneg_left (mul_pos hk hb).le
  have bound := exit_discs (M := a.κ*a.β/2)
    (show 0 < discRadius a i by unfold discRadius; positivity) room S apart f int
    (fun z _ => nn z) (by
      intro x hx z hz h
      have t : 1 ≤ T z := ok x hx z hz h
      apply (le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (ht z))).mpr
      linarith only [mul_le_mul_of_nonneg_left t (mul_pos hk hb).le])
  refine (le_div_iff₀ (by positivity : 0 < (a.R i : ℝ)^2)).mpr (le_trans ?_ bound)
  unfold discRadius
  exact le_of_eq (by ring)

end Orient.Rec
