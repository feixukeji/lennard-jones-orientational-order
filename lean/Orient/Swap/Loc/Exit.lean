import Orient.Swap.Loc.Area
import Orient.Swap.Loc.Locality
import Orient.Swap.Loc.Discs
import Orient.Swap.Base

/-! Local changes affect only a disc of centres. The same estimate treats
the previous exit terms in Γ and the present term in the flow. -/
noncomputable section
open LJ Set MeasureTheory Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {a : Params} {U : Correction} {i j : ℕ} {p : Period} {z : Plane}
  {X Y A B : Cloud} {ν : Channel}

def RateScale (a : Params) :=
  121*((34*K₀ a)^2*Real.pi) ≤ a.rateCost ∧ a.rateCost ≤ a.β ∧ a.κ ≤ 1

lemma rate_scale (w : Window) : ∀ᶠ a in table w, RateScale a := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  filter_upwards [knobs_large (by decide : 15 < 26)
    (121*((34*(30*(1+Gen.spacing w.m w.n)))^2*Real.pi)),
    knobs_large (by decide : 19 < 26) 1] with u b c
  filter_upwards [eventually_ge_atTop (u 15)] with β h
  exact fun t _ => ⟨b.le,h,inv_le_one_of_one_le₀ c.le⟩

def intensity (a : Params) (U : Correction) (i : ℕ) (p : Period) (X : Cloud) (w : Plane) :=
  let q := prelim a (run a U).spacing i p w X
  a.κ*a.β*q/(1+q)

lemma intensity_range (v : a.Valid) (c : a.Cold) (w : Plane) :
    intensity a U i p X w ∈ Icc 0 (a.κ*a.β) := by
  have k : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have b := c.1
  have q := prelim_nonneg a (run a U).spacing i p w X
  unfold intensity
  dsimp only
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩

lemma intensity_int (v : a.Valid) (c : a.Cold) :
    IntegrableOn (intensity a U i p X) p.domain := by
  have m := prelim_meas a (run a U).spacing i p X
  have e : Measurable (intensity a U i p X) :=
    (measurable_const.mul m).div (measurable_const.add m)
  have : IsFiniteMeasure (volume.restrict p.domain) :=
    isFiniteMeasure_restrict.mpr (domain_finite p).ne
  refine Integrable.of_bound e.aestronglyMeasurable (a.κ*a.β) (ae_of_all _ fun w => ?_)
  obtain ⟨l,u⟩ := intensity_range (U := U) (i := i) (p := p) (X := X) v c w
  rwa [Real.norm_eq_abs,abs_of_nonneg l]

def LocalChange (p : Period) (z : Plane) (d : ℝ) (X Y : Cloud) :=
  ∀ x : Plane × Bits, ¬ Close p z d x.1 → (x ∈ X ↔ x ∈ Y)

lemma LocalChange.outside {d b : ℝ} {w : Plane} (h : LocalChange p z d X Y)
    (far : ¬ Close p z (b+d) w) : Agree p w b X Y :=
  fun x hx => h x fun near => far (close_triangle near (close_symm hx))

lemma LocalChange.union {d : ℝ} (C : Cloud) (ha : ∀ x ∈ A, Close p z d x.1)
    (hb : ∀ x ∈ B, Close p z d x.1) : LocalChange p z d (C ∪ A) (C ∪ B) := by
  intro x hx
  have h : x ∉ A := fun g => hx (ha _ g)
  have h' : x ∉ B := fun g => hx (hb _ g)
  simp [h,h']

theorem exit_difference (n : Numeric a) (v : a.Valid) (c : a.Cold) (s : TestScale a)
    (sc : LocalScale a) (rate : RateScale a) (sp : (run a U).Spaced j)
    (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain) (ij : i ≤ j)
    (sx : separated p a.η X) (sy : separated p a.η Y)
    (dx : ∀ x ∈ X, x.1 ∈ p.domain) (dy : ∀ x ∈ Y, x.1 ∈ p.domain)
    (change : LocalChange p z (2*K₀ a*a.R j) X Y) :
    |(run a U).exitRate i p X - (run a U).exitRate i p Y| ≤
      a.rateCost*a.κ*a.β*(a.R j:ℝ)^2/(a.R i:ℝ)^2 := by
  let d := 34*K₀ a*a.R j
  let S := {w | Close p z d w}
  let g := fun w => intensity a U i p X w - intensity a U i p Y w
  have k := zero_lt_one.trans_le (K_large a)
  have b := c.1
  have kp : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have r : 1 ≤ (a.R i:ℝ) := sc.1.trans (radius_ge n i)
  have h : (a.R i:ℝ) ≤ a.R j := by
    have base : 0 < a.B := by have := n.base; omega
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right base ij))
  have big : d ≤ p.L := (show d ≤ 48*K₀ a*a.R j by unfold d; gcongr; norm_num).trans
    (period_bounds n sc hp).2.2.2.1
  have z0 : g = S.indicator g := by
    ext w
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
    rw [indicator_of_notMem hw]
    have ag : Agree p w (reach a i) X Y := change.outside fun he =>
      hw (he.mono (by
        unfold reach d
        linarith [mul_le_mul_of_nonneg_left h k.le]))
    have loc := prelim_local s r (spacing_range v sp ij) ag sx sy dx dy
    simp only [g,intensity,loc,sub_self]
  have area := close_area hz (by unfold d; positivity) big
  have cost : volume.real (p.domain ∩ S) ≤ a.rateCost*(a.R j:ℝ)^2 := by
    refine area.trans ?_
    unfold d
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_right rate.1 (sq_nonneg (a.R j:ℝ))]
  have u : |∫ w in p.domain, g w| ≤ a.rateCost*a.κ*a.β*(a.R j:ℝ)^2 := by
    rw [z0,setIntegral_indicator (close_meas ..),← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := a.κ*a.β)
      ((measure_mono inter_subset_left).trans_lt (domain_finite p)) ?_).trans
        ((mul_le_mul_of_nonneg_left cost (by positivity)).trans_eq (by ring))
    intro w _
    obtain ⟨x₁,x₂⟩ := intensity_range (U := U) (i := i) (p := p) (X := X) v c w
    obtain ⟨y₁,y₂⟩ := intensity_range (U := U) (i := i) (p := p) (X := Y) v c w
    rw [Real.norm_eq_abs,abs_le]
    unfold g
    constructor <;> linarith
  change |(∫ w in p.domain, intensity a U i p X w)/(a.R i:ℝ)^2 -
    (∫ w in p.domain, intensity a U i p Y w)/(a.R i:ℝ)^2| ≤ _
  rw [← sub_div,← integral_sub (intensity_int v c) (intensity_int v c),
    abs_div,abs_of_nonneg (sq_nonneg (a.R i:ℝ))]
  exact div_le_div_of_nonneg_right u (sq_nonneg _)

end Orient.Swap
