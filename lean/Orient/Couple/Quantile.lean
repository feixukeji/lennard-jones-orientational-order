import Orient.External
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The one-dimensional midpoint Prékopa–Leindler inequality. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Orient.Couple

variable {a b : ℝ} {f g h : ℝ → ℝ}

private theorem quantile (hab : a < b) (hf : Continuous f) (pf : ∀ x, 0 < f x) :
    let m := ∫ x in a..b, f x
    0 < m ∧ ∃ q : ℝ → ℝ, q 0 = a ∧ q 1 = b ∧
      ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ Icc a b ∧ HasDerivAt q (m / f (q t)) t := by
  let F := fun y => ∫ x in a..y, f x
  have hd (y : ℝ) : HasStrictDerivAt F (f y) y :=
    intervalIntegral.integral_hasStrictDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hF : StrictMono F := strictMono_of_deriv_pos fun x => by
    rw [(hd x).hasDerivAt.deriv]
    exact pf _
  have ha : F a = 0 := intervalIntegral.integral_same
  have hb : 0 < F b := ha ▸ hF hab
  have hi := Function.leftInverse_invFun hF.injective
  refine ⟨hb, fun t => Function.invFun F (F b * t), by simpa [ha] using hi a,
    by simpa using hi b, ?_⟩
  intro t ht
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hab.le
    (show Continuous F from continuous_iff_continuousAt.mpr fun y =>
      (hd y).hasDerivAt.continuousAt).continuousOn
    (show F b * t ∈ Icc (F a) (F b) from
      ⟨ha.symm ▸ mul_nonneg hb.le ht.1, mul_le_of_le_one_right hb.le ht.2⟩)
  have hx' : Function.invFun F (F b * t) = x := hxt ▸ hi x
  dsimp only
  rw [hx']
  refine ⟨hx, ?_⟩
  have hinv := ((hd x).to_local_left_inverse (pf x).ne' (Eventually.of_forall hi)).hasDerivAt
  rw [hxt] at hinv
  rw [div_eq_inv_mul]
  simpa only [mul_one, Function.comp_def] using
    hinv.comp t ((hasDerivAt_id' t).const_mul (F b))

private theorem amgm {r s u v w : ℝ} (_hr : 0 < r) (_hs : 0 < s)
    (hu : 0 < u) (hv : 0 < v) (hw : u * v ≤ w ^ 2) :
    r * s ≤ (w * ((r / u + s / v) / 2)) ^ 2 := by
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  field_simp
  nlinarith [sq_nonneg (r*v - s*u)]

theorem prekopa_line (hab : a < b) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x)
    (hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x * g y ≤ h ((x+y)/2) ^ 2) :
    (∫ x in Icc a b, f x) * (∫ x in Icc a b, g x) ≤ (∫ x in Icc a b, h x) ^ 2 := by
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  obtain ⟨hr, p, pa, pb, hp⟩ := quantile hab hf pf
  obtain ⟨hs, q, qa, qb, hq⟩ := quantile hab hg pg
  let H := fun t => ∫ x in a..((p t + q t) / 2), h x
  let D := fun t => h ((p t + q t) / 2) *
    (((∫ x in a..b, f x) / f (p t) + (∫ x in a..b, g x) / g (q t)) / 2)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt H (D t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
      hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt).comp t
      (((hp t ht).2.add (hq t ht).2).div_const 2)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope H D zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hx := Ioo_subset_Icc_self ht
  have hD : D t = ∫ x in a..b, h x := by
    simpa [H, pa, qa, pb, qb, add_self_div_two] using he
  rw [← hD]
  exact amgm hr hs (pf _) (pg _) (hle _ (hp t hx).1 _ (hq t hx).1)

end Orient.Couple
