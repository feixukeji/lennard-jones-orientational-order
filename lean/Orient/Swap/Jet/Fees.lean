import Orient.Swap.Jet.Count
import Orient.Swap.Jet.Envelope

/-! Absorb all effective output charges into the last polynomial in Table 1. -/
noncomputable section
open LJ Set Filter MeasureTheory Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {a : Params} {U : Correction} {j d : ℕ} {p : Period} {ν : Channel} {X A : Cloud}
  {z : Plane}

lemma fee_arithmetic {R v g M : ℝ} (hr : 20 ≤ R) (hv : v ∈ Icc 0 (R^5))
    (hg : |g| ≤ 5*R^2) (hm : M ∈ Icc 0 R) (hf : 2^d*(d.factorial:ℝ) ≤ R) :
    logCost (R^d) (R^d) v g d M ≤ R^(d+(d+6)*d+2) := by
  have r : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le r
  have vn := hv.1
  have mn := hm.1
  have th : 0 ≤ threshold (R^d) v g := by unfold threshold; positivity
  have t : 1 + threshold (R^d) v g ≤ R^(d+6) := by
    have u : R^d ≤ R^(d+5) := pow_le_pow_right₀ r (by omega)
    have u' : v ≤ R^(d+5) := hv.2.trans (pow_le_pow_right₀ r (by omega))
    have g' := hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r
      (show 2 ≤ d+5 by omega)) (by norm_num))
    rw [show d+6 = (d+5)+1 from rfl,pow_succ,threshold,abs_of_pos (pow_pos rp d)]
    linarith [one_le_pow₀ (n := d+5) r,
      mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ R^(d+5))]
  have first : R^d*(1+threshold (R^d) v g)^d*M ≤ R^(d+(d+6)*d+1) := by
    rw [pow_succ,pow_add,pow_mul]
    exact mul_le_mul (by gcongr) hm.2 mn (by positivity)
  have second : R^d*2^d*d.factorial ≤ R^(d+(d+6)*d+1) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans
      ((pow_succ R d).symm.le.trans (pow_le_pow_right₀ r (by omega)))
  unfold logCost
  rw [show d+(d+6)*d+2 = d+(d+6)*d+1+1 from rfl,pow_succ _ (d+(d+6)*d+1)]
  linarith [mul_le_mul_of_nonneg_left (by linarith : 2 ≤ R)
    (by positivity : 0 ≤ R^(d+(d+6)*d+1))]

lemma fee_bound (n : Numeric a) (v : a.Valid) (c : a.Cold) (rs : RefillScale a)
    (sc : LocalScale a) (rate : RateScale a) (s : SpokeScale a) (fees : FeeScale a d)
    (sp : (run a U).Spaced j) (hp : a.radius j ≤ p.L) (hz : ν.1 ∈ p.domain)
    (pos : 0 < (run a U).refill j p ν A) :
    feeAt (run a U) j p ν A d ((a.R j:ℝ)^d) ((a.R j:ℝ)^d) ≤
      (a.R j:ℝ)^(d+(d+6)*d+2) := by
  have r := radius_ge n j
  have hr := zero_lt_one.trans_le (rs.one n j)
  have m : output (run a U) j p ν A ≤ a.R j := by
    have b := c.1
    have k : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e : (run a U).refill j p ν A ≤ 1 :=
      refill_le_one (j := j) (l := (run a U).spacing) (p := p) (ν := ν) (A := A)
        s v (Nat.cast_pos.mp hr) (spacing_range v sp le_rfl)
    exact (mul_le_of_le_one_right (show 0 ≤ a.κ*a.β by positivity) e).trans
      ((mul_le_of_le_one_left b.le rate.2.2).trans r)
  rw [feeAt,ite_eq_left pos]
  exact fee_arithmetic ((by norm_num : (20:ℝ) ≤ 10^10).trans (rs.large.trans r))
    ⟨by unfold logVolume; positivity,volume_bound_new n sc rate hp hz pos⟩
    (gain_le n v c sc rate fees) ⟨output_nonneg v c p ν A,m⟩ (fees.2.2.1.trans r)

lemma fees_total (n : Numeric a) (v : a.Valid) (c : a.Cold) (rs : RefillScale a)
    (sc : LocalScale a) (rate : RateScale a) (s : SpokeScale a) (fees : FeeScale a d)
    (sp : (run a U).Spaced j) (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain)
    (hx : (run a U).sectorOK j p X) :
    let r := run a U
    let R := (a.R j:ℝ)
    ∑ A ∈ X.powerset, (∑' f : r.labels j (X \ A), ENNReal.ofReal
      (feeAt r j p (z,X \ A,f.val) A d (R^d) (R^d))) ≤ ENNReal.ofReal (a.polynomial j) := by
  intro r R
  have hr : 1 ≤ R := rs.one n j
  let w := fun (A : Cloud) (f : r.labels j (X \ A)) =>
    ENNReal.ofReal (feeAt r j p (z,X \ A,f.val) A d (R^d) (R^d))
  refine (active_sum (z := z) rs n v s sp hx w
    (K := ENNReal.ofReal (R^(d+(d+6)*d+2))) ?_ ?_).trans ?_
  · intro A _ f off
    simp only [w,r,feeAt,ite_eq_right off,ENNReal.ofReal_zero]
  · intro A _ f on'
    exact ENNReal.ofReal_le_ofReal (fee_bound (ν := (z,X \ A,f.val)) (A := A)
      n v c rs sc rate s fees sp hp hz on')
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change R^6*R^(d+(d+6)*d+2) ≤ a.C*(1+a.β+R)^a.poly
  have hb := c.1
  have rp := zero_lt_one.trans_le hr
  rw [← pow_add]
  refine (pow_le_pow_right₀ hr (show 6+(d+(d+6)*d+2) ≤ a.poly by
    have := fees.2.2.2; omega)).trans ?_
  exact (pow_le_pow_left₀ rp.le (by linarith : R ≤ 1+a.β+R) _).trans
    (le_mul_of_one_le_left (by positivity) n.big)

end Orient.Swap
