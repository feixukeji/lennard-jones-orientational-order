import Orient.Swap.Loc.Channels
import Orient.Swap.Incoming

/-! Bounds for the logarithmic losses in the incoming integral, uniform
in the period. Use the position cutoff of the new selection even if no
old particle configuration is admitted. -/
noncomputable section
open LJ Set Filter MeasureTheory Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel} {A : Cloud}

lemma new_radius (hr : 0 < a.R j) (pos : 0 < (run a U).refill j p ν A)
    (x : Plane) (h : x ∈ (run a U).polygon j p ν) : Close p ν.1 (2*K₀ a*a.R j) x := by
  refine close_lift (inside_radius (by omega : 0 < 5*a.R j) h.2 ?_)
  intro v hv
  have e := boundary_iff.mp hv
  exact band_near (l := (run a U).spacing) (p := p) (ν := ν) (A := A) (o := false)
    hr pos ⟨e.ge,by omega⟩

lemma volume_bound_new (n : Numeric a) (sc : LocalScale a) (rate : RateScale a)
    (hp : a.radius j ≤ p.L) (hz : ν.1 ∈ p.domain) (pos : 0 < (run a U).refill j p ν A) :
    logVolume (a.topBit j+1) ((run a U).polygon j p ν) ≤ (a.R j:ℝ)^5 := by
  have hr := sc.1.trans (radius_ge n j)
  have hk := zero_lt_one.trans_le (K_large a)
  have hL : 2*K₀ a*a.R j ≤ p.L :=
    (show 2*K₀ a*a.R j ≤ 48*K₀ a*a.R j by gcongr; norm_num).trans
      (period_bounds n sc hp).2.2.2.1
  have sub : (run a U).polygon j p ν ⊆ p.domain ∩ {x | Close p ν.1 (2*K₀ a*a.R j) x} :=
    fun x hx => ⟨hx.1,new_radius (Nat.cast_pos.mp (zero_lt_one.trans_le hr)) pos x hx⟩
  have bound := (measureReal_mono (μ := volume) sub
    (measure_ne_top_of_subset inter_subset_left (domain_finite p).ne)).trans
    (close_area hz (by positivity) hL)
  have h₁ : 2*(121*((2*K₀ a)^2*Real.pi)) ≤ a.R j := by
    refine le_trans ?_ (rate.1.trans (rate.2.1.trans (radius_ge n j)))
    linarith [mul_nonneg (sq_nonneg (K₀ a)) Real.pi_pos.le]
  have h₂ : (2:ℝ)^a.topBit j ≤ a.R j := by
    exact_mod_cast (show 2^a.topBit j ≤ a.R j from (bit_count hr).2)
  unfold logVolume
  rw [pow_succ]
  calc
    _ ≤ ((a.R j:ℝ)*2)*(121*((2*K₀ a*a.R j)^2*Real.pi)) :=
      mul_le_mul (by gcongr) bound ENNReal.toReal_nonneg (by positivity)
    _ = 2*(121*((2*K₀ a)^2*Real.pi))*(a.R j:ℝ)^3 := by ring
    _ ≤ (a.R j:ℝ)*(a.R j:ℝ)^3 := by gcongr
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hr (by decide)

def FeeScale (a : Params) (d : ℕ) :=
  a.c₃ ≤ 1 ∧ a.c₄ ≤ 1 ∧ 2^d * (d.factorial:ℝ) ≤ a.β ∧
    d + (d+6)*d + 8 ≤ a.poly

lemma fee_scale (w : Window) (d : ℕ) : ∀ᶠ a in table w, FeeScale a d := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  filter_upwards [knobs_large (by decide : 17 < 26) 1,knobs_large (by decide : 21 < 26) 1,
    knobs_large (by decide : 25 < 26) (↑(d+(d+6)*d+8:ℕ))] with h u v b
  filter_upwards [eventually_ge_atTop (2^d*(d.factorial:ℝ))] with β e
  exact fun t _ => ⟨inv_le_one_of_one_le₀ u.le,inv_le_one_of_one_le₀ v.le,e,
    Nat.cast_le (α := ℝ) |>.mp (b.le.trans (Nat.le_ceil _))⟩

lemma gain_le (n : Numeric a) (v : a.Valid) (c : a.Cold) (sc : LocalScale a)
    (rate : RateScale a) {d : ℕ} (fees : FeeScale a d) :
    |gain a j| ≤ 5*(a.R j:ℝ)^2 := by
  let R := (a.R j:ℝ)
  have b : a.β ≤ R := radius_ge n j
  have u : 1 ≤ R := sc.1.trans b
  have hβ := c.1
  have k : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have l : 0 < a.c₃ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have m : 0 < a.c₄ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc := zero_lt_one.trans_le n.big
  have ht : 0 ≤ a.rateCost := le_trans (by positivity) rate.1
  have h₁ : 0 ≤ a.margin j := by unfold Params.margin; positivity
  have h₂ : a.margin j ≤ R^2 := (div_le_self (by positivity) (one_le_pow₀ u)).trans
    (by rw [pow_two]; exact mul_le_mul (by linarith [n.big,n.cold]) b hβ.le (by linarith))
  have h₃ : a.rateCost*a.κ*a.β ≤ R^2 := by
    rw [pow_two]
    exact mul_le_mul ((mul_le_of_le_one_right ht rate.2.2).trans (rate.2.1.trans b)) b hβ.le
      (by linarith)
  have h₄ := (mul_le_of_le_one_left hβ.le fees.1).trans b
  have h₅ : a.c₄*a.β*((j:ℝ)+1) ≤ R^2 := by
    rw [pow_two]
    have e : (j:ℝ)+1 ≤ R := by
      rw [← Nat.cast_add_one]
      exact Nat.cast_le.mpr ((n.step j).trans (bit_count u).2)
    exact mul_le_mul ((mul_le_of_le_one_left hβ.le fees.2.1).trans b) e (by positivity)
      (by linarith)
  change |gain a j| ≤ 5*R^2
  rw [abs_le,gain]
  constructor <;> nlinarith [mul_nonneg (mul_nonneg ht k.le) hβ.le,
    mul_nonneg l.le hβ.le,mul_nonneg (mul_nonneg m.le hβ.le) (by positivity : 0 ≤ (j:ℝ)+1)]

end Orient.Swap
