import Orient.Swap.Str.Defect
import Orient.Swap.Uniform

noncomputable section
open Filter Set LJ LJ.Exp Orient.Concrete
namespace Orient.Swap.Str

variable {a : Params} {j : ℕ}

lemma initial_le (n : Numeric a) (j : ℕ) : a.β^2 ≤ (a.R j:ℝ) := by
  have k : 0 < a.B := by have := n.base; omega
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pow_pos k j)))

lemma position_small (n : Numeric a) (hb : 16*a.C^2 ≤ a.β)
    {l : ℝ} (hl : 1 ≤ a.C*l) : a.C*(a.R j:ℝ)^(1/8:ℝ) ≤ l*a.R j/16 := by
  have b : 1 ≤ a.β := by linarith [n.cold,n.big]
  have c : 0 < a.C := zero_lt_one.trans_le n.big
  have h := initial_le n j
  have r : 1 ≤ (a.R j:ℝ) := by nlinarith
  have e := Real.rpow_le_rpow_of_exponent_le r (by norm_num : (1/8:ℝ) ≤ 1/2)
  rw [← Real.sqrt_eq_rpow] at e
  have g := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by linarith)] at g
  apply le_of_mul_le_mul_left _ c
  have d := mul_le_mul (hb.trans g) e (Real.rpow_nonneg (by positivity) _)
    (Real.sqrt_nonneg _)
  rw [← pow_two,Real.sq_sqrt (by positivity)] at d
  linarith only [d,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (a.R j))]

lemma uniform_scale (w : Window) : ∀ᶠ a in table w, Numeric a → a.Valid →
    ∀ j t, t ∈ Icc a.tlo a.thi →
      Scale a j (ell a.w.m a.w.n t) ∧ 100*ell a.w.m a.w.n t ≤ a.Lstar := by
  obtain ⟨K₀,hK⟩ := interval w
  let K := max 1 K₀
  have k : 0 < K := lt_max_of_lt_left one_pos
  have lower := (hK K (le_max_right _ _)).pos
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  filter_upwards [knobs_large (by decide : 4 < 26) (32*K),
    knobs_large (by decide : 7 < 26) 100,knobs_large (by decide : 11 < 26)
      (100*Gen.spacing w.m w.n)] with f hf ht hL
  filter_upwards [eventually_ge_atTop (16*(f 23)^2),eventually_ge_atTop (8:ℝ)] with β hb hb'
  intro u _ n v j t h
  let a := sample w q η L Ct ct f β u
  have h₀ := lower t h
  have tl : 1 < t := lt_of_lt_of_le v.2.2.2.1 h.1
  have el := ell_pos (hn w) w.hm (zero_lt_one.trans tl)
  have r : 64 ≤ a.R j := by
    have := initial_le n j
    change β^2 ≤ (a.R j:ℝ) at this
    exact_mod_cast (show (64:ℝ) ≤ (a.R j:ℝ) by nlinarith)
  have p : 0 < f 4 := by linarith
  refine ⟨⟨show 0 < β by linarith,el,r,position_small n hb (n.pos t h),?_,?_⟩,
    (mul_le_mul_of_nonneg_left (ell_le (hn w) w.hm tl.le) (by norm_num : (0:ℝ) ≤ 100)).trans hL.le⟩
  · change (f 4)⁻¹ ∈ Ioc (0:ℝ) (ell w.m w.n t/32)
    refine ⟨by positivity,?_⟩
    field_simp
    nlinarith
  have : 0 < f 7 := by linarith
  exact ⟨inv_pos.mpr this,by change (f 7)⁻¹ ≤ 1/100; field_simp; linarith⟩

def Persists (r : Run) (j : ℕ) :=
  ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν A, 0 < r.old j p ν A →
    ∀ q, r.reference j q → q.angle = r.fitAngle j p ν →
      ∀ D u w X, sewing r.a j (r.spacing j) p ν true false A u D →
        sewing r.a j (r.spacing j) p ν true true X w D →
        (∀ b ∈ X, b.1 ∈ q.domain) → r.bad j q X

theorem persists : Uniform D fun r _ => ∀ j, r.Spaced j → Persists r j := by
  intro w
  filter_upwards [uniform_scale w,edge_scale w] with a scale edge
  intro n v _ U _ j sp p hp ν A old q ref ang D u y X op ot dom
  obtain ⟨s,k⟩ := scale n v j _ (sp.1 j le_rfl).1
  apply periodic_bad old s (edge _ (sp.1 j le_rfl).1) _ ref ang op ot dom
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _)).trans hp

end Orient.Swap.Str
