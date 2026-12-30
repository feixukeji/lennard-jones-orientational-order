import Orient.Swap.Localization
import Orient.Swap.Levels

/-! §7.5. Pass from per-exchange estimates to `Ratio` for every channel.
`Step` keeps the intermediate functional common to the two inequalities. -/
noncomputable section
open LJ Set Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {r : Run} {j : ℕ} {p q : Period} {ν : Channel}

def logZ (x : ℝ≥0∞) := Real.log x.toReal

def Step (zo zn ot it cost lower : ℝ) :=
  ∃ (source ideal refill mid periodic complete deficit e₁ e₂ : ℝ),
    zo ≤ source ∧ it - Real.log 2 ≤ ideal ∧
    source + ideal ≤ refill + mid + e₁ ∧
    mid + ideal ≤ periodic + complete + e₂ ∧
    refill ≤ zn ∧ periodic ≤ ot ∧ complete ≤ it - deficit ∧
    lower ≤ deficit + Real.log 2 ∧ e₁ + e₂ + 3*Real.log 2 ≤ cost

lemma two {zo zn ot it cost lower : ℝ} (h : Step zo zn ot it cost lower) :
    zo - zn + it - ot ≤ cost - lower := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,c,d,e,f,g,i,k⟩ := h
  linarith

def StripEstimates (r : Run) (j : ℕ) :=
  ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν → 0 < r.Zo j p ν →
    ∀ q : Period, r.reference j q → q.angle = r.fitAngle j p ν → r.Split j p q ν →
      0 < r.Zot j p q ν ∧ ∃ (c : ℝ) (A : ℕ → ℝ), c ∈ Ioc (0:ℝ) 1 ∧
        (∀ n ≤ last r.a j, A n ∈ Icc 0 (r.a.C*r.a.β*(r.a.R j:ℝ)^3)) ∧
        ∀ n, n+2 ≤ last r.a j →
          Step (logZ (r.Zo j p ν)) (logZ (r.Zn j p ν)) (logZ (r.Zot j p q ν))
            (logZ (r.ideal j)) (expense r.a*((n:ℝ)+3)^7 + c/4*A (n+2)) (c*A n)

lemma log_lower {X : ℝ≥0∞} {b : ℝ} (hf : X ≠ ⊤) (h : ENNReal.ofReal (Real.exp b) ≤ X) :
    b ≤ logZ X := by
  have l := (ENNReal.ofReal_le_iff_le_toReal hf).mp h
  simpa only [logZ,Real.log_exp] using Real.log_le_log (Real.exp_pos _) l

lemma log_upper {X : ℝ≥0∞} {b : ℝ} (hp : 0 < X) (h : X ≤ ENNReal.ofReal (Real.exp b)) :
    logZ X ≤ b := by
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have l := (ENNReal.le_ofReal_iff_toReal_le hf (Real.exp_pos _).le).mp h
  simpa only [logZ,Real.log_exp] using Real.log_le_log (ENNReal.toReal_pos hp.ne' hf) l

lemma log_compare {X Y : ℝ≥0∞} {b : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (fx : X ≠ ⊤) (fy : Y ≠ ⊤) (h : logZ X - logZ Y ≤ b) :
    X ≤ ENNReal.ofReal (Real.exp b) * Y := by
  have e := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp h)
  unfold logZ at e
  rw [Real.exp_log (ENNReal.toReal_pos hx.ne' fx),Real.exp_add,
    Real.exp_log (ENNReal.toReal_pos hy.ne' fy)] at e
  have v := ENNReal.ofReal_le_ofReal e
  rwa [ENNReal.ofReal_toReal fx,ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_toReal fy] at v

lemma old_exists {a : Params} {U : Correction} (h : 0 < (run a U).Zo j p ν) :
    ∃ A, 0 < (run a U).old j p ν A := by
  by_contra! ne
  have e (A : Cloud) : (run a U).old j p ν A = 0 :=
    le_antisymm (ne A) (old_nonneg a (run a U).spacing j p ν A)
  simp [Run.Zo,Run.integralAt,e,integrate] at h

lemma log_pin {a : Params} (h : 6 ≤ a.C) (hb : 0 < a.β) (hm : 1 ≤ (a.M j:ℝ)) :
    Real.log (a.C * (a.M j:ℝ)^2) ≤ a.logErr j / 2 := by
  have hc : 0 < a.C := by linarith
  have m : 0 < (a.M j:ℝ) := zero_lt_one.trans_le hm
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < a.C/2)
  rw [Real.log_div hc.ne' (by norm_num)] at hl
  rw [Real.log_mul hc.ne' (by positivity),Real.log_pow,Nat.cast_ofNat,Params.logErr]
  have hs : 0 ≤ a.C * (a.β/(a.M j:ℝ)^2) := by positivity
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),Real.log_nonneg hm]

lemma periodic_upper (hC : 6 ≤ r.a.C) (cold : r.a.Cold) (hm : 1 ≤ (r.a.M j:ℝ))
    (pos : 0 < r.Zot j p q ν) (ref : r.reference j q) (rare : r.Rare j)
    (h : r.Zot j p q ν ≤ ENNReal.ofReal (r.a.C*(r.a.M j:ℝ)^2)*r.Zbad j q) :
    logZ (r.Zot j p q ν) ≤ r.pressure j - r.a.c₀*r.a.β - r.a.c₂*r.a.β*(j+1) +
      r.a.logErr j / 2 := by
  refine log_upper pos ((h.trans (mul_le_mul_right (rare _ ref) _)).trans ?_)
  have hc := cold.2.1
  have ha : 0 < r.a.C * (r.a.M j:ℝ)^2 := by
    have : 0 < (r.a.M j:ℝ) := by linarith
    positivity
  rw [← ENNReal.ofReal_mul ha.le,Real.exp_add,mul_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((Real.exp_log ha).symm.le.trans (Real.exp_le_exp.mpr (log_pin hC cold.1 hm)))
    (Real.exp_pos _).le)

theorem ratio {a : Params} {U : Correction} (n : Numeric a) (c : a.Cold)
    (hC : 6 ≤ a.C) (b : Budget a) (small : a.c₄ ≤ a.c₂/4)
    (sp : (run a U).Spaced j) (fe : FreeEnergy (run a U) j)
    (four : (run a U).Four j) (rare : (run a U).Rare j)
    (est : StripEstimates (run a U) j) : (run a U).Ratio j := by
  let r := run a U
  intro p hp ν ok
  by_cases h : 0 < r.Zo j p ν
  · obtain ⟨fo,fn,_,fill,cmp⟩ := four p hp ν ok
    have hn : 0 < r.Zn j p ν :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (fill (old_exists h))
    have len : 0 < (r.a.M j:ℝ)*r.spacing j :=
      lt_of_lt_of_le (by positivity : (0:ℝ) < j+1) (c.2.2.2.2.2.2.2.2.2 j _ (sp.1 j le_rfl).1)
    have hm : 1 ≤ (r.a.M j:ℝ) := by
      have m : 0 < r.a.M j := Nat.pos_of_ne_zero fun e => by simp [e] at len
      exact_mod_cast (show 1 ≤ r.a.M j from m)
    let q : Period := ⟨_,r.fitAngle j p ν,len⟩
    obtain ⟨split,_,forget⟩ := (cmp h).2.2 q rfl rfl
    obtain ⟨ot,k,A,hk,ha,hstep⟩ := est p hp ν ok h q rfl rfl split
    have sum := absorb (j := j) n c b.1 ⟨hk.1.le,hk.2⟩ ha fun i hi => two (hstep i hi)
    have per := periodic_upper hC c hm ot rfl rare forget
    have ideal := log_lower fe.2.2.2.2 fe.2.2.2.1
    have gain := mul_le_mul_of_nonneg_right small
      (show 0 ≤ a.β*(j+1) from mul_nonneg c.1.le (by positivity))
    apply log_compare h hn fo fn
    change logZ (r.Zo j p ν) - logZ (r.Zn j p ν) ≤ -a.c₃*a.β - a.c₄*a.β*(j+1)
    change logZ (r.Zot j p q ν) ≤ r.pressure j-a.c₀*a.β-a.c₂*a.β*(j+1)+a.logErr j/2 at per
    change r.pressure j-a.logErr j ≤ logZ (r.ideal j) at ideal
    linarith only [sum,per,ideal,gain,b.2.1,c.2.2.2.2.2.2.2.2.1 j]
  exact (not_lt.mp h).trans bot_le

theorem exchanges_of_estimates
    (h : BrascampLieb → MidpointTransport → Uniform D fun r _ =>
      ∀ j, r.Input j → r.Spaced j → Gates r j → FreeEnergy r j → r.Four j →
        StripEstimates r j) : Exchanges D := by
  intro bl mt w
  have scale : ∀ᶠ a in table w, 6 ≤ a.C ∧ a.c₄ ≤ a.c₂/4 := by
    apply table_iff.mpr
    refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
    have g := after (by decide : 21 < 26) (fun x => 4*x 20)
      (by intro x j hj z; simp [Function.update_of_ne (by omega : 20 ≠ j)])
    filter_upwards [g,knobs_large (by decide : 20 < 26) 0,knobs_large (by decide : 23 < 26) 6]
      with x hx h₂ hC
    have h₄ : 0 < x 21 := by linarith
    exact .of_forall fun _ _ _ => ⟨hC.le,show (x 21)⁻¹ ≤ (x 20)⁻¹/4 by field_simp; linarith⟩
  filter_upwards [scale,budget w,h bl mt w] with a hs b he
  intro n v c U hu j hi sp g fe four rare
  exact ratio n c hs.1 b hs.2 sp fe four rare (he n v c U hu j hi sp g fe four)

end Orient.Swap
