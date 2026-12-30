import Orient.Design.Interval
import Orient.Design.Fees
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open LJ LJ.Exp Set Filter Topology Real
namespace Orient.Concrete

-- Rows 1–5, before the uniform temperature threshold.
structure Fixed (a : Params) : Prop where
  l : a.tlo = left a.w
  u : a.thi = right a.w
  interval : Interval a.w a.C
  smooth : Interval a.w (sqrt a.C)
  q : 0 < a.q
  η : 0 < a.η
  thin : 0 < a.cthin
  τ : 0 < a.τ
  b : 0 < a.b
  ε : 0 < a.ε
  deep : 0 < a.deepFactor
  n : 0 < a.normBudget
  n' : a.normBudget ≤ 1
  L : 0 < a.Lstar
  B : 4 ≤ a.B
  lam : 0 < a.lam
  κ : 0 < a.κ
  c₀ : 0 < a.c₀
  c₂ : 0 < a.c₂
  c₃ : 0 < a.c₃
  c₄ : 2*a.d < a.c₄
  rate : a.rateCost*a.κ ≤ a.c₃/4
  d : 0 < a.d
  C : 1 ≤ a.C
  c : 0 < a.c
  dc : a.c ≤ a.d

lemma poly_exp (K d ε : ℝ) (p : ℕ) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, K*x^p*exp (-d*x) ≤ ε := by
  have f := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p d hd).const_mul K
  simp only [mul_zero, Real.rpow_natCast,← mul_assoc] at f
  exact f.eventually (ge_mem_nhds he)

lemma log_small (K L d : ℝ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, K + L*log x ≤ d*x := by
  have f : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have g := (tendsto_const_nhds (x := K) |>.div_atTop tendsto_id).add (f.const_mul L)
  simp only [mul_zero,add_zero] at g
  filter_upwards [g.eventually (ge_mem_nhds hd),eventually_gt_atTop 0] with x hx hx'
  rw [← div_le_iff₀ hx',add_div,mul_div_assoc]
  exact hx

variable {a : Params}
lemma threshold (h : Fixed a) :
    ∀ᶠ β : ℝ in atTop, ∀ t, InWindow a.w t →
      let b := {a with β := β, t := t}
      Low b ∧ a.C ≤ log β ∧ log β + a.C ≤ β * gap a.w ∧
      a.Cthin*exp (-a.cthin*β) ≤ b.budget 0 ∧ exp (-a.c*β) ≤ 1/2 ∧
      (a.C+2*a.C^2)*exp (-a.c*β) ≤ 1/β := by
  have hp : 0 < a.C := by linarith [h.C]
  have hb : 0 < (a.B:ℝ) := by exact_mod_cast (show 0 < a.B by have := h.B; omega)
  have hn := h.n
  have hc := h.c
  have hl := h.lam
  have ht := h.τ
  let K := 1000*(a.B:ℝ)
  have hk : 0 < K := by unfold K; positivity
  let p := a.poly+66
  filter_upwards [eventually_ge_atTop (2*a.C),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop a.C),eventually_ge_atTop (4*a.C/a.c₃),
    poly_exp (K^p) (a.c₄-2*a.d) 1 (2*p) (sub_pos.mpr h.c₄) one_pos,
    poly_exp 1 a.d (a.normBudget/16) 0 h.d (by positivity),
    log_small (a.C*(2+log K)) (2*a.C) (a.c₂/2) (by linarith [h.c₂]),
    poly_exp a.B a.c 1 0 hc one_pos,
    poly_exp (8*a.C^2) a.c (min a.lam (a.c*a.τ/(16*a.C))) 2 hc (by positivity),
    log_small a.C 1 (gap a.w) (gap_pos a.w),
    poly_exp a.Cthin a.cthin (a.normBudget/2) 0 h.thin (by positivity),
    poly_exp 1 a.c (1/2) 0 hc (by norm_num),
    poly_exp (a.C+2*a.C^2) a.c 1 1 hc one_pos] with β z l m f u g d s y v e t'
  have b : 0 < β := by linarith
  simp only [pow_zero,mul_one,one_mul,pow_one] at u d v e t'
  intro t _
  refine ⟨⟨h.C,z,h.B,h.n,h.n',h.d,h.c,h.dc,h.rate,?_,?_,u,?_,d,s⟩,l,?_,?_,e,?_⟩
  · exact ((div_le_iff₀ h.c₃).mp m).trans_eq (mul_comm _ _)
  · change (K*β^2)^p * exp (-a.c₄*β) ≤ exp (-a.d*β)^2
    rw [mul_pow,← pow_mul,← div_le_one (by positivity),mul_div_assoc,← exp_nat_mul,← exp_sub]
    convert f using 3
    push_cast
    ring
  · change a.C*(2+log (K*β^2)) ≤ a.c₂*β/2
    rw [log_mul hk.ne' (by positivity),log_pow]
    push_cast
    linarith
  · linarith
  · change a.Cthin * _ ≤ a.normBudget*(1-(1/2:ℝ)^(0+1))
    linarith
  · rw [le_div_iff₀ b]
    linarith

lemma ready (h : Fixed a) :
    ∀ᶠ β : ℝ in atTop, ∀ t, InWindow a.w t →
      let b := {a with β := β, t := t}
      Numeric b ∧ b.Valid ∧ b.Cold := by
  filter_upwards [threshold h] with β hb
  intro t ht
  let b := {a with β := β, t := t}
  obtain ⟨(l : Low b),g,y,v,e,t'⟩ := hb t ht
  have bpos : 0 < β := lt_of_lt_of_le one_pos l.bp
  have r := endpoints a.w ht
  rw [← h.l,← h.u] at r
  have pos := h.interval.pos
  have lip := h.smooth.lip
  rw [← h.l,← h.u] at pos lip
  refine ⟨⟨h.C,l.β,g,h.B,h.n',l.step,l.span,y.trans (mul_le_mul_of_nonneg_left
    r.2.2.2.1 bpos.le),r.2.2.2.2,pos,lip,h.dc,l.shift_bound,l.fees⟩,
    ⟨ht,h.q,h.η,r.1,r.2.1,r.2.2.1,h.τ,h.b,h.ε,h.deep,h.n,h.L,
      show 1 < a.B by have := h.B; omega,h.lam,h.κ,h.d,h.c₃,
      show 0 < a.c₄ by linarith [h.d,h.c₄],h.rate,v⟩,
    ⟨bpos,l.cp,h.c,h.c₂,h.c₀,e,t',l.delta,l.logs_bound,?_⟩⟩
  intro i x hx
  have px : 1 ≤ b.C*ell b.w.m b.w.n x := pos x hx
  have ex : 0 < ell b.w.m b.w.n x := pos_of_mul_pos_right (zero_lt_one.trans_le px) l.cp.le
  have a₁ := mul_le_mul_of_nonneg_left px (by positivity : (0:ℝ) ≤ i+1)
  have a₂ : ((i:ℝ)+1)*b.C ≤ b.M i := by
    have g₁ := mul_le_mul_of_nonneg_left (Low.index i) l.cp.le
    have g₂ := mul_le_mul (show b.C ≤ b.β^2 by linarith [l.β,l.bp,l.βsq])
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) i)
      (by positivity) (sq_nonneg _)
    have g₃ := l.lower i
    simp only [Params.M,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) (b.R i)]
  exact le_trans (by linarith : (i:ℝ)+1 ≤ ((i:ℝ)+1)*b.C*ell b.w.m b.w.n x)
    (mul_le_mul_of_nonneg_right a₂ ex.le)

end Orient.Concrete
