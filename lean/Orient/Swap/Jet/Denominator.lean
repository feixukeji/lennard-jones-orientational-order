import Orient.Swap.Jet.Inverse
import Orient.Swap.Jet.Raw

/-! Pass from the unnormalized derivative integrals to the relative
normalizer estimate on its active region. Only a lower bound for Zₙ
is used in the logarithmic tail, even if Zₙ is large. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap.Jet

variable {a : Params} {U : Correction} {j d : ℕ} {p : Period} {ν : Channel}
  {X : Cloud} {f : Fun} {k : ℕ} {K : ℝ}

def Words (X : Cloud) (k : ℕ) (f : Fun) (K : ℝ) :=
  ∀ w : Word, w.length ≤ k → (∀ o ∈ w, Allowed X o) →
    |Run.partials w f id| ≤ K ∧ (w.length < k → SmoothAt X (Run.partials w f))

lemma Words.bound (h : Words X k f K) : Bound X k f K := by
  induction k generalizing f with
  | zero => exact (h [] le_rfl (by simp)).1
  | succ k ih =>
    obtain ⟨v,g⟩ := h [] (by simp) (by simp)
    rw [Bound]
    refine ⟨v,g (by simp),fun o ho => ih (fun w hw mem => ?_)⟩
    have chain : Run.partials (w ++ [o]) f = Run.partials w (diff o f) := by
      clear hw mem
      induction w with
      | nil => rfl
      | cons x w ih => simp only [List.cons_append,Run.partials,ih]
    have q := h (w ++ [o]) (by simpa using hw) (by
      intro x hx
      rcases List.mem_append.mp hx with b|b
      · exact mem _ b
      exact (List.mem_singleton.mp b).symm ▸ ho)
    simpa only [chain,List.length_append,List.length_singleton,Nat.succ_lt_succ_iff] using q

lemma cost_le (rs : RefillScale a) (n : Numeric a) :
    (run a U).refillCost j ≤ (a.R j:ℝ)^19 := by
  let R := (a.R j:ℝ)
  have b : a.β ≤ R := radius_ge n j
  have big : 10^10 ≤ R := rs.large.trans b
  have h : 1 ≤ R := rs.one n j
  have u : a.C ≤ R := by linarith [n.big,n.cold]
  have hb : 0 ≤ a.β := by linarith [rs.large]
  change a.C*(1+a.β+R)^16 ≤ R^19
  calc
    _ ≤ R*(3*R)^16 := by gcongr; linarith
    _ = 3^16*R^17 := by ring
    _ ≤ R^2*R^17 := by gcongr; nlinarith
    _ = _ := by ring

def denDegree (d : ℕ) := d+(d+21)*d+2

lemma log_fee {R P Z v : ℝ} (r : 20 ≤ R) (p : P ∈ Icc 0 (R^19))
    (hv : v ∈ Icc 0 (R^5)) (z : Real.exp (-P) ≤ Z)
    (fac : 2^d*(d.factorial:ℝ) ≤ R) :
    logCost (R^d) (R^d) v (-P) d (Z*Real.exp P)*Real.exp (-P) ≤ R^(denDegree d)*Z := by
  have rp : 0 < R := by linarith
  have r₁ : 1 ≤ R := by linarith
  have zp := (Real.exp_pos _).trans_le z
  have vn := hv.1
  have th : 0 ≤ threshold (R^d) v (-P) := by unfold threshold; positivity
  have t : 1+threshold (R^d) v (-P) ≤ R^(d+21) := by
    rw [threshold,abs_neg,abs_of_nonneg p.1,abs_of_pos (pow_pos rp d),
      show d+21 = d+20+1 from rfl,pow_succ]
    linarith [pow_le_pow_right₀ r₁ (by omega : d ≤ d+20),
      pow_le_pow_right₀ r₁ (by omega : 19 ≤ d+20),pow_le_pow_right₀ r₁ (by omega : 5 ≤ d+20),
      one_le_pow₀ (n := d+20) r₁,p.2,hv.2,
      mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ R^(d+20))]
  have total : R^d*(1+threshold (R^d) v (-P))^d + R^d*2^d*d.factorial ≤ R^(denDegree d) := by
    let m := d+(d+21)*d+1
    have e : R^d*(1+threshold (R^d) v (-P))^d ≤ R^m := by
      refine le_trans ?_ (pow_le_pow_right₀ r₁ (Nat.le_succ (d+(d+21)*d)))
      rw [pow_add,pow_mul]
      gcongr
    have b : R^d*2^d*d.factorial ≤ R^m := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left fac (by positivity)).trans
        ((pow_succ R d).symm.le.trans (pow_le_pow_right₀ r₁ (by unfold m; omega)))
    change _ ≤ R^(m+1)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (by linarith : 2 ≤ R) (by positivity : 0 ≤ R^m)]
  unfold logCost
  rw [add_mul,mul_assoc _ (Z*Real.exp P),mul_assoc Z,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,mul_one]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left z (by positivity))).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right total zp.le)

def newDensity (r : Run) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) :=
  r.refill j p ν A * r.gamma j p ν A * Real.exp (r.localH j p ν A)

lemma density_nn (A : Cloud) : 0 ≤ newDensity (run a U) j p ν A :=
  mul_nonneg (mul_nonneg (le_max_left _ _) (gamma_range ..).1) (Real.exp_pos _).le

lemma new_inside (A : Cloud) (out : ¬ ∀ x ∈ A, x.1 ∈ (run a U).polygon j p ν) :
    newDensity (run a U) j p ν A = 0 := by
  have z : (run a U).refill j p ν A = 0 :=
    le_antisymm (le_of_not_gt (fun h => out (refill_admissible (U := U) h).2)) (le_max_left _ _)
  simp only [newDensity,z,zero_mul]

lemma some_new (pos : 0 < ((run a U).Zn j p ν).toReal) :
    ∃ A, 0 < (run a U).refill j p ν A := by
  by_contra! h
  have z (A) : (run a U).refill j p ν A = 0 := le_antisymm (h _) (le_max_left _ _)
  simp [Run.Zn,Run.integralAt,integrate,z] at pos

theorem normalized_integral (rs : RefillScale a) (n : Numeric a) (c : a.Cold)
    (sc : LocalScale a) (rate : RateScale a) (fees : FeeScale a d)
    (hp : a.radius j ≤ p.L) (hz : ν.1 ∈ p.domain)
    (low : Real.exp (-(run a U).refillCost j) ≤ ((run a U).Zn j p ν).toReal)
    {g : Cloud → ℝ} (loss : ∀ A,
      let N := newDensity (run a U) j p ν A
      let H := (a.R j:ℝ)^d
      g A ≤ H*(1+max 0 (H-Real.log N))^d*N) :
    integrate (a.topBit j+1) p.domain (fun A => ENNReal.ofReal (g A)) ≤
      ENNReal.ofReal ((a.R j:ℝ)^(denDegree d)*((run a U).Zn j p ν).toReal) := by
  let r := run a U
  let Z := (r.Zn j p ν).toReal
  let P := r.refillCost j
  have z : 0 < Z := (Real.exp_pos _).trans_le low
  obtain ⟨A,hA⟩ := some_new (a := a) (U := U) (j := j) (p := p) (ν := ν) z
  have v := volume_bound_new n sc rate hp hz hA
  have fin : volume (r.polygon j p ν) ≠ ⊤ := measure_ne_top_of_subset
    (fun x hx => hx.1) (domain_finite p).ne
  have base : integrate (a.topBit j+1) (r.polygon j p ν)
      (fun A => ENNReal.ofReal (newDensity r j p ν A)) ≤ ENNReal.ofReal (Z*Real.exp P*Real.exp (-P)) := by
    rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    exact (ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp z).2.ne).symm.le
  have hb := c.1
  have hc := c.2.1
  have pp : 0 ≤ P := by
    change 0 ≤ a.C*(1+a.β+a.R j)^16
    positivity
  exact (mass_log fin (by positivity) (by positivity) density_nn new_inside loss base).trans
    (ENNReal.ofReal_le_ofReal (log_fee
      ((by norm_num : (20:ℝ) ≤ 10^10).trans (rs.large.trans (radius_ge n j)))
      ⟨pp,cost_le rs n⟩ ⟨by unfold logVolume; positivity,v⟩ low
      (fees.2.2.1.trans (radius_ge n j))))

end Orient.Swap.Jet
