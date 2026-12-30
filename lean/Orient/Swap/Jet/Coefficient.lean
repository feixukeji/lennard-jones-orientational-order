import Orient.Swap.Jet.Normalize

/-! Combine the two unnormalized estimates. Below the refill floor the
whole coefficient vanishes in a neighbourhood; above it use the reciprocal
rule and absorb the exact energy into the logarithmic loss. -/
noncomputable section
open LJ Set Filter Topology Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap.Jet

def degree (d : ℕ) := 7+invDegree (denDegree d) 7+d+20

lemma loss_change {R Z N E P : ℝ} {d : ℕ}
    (hr : 20 ≤ R) (low : Real.exp (-P) ≤ Z) (price : P ≤ R^19)
    (en : N ≠ 0 → E ≤ R^10) :
    R^(7+invDegree (denDegree d) 7)*loss R d |N| * |N*Z⁻¹| * Real.exp E ≤
      loss R (degree d) (|N*Z⁻¹| * Real.exp E) * (|N*Z⁻¹| * Real.exp E) := by
  by_cases n : N = 0
  · simp [n]
  have zp := (Real.exp_pos _).trans_le low
  have rp : 1 ≤ R := by linarith
  have z := Real.log_le_log (Real.exp_pos _) low
  rw [Real.log_exp] at z
  have h : R^d + R^19 + R^10 ≤ R^(degree d) := by
    let s := 7+invDegree (denDegree d) 7+d+19
    have a : d ≤ s := by unfold s; omega
    have b : 19 ≤ s := by unfold s; omega
    change _ ≤ R^(s+1)
    rw [pow_succ R s]
    linarith [pow_le_pow_right₀ rp a,pow_le_pow_right₀ rp b,
      pow_le_pow_right₀ rp (show 10 ≤ s by omega),
      mul_le_mul_of_nonneg_left (by linarith : 3 ≤ R) (zero_le_one.trans (one_le_pow₀ (n := s) rp))]
  have arg : R^d-Real.log |N| ≤ R^(degree d)-Real.log (|N*Z⁻¹| * Real.exp E) := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr zp),Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (abs_pos.mpr n).ne' (inv_pos.mpr zp).ne',Real.log_inv,Real.log_exp]
    linarith [en n]
  have a : 7+invDegree (denDegree d) 7+d ≤ degree d := Nat.le_add_right ..
  have b : d ≤ degree d := by omega
  rw [mul_assoc _ |N*Z⁻¹|,loss,loss,← mul_assoc _ (R^d),← pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul (pow_le_pow_right₀ rp a)
    ((pow_le_pow_left₀ (by positivity) (add_le_add_right (max_le_max le_rfl arg) 1) d).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (le_max_left _ _)) b))
    (by positivity) (by positivity)

variable {a : Params} {U : Correction} {j d : ℕ} {p : Period} {z : Plane}
  {f : Patch} {t : ℝ} {C D A X : Cloud}

theorem coefficient (rs : RefillScale a) (n : Numeric a) (v : a.Valid) (c : a.Cold)
    (sc : LocalScale a) (rate : RateScale a) (fees : FeeScale a d)
    (hi : (run a U).Input j) (four : (run a U).Four j)
    (hc : (run a U).sectorOK j p C) (hd : (run a U).sectorOK j p D)
    (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain)
    (continuous : ContinuousAt (normalizer (run a U) j p z C f) id)
    (rawJets : Real.exp (-(run a U).refillCost j) ≤ normalizer (run a U) j p z C f id →
      Differentiated (run a U) j d p z X C f ∧
      ∀ A, let N := raw (run a U) j p z t C D f A
           Bound X 7 N (loss (a.R j) d |N id| * |N id|))
    (ops : Word) (len : ops.length ≤ 7) (mem : ∀ o ∈ ops, Allowed X o) :
    let B := (a.R j:ℝ)^degree d
    relative (run a U) j p z t C D f (degree d) B B ops := by
  intro B A
  let r := run a U
  let Z := normalizer r j p z C f
  let N := raw r j p z t C D f A
  let E := r.smooth j p (C ∪ A)-r.smooth j p (C ∪ D)
  have fact := coeff_factor (D := D) (A := A) (t := t) (f := f) c hc hz four hp
  let g := fun u => N u*(Z u)⁻¹
  change r.coeff j p z t C D f A = g at fact
  change |Run.partials ops (r.coeff j p z t C D f A) id| * Real.exp E ≤
    loss (a.R j) (degree d) (|r.coeff j p z t C D f A id| * Real.exp E) *
      (|r.coeff j p z t C D f A id| * Real.exp E)
  rw [fact]
  have hr : 20 ≤ (a.R j:ℝ) := (by norm_num : (20:ℝ) ≤ 10^10).trans (rs.large.trans (radius_ge n j))
  by_cases low : Real.exp (-r.refillCost j) ≤ Z id
  · obtain ⟨den,num⟩ := rawJets low
    have zp := (Real.exp_pos _).trans_le low
    have nz : ∀ᶠ u in 𝓝 (id : Map), Z u ≠ 0 :=
      (continuous.eventually (lt_mem_nhds zp)).mono fun u hu => (show 0 < Z u from hu).ne'
    have b := quotient (by linarith : 2 ≤ (a.R j:ℝ)) zp nz (num A)
      (den_bound rs n c sc rate fees hp hz low den)
    exact (mul_le_mul_of_nonneg_right (b.partial ops len mem) (Real.exp_pos E).le).trans
      (loss_change (d := d) hr low (cost_le rs n)
        (fun e => raw_shift rs n v hi four hc hd hp hz e))
  have off : (fun _ => (0:ℝ)) =ᶠ[𝓝 (id : Map)] g := by
    filter_upwards [continuous.eventually (gt_mem_nhds (lt_of_not_ge low))] with u hu
    have h : N u = 0 := by
      by_contra ne
      exact (not_le.mpr (show Z u < Real.exp (-r.refillCost j) from hu))
        (raw_lower hc hz four hp ne)
    simp [g,h]
  have eq := ((zero_bound X 7).congr off).partial ops len mem
  rw [abs_nonpos_iff.mp eq,abs_zero,zero_mul]
  unfold loss
  positivity

end Orient.Swap.Jet
