import Orient.Evo.Dyn.Bounds

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

def stayAt (r : Run) (j : ℕ) (p : Period) (X : Cloud) (z : Plane) :=
  1 / (1+r.prelim j p z X)
def stay (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (ENNReal.ofReal p.area)⁻¹ * ∫⁻ z in p.domain, ENNReal.ofReal (stayAt r j p X z)

def moves (r : Run) (j : ℕ) (p : Period) (f : Fn) (z : Plane) (C A : Cloud) :=
  ∑' v : r.labels j C, let ν : Channel := (z,C,v)
    ENNReal.ofReal (r.old j p ν A * r.cutoff j (r.Zn j p ν)) *
      integrate (r.a.topBit j+1) (r.polygon j p ν) (fun D => refillDensity r j p ν D * f (C ∪ D))

def sent (r : Run) (j : ℕ) (p : Period) (f : Fn) (z : Plane) (X : Cloud) :=
  ∑ A ∈ X.powerset, moves r j p f z (X \ A) A

def gain (r : Run) (j : ℕ) (p : Period) (f : Fn) (X : Cloud) :=
  (ENNReal.ofReal p.area)⁻¹ * ∫⁻ z in p.domain, sent r j p f z X

variable {r : Run} {p : Period} {j : ℕ} {f : Fn} {α : Type} [MeasurableSpace α]
  {C A : α → Cloud} {z : α → Plane}

lemma gain_one (r : Run) (j : ℕ) (p : Period) : gain r j p 1 = depart r j p := by
  funext X
  simp only [gain,sent,moves,depart,Pi.one_apply,mul_one]
  rfl

namespace Stage
variable (h : Stage r j p)
include h

set_option maxHeartbeats 800000 in
lemma moves_meas (m : Borel f) (s : Measurable z) (c : Many C) (a : Many A) :
    Measurable fun i => moves r j p f (z i) (C i) (A i) := by
  refine (labels_listed r j c).tsum (f := fun i v =>
    let ν : Channel := (z i,C i,v)
    ENNReal.ofReal (r.old j p ν (A i) * r.cutoff j (r.Zn j p ν)) *
      integrate (r.a.topBit j+1) (r.polygon j p ν)
        (fun D => refillDensity r j p ν D * f (C i ∪ D))) ?_
  intro v t
  exact ((h.kernel.old _ s c t a).mul (h.kernel.cutoff_meas s c t)).ennreal_ofReal.mul
    (h.kernel.integrate_meas m.test (measurable_const (a := points ∅))
      (measurable_const (a := (0:ℕ))) s c t)

lemma sent_meas (m : Borel f) (s : Measurable z) (c : Many C) :
    Measurable fun i => sent r j p f (z i) (C i) :=
  c.powersum fun _ _ _ g _ a => h.moves_meas m (s.comp g) ((c.comp g).diff a) a

lemma gain_meas (m : Borel f) : Borel (gain r j p f) := by
  intro δ _ X b
  exact Measurable.const_mul (Measurable.lintegral_prod_right' (ν := volume.restrict p.domain)
    (f := fun v : δ × Plane => sent r j p f v.2 (X v.1))
    (h.sent_meas m measurable_snd (b.comp measurable_fst))) _

lemma stay_meas : Borel (stay r j p) := by
  intro δ _ X b
  exact Measurable.const_mul (Measurable.lintegral_prod_right' (ν := volume.restrict p.domain)
    (f := fun v : δ × Plane => ENNReal.ofReal (stayAt r j p (X v.1) v.2))
    (measurable_const.div (measurable_const.add
      (h.kernel.prelim _ measurable_snd (b.comp measurable_fst)))).ennreal_ofReal) _

lemma stay_at (X : Cloud) : Measurable (stayAt r j p X) :=
  measurable_const.div (measurable_const.add (h.kernel.prelim _ measurable_id (Many.const X)))

lemma split_attempt (_m : Borel f) (X : Cloud) :
    nextFn r j p f X = stay r j p X * f X + gain r j p f X := by
  let B := (ENNReal.ofReal p.area)⁻¹
  change B * (∫⁻ z in p.domain,
    ENNReal.ofReal (stayAt r j p X z) * f X + sent r j p f z X) = _
  rw [lintegral_add_left ((h.stay_at X).ennreal_ofReal.mul_const _),mul_add,
    lintegral_mul_const _ (h.stay_at X).ennreal_ofReal,← mul_assoc]
  rfl

lemma unit_split {X : Cloud} (ok : r.sectorOK j p X) :
    stay r j p X + depart r j p X = 1 := by
  have e := h.split_attempt (Nice.one r j p).meas X
  rw [Pi.one_apply,mul_one,gain_one] at e
  exact e.symm.trans (h.s.step _ (Nat.lt_succ_self _) 1 (fun _ _ _ => rfl) X ok 0)

lemma stay_exit {X : Cloud} (ok : r.sectorOK j p X) :
    ENNReal.ofReal (intensity r j p) * stay r j p X + leaving r j p X =
      ENNReal.ofReal (intensity r j p) := by
  let u := r.prelim j p
  let b := r.a.κ*r.a.β
  let a := (r.a.R j:ℝ)^2
  have bp : 0 < b := mul_pos h.s.κ h.s.β
  let μ := volume.restrict p.domain
  have pre (z) (hz : z ∈ p.domain) : 0 ≤ u z X :=
    ((h.s.gates j (Nat.le_succ _)) p (h.s.minL _ (Nat.le_succ _)) X ok).2.2.2
      (h.s.minL (j+1) le_rfl) z hz |>.1
  let F := stayAt r j p X
  have unit (z) (hz : z ∈ p.domain) : F z ∈ Icc (0:ℝ) 1 := by
    have n := pre z hz
    change 1/(1+u z X) ∈ _
    exact ⟨by positivity,div_le_self zero_le_one (by linarith)⟩
  have f : Integrable F μ :=
    (integrableOn_const (C := (1:ℝ)) p.domain_lt_top.ne).mono'
      (h.stay_at X).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem p.domain_measurable] with z hz
        rw [Real.norm_of_nonneg (unit z hz).1]
        exact (unit _ hz).2)
  let d := ∫ z, F z ∂μ
  have d₀ : 0 ≤ d := integral_nonneg_of_ae ((ae_restrict_mem p.domain_measurable).mono
    fun z hz => (unit z hz).1)
  have one : Integrable (fun _ => (1:ℝ)) μ := integrableOn_const p.domain_lt_top.ne
  have t : (∫ _z, (1:ℝ) ∂μ) = p.area := by
    simp only [μ,setIntegral_const,smul_eq_mul,mul_one,p.domain_real]
  have d₁ : d ≤ p.area := (integral_mono_ae f one ((ae_restrict_mem p.domain_measurable).mono
    fun z hz => (unit z hz).2)).trans_eq t
  have out : r.exitRate j p X = b*(p.area-d)/a := by
    unfold Run.exitRate
    apply congrArg (· / a)
    have e : (∫ z, b*u z X/(1+u z X) ∂μ) = ∫ z, b*(1-F z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem p.domain_measurable] with z hz
      have n := pre z hz
      change b*u z X/(1+u z X) = b*(1-1/(1+u z X))
      field_simp
      ring
    rw [integral_const_mul,integral_sub one f,t] at e
    exact e
  have hold : stay r j p X = ENNReal.ofReal (p.area⁻¹*d) := by
    unfold stay d
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr p.area_pos.le),ENNReal.ofReal_inv_of_pos p.area_pos,
      ofReal_integral_eq_lintegral_ofReal f ((ae_restrict_mem p.domain_measurable).mono
        fun z hz => (unit z hz).1)]
  have k := intensity_nonneg h.s
  rw [hold,leaving,out,← ENNReal.ofReal_mul k,← ENNReal.ofReal_add
    (mul_nonneg k (mul_nonneg (inv_nonneg.mpr p.area_pos.le) d₀))
    (div_nonneg (mul_nonneg bp.le (sub_nonneg.mpr d₁)) (sq_nonneg _))]
  congr 1
  change b*p.area/a*(p.area⁻¹*d)+_ = b*p.area/a
  have e := p.area_pos
  rw [div_mul_eq_mul_div,← add_div,mul_assoc,← mul_assoc p.area,
    mul_inv_cancel₀ e.ne',one_mul]
  ring

end Stage
end Orient.Evo.Dyn
