import Orient.Vib.Gra.Center
import Orient.Vib.Gra.Envelope

/-! Graph mass comparison for smooth convex regularizations. The tilt term
vanishes against each centred law, even when the two masses are different. -/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped RealInnerProductSpace
namespace Orient.Vib

variable {d : ℕ} {K : Vec d → ℝ} {h : Vec d}

def massive (K : Vec d → ℝ) (t : ℝ) (x : Vec d) := K x+t*‖x‖^2
def fieldMoment (P : Measure (Vec d)) := ∫ x, ‖x‖^2 ∂P

lemma support_at {t u : ℝ} (ht : SmoothEnergy (massive K t))
    (hu : SmoothEnergy (massive K u)) (c : Centered (massive K t) h) (z : Vec d) :
    let A := shifted (massive K t) h
    let B := shifted (massive K u) z
    log (integralZ A) - log (integralZ B) ≤ (u-t)*fieldMoment (probability A) := by
  intro A B
  let P := probability A
  have a : SmoothEnergy A := shifted_smooth ht h
  have b : SmoothEnergy B := shifted_smooth hu z
  have pa : IsProbabilityMeasure P := (probability_gibbs a).1
  have pb := (probability_gibbs b).1
  have e := gibbs_entropy a (P := P) (integralZ_pos a) rfl
  have w := variational b (P := probability B) (integralZ_pos b) rfl e
  have ia : Integrable A P := integrable_energy a e.2.1
  have ib : Integrable B P := integrable_energy b e.2.1
  have ix : Integrable (fun x => x) P := e.2.1.integrable (by norm_num)
  have im : Integrable (fun x => ‖x‖^2) P := e.2.1.norm.integrable_sq
  let L := innerSL ℝ (h-z)
  have eq : (∫ x, B x ∂P)-(∫ x, A x ∂P) = (u-t)*fieldMoment P := by
    have sub : ∀ x, B x-A x = (u-t)*‖x‖^2 + L x := by
      intro x
      simp only [B,A,shifted,massive,L,innerSL_apply_apply,inner_sub_left]
      ring
    rw [← integral_sub ib ia]
    simp_rw [sub]
    rw [integral_add (im.const_mul _) (L.integrable_comp ix),integral_const_mul,
      L.integral_comp_comm ix,show (∫ x, x ∂P) = 0 from c,map_zero,add_zero]
    rfl
  change _ ≤ (u-t)*fieldMoment P
  linarith

structure MassPath (K : Vec d → ℝ) where
  tilt : ℝ → Vec d
  smooth : ∀ t, 0 < t → SmoothEnergy (massive K t)
  center : ∀ t, 0 < t → Centered (massive K t) (tilt t)
  upper : ∀ t, 0 < t → integralZ (shifted (massive K t) (tilt t)) ≤ integralZ (massive K t)

lemma has_path (s : ∀ t, 0 < t → SmoothEnergy (massive K t)) : Nonempty (MassPath K) := by
  have w (t : ℝ) : ∃ h, 0 < t → Centered (massive K t) h ∧
      integralZ (shifted (massive K t) h) ≤ integralZ (massive K t) := by
    by_cases ht : 0 < t
    · obtain ⟨h,e⟩ := centered_tilt (s t ht)
      exact ⟨h,fun _ => e⟩
    exact ⟨0,fun hp => (ht hp).elim⟩
  choose h c using w
  exact ⟨⟨h,s,fun t p => (c t p).1,fun t p => (c t p).2⟩⟩

namespace MassPath
variable (p : MassPath K)

def energy (t : ℝ) := shifted (massive K t) (p.tilt t)
def logZ (t : ℝ) := log (integralZ (p.energy t))
def tr (t : ℝ) := fieldMoment (probability (p.energy t))

lemma regular {t : ℝ} (ht : 0 < t) : SmoothEnergy (p.energy t) :=
  shifted_smooth (p.smooth _ ht) _

lemma support {s : ℝ} (hs : 0 < s) : SupportsTrace p.logZ p.tr s :=
  fun x hx y hy => support_at (p.smooth x (hs.trans_le hx)) (p.smooth y (hs.trans_le hy))
    (p.center x (hs.trans_le hx)) (p.tilt y)

lemma gaussian_upper {n : ℕ} (hd : d = n*2) (hk : ∀ x, 0 ≤ K x) {t : ℝ} (ht : 0 < t) :
    p.logZ t ≤ n*log (π/t) := by
  have h := integral_mono (exp_int (p.smooth _ ht)) (gaussian_int ht)
    (by intro x; dsimp only [massive]; rw [exp_le_exp]; linarith [hk x])
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ht] at h
  refine (log_le_log (integralZ_pos (p.regular ht)) ((p.upper t ht).trans h)).trans_eq ?_
  rw [log_rpow (by positivity),finrank_euclideanSpace_fin,hd,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma gaussian_lower {n : ℕ} (hd : d = n*2) {b t : ℝ} (hb : 0 < b)
    (hk : ∀ x, K x ≤ b*‖x‖^2) (ht : 0 < t) :
    n*log (π/(b+t)) ≤ p.logZ t := by
  have w := shift_lower (p.smooth _ ht) (add_pos hb ht) (c := 0)
    (fun x => by unfold massive; linarith [hk x]) (p.tilt t)
  rw [sub_zero] at w
  have g := (le_mul_of_one_le_left (by positivity)
    (Real.one_le_exp_iff.mpr (by positivity))).trans w
  refine le_trans ?_ (log_le_log (by positivity) g)
  rw [log_rpow (by positivity),finrank_euclideanSpace_fin,hd,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

variable {m n : ℕ} {H : Vec (m*2) → ℝ}

theorem graph_log {K : Vec (n*2) → ℝ} (p : MassPath K) (q : MassPath H)
    {ι : Type} [Fintype ι] (rates : GroupRates ι) {s b : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hk : ∀ x, 0 ≤ K x) (hb : 0 < b) (hh : ∀ x, H x ≤ b*‖x‖^2)
    (trace_le : ∀ t, s ≤ t → p.tr t ≤ n/m*q.tr t + rates.total t) :
    p.logZ s ≤ n/m*q.logZ s + rates.budget := by
  have supp : SupportsTrace (fun t => n/m*q.logZ t) (fun t => n/m*q.tr t) s := by
    intro x hx y hy
    rw [← mul_sub,mul_left_comm (y-x)]
    exact mul_le_mul_of_nonneg_left (q.support hs x hx y hy) (by positivity)
  apply rates.integrate hs (p.support hs) supp trace_le
  intro ε he
  let t := max s (n*b/ε)
  have ts : s ≤ t := le_max_left _ _
  have ht := hs.trans_le ts
  refine ⟨t,ts,?_⟩
  have u := p.gaussian_upper rfl hk ht
  have v := mul_le_mul_of_nonneg_left (q.gaussian_lower rfl hb hh ht)
    (by positivity : (0:ℝ) ≤ n/m)
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at v
  have e : n*b ≤ ε*t := by
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp (le_max_right _ _)
  have a : log (π/t)-log (π/(b+t)) ≤ b/t := by
    rw [← log_div (by positivity) (by positivity),show π/t/(π/(b+t)) = b/t+1 by
      field_simp]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have f : n*(b/t) ≤ ε := by rw [← mul_div_assoc,div_le_iff₀ ht]; exact e
  linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n)]

end MassPath
end Orient.Vib
