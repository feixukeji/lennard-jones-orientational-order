import SunHu.EvoProfile

/-! §8.2 at derivative order zero. Exact integrated exit rate and
upper bound for the reversed measure, with no lower bound on Zo. -/
open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Evo.Profile
open Cloud
variable {E Z : Type} [DecidableEq E] [MeasurableSpace E] [MeasurableSpace Z]
    {p : Profile E Z} {E₀ G : ℝ}

def exposure (p : Profile E Z) (g : Z → Cloud E → Cloud E → ℝ)
    (x : Cloud E) (z : Z) :=
  eraseSum (fun c a => ENNReal.ofReal (p.rate * g z c a)) x

structure Regular (p : Profile E Z) (E₀ : ℝ) : Prop where
  io : ∀ z c, Integrable (p.old z c) (gas p.mother)
  inew : ∀ z c, Integrable (p.new z c) (gas p.mother)
  active : ∀ z c a, 0 < p.u z c a → 0 < p.Zn z c ∧ p.gate (p.Zn z c) = 1
  localize : ∀ z c a d, 0 < p.u z c a → 0 < p.v z c d →
    |p.error z c a| ≤ E₀ ∧ |p.error z c d| ≤ E₀

def GainAt (p : Profile E Z) (G : ℝ) :=
  ∀ z c, p.Zo z c ≤ exp (-G)*p.Zn z c

namespace Regular
variable (h : p.Regular E₀)
include h

theorem out_one (z : Z) (c a : Cloud E) :
    ∫⁻ d, p.out z c a d ∂gas p.mother = ENNReal.ofReal (p.rate*p.u z c a) := by
  rcases (p.gu z c a).eq_or_lt with e|e
  · simp [out,←e]
  obtain ⟨b,q⟩ := h.active z c a e
  have u := mul_nonneg (mul_pos p.rate_pos e).le (p.ratio_nn z c)
  have t (d) : p.out z c a d = ENNReal.ofReal (p.rate * p.u z c a * p.ratio z c) *
      ENNReal.ofReal (p.new z c d) := ENNReal.ofReal_mul u
  simp_rw [t]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (h.inew z c) (ae_of_all _ (p.new_nn z c)),
    ← ENNReal.ofReal_mul u]
  change ENNReal.ofReal (p.rate * p.u z c a * p.ratio z c * p.Zn z c) = _
  rw [ratio,q,mul_assoc,div_mul_cancel₀ _ b.ne',mul_one]

theorem out_mass (x : Cloud E) :
    eraseSum (fun c a => ∫⁻ d, group p.centres p.out c a d ∂gas p.mother) x =
      ∫⁻ z, p.exposure p.u x z ∂p.centres := by
  rw [p.out_m.mass p.mother p.centres]
  simp only [sizeAt,exposure,h.out_one]

theorem outgoing {L : ℝ} (l : 0 < L)
    (v : ∀ x, (∫⁻ z, p.exposure p.u x z ∂p.centres) ≤ ENNReal.ofReal L) :
    Bounded p.mother (group p.centres p.out) L :=
  ⟨p.out_m.grouped _,l,fun x => (h.out_mass x).trans_le (v _)⟩

theorem back_one (g : p.GainAt G) (z : Z) (c d : Cloud E) :
    (∫⁻ a, p.back z c d a ∂gas p.mother) ≤
      ENNReal.ofReal (exp (2*E₀-G)) * ENNReal.ofReal (p.rate*p.v z c d) := by
  rcases (p.zn_nn z c).eq_or_lt with zero|b
  · simp [back,ratio,←zero]
  have v := mul_nonneg p.rate_pos.le (p.gv z c d)
  have q := mul_nonneg v (p.ratio_nn z c)
  let B := p.rate*p.v z c d*p.ratio z c*exp (2*E₀)
  have nn : 0 ≤ B := mul_nonneg q (exp_pos _).le
  have est (a : Cloud E) :
      p.back z c d a ≤ ENNReal.ofReal B * ENNReal.ofReal (p.old z c a) := by
    rw [←ENNReal.ofReal_mul nn,back]
    apply ENNReal.ofReal_le_ofReal
    rcases (p.gu z c a).eq_or_lt with e|e
    · simp [old,←e]
    rcases (p.gv z c d).eq_or_lt with e'|e'
    · simp [B,←e']
    obtain ⟨m,n⟩ := h.localize z c a d e e'
    unfold B
    rw [mul_right_comm _ (exp (2*E₀)) (p.old z c a)]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith [(abs_le.mp m).2,(abs_le.mp n).1]))
      (mul_nonneg q (p.old_nn _ _ _))
  apply (lintegral_mono est).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (h.io z c) (ae_of_all _ (p.old_nn z c)),
    ← ENNReal.ofReal_mul nn,← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left (g z c) nn).trans
  have u := mul_le_mul_of_nonneg_left (p.gates (p.Zn z c)).2
    (mul_nonneg (exp_pos (2*E₀-G)).le v)
  unfold B
  rw [ratio]
  apply le_trans _ (show _ ≤ exp (2*E₀-G)*(p.rate*p.v z c d) from
    u.trans (by rw [mul_one]))
  rw [sub_eq_add_neg,exp_add (2*E₀) (-G)]
  exact le_of_eq (by field_simp)

theorem back_mass (g : p.GainAt G) (x : Cloud E) :
    eraseSum (fun c d => ∫⁻ a, group p.centres p.back c d a ∂gas p.mother) x ≤
      ENNReal.ofReal (exp (2*E₀-G)) * ∫⁻ z, p.exposure p.v x z ∂p.centres := by
  rw [p.back_m.mass p.mother p.centres,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [sizeAt,exposure,eraseSum,eraseSum,Finset.mul_sum]
  exact sum_le_sum fun _ _ => h.back_one g _ _ _

theorem incoming (g : p.GainAt G) {B : ℝ} (b : 0 < B)
    (v : ∀ x, (∫⁻ z, p.exposure p.v x z ∂p.centres) ≤ ENNReal.ofReal B) :
    Bounded p.mother (group p.centres p.back) (exp (2*E₀-G)*B) := by
  refine ⟨p.back_m.grouped _,by positivity,fun x => ?_⟩
  rw [ENNReal.ofReal_mul (exp_pos _).le]
  exact (h.back_mass g x).trans (mul_le_mul_right (v _) _)
end Regular
end SunHu.Evo.Profile

