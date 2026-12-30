import SunHu.VibMass
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! §B.4 and (4.9). A volume-preserving reflection exchanges the mean
of a given subset with the negative mean of all sites. This provides
the pinned partition inequality without a choice of coordinates on
the space of mean-zero displacements. -/
open LJ Real MeasureTheory Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace SunHu.Vib

variable {ι : Type*}

def average (s : Finset ι) : (ι → Plane) →ₗ[ℝ] Plane :=
  (s.card:ℝ)⁻¹ • ∑ i ∈ s, LinearMap.proj i

theorem average_eq (s : Finset ι) (u : ι → Plane) :
    average s u = (s.card:ℝ)⁻¹ • ∑ i ∈ s, u i := by
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply]

theorem average_const {s : Finset ι} (n : s.Nonempty) (v : Plane) :
    average s (fun _ => v) = v := by
  have a : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr n
  rw [average_eq,sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ a.ne',one_smul]

variable [Fintype ι]

def reflect (s : Finset ι) : (ι → Plane) →ₗ[ℝ] ι → Plane :=
  LinearMap.id - LinearMap.pi fun _ => average s + average univ

theorem reflect_eq (s : Finset ι) (u : ι → Plane) :
    reflect s u = u - (fun _ => average s u + average univ u) := by
  ext
  simp [reflect]

theorem av_reflect {s : Finset ι} (n : s.Nonempty) (u : ι → Plane) :
    average s (reflect s u) = -average univ u ∧
    average univ (reflect s u) = -average s u := by
  rw [reflect_eq,map_sub,map_sub,average_const n,
    average_const (n.mono (subset_univ s))]
  constructor <;> abel

theorem reflection {s : Finset ι} (n : s.Nonempty) :
    Function.Involutive (reflect s) := by
  intro u
  obtain ⟨a,b⟩ := av_reflect n u
  rw [reflect_eq,a,b,reflect_eq]
  funext i
  simp only [Pi.sub_apply]
  abel

theorem preserve {s : Finset ι} (n : s.Nonempty) :
    MeasurePreserving (reflect s) volume volume := by
  have e : (reflect s).comp (reflect s) = LinearMap.id :=
    LinearMap.ext fun _ => reflection n _
  have f := congrArg LinearMap.det e
  rw [LinearMap.det_comp,LinearMap.det_id] at f
  have u : |LinearMap.det (reflect s)| = 1 := by
    have z : |LinearMap.det (reflect s)|^2 = 1 := by rw [sq_abs,pow_two,f]
    nlinarith [abs_nonneg (LinearMap.det (reflect s))]
  have p : LinearMap.det (reflect s) ≠ 0 := by
    intro a; rw [a,abs_zero] at u; exact zero_ne_one u
  exact ⟨(reflect s).continuous_of_finiteDimensional.measurable,by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ p,
      abs_inv,u,inv_one,ENNReal.ofReal_one,one_smul]⟩

omit [Fintype ι] in
theorem mean_square (s : Finset ι) (u : ι → Plane) :
    ‖average s u‖^2 ≤ (∑ i ∈ s, ‖u i‖^2)/s.card := by
  by_cases h : s.card = 0
  · simp [average_eq,h]
  have c : 0 < (s.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [average_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr c),mul_pow,
    inv_pow,inv_mul_le_iff₀ (by positivity)]
  have b := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖u i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at b
  apply ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s u) 2).trans b).trans
  exact le_of_eq (by field_simp)

def massive (M : ℕ) (ρ : (ι → Plane) → ℝ≥0∞) :=
  ∫⁻ v, ρ v * ENNReal.ofReal (exp (-((∑ i, ‖v i‖^2)/((M:ℝ)^2))/2))

def pinned (s : Finset ι) (ρ : (ι → Plane) → ℝ≥0∞) :=
  ∫⁻ v, ρ v * ENNReal.ofReal (exp (-(‖average s v‖^2)/2))

theorem pin_ge_mass {M : ℕ} (m : Fintype.card ι = M^2)
    {s : Finset ι} (n : s.Nonempty) {ρ : (ι → Plane) → ℝ≥0∞}
    (hρ : Measurable ρ)
    (shift : ∀ (v : ι → Plane) (z : Plane), ρ (v - fun _ => z) = ρ v) :
    massive M ρ ≤ pinned s ρ := by
  have h : Measurable (fun v => ρ v * ENNReal.ofReal (exp (-(‖average s v‖^2)/2))) := by
    have e := (average s).continuous_of_finiteDimensional.measurable
    fun_prop
  rw [pinned,←(preserve n).lintegral_comp h]
  apply lintegral_mono
  intro v
  have q := mean_square univ v
  rw [card_univ,m,Nat.cast_pow] at q
  dsimp only
  rw [(av_reflect n v).1,norm_neg,reflect_eq,shift]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))) _

/-- Logarithm of the complete pinned partition function defined in B.1,
including the static factor and the physical entropy normalization. -/
def ideal (s : Finset ι) (ρ : (ι → Plane) → ℝ≥0∞)
    (M : ℕ) (β μ E U : ℝ) :=
  exp ((M:ℝ)^2*(β*(μ-E)+U-log β)) * (pinned s ρ).toReal

theorem ideal_bound {s : Finset ι} {ρ : (ι → Plane) → ℝ≥0∞} {M : ℕ}
    (m : Fintype.card ι = M^2) (n : s.Nonempty)
    (hρ : Measurable ρ)
    (shift : ∀ (v : ι → Plane) (z : Plane), ρ (v - fun _ => z) = ρ v)
    (positive : 0 < (massive M ρ).toReal) (fin : pinned s ρ ≠ ⊤)
    {f C : ℝ} (rate : |log (massive M ρ).toReal/(M:ℝ)^2-f| ≤ massError C M)
    (β μ E U : ℝ) :
    (M:ℝ)^2*(β*(μ-E)+(U+f)-log β) - 33*C*(1+log M) ≤
      log (ideal s ρ M β μ E U) := by
  have a := ENNReal.toReal_mono fin (pin_ge_mass m n hρ shift)
  have b := Real.log_le_log positive a
  have t : 0 < (M:ℝ)^2 := by
    rw [←Nat.cast_pow,←m,←card_univ]
    exact_mod_cast card_pos.mpr (n.mono (subset_univ _))
  have r := (abs_le.mp rate).1
  unfold massError at r
  have u := mul_le_mul_of_nonneg_right r t.le
  rw [neg_mul,div_mul_cancel₀ _ t.ne',sub_mul,div_mul_cancel₀ _ t.ne'] at u
  rw [ideal,Real.log_mul (exp_pos _).ne' (positive.trans_le a).ne',log_exp]
  linarith

end SunHu.Vib

