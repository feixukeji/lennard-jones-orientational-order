import Orient.Swap.Localization
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Lemma 6.1. Integrating a product of perturbation discs. The bound
uses only one ordering and one colour word, including the full factorial. -/
noncomputable section
open LJ MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Swap

def zeroCloud {n : ℕ} (y : Fin n → Plane) : Cloud :=
  Finset.univ.image fun i => (y i,∅)

lemma mass_discs {n k : ℕ} {B : Set Plane} {x : Fin n → Plane} {d : ℝ}
    {f : Cloud → ℝ≥0∞} {b : ℝ≥0∞} (inside : ∀ i, Metric.ball (x i) d ⊆ B)
    (lower : ∀ y, (∀ i, y i ∈ Metric.ball (x i) d) → b ≤ f (zeroCloud y)) :
    (n.factorial:ℝ≥0∞)⁻¹ * (b * (ENNReal.ofReal d ^ 2 * ENNReal.ofReal Real.pi)^n) ≤
      integrate k B f := by
  let D := fun i => Metric.ball (x i) d
  let T := univ.pi D
  have h : volume T = (ENNReal.ofReal d ^ 2 * ENNReal.ofReal Real.pi)^n := by
    simp [T,D,volume_pi_pi]
  have sub : T ⊆ univ.pi (fun _ => B) := fun y hy i hi => inside i (hy i hi)
  unfold integrate
  refine le_trans ?_ (ENNReal.le_tsum n)
  apply mul_le_mul_right
  rw [← h,← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono_set sub)
  have hm : MeasurableSet T := MeasurableSet.univ_pi fun _ => measurableSet_ball
  refine setLIntegral_mono' hm fun y hy => ?_
  refine (lower y fun i => hy i (mem_univ _)).trans ?_
  let σ := fun (_ : Fin n) (_ : Fin k) => false
  have zero : (Finset.univ.image fun i => (y i,
      (Finset.univ.filter (fun b => σ i b)).image Fin.val)) = zeroCloud y := by
    simp [zeroCloud,σ]
  rw [← zero]
  exact Finset.single_le_sum (f := fun w : Fin n → Fin k → Bool => f
    (Finset.univ.image fun i => (y i,(Finset.univ.filter fun b => w i b).image Fin.val)))
    (fun _ _ => bot_le) (Finset.mem_univ σ)

lemma discs_cost {n : ℕ} {d E P : ℝ} (hd : 0 < d)
    (hp : E + Real.log n.factorial - n*(2*Real.log d + Real.log Real.pi) ≤ P) :
    ENNReal.ofReal (Real.exp (-P)) ≤ (n.factorial:ℝ≥0∞)⁻¹ *
      (ENNReal.ofReal (Real.exp (-E)) * (ENNReal.ofReal d ^ 2 * ENNReal.ofReal Real.pi)^n) := by
  have nf : (0:ℝ) < n.factorial := by positivity
  have p := Real.pi_pos
  have h : Real.exp (-P) ≤ (n.factorial:ℝ)⁻¹ * (Real.exp (-E) * (d^2*Real.pi)^n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
      Real.log_mul (by positivity) (by positivity),Real.log_inv,
      Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
    linarith
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos nf,ENNReal.ofReal_natCast,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow (by positivity : 0 ≤ d^2*Real.pi),
    ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hd.le] using ENNReal.ofReal_le_ofReal h

def RefillDiscs (r : Run) (j : ℕ) (p : Period) (ν : Channel) :=
  (∃ A, 0 < r.old j p ν A) →
    ∃ (n : ℕ) (x : Fin n → Plane) (d E : ℝ), 0 < d ∧
      E + Real.log n.factorial - n*(2*Real.log d + Real.log Real.pi) ≤ r.refillCost j ∧
      (∀ i, Metric.ball (x i) d ⊆ r.polygon j p ν) ∧
      ∀ y, (∀ i, y i ∈ Metric.ball (x i) d) →
        let A := zeroCloud y
        r.refill j p ν A = 1 ∧ Real.exp (-E - r.localH j p ν A) ≤ r.gamma j p ν A

theorem fill_of_discs {r : Run} {j : ℕ} {p : Period} {ν : Channel}
    (h : RefillDiscs r j p ν) : Fill r j p ν := by
  intro old
  obtain ⟨n,x,d,E,hd,hp,sub,law⟩ := h old
  unfold Run.Zn Run.integralAt
  refine (discs_cost hd hp).trans (mass_discs sub fun y hy => ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨eq,b⟩ := law y hy
  rw [eq,one_mul]
  exact le_trans (le_of_eq (by rw [← Real.exp_add,sub_add_cancel]))
    (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le)

lemma wall_margin {t z : ℝ} (ht : 0 < t) (hz : z ≤ 1-t) :
    wall z ≠ ⊤ ∧ (wall z).toReal ≤ 1/t^8 := by
  unfold wall
  split
  · exact ⟨ENNReal.zero_ne_top,by simp; positivity⟩
  next h =>
    rw [ite_eq_left (by linarith : z < 1)]
    refine ⟨ENNReal.ofReal_ne_top,?_⟩
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by norm_num) (by linarith))) (by positivity) (by gcongr; linarith)

lemma survival_margin {t : ℝ} (ht : 0 < t) (l : List ℝ) (h : ∀ z ∈ l, z ≤ 1-t) :
    Real.exp (-(l.length:ℝ)*(1/t^8)) ≤ (l.map wallWeight).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨finite,le⟩ := wall_margin ht (h x (List.mem_cons_self ..))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,neg_add,add_mul,neg_one_mul,Real.exp_add,
      List.map_cons,List.prod_cons,wallWeight,ite_eq_right finite,mul_comm]
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg le))
      (ih fun _ e => h _ (List.mem_cons_of_mem _ e)) (Real.exp_pos _).le (Real.exp_pos _).le

end Orient.Swap
