import Orient.Vib.Mass

/-! The complete torus, parametrized by t = mass²/2. The unregularized
walls cause no boundary terms for this differentiation. -/
noncomputable section
open LJ Filter Topology MeasureTheory Finset Orient.Concrete
open scoped ENNReal
namespace Orient.Vib

variable {M : ℕ} {a : Params} {l L : ℝ} {U : Correction}

def base {M : ℕ} (K : Field M → ℝ≥0∞) (u : Field M) :=
  if K u = ⊤ then 0 else Real.exp (-(K u).toReal)

structure Weight {M : ℕ} (w : Field M → ℝ) : Prop where
  meas : Measurable w
  unit : ∀ u, w u ∈ Set.Icc (0:ℝ) 1
  cont : ContinuousAt w 0
  zero : w 0 = 1

lemma energy_origin (m : Margin a l) (U : Correction) (M : ℕ) :
    smoothEnergy a U l (0:Field M) = 0 := by
  have p (i : Sites M) : periodic (0:Field M) i = 0 := by
    funext v; unfold periodic; split <;> rfl
  have c (i j : Lattice) (ne : i ≠ j) :
      cap (a.pairTol*Real.sqrt a.β*‖triPoint l i-triPoint l j‖) 0 = 1 := by
    have z := m.apart {i,j} i (by simp) j (by simp) ne
    have d := mul_pos (mul_pos m.tol (Real.sqrt_pos.mpr m.beta)) (m.eta.trans z)
    exact fall_one (by linarith) d.le
  have w (V) : shield a V (triPoint l) 0 = 1 := by
    unfold shield
    rw [prod_eq_one,Real.sqrt_one]
    intro i _
    exact prod_eq_one fun j hj => by simpa using c i j (mem_erase.mp hj).1.symm
  have r (k) : remainder a U l k 0 = 0 := by
    simp [remainder,w]
  have b (z) : pair a z 0 = 0 := by simp [pair]
  simp only [smoothEnergy,p,Pi.zero_apply,sub_self,show (fun _ : Lattice => (0:Plane)) = 0 from rfl,
    r,b,sum_const_zero,zero_div,add_zero]

theorem base_weight (m : Margin a l) (h : Regular a.η L U) (n M : ℕ) :
    Weight (base (convexEnergy a U n l M)) := by
  let K := convexEnergy a U n l M
  let g := fun u : Field M => Real.exp (-(ENNReal.ofReal (smoothEnergy a U l u)).toReal)
  have c := (smooth_energy m h M).continuous
  have v : ContinuousAt (fun u : Field M => (ENNReal.ofReal (smoothEnergy a U l u)).toReal) 0 :=
    ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top |>.comp
      (f := fun u : Field M => ENNReal.ofReal (smoothEnergy a U l u))
      (ENNReal.continuous_ofReal.comp c).continuousAt
  have d : ContinuousAt g 0 := v.neg.rexp
  have e : base K =ᶠ[𝓝 0] g := by
    have w : ∀ᶠ u in 𝓝 (0:Field M), ∀ i : Sites M, ∀ k ∈ range (n+1),
        listCost a i k u = 0 := eventually_all.mpr fun i =>
      (eventually_all_finset _).mpr fun k _ => (walls_regular a i k).2
    filter_upwards [w] with u hu
    have z : K u = ENNReal.ofReal (smoothEnergy a U l u) := by
      unfold K convexEnergy
      unfold listCost at hu
      rw [sum_eq_zero (fun i _ => sum_eq_zero (hu i)),add_zero]
    rw [base,z,ite_eq_right ENNReal.ofReal_ne_top]
  refine ⟨?_,?_,d.congr_of_eventuallyEq e,e.self_of_nhds.trans ?_⟩
  · have q := energy_meas m h n M
    exact Measurable.ite (measurableSet_eq_fun q measurable_const) measurable_const
      q.ennreal_toReal.neg.exp
  · intro u
    unfold base; split
    · exact ⟨le_rfl,zero_le_one⟩
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩
  simp [g,energy_origin m]

def squares (u : Field M) := ∑ i, ‖u i‖^2
def weighted (w : Field M → ℝ) (t : ℝ) (u : Field M) := w u * Real.exp (-t*squares u)
def partition (w : Field M → ℝ) (t : ℝ) := ∫ u, weighted w t u
def freeLog (w : Field M → ℝ) (t : ℝ) := Real.log (partition w t)/(M:ℝ)^2
def trace (w : Field M → ℝ) (t : ℝ) :=
  (∫ u, squares u*weighted w t u)/partition w t/(M:ℝ)^2
def startMass (M : ℕ) := 1/(2*(M:ℝ)^2)

lemma mass_eq (r : Run) (U : Correction) (k : ℕ) (x : ℝ) (M : ℕ) :
    mass r U k x M = freeLog (base (r.convexEnergy U k x M)) (startMass M) := by
  unfold mass freeLog partition
  congr 2
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  simp only [density,weighted,base,squares,startMass]
  split
  · simp
  rw [← Real.exp_add]; congr 1; ring

namespace Weight
variable {w : Field M → ℝ} (h : Weight w) {t : ℝ}
include h

lemma measurable (t) : Measurable (weighted w t) := by
  have := h.meas
  unfold weighted squares
  fun_prop

lemma nn (t : ℝ) (u) : 0 ≤ weighted w t u := mul_nonneg (h.unit u).1 (Real.exp_pos _).le

lemma upper (t : ℝ) (u) : ‖weighted w t u‖ ≤ Real.exp (-t*squares u) := by
  rw [Real.norm_of_nonneg (h.nn t u)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (h.unit u).2

lemma integrable (ht : 0 < t) : Integrable (weighted w t) :=
  (gauss_field ht M).mono' (h.measurable t).aestronglyMeasurable (.of_forall (h.upper t))

lemma pos (ht : 0 < t) : 0 < partition w t := by
  unfold partition
  rw [integral_pos_iff_support_of_nonneg (show 0 ≤ weighted w t from h.nn t) (h.integrable ht)]
  apply Measure.measure_pos_of_mem_nhds (volume : Measure (Field M)) (x := (0:Field M))
  filter_upwards [h.cont.eventually (lt_mem_nhds (show 0 < w 0 by rw [h.zero]; norm_num))]
    with u hu
  exact (mul_pos hu (Real.exp_pos _)).ne'

lemma trace_nn (ht : 0 < t) : 0 ≤ trace w t :=
  div_nonneg (div_nonneg (integral_nonneg fun u => mul_nonneg
    (show 0 ≤ squares u by unfold squares; positivity) (h.nn _ _)) (h.pos ht).le) (sq_nonneg _)

private lemma majorant {s b : ℝ} (hb : 0 < b) (hs : 2*b ≤ s) (u : Field M) :
    ‖-(squares u*weighted w s u)‖ ≤ b⁻¹ * Real.exp (-b*squares u) := by
  have p : 0 ≤ squares u := by unfold squares; positivity
  rw [norm_neg,norm_mul,Real.norm_of_nonneg p,le_inv_mul_iff₀ hb,← mul_assoc]
  refine (mul_le_mul (show b*squares u ≤ Real.exp (b*squares u) by
    linarith [Real.add_one_le_exp (b*squares u)]) (h.upper s u) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hs p]

theorem derivative (ht : 0 < t) : HasDerivAt (freeLog w) (-trace w t) t := by
  have hp : 0 < t/4 := by linarith
  have a := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := weighted w) (F' := fun s u => -(squares u*weighted w s u))
    (Ioi_mem_nhds (show 2*(t/4) < t by linarith))
    (.of_forall fun s => (h.measurable s).aestronglyMeasurable) (h.integrable ht)
    ((show Measurable squares from by unfold squares; fun_prop).mul (h.measurable t)).neg.aestronglyMeasurable
    (.of_forall fun u _ hs => h.majorant hp (le_of_lt hs) u)
    ((gauss_field hp M).const_mul (t/4)⁻¹)
    (by
      refine .of_forall fun u s _ => ?_
      have d := (((hasDerivAt_id' s).neg.mul_const (squares u)).exp.const_mul (w u))
      simp only [Pi.neg_apply] at d
      convert d using 1 <;> unfold weighted <;> ring)
  have d := (a.2.log (h.pos ht).ne').div_const ((M:ℝ)^2)
  rw [integral_neg,neg_div,neg_div] at d
  exact d

end Weight
end Orient.Vib
