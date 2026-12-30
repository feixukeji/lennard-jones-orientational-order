import SunHu.Translation

/-! §9.3. Use the cofinal radii L = 2ⁿr. The larger of the two
pointwise differences is estimated at the smaller radius. -/
open Topology LJ LJ.Local MeasureTheory Filter Real Finset Metric
noncomputable section
namespace SunHu.Cutoff

def radius (r : ℝ) (n : ℕ) := 2^n*r
def den (n : ℕ) := (n:ℝ)*log 2
def cut (r : ℝ) (n : ℕ) (x : Plane) :=
  max ((log (radius r n) - log (max ‖x‖ r)) / den n) 0
def move (r : ℝ) (n : ℕ) (v x : Plane) := x + cut r n x • v

variable {r : ℝ} {n : ℕ} {v : Plane}
theorem rp (hr : 0 < r) (n : ℕ) : 0 < radius r n := by unfold radius; positivity
theorem dp (hn : 0 < n) : 0 < den n :=
  mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))

theorem rlog (hr : 0 < r) (n : ℕ) : log (radius r n) = den n + log r := by
  rw [radius,log_mul (by positivity) hr.ne',log_pow]; rfl

theorem inner (hr : 0 < r) (hn : 0 < n) {x : Plane} (h : ‖x‖ ≤ r) :
    cut r n x = 1 := by
  rw [cut,max_eq_right h,rlog hr,add_sub_cancel_right,div_self (dp hn).ne',max_eq_left zero_le_one]

theorem outer (hr : 0 < r) (hn : 0 < n) {x : Plane} (h : radius r n ≤ ‖x‖) :
    cut r n x = 0 := by
  exact max_eq_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (log_le_log (rp hr n) (h.trans (le_max_left _ _)))) (dp hn).le)

theorem bounds (hr : 0 < r) (hn : 0 < n) (x : Plane) :
    0 ≤ cut r n x ∧ cut r n x ≤ 1 := by
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  rw [div_le_iff₀ (dp hn),one_mul,rlog hr]
  linarith [log_le_log hr (le_max_right ‖x‖ r)]

theorem cont (hr : 0 < r) (n : ℕ) : Continuous (cut r n) :=
  ((continuous_const.sub ((continuous_norm.max continuous_const).log
    (fun x => (hr.trans_le (le_max_right ‖x‖ r)).ne'))).div_const _).max continuous_const

theorem compare (hr : 0 < r) (hn : 0 < n) {x y : Plane} (e : ‖x‖ ≤ ‖y‖) :
    |cut r n x-cut r n y| ≤ ‖x-y‖/(max ‖x‖ r)/den n := by
  have a := hr.trans_le (le_max_right ‖x‖ r)
  have b := hr.trans_le (le_max_right ‖y‖ r)
  have k : max ‖x‖ r ≤ max ‖y‖ r := max_le_max e le_rfl
  have t := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne',← div_self a.ne',←sub_div] at t
  have h := (abs_max_sub_max_le_abs ‖y‖ ‖x‖ r).trans (abs_norm_sub_norm_le y x)
  rw [norm_sub_rev,abs_of_nonneg (sub_nonneg.mpr k)] at h
  unfold cut
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [←sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos (dp hn),
    abs_of_nonneg (sub_nonneg.mpr (log_le_log a k))]
  exact div_le_div_of_nonneg_right (t.trans (div_le_div_of_nonneg_right h a.le)) (dp hn).le

theorem lip (hr : 0 < r) (hn : 0 < n) (x y : Plane) :
    |cut r n x-cut r n y| ≤ ‖x-y‖/r/den n := by
  rcases le_total ‖x‖ ‖y‖ with e|e
  · exact (compare hr hn e).trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (norm_nonneg _) hr (le_max_right _ _)) (dp hn).le)
  · rw [abs_sub_comm,norm_sub_rev]
    exact (compare hr hn e).trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (norm_nonneg _) hr (le_max_right _ _)) (dp hn).le)

theorem onto (hr : 0 < r) (hn : 0 < n) (v : Plane) : Function.Surjective (move r n v) := by
  intro y
  let f := fun t : ℝ => t - cut r n (y-t • v)
  have c : Continuous f := continuous_id.sub ((cont hr n).comp
    (continuous_const.sub (continuous_id.smul continuous_const)))
  have z : (0:ℝ) ∈ Set.Icc (f 0) (f 1) :=
    ⟨sub_nonpos.mpr (bounds hr hn _).1,sub_nonneg.mpr (bounds hr hn _).2⟩
  obtain ⟨t,_,e⟩ := intermediate_value_Icc zero_le_one c.continuousOn z
  refine ⟨y-t • v,?_⟩
  rw [move,←sub_eq_zero.mp (show t - cut r n (y-t • v) = 0 from e),sub_add_cancel]

theorem comparison (hr : 0 < r) (hn : 0 < n) (small : 2*‖v‖ ≤ r*den n)
    (x y : Plane) : ‖x-y‖/2 ≤ ‖move r n v x-move r n v y‖ ∧
      ‖move r n v x-move r n v y‖ ≤ 3/2*‖x-y‖ := by
  let z := (cut r n x-cut r n y) • v
  have h : ‖z‖ ≤ ‖x-y‖/2 := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (lip hr hn x y) (norm_nonneg v)).trans
    rw [div_div,div_mul_eq_mul_div,div_le_iff₀ (mul_pos hr (dp hn))]
    linarith [mul_le_mul_of_nonneg_left small (norm_nonneg (x-y))]
  have q : move r n v x - move r n v y = x-y+z := by unfold move z; rw [sub_smul]; abel
  rw [q]
  have g := norm_sub_le (x-y+z) z
  rw [add_sub_cancel_right] at g
  constructor <;> linarith [norm_add_le (x-y) z]

theorem bijective (hr : 0 < r) (hn : 0 < n) (small : 2*‖v‖ ≤ r*den n) :
    Function.Bijective (move r n v) := by
  refine ⟨fun x y e => sub_eq_zero.mp (norm_eq_zero.mp ?_),onto hr hn v⟩
  have b := (comparison hr hn small x y).1
  rw [e,sub_self,norm_zero] at b
  linarith [norm_nonneg (x-y)]




def ann (r : ℝ) (i : ℕ) (x : Plane) :=
  (closedBall (0:Plane) (radius r (i+1))).indicator (fun _ => (1:ℝ)/(radius r i)^2) x
def majorant (r : ℝ) (n : ℕ) (x : Plane) := (∑ i ∈ range n, ann r i x)/(den n)^2

theorem ann_int (r : ℝ) (i : ℕ) : Integrable (ann r i) := by
  exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
    measurableSet_closedBall

theorem ann_mass (hr : 0 < r) (i : ℕ) : ∫ x, ann r i x = 4*π := by
  unfold ann
  rw [integral_indicator_const _ measurableSet_closedBall,smul_eq_mul,measureReal_def,
    EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (rp hr _).le, ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [radius,radius,pow_succ]
  field_simp
  ring

theorem majorant_int (r : ℝ) (n : ℕ) : Integrable (majorant r n) :=
  (integrable_finsetSum _ (fun i _ => ann_int r i)).div_const _

theorem mass (hr : 0 < r) (n : ℕ) :
    (∫ x, majorant r n x) = 4*π/(log 2)^2/n := by
  unfold majorant
  rw [integral_div,integral_finsetSum _ (fun i _ => ann_int r i)]
  simp_rw [ann_mass hr]
  rw [sum_const,card_range,nsmul_eq_mul,den]
  by_cases h : n = 0
  · simp [h]
  have p : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have : 0 < log 2 := log_pos (by norm_num)
  field_simp

theorem vanishes (hr : 0 < r) :
    Tendsto (fun n : ℕ => ∫ x, majorant r n x) atTop (𝓝 0) := by
  simp_rw [mass hr]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem ann_nn (r : ℝ) (i : ℕ) (x : Plane) : 0 ≤ ann r i x :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

theorem majorant_nn (r : ℝ) (n : ℕ) (x : Plane) : 0 ≤ majorant r n x :=
  div_nonneg (sum_nonneg (fun i _ => ann_nn _ i x)) (sq_nonneg _)

theorem ann_cover (hr : 0 < r) (hn : 0 < n) (x : Plane)
    (h : ‖x‖ ≤ radius r n) :
    1/(max ‖x‖ r)^2 ≤ ∑ i ∈ range n, ann r i x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : 0 < n ∧ ‖x‖ ≤ radius r n
    · rw [sum_range_succ]
      exact (ih e.1 e.2).trans (le_add_of_nonneg_right (ann_nn r n x))
    have a : radius r n ≤ max ‖x‖ r := by
      by_cases t : n = 0
      · simp [t,radius]
      · exact le_max_of_le_left (le_of_not_ge (fun f => e ⟨Nat.pos_of_ne_zero t,f⟩))
    apply le_trans _ (single_le_sum (f:=fun i => ann r i x)
      (fun i _ => ann_nn _ _ _) (mem_range.mpr (Nat.lt_succ_self n)))
    rw [ann,Set.indicator_of_mem (mem_closedBall_zero_iff.mpr h)]
    exact one_div_le_one_div_of_le (sq_pos_of_pos (rp hr n))
      (pow_le_pow_left₀ (rp hr n).le a 2)

theorem localized (hr : 0 < r) (hn : 0 < n) {x y : Plane} (ord : ‖x‖ ≤ ‖y‖) :
    (cut r n x-cut r n y)^2 ≤ ‖x-y‖^2*majorant r n x := by
  rcases le_total ‖x‖ (radius r n) with le|le
  · have a := pow_le_pow_left₀ (abs_nonneg _) (compare hr hn ord) 2
    rw [sq_abs,div_pow,div_pow] at a
    apply a.trans
    unfold majorant
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (ann_cover hr hn x le) (sq_nonneg _)
  · rw [outer hr hn le,outer hr hn (le.trans ord),sub_zero,zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) (majorant_nn _ _ _)

theorem difference (hr : 0 < r) (hn : 0 < n) (x y : Plane) :
    (cut r n x-cut r n y)^2 ≤ ‖x-y‖^2*(majorant r n x+majorant r n y) := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact (localized hr hn h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (majorant_nn _ _ _)) (sq_nonneg _))
  · rw [sub_sq_comm,norm_sub_rev]
    exact (localized hr hn h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (majorant_nn _ _ _)) (sq_nonneg _))

end SunHu.Cutoff

