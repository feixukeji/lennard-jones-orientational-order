import SunHu.Rotations

/-! End of §9.4. A quarter turn exchanges the convention on two
boundaries of the half-open square. Translation invariance suffices to
identify their expectations. No boundary atom hypothesis is needed. -/
open Real LJ LJ.Local MeasureTheory Finset
open scoped Classical
noncomputable section
namespace SunHu

def bottom (X : Config) := ((tile 1).points X).filter fun y => y 1 = 0
def side (l q : ℝ) (X : Config) := ∑ y ∈ bottom X, b l q X y
def upper (X : Config) := ((tile 1).points X).filter fun y => y 1 ≠ 0

theorem side_meas (l q : ℝ) : Measurable (side l q) := by
  have m : MeasurableSet {p : Config × Plane | p.2 1 = 0} :=
    measurableSet_eq_fun ((EuclideanSpace.proj 1).continuous.measurable.comp measurable_snd)
      measurable_const
  have f := (tile 1).measurable_sum (g:=fun p => if p.2 1 = 0 then b l q p.1 p.2 else 0)
    (Measurable.ite m (b_meas l q)
    (measurable_const (a:=(0:ℂ))))
  change Measurable (fun X => ∑ x ∈ bottom X, b l q X x)
  simpa only [bottom,sum_filter] using f

theorem side_int {P : Measure Config} (l q : ℝ) (i : Integrable N P) :
    Integrable (side l q) P := by
  apply i.mono' (side_meas l q).aestronglyMeasurable
  refine ae_of_all _ fun X => (norm_sum_le _ _).trans ?_
  apply (sum_le_sum (fun x _ => norm_b l q X x)).trans
  simp only [sum_const,nsmul_eq_mul,mul_one,N]
  exact_mod_cast card_filter_le _ _

theorem sides (l q : ℝ) (X : Config) :
    (∑ x ∈ upper X, b l q X x) = h l q X - side l q X := by
  symm
  rw [sub_eq_iff_eq_add,add_comm]
  exact (sum_filter_add_sum_filter_not _ (fun y : Plane => y 1 = 0) _).symm

theorem quarter_phase : phase (π/2) = -1 := by
  rw [phase,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I,
    show (6:ℕ) = 2*3 by rfl,pow_mul,Complex.I_sq]
  norm_num

theorem quarter_coordinates (x : Plane) :
    rotP (π/2) x 0 = -x 1 ∧ rotP (π/2) x 1 = x 0 := by
  simp [rotP_apply0,rotP_apply1]

theorem split_quarter (l q : ℝ) (X : Config) :
    h l q (rotate (π/2) X) =
      -(side l q X + (h l q (X.shift (grid 0 1))-side l q (X.shift (grid 0 1)))) := by
  let R := rotP (π/2)
  let Y := rotate (π/2) X
  let d := grid 0 1
  have eq (x : Plane) :
      R x ∈ (tile 1).points Y ↔ x ∈ X.1 ∧
      (0 ≤ -x 1 ∧ -x 1 < 1) ∧ (0 ≤ x 0 ∧ x 0 < 1) := by
    rw [in_tile,mem_rotate,(quarter_coordinates x).1,(quarter_coordinates x).2]
  have a : (∑ y ∈ ((tile 1).points Y).filter (fun y => y 0 = 0), b l q Y y)
      = -side l q X := by
    rw [side,←sum_neg_distrib]
    symm
    refine sum_bij (fun x _ => R x) ?_ (fun _ _ _ _ e => R.injective e) ?_ ?_
    · intro x hx
      rw [bottom,mem_filter,in_tile] at hx
      rw [mem_filter,eq,(quarter_coordinates x).1]
      grind
    · intro y hy
      obtain ⟨x,rfl⟩ := R.surjective y
      rw [mem_filter,eq,(quarter_coordinates x).1] at hy
      refine ⟨x,?_,rfl⟩
      rw [bottom,mem_filter,in_tile]
      grind
    · intro x _
      rw [b_rotate,quarter_phase,neg_one_mul]
  have sh (x : Plane) : x+d ∈ upper (X.shift d) ↔
      R x ∈ ((tile 1).points Y).filter (fun y => ¬ y 0 = 0) := by
    rw [upper,mem_filter,in_tile,Config.mem_shift,mem_filter,eq,(quarter_coordinates x).1]
    simp only [d,grid,PiLp.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Nat.cast_zero,Nat.cast_one]
    grind
  have e : (∑ y ∈ ((tile 1).points Y).filter (fun y => ¬y 0 = 0), b l q Y y) =
      -(h l q (X.shift d) - side l q (X.shift d)) := by
    rw [←sides,←sum_neg_distrib]
    symm
    refine sum_bij (fun x _ => R (x-d)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [←sh,sub_add_cancel]
      exact hx
    · exact fun _ _ _ _ e => sub_left_injective (R.injective e)
    · intro y hy
      obtain ⟨x,rfl⟩ := R.surjective y
      exact ⟨x+d,(sh x).mpr hy,by rw [add_sub_cancel_right]⟩
    · intro x _
      rw [b_rotate,quarter_phase,neg_one_mul,←b_cov l q X (x-d) d,sub_add_cancel]
  change (∑ y ∈ (tile 1).points Y, b l q Y y) = _
  rw [←sum_filter_add_sum_filter_not _ (fun y : Plane => y 0 = 0),a,e]
  exact (neg_add _ _).symm




theorem quarter_mean {P : Measure Config} (s : Stationary P) (i : Integrable N P) (l q : ℝ) :
    (∫ X, h l q X ∂P.map (rotate (π/2))) = -(∫ X, h l q X ∂P) := by
  let d := grid 0 1
  have mp : MeasurePreserving (Config.shift d) P P := ⟨Config.measurable_shift' _,s.shift _⟩
  have it := side_int l q i
  have ih := i.mono' (meas_h l q).aestronglyMeasurable (ae_of_all _ (norm_h l q))
  have change (f : Config → ℂ) (m : Measurable f) :
      (∫ X, f (Config.shift d X) ∂P) = ∫ X, f X ∂P := by
    have a := integral_map (μ:=P) mp.measurable.aemeasurable m.aestronglyMeasurable
    rw [mp.map_eq] at a
    exact a.symm
  rw [integral_map (rotate_meas _).aemeasurable (meas_h _ _).aestronglyMeasurable]
  simp_rw [split_quarter]
  have x : Integrable (fun X => h l q (Config.shift d X)) P :=
    mp.integrable_comp_of_integrable ih
  have y : Integrable (fun X => side l q (Config.shift d X)) P :=
    mp.integrable_comp_of_integrable it
  have z : Integrable (fun X => h l q (Config.shift d X)-side l q (Config.shift d X)) P :=
    x.sub y
  rw [integral_neg,integral_add it z,integral_sub x y,
    change _ (meas_h _ _),change _ (side_meas _ _),add_sub_cancel]

theorem broken {P : Measure Config} (s : Stationary P) (i : Integrable N P)
    {l q : ℝ} (nonzero : (∫ X, h l q X ∂P) ≠ 0) :
    P.map (rotate (π/2)) ≠ P := by
  intro e
  have j := quarter_mean s i l q
  rw [e] at j
  apply nonzero
  have d := eq_neg_iff_add_eq_zero.mp j
  rw [←two_mul] at d
  exact (mul_eq_zero.mp d).resolve_left (by norm_num)

/-- The one-point clause forces a non-rotation-invariant witness
once the inverse temperature is strictly larger than C. -/
theorem OrderAt.breaks {p : Powers} {q β μ C c : ℝ}
    (a : OrderAt p q β μ C c) (hc : 0 < β) (hb : C < β) :
    ∃ P : Measure Config, LowStatement.GibbsState p.m p.n β μ P ∧
      Stationary P ∧ P.map (rotate (π/2)) ≠ P ∧
      1-C/β ≤ ‖∫ X, h (p.spacing μ) q X ∂P‖ / (∫ X, N X ∂P) := by
  obtain ⟨P,g,s,_,_,_,_,_,_,_,_,r⟩ := a
  let := g.prob
  refine ⟨P,g,s,broken s ((count_L2 (p:=p) g s hc).integrable (by norm_num))
    (l:=p.spacing μ) (q:=q) ?_,r⟩
  intro e
  rw [e,norm_zero,zero_div] at r
  linarith [(div_lt_one hc).mpr hb]

end SunHu

