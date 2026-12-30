import SunHu.PairSplit

/-! Exact paired log-cost formula for the original, unthinned gas. -/
open LJ LJ.Local LJ.LowStatement Finset Real MeasureTheory Filter
open scoped Classical
noncomputable section
namespace SunHu.Cutoff
variable {r : ℝ} {n : ℕ} {v : Plane} {W : Window} (p : Powers)

theorem outside (hr : 0 < r) (hn : 0 < n) (big : Metric.closedBall 0 (radius r n) ⊆ W.carrier)
    {x : Plane} (hx : x ∉ W.carrier) :
    cut r n x = 0 ∧ jac r n v x = 0 := by
  have b : radius r n ≤ ‖x‖ := le_of_not_ge fun a => hx (big (mem_closedBall_zero_iff.mpr a))
  exact ⟨outer hr hn b,by simp [jac,slope,b.not_gt]⟩

theorem cost_field (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n)
    (big : Metric.closedBall 0 (radius r n) ⊆ W.carrier) (X : Config) :
    energy p W (deform hr hn v X) =
      1/2*(∑ x ∈ W.points X, ∑ y ∈ W.points X,
        p.potential ‖move r n v x-move r n v y‖) +
      ∑ x ∈ W.points X, field p (X.out W.carrier) (move r n v x) := by
  have inj := (bijective hr hn s).1
  have a : W.points (deform hr hn v X) = (W.points X).image (move r n v) := by
    ext y
    obtain ⟨x,rfl⟩ := (bijective hr hn s).2 y
    rw [Window.mem_points,stays hr hn s big]
    have g := inj.mem_set_image (a:=x) (s:=X.1)
    change move r n v x ∈ move r n v '' X.1 ∧ _ ↔ _
    rw [g,mem_image]
    simp [inj.eq_iff]
  have c : (deform hr hn v X).out W.carrier = X.out W.carrier := by
    apply Config.ext'
    ext x
    by_cases e : x ∈ W.carrier
    · simp [Config.out,e]
    · have g := inj.mem_set_image (a:=x) (s:=X.1)
      rw [outside_fixed hr hn v big e] at g
      exact and_congr_left' g
  rw [energy,a,c]
  simp_rw [sum_image inj.injOn]

theorem delta_eq (r : ℝ) (n : ℕ) (v x y : Plane) :
    deltaV p r n v x y =
      p.potential ‖move r n v x-move r n v y‖ +
      p.potential ‖move r n (-v) x-move r n (-v) y‖ - 2*p.potential ‖x-y‖ := by
  have h (u) : move r n u x - move r n u y = x-y + (cut r n x-cut r n y) • u := by
    rw [sub_smul];unfold move;abel
  rw [h,h,smul_neg,←sub_eq_add_neg]
  rfl

theorem paired_energy (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n)
    (big : Metric.closedBall 0 (radius r n) ⊆ W.carrier)
    {X : Config} (h : Decays p X)
    (sm : Summable (fun z : X.1 × X.1 => deltaV p r n v z.1.val z.2.val)) :
    energy p W (deform hr hn v X) + energy p W (deform hr hn (-v) X) -
      2 * energy p W X = pairSum p r n v X / 2 := by
  have sym (x y) : deltaV p r n v x y = deltaV p r n v y x := by
    simp only [delta_eq,norm_sub_rev (move r n v x),norm_sub_rev (move r n (-v) x),
      norm_sub_rev x y]
  have z (x) (hx : x ∉ W.carrier) (y) (hy : y ∉ W.carrier) : deltaV p r n v x y = 0 := by
    rw [deltaV,(outside (v:=v) hr hn big hx).1,(outside (v:=v) hr hn big hy).1,
      sub_self,zero_smul,second,add_zero,sub_zero]
    ring
  let Y := X.out W.carrier
  have out := Decays.out X W h
  have g (x : Plane) :
      (∑' y : Y.1, deltaV p r n v x y.val) =
        field p Y (move r n v x)+field p Y (move r n (-v) x)-2*field p Y x := by
    have a (y : Y.1) : deltaV p r n v x y.val =
        p.potential ‖move r n v x-y.val‖ + p.potential ‖move r n (-v) x-y.val‖ -
        2*p.potential ‖x-y.val‖ := by
      rw [delta_eq,outside_fixed hr hn _ big y.2.2,outside_fixed hr hn _ big y.2.2]
    have t (x) := Decays.vsum Y out x
    rw [tsum_congr a, (Summable.add (t (move r n v x)) (t (move r n (-v) x))).tsum_sub
      ((t x).mul_left 2), (t _).tsum_add (t _),tsum_mul_left]
    rfl
  rw [pairSum,ordered X W sym z sm,cost_field p hr hn s big,
    cost_field p hr hn (v:=-v) (by simpa using s) big,energy]
  rw [sum_congr (s₁:=W.points X) rfl (fun x _ => g x)]
  simp only [Y,delta_eq,sum_sub_distrib,sum_add_distrib,←mul_sum]
  ring




theorem joint_cost (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n) (β : ℝ)
    (big : Metric.closedBall 0 (radius r n) ⊆ W.carrier)
    {X : Config} (h : Decays p X)
    (sm : Summable (fun z : X.1 × X.1 => deltaV p r n v z.1.val z.2.val)) :
    shiftCost p W β hr hn (-v) X + shiftCost p W β hr hn v X =
      jacSum r n v X - β/2*pairSum p r n v X := by
  have e (x : Plane) : slope r n (-v) x = -slope r n v x := by
    unfold slope
    split <;> simp [inner_neg_right,neg_div]
  have j := (supported X W (f:=jac r n v) (fun _ hx => (outside hr hn big hx).2)).tsum_eq
  have b := paired_energy p hr hn s big h sm
  unfold shiftCost jacSum
  rw [j]
  simp only [e,←sub_eq_add_neg,jac,sum_add_distrib]
  linarith [congrArg (fun x => β*x) b]

theorem container {R : ℝ} (h : 0 < R) :
    ∃ (W : Window) (z : Plane) (s : ℝ), 0 < s ∧ W.carrier = Local.square z s ∧
      Metric.closedBall (0:Plane) R ⊆ W.carrier := by
  let z : Plane := !₂[-R,-R]
  let s := 2*R+1
  have a (i : Fin 2) : z i = -R := by fin_cases i <;> simp [z]
  have k : Local.square z s ⊆ Metric.closedBall (0:Plane) (2*s+‖z‖) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact (norm_le_norm_sub_add x z).trans (add_le_add_left
      (mem_closedBall_iff_norm.mp (square_subset_ball z s hx)) _)
  refine ⟨⟨_,measurableSet_square z s,_,k⟩,z,s,by unfold s; positivity,rfl,?_⟩
  intro x hx i
  have t := abs_le.mp ((show |x i| ≤ ‖x‖ by
    simpa using PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.mp hx))
  change z i ≤ x i ∧ x i < z i + s
  rw [a]
  exact ⟨t.1,by unfold s; linarith⟩

variable {p} {β μ : ℝ} {P : Measure Config}

theorem change_formula (g : GibbsState p.m p.n β μ P) 
    (decays : ∀ᵐ X ∂P, Decays p X) (hi : Weighted P p) : ChangeFormula P p β := by
  intro r hr v
  obtain ⟨_,_,test⟩ := hi
  obtain ⟨_,_,pair⟩ := total_pair p v
  filter_upwards [small hr ((2:ℝ) • v),eventually_gt_atTop (0:ℕ)] with n s hn
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos zero_lt_two] at s
  have m : 2*‖v‖ ≤ r*den n := by linarith [norm_nonneg v]
  obtain ⟨_,_,_,_,h,_,_⟩ := test r n
  obtain ⟨W,u,L,b,w,big⟩ := container (rp hr n)
  refine ⟨hn,_,_,ratio_dlr (p:=p) (v:=-v) g hr hn (by simpa using m) big b w,
    ratio_dlr (p:=p) g hr hn m big b w,?_⟩
  filter_upwards [h,decays] with X e d
  rw [Real.log_exp,Real.log_exp]
  exact joint_cost p hr hn m β big d (pair _ _ hr hn (by linarith) X _ e.2).1

theorem tail_stationarity (g : GibbsState p.m p.n β μ P) (hb : 0 < β)
    (hi : Intensity P p β) : TailStationary P := by
  let := g.prob
  exact (estimate hb (hi.weighted hb) (change_formula g (Intensity_decay hi) (hi.weighted hb))).work.stationary

end SunHu.Cutoff

