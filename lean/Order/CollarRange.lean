import Orient.Swap.Local

/-! Within the protected collar every exterior particle has a retained
label. A closest old vertex can be improved by rounding a single step
towards the particle in the fitted lattice. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Swap.Source
open Concrete

variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel} {B : Cloud}
  {F : Patch} {v w : Lattice} {y : Plane} (h : Source a j l p ν B F)

private lemma short_step {m : ℝ} {x : Plane} (hm : 0 < m) (hx : m < ‖x‖) (θ : ℝ) :
    ∃ u : Lattice, hex u ≤ 3 ∧ ‖x-rotP θ (triPoint m u)‖ ≤ ‖x‖-m/3 := by
  let t := m / ‖x‖
  have b := hm.trans hx
  have tp : 0 < t := div_pos hm b
  have ts : t < 1 := (div_lt_one b).mpr hx
  have te : t*‖x‖ = m := div_mul_cancel₀ _ b.ne'
  obtain ⟨u,hu⟩ := near_basis hm θ (t • x)
  refine ⟨u,?_,?_⟩
  · have k := (abs_le.mp ((abs_norm_sub_norm_le ..).trans hu)).1
    rw [norm_smul,Real.norm_of_nonneg tp.le,te,LinearIsometryEquiv.norm_map] at k
    by_contra! large
    have cnt : (4:ℝ) ≤ hex u := by exact_mod_cast (show 4 ≤ hex u by omega)
    linarith only [k,hex_lower hm u,mul_le_mul_of_nonneg_left cnt hm.le,hm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (t • x) _).trans ?_
  rw [show x-t • x = (1-t) • x by rw [sub_smul,one_smul],norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr ts.le),sub_mul,one_mul,te]
  linarith only [hu]

include h

private lemma nearest (low : 4*a.R j ≤ rad v) (high : 8*rad v ≤ 41*a.R j)
    (best : ∀ w ∈ patch (a.R j) true, ‖y-F v‖ ≤ ‖y-F w‖) : ‖y-F v‖ ≤ l j := by
  by_contra! far
  have lp := h.size.pos
  let T := fitted a j l p ν
  let θ := angle (a.R j) p ν
  obtain ⟨u,hu,step⟩ := short_step lp far θ
  let D := fun i => F (v+i)-T (v+i)
  have bound (b) (hb : hex b ≤ 3) : 2*a.R j ≤ rad (v+b) ∧ rad (v+b) ≤ 6*a.R j := by
    have small : rad b ≤ 3 := (le_max_left _ _).trans hb
    have big := h.size.big
    simp only [rad,Prod.fst_add,Prod.snd_add] at low high small ⊢
    omega
  have lip := path_lip (D := D) (by positivity : 0 ≤ l j/4000) hu (fun b hb i _ => by
    obtain ⟨le,ge⟩ := bound b hb
    unfold D
    rw [← add_assoc]
    exact (h.old_edge le ge i).trans
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right lp.le h.size.τ.τ.2) (by norm_num)))
  have eq : T (v+u)-T v = rotP θ (triPoint (l j) u) := by
    simp only [T,θ,fitted,motion,triPoint_add,map_add,add_sub_add_left_eq_sub,add_sub_cancel_left]
  unfold D at lip
  rw [add_zero,sub_sub_sub_comm,eq] at lip
  have tri := norm_sub_le (y-F v - rotP θ (triPoint (l j) u))
    (F (v+u)-F v - rotP θ (triPoint (l j) u))
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at tri
  obtain ⟨d,e⟩ := bound u hu
  have cmp := best (v+u) (in_patch (by omega) (by omega))
  have cnt : (hex u:ℝ) ≤ 3 := by exact_mod_cast hu
  linarith only [tri,cmp,lip,step,mul_le_mul_of_nonneg_right cnt lp.le,lp]

omit h in
private lemma radius_bounds {R : ℕ} (r : rad w = 5*R) (b : 8*hex (v-w) ≤ R) :
    39*R ≤ 8*rad v ∧ 8*rad v ≤ 41*R := by
  have d : 8*rad (v-w) ≤ R := (Nat.mul_le_mul_left 8 (le_max_left _ _)).trans b
  simp only [rad,Prod.fst_sub,Prod.snd_sub] at d r ⊢
  omega

set_option maxHeartbeats 450000 in
lemma collar_label (hw : w ∈ Concrete.boundary (5*a.R j))
    (mem : y ∈ support p (ν.2.1 ∪ B))
    (near : ‖y-F w‖ ≤ l j*a.R j/40) :
    ∃ v, 4*a.R j ≤ rad v ∧ 4*rad v ≤ 21*a.R j ∧ F v = y := by
  have big := h.size.big
  have rw₀ := boundary_iff.mp hw
  have mw : w ∈ patch (a.R j) true := in_patch (by omega) (by omega)
  obtain ⟨v,hv,best⟩ := Finset.exists_min_image (patch (a.R j) true) (fun u => ‖y-F u‖) ⟨w,mw⟩
  have lp := h.size.pos
  have drift : 8*hex (v-w) ≤ a.R j := by
    have lower := hex_lower lp (v-w)
    rw [← motion_dist (a.R j) (l j) p ν] at lower
    let T := fitted a j l p ν
    have lim := norm_sub_le_norm_sub_add_norm_sub (T v) (F v) (T w)
    have lim' := norm_sub_le_norm_sub_add_norm_sub (F v) (F w) (T w)
    have lim'' := norm_sub_le_norm_sub_add_norm_sub (F v) y (F w)
    rw [norm_sub_rev (T v) (F v)] at lim
    rw [norm_sub_rev (F v) y] at lim''
    have le : (8:ℝ)*hex (v-w) ≤ a.R j := by
      apply le_of_mul_le_mul_left _ lp
      change _ ≤ ‖T v-T w‖ at lower
      linarith only [best w mw,lim,lim',lim'',near,h.close hv,h.close mw,h.tiny,lower,h.root]
    exact_mod_cast le
  obtain ⟨low,high⟩ := radius_bounds rw₀ drift
  by_cases eq : y = F v
  · exact ⟨v,by omega,by omega,eq.symm⟩
  obtain ⟨i,e⟩ := star_exhaust lp (h.old_star hv) mem eq
    ((h.nearest (by omega) high best).trans (by linarith))
  have := spoke_rad v i
  exact ⟨v+eu i,by omega,by omega,e⟩

end Orient.Swap.Source
