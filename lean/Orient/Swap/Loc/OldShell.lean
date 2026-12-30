import Orient.Swap.Loc.DiscInside

/-! A lift near an unchanged site is itself labelled. Round to the
nearest triangular site, then use the old star at that site. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

lemma near_basis {l : ℝ} (hl : 0 < l) (θ : ℝ) (z : Plane) :
    ∃ u : Lattice, ‖z-rotP θ (triPoint l u)‖ ≤ 2/3*l := by
  let r := aLJ/l
  have hp : 0 < r := div_pos aLJ_pos hl
  obtain ⟨u,h⟩ := exists_near_lattice (r • (rotP θ).symm z)
  have eq : ev u = r • triPoint l u := by
    have e : aLJ = r*l := (div_mul_cancel₀ _ hl.ne').symm
    change triPoint aLJ u = _
    rw [e]
    ext i
    fin_cases i <;> simp [triPoint] <;> ring
  refine ⟨u,le_of_mul_le_mul_left ?_ hp⟩
  rw [eq,← smul_sub,norm_smul,Real.norm_of_nonneg hp.le,← (rotP θ).norm_map,
    map_sub,LinearIsometryEquiv.apply_symm_apply] at h
  exact h.trans_eq (by unfold r; field_simp)

namespace Source
variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel} {B : Cloud}
  {F Y : Patch} {v : Lattice} (h : Source a j l p ν B F)
include h

lemma old_star {w : Lattice} (hw : w ∈ patch (a.R j) true) :
    Concrete.star (support p (ν.2.1 ∪ B)) (l j) (a.τ/2) a.τ 1.3 (F w)
      (fun k => F (w+eu k)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul h.on')) w hw

set_option maxHeartbeats 700000 in
lemma old_shell (lo : 4*a.R j ≤ rad v) (hi : rad v ≤ 5*a.R j+a.R j/2)
    {z : Plane} (mem : z ∈ support p (ν.2.1 ∪ B)) (near : ‖z-F v‖ ≤ 1.5*l j) :
    ∃ w, 3*a.R j ≤ rad w ∧ rad w ≤ 6*a.R j ∧ F w = z := by
  let T := fitted a j l p ν
  let θ := angle (a.R j) p ν
  let D := fun u => F (v+u) - T (v+u)
  have hl := h.size.pos
  have r := h.size.big
  obtain ⟨u,hu⟩ := near_basis hl θ (z-F v)
  have size : hex u ≤ 3 := by
    by_contra! k
    have g : (4:ℝ) ≤ hex u := by exact_mod_cast (show 4 ≤ hex u by omega)
    have t := (abs_le.mp ((abs_norm_sub_norm_le ..).trans hu)).1
    rw [LinearIsometryEquiv.norm_map] at t
    linarith [hex_lower hl u,mul_le_mul_of_nonneg_left g hl.le]
  have bounds (w) (hw : hex w ≤ 3) :
      3*a.R j+1 ≤ rad (v+w) ∧ rad (v+w)+1 ≤ 6*a.R j := by
    have g : rad w ≤ 3 := (le_max_left _ _).trans hw
    clear * - lo hi g r
    simp only [rad,Prod.fst_add,Prod.snd_add] at lo hi g ⊢
    omega
  have lip := path_lip (D := D) (by positivity : 0 ≤ l j/4000) size (fun w hw i _ => by
    have g := bounds _ hw
    unfold D
    rw [← add_assoc]
    exact (h.old_edge (v := v+w) (by omega) (by omega) i).trans
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hl.le h.size.τ.τ.2) (by norm_num)))
  have eq : T (v+u)-T v = rotP θ (triPoint (l j) u) := by
    simp only [T,θ,fitted,motion,triPoint_add,map_add,add_sub_add_left_eq_sub,add_sub_cancel_left]
  unfold D at lip
  rw [add_zero,sub_sub_sub_comm,eq] at lip
  have dist : ‖z-F (v+u)‖ ≤ 1.3*l j := by
    have g := norm_sub_le (z-F v - rotP θ (triPoint (l j) u))
      (F (v+u)-F v - rotP θ (triPoint (l j) u))
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at g
    have cnt : (hex u:ℝ) ≤ 3 := by exact_mod_cast size
    linarith [mul_le_mul_of_nonneg_right cnt hl.le]
  have b := bounds u size
  by_cases e : z = F (v+u)
  · exact ⟨_,by omega,by omega,e.symm⟩
  obtain ⟨i,f⟩ := star_exhaust hl (h.old_star (in_patch (v := v+u) (by omega) (by omega)))
    mem e dist
  have t := spoke_rad (v+u) i
  exact ⟨v+u+eu i,by omega,by omega,f⟩

lemma exterior_label (pert : Perturbed a j l p ν F Y) (hv : v ∈ patch (a.R j) false)
    {x : Plane × Bits} (hx : x ∈ ν.2.1) {d : Lattice} (near : ‖x.1+p.shift d-Y v‖ < 1.4*l j) :
    ∃ w, 5*a.R j ≤ rad w ∧ rad w ≤ 6*a.R j ∧ Y w = x.1+p.shift d := by
  have lo : 4*a.R j ≤ rad v := le_of_not_gt fun e =>
    near.not_ge (h.interior_far pert e.le hx d)
  have hi := refill_patch.mp hv
  have lp := h.size.pos
  have k := pert.2 v
  rw [fillPatch,taper_one h.rp lo,one_smul,show ∀ x y : Plane, x+(y-x) = y by intros; abel] at k
  have d₀ := (h.good.2.2.2.2.1 _ hx).1
  have mem : x.1+p.shift d ∈ support p (ν.2.1 ∪ B) := mem_iUnion₂.mpr
    ⟨_,⟨⟨x,Finset.mem_union_left _ hx,rfl⟩,d₀⟩,d,add_comm _ _⟩
  obtain ⟨w,low,high,eq⟩ := h.old_shell lo hi mem (by
    linarith [norm_sub_le_norm_sub_add_norm_sub (x.1+p.shift d) (Y v) (F v),h.err_small])
  have r := h.size.big
  have le : 5*a.R j ≤ rad w := by
    by_contra! bad
    have wm : w ∈ patch (a.R j) true := in_patch (by omega) (by omega)
    obtain ⟨y,hy,e,mem',_⟩ := h.good.2.2.2.2.2.2.1 _ (in_extended wm)
    have z : y ≠ x := fun ey => Finset.disjoint_left.mp h.good.2.1 hx (ey ▸ mem'.mpr bad)
    have g := lift_sep h.good.1 hy (Finset.mem_union_left _ hx) z (-(liftIndex p y.1 ν.1)) d
    rw [shift_neg,← sub_eq_add_neg] at g
    change a.η < ‖liftAt p ν.1 y.1 - (x.1+p.shift d)‖ at g
    rw [e,eq,sub_self,norm_zero] at g
    exact h.η.not_ge g.le
  exact ⟨w,le,high,(pert.1 w le).trans eq⟩

end Source
end Orient.Swap
