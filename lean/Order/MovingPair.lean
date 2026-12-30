import Order.PairBase
import Order.PairCurve
import Order.PairSimilarity

/-! At the point of differentiation divide the new offset by the
original offset in complex coordinates. The quotient acts on the
displacement by its inverse. This reduces each pair to two fixed
offset energies, uniformly in the inverse temperature. -/
noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete Rigid

def powerRay (a : Params) (s : ℝ) (g : ℝ → ℝ) (z q : Plane) (ξ : ℂ) (v : Plane) (t : ℝ) :=
  g ‖1+t • ξ‖ * pair a (s • z) (planeRay s ξ q v t)

lemma power_ray (w : Window) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {g : ℝ → ℝ} (sm : ContDiffOn ℝ 2 g (Set.Ioi 0)) :
    ∃ A > 0, ∀ᶠ a in table w, ∀ z : Plane, r ≤ ‖z‖ → ∀ (q : Plane) (ξ : ℂ) (v : Plane),
      let D := ‖v‖+‖ξ‖*‖q‖
      ∃ d e, Line (powerRay a s g z q ξ v) d e ∧
        |d| ≤ A/‖z‖^8*‖q‖*D ∧ |e| ≤ A/‖z‖^8*D^2 := by
  obtain ⟨K,hk,cost⟩ := pair_curve sm
  obtain ⟨B,hb,base⟩ := pair_base w (mul_pos hs hr)
  refine ⟨K*B*s^2/s^8,by positivity,?_⟩
  filter_upwards [base] with a bound
  intro z hz q ξ v D
  have len : ‖s • z‖ = s*‖z‖ := by rw [norm_smul,Real.norm_of_nonneg hs.le]
  obtain ⟨reg,val,force,hess⟩ := bound (s • z) (len.symm ▸ mul_le_mul_of_nonneg_left hz hs.le)
  obtain ⟨d,e,jet,first,second⟩ := cost (by positivity) reg val force hess s ξ q v
  have eq : K*(B/‖s • z‖^8)*s^2 = K*B*s^2/s^8/‖z‖^8 := by
    rw [len,mul_pow]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [eq] at first second
  exact ⟨d,e,jet,first,second⟩

theorem moving_pair (w : Window) {r : ℝ} (hr : 0 < r) :
    ∃ A > 0, ∀ᶠ a in table w, ∀ z : Plane, r ≤ ‖z‖ → ∀ q u v : Plane,
      let D := ‖v‖+‖u‖/‖z‖*‖q‖
      ∃ d e, Line (fun t : ℝ => pair a (z+t • u) (q+t • v)) d e ∧
        |d| ≤ A/‖z‖^8*‖q‖*D ∧ |e| ≤ A/‖z‖^8*D^2 := by
  obtain ⟨x,hx,y,hy,g,h,sg,sh,interp⟩ := pair_split w
  have pos {b : ℝ} (hb : b ∈ FinVol.interval w) : 0 < b :=
    lt_of_lt_of_le (Pinned.base_pos w) ((Pinned.base_le hb).trans
      (by linarith only [Pinned.base_pos w,Pinned.base_le hb]))
  obtain ⟨K,hK,X⟩ := power_ray w hr (pos hx) sg
  obtain ⟨L,hL,Y⟩ := power_ray w hr (pos hy) sh
  refine ⟨K+L,by positivity,?_⟩
  filter_upwards [X,Y,Pinned.half_margin w] with a f b hw
  intro z hz q u v D
  have nz := norm_pos_iff.mp (hr.trans_le hz)
  have ne : Z z ≠ 0 := by rwa [← norm_pos_iff,Z.norm_map,norm_pos_iff]
  let ξ := Z u / Z z
  obtain ⟨d,e,j,p,t⟩ := f z hz q ξ v
  obtain ⟨d',e',j',p',t'⟩ := b z hz q ξ v
  have eq : ‖ξ‖ = ‖u‖/‖z‖ := by rw [show ξ = Z u/Z z from rfl,norm_div,Z.norm_map,Z.norm_map]
  rw [eq] at p t p' t'
  refine ⟨_,_,(j.add j').congr ?_,?_,?_⟩
  · filter_upwards [(Line.affine z u 0).continuousAt.eventually_ne
        (by simpa using nz : z+(0:ℝ) • u ≠ 0)] with t ht
    have id : Z (z+t • u)/Z z = 1+t • ξ := by
      rw [map_add,map_smul,add_div,div_self ne,smul_div_assoc]
    have h := interp a hw.1 nz _ (q+t • v) ht
    dsimp only at h
    rw [id,map_add,map_smul] at h
    exact h
  · rw [add_div,add_mul,add_mul]
    exact (abs_add_le _ _).trans (add_le_add p p')
  rw [add_div,add_mul]
  exact (abs_add_le _ _).trans (add_le_add t t')

end Orient.Vib.Mod
