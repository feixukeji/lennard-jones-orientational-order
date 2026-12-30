import Order.MotionGap
import Order.ForwardDisc
import Order.ShortWalk

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

private lemma centre_index_dist (z : Plane) : ‖triPoint 1 (Code.centreIndex z)-z‖ ≤ 2 := by
  let u := z 0 - z 1 / √3
  let w := 2*z 1 / √3
  have e : z 0 = u+w/2 := by unfold u w; ring
  have f : z 1 = √3/2*w := by unfold w; field_simp
  have a : |⌊u⌋+(⌊w⌋:ℝ)/2-z 0| ≤ 3/2 := by
    rw [abs_le]
    constructor <;> linarith only [e,Int.floor_le u,Int.floor_le w,
      Int.lt_floor_add_one u,Int.lt_floor_add_one w]
  have b : |√3/2*⌊w⌋-z 1| ≤ 1 := by
    have h : √3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    rw [abs_le]
    constructor <;> nlinarith only [f,h,Int.floor_le w,Int.lt_floor_add_one w,Real.sqrt_nonneg 3]
  have i := pow_le_pow_left₀ (abs_nonneg _) a 2
  have k := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at i k
  change ‖triPoint 1 (⌊u⌋,⌊w⌋)-z‖ ≤ 2
  apply le_of_sq_le_sq _ (by norm_num)
  simp [norm_sq_coord,triPoint]
  linarith only [i,k]

theorem chart_round {R : ℕ} {l : ℝ} {t c : Plane} (hl : 0 < l) (hr : 1000 ≤ R)
    (lo : 1.5*(R*l) ≤ ‖t-c‖) (hi : ‖t-c‖ ≤ 2.5*(R*l)) (θ : ℝ) :
    ∃ v : Lattice, shell (2*R/3) (13*R/2) v ∧
      ‖t-rotP θ (triPoint l v)-c‖ ≤ 2*l := by
  let z := l⁻¹ • (rotP θ).symm (t-c)
  let v := Code.centreIndex z
  have back : rotP θ (l • z) = t-c := by
    rw [show l • z = (rotP θ).symm (t-c) from smul_inv_smul₀ hl.ne' _,
      LinearIsometryEquiv.apply_symm_apply]
  have close : ‖rotP θ (triPoint l v)-(t-c)‖ ≤ 2*l := by
    rw [triPoint_smul,← back,← map_sub,LinearIsometryEquiv.norm_map,← smul_sub,
      norm_smul,Real.norm_of_nonneg hl.le]
    exact (mul_le_mul_of_nonneg_left (centre_index_dist z) hl.le).trans_eq (mul_comm ..)
  have gap := abs_le.mp ((abs_norm_sub_norm_le _ _).trans close)
  simp only [LinearIsometryEquiv.norm_map] at gap
  have scale := mul_le_mul_of_nonneg_right (show (1000:ℝ) ≤ R by exact_mod_cast hr) hl.le
  have lower : 2*R ≤ 3*rad v := by
    suffices 2*(R:ℝ) ≤ 3*(rad v:ℝ) by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hl
    linarith only [hl,lo,scale,gap.1,(Swap.Str.tri_bounds hl v).2]
  have upper : 2*rad v ≤ 13*R := by
    suffices 2*(rad v:ℝ) ≤ 13*(R:ℝ) by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hl
    linarith only [hl,hi,scale,gap.2,(Swap.Str.tri_bounds hl v).1]
  refine ⟨v,⟨by omega,by omega⟩,?_⟩
  rw [sub_right_comm,norm_sub_rev]
  exact close

private lemma reindex_residual (P : Patch) (v : Lattice) (θ l : ℝ) :
    (fun x => ((fun y => P (y-v))-idealMotion 0 θ l) (v+x)) =
      (fun x => (P-idealMotion 0 θ l) x - rotP θ (triPoint l v)) := by
  funext x
  simp only [Pi.sub_apply,idealMotion,zero_add,add_sub_cancel_left,triPoint_add,map_add]
  abel

lemma rigid_reindex (P : Patch) (v : Lattice) (n : ℕ) (θ l : ℝ) :
    rigidAt (fun x => P (x-v)) v n θ l =
      idealMotion (rigidAt P 0 n θ l 0 - rotP θ (triPoint l v)) θ l := by
  have ne : (Concrete.box n).Nonempty := ⟨0,by simp [Concrete.box]⟩
  unfold rigidAt
  rw [mean_grid_add,reindex_residual,mean_minus _ _ ne,mean_grid_add]
  simp only [zero_add,idealMotion,triPoint_zero,map_zero,add_zero]

lemma energy_reindex (P : Patch) (v : Lattice) (n : ℕ) (θ l : ℝ) :
    gridEnergy ((fun x => P (x-v))-idealMotion 0 θ l) v n =
      gridEnergy (P-idealMotion 0 θ l) 0 n := by
  unfold gridEnergy
  rw [reindex_residual]
  simp only [Vib.Mod.localEdges,Vib.edge,zero_add,sub_sub_sub_cancel_right]

end Orient.Rec
