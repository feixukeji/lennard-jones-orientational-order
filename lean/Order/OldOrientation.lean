import Order.GridBoundary
import Orient.Swap.Str.Core

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

private lemma old_side_cross {n : ℕ} (hn : 0 < n) (l : ℝ) (s : Fin 4)
    {i : ℤ} (hi : i ∈ Swap.axis n) :
    let v := Swap.side n s i
    Local.cross (triPoint l v) (triPoint l (Concrete.next v-v)) = √3/2*l^2*n := by
  dsimp only
  rw [Swap.side_next hn s hi]
  fin_cases s <;> simp [Swap.side,Local.cross,triPoint] <;> ring

private lemma old_step_length {l : ℝ} (hl : 0 < l) (v : Lattice) :
    ‖triPoint l (Concrete.next v-v)‖ = l := by
  apply (pow_left_inj₀ (norm_nonneg _) hl.le two_ne_zero).mp
  rw [norm_triPoint_sq,hexNat_cast]
  unfold Concrete.next
  dsimp only
  split_ifs <;> simp

private lemma perturbed_cross {x y u v : Plane} {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hx : ‖x‖ ≤ 2*r) (hy : ‖y‖ = l) (area : Local.cross x y = √3/2*l*r)
    (dx : ‖u-x‖ ≤ r/100) (dy : ‖v-y‖ ≤ l/100) : 0 < Local.cross u v := by
  have hu : ‖u‖ ≤ 3*r := by linarith only [norm_le_norm_sub_add u x,dx,hx,hr]
  have change := Rigid.cross_change x y u v
  rw [area,hy,dist_comm x u,dist_comm y v,dist_eq_norm,dist_eq_norm] at change
  have root : 1 ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
  linarith only [change,mul_le_mul_of_nonneg_right dx hl.le,
    mul_le_mul hu dy (norm_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right root (mul_pos hl hr).le,mul_pos hl hr]

theorem old_orientation {n : ℕ} {l θ : ℝ} {W : Patch} {c : Plane}
    (hn : 0 < n) (hl : 0 < l)
    (pos : ∀ v ∈ Concrete.boundary n, ‖W v-c-rotP θ (triPoint l v)‖ ≤ l*n/100)
    (step : ∀ v ∈ Concrete.boundary n,
      ‖W (Concrete.next v)-W v-rotP θ (triPoint l (Concrete.next v-v))‖ ≤ l/100) :
    0 < ∑ v ∈ Concrete.boundary n, Local.cross (W v) (W (Concrete.next v)) := by
  have center (v : Lattice) :
      Local.cross (W v-c) (W (Concrete.next v)-W v) =
        Local.cross (W v) (W (Concrete.next v)) -
          (Local.cross c (W (Concrete.next v)) - Local.cross c (W v)) := by
    simp only [Local.cross,PiLp.sub_apply]
    ring
  have total : (∑ v ∈ Concrete.boundary n, Local.cross (W v-c) (W (Concrete.next v)-W v)) =
      ∑ v ∈ Concrete.boundary n, Local.cross (W v) (W (Concrete.next v)) := by
    simp_rw [center]
    rw [sum_sub_distrib,Swap.boundary_sum hn (fun v => Local.cross c (W v)),sub_zero]
  have axis : (Swap.axis n).Nonempty := ⟨0,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  rw [← total,Swap.sum_sides hn]
  refine sum_pos (fun s _ => sum_pos (fun i hi => ?_) axis) univ_nonempty
  let v := Swap.side n s i
  have hv : v ∈ Concrete.boundary n := Swap.side_mem hn s hi
  refine perturbed_cross hl (by positivity : 0 < l*(n:ℝ)) ?_ ?_ ?_ (pos v hv) (step v hv)
  · rw [LinearIsometryEquiv.norm_map]
    have size := (Swap.Str.tri_bounds hl v).2
    rw [Swap.boundary_iff.mp hv] at size
    linarith only [size,show 0 < l*(n:ℝ) by positivity]
  · rw [LinearIsometryEquiv.norm_map,old_step_length hl]
  rw [Rigid.rot_cross]
  exact (old_side_cross hn l s hi).trans (by ring)

end Orient.Rec
