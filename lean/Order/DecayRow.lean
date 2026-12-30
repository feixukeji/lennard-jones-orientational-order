import Order.KernelMoment
import Order.MiddleIndex

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def latticeMoment := ∑' v : Lattice, (1+‖Vib.pt v‖)^3*decayKernel v

theorem moment_row (S : Finset Lattice) (x : Lattice) :
    (∑ y ∈ S, (1+‖Vib.pt (y-x)‖)^3*decayKernel (y-x)) ≤ latticeMoment := by
  have inj : Set.InjOn (fun y => y-x) ↑S := fun _ _ _ _ e => sub_left_inj.mp e
  rw [← sum_image inj (f := fun v => (1+‖Vib.pt v‖)^3*decayKernel v)]
  exact kernel_moment.sum_le_tsum _ (fun _ _ => by unfold decayKernel; positivity)

theorem edge_row {M : ℕ} (hm : 0 < M) {S : Finset Lattice}
    (sub : S ⊆ Concrete.square M) (x : Patch) :
    (∑ i ∈ S, ∑ j ∈ S, decayKernel (j-i)*‖x j-x i‖^2) ≤
      4*latticeMoment*Vib.Mod.edges (Run.periodField M x) := by
  let u := Run.periodField M x
  let A := Vib.torus hm u
  let idx (i : Lattice) := A.tr i (rootSite hm)
  have inj : Set.InjOn idx ↑S := by
    intro i hi j hj e
    have a := sub hi
    have b := sub hj
    simp only [Concrete.square, mem_product, mem_Ico] at a b
    exact Vib.Mod.local_inj hm (rootSite hm) (by omega) (by omega) (by omega) (by omega) e
  have read (i) (hi : i ∈ S) : A.u (idx i) = x i := by
    have m := sub hi
    rw [← labels_square] at m
    obtain ⟨k, _, rfl⟩ := mem_image.mp m
    exact (Vib.FinVol.reindex hm u (rootSite hm) (siteLabel k)).symm.trans
      (congrFun (read_period hm u) k)
  have step (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      A.diff (j-i) (idx i) = x j-x i := by
    rw [Vib.Crystal.diff, ← read i hi, ← read j hj]
    simp only [idx, ← A.shift, add_sub_cancel]
  let V := (S ×ˢ S).image fun ij => ij.2-ij.1
  have nn (v) : 0 ≤ decayKernel v := by unfold decayKernel; positivity
  have row (i) (hi : i ∈ S) :
      (∑ j ∈ S, decayKernel (j-i)*‖x j-x i‖^2) ≤
        ∑ v ∈ V, decayKernel v * ‖A.diff v (idx i)‖^2 := by
    have inside : S.image (fun j => j-i) ⊆ V := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨(i,j), mem_product.mpr ⟨hi,hj⟩, rfl⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg inside
      (fun v _ _ => mul_nonneg (nn v) (sq_nonneg _)))
    rw [sum_image (fun _ _ _ _ e => sub_left_inj.mp e)]
    exact le_of_eq (sum_congr rfl fun j hj => by rw [step i hi j hj])
  have grad (v) : (∑ i ∈ S, ‖A.diff v (idx i)‖^2) ≤ A.grad v := by
    rw [← sum_image inj (f := fun k => ‖A.diff v k‖^2), Vib.Crystal.grad, tsum_fintype]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have mass : (∑ v ∈ V, (1+‖Vib.pt v‖)^3*decayKernel v) ≤ latticeMoment :=
    kernel_moment.sum_le_tsum V (fun v _ => mul_nonneg (by positivity) (nn v))
  have pos : 0 ≤ A.nearest := A.orbit_nn Vib.e
  refine (sum_le_sum row).trans ?_
  rw [sum_comm, Vib.Mod.edges_eq hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left mass (by norm_num : (0:ℝ) ≤ 4)) pos)
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((grad v).trans (crystal_step A v)) (nn v)).trans ?_
  have power : (1+‖Vib.pt v‖)^2 ≤ (1+‖Vib.pt v‖)^3 :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by decide)
  linarith only [mul_le_mul_of_nonneg_right power (mul_nonneg (nn v) pos)]

end Orient.Swap.Str
