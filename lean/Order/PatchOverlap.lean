import Order.OffsetFibre

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Wedge

def localGap (X : Patch) (x : Lattice) (N : ℕ) :=
  patchFactor N * patchEnergy (fun v => X (x+v)) (3*N)

lemma localGap_nn (X : Patch) (x : Lattice) (N : ℕ) : 0 ≤ localGap X x N := by
  exact mul_nonneg (patchFactor_pos N).le (patchEnergy_nn ..)

lemma localGap_bound (X : Patch) (x : Lattice) {v : Lattice} {N : ℕ} (hv : hex v ≤ N) :
    ‖X (x+v) - X x‖^2 ≤ localGap X x N := by
  simpa only [localGap,patchFactor,add_zero] using patch_log (fun u => X (x+u)) hv

lemma localGap_total (X : Patch) {k N : ℕ} (short : N ≤ 16^k) :
    (∑ w ∈ Block.square (16^k), localGap X (inset k+w) N) ≤
      40000*(1+(N:ℝ))^3 * Swap.Str.gradient (Block.square (Block.patchSize (wideSide k))) X := by
  let S := Block.square (16^k)
  let D := Block.square (Block.patchSize (wideSide k))
  let P (w : Lattice) : Patch := fun v => X (inset k+w+v)
  have room : 3*N+1 ≤ 4*16^k := by
    have : 1 ≤ (16:ℕ)^k := one_le_pow₀ (by decide)
    omega
  have step (v) (hv : v ∈ ball (3*N)) (j : Fin 6) :
      (∑ w ∈ S, ‖P w (v+eu j)-P w v‖^2) ≤ Swap.Str.gradient D X := by
    let f (w : Lattice) := (inset k+w+v,j)
    have inj : Function.Injective f := by
      intro u w eq
      exact add_left_cancel (add_right_cancel (Prod.mk.inj eq).1)
    have sub : S.image f ⊆ Swap.Str.edges D := by
      refine image_subset_iff.mpr fun w hw => ?_
      have start := (Rec.Fibre.in_ball.mp hv).trans ((Nat.le_succ _).trans room)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨wide_mem hw start,mem_univ _⟩,?_⟩
      change inset k+w+v+eu j ∈ D
      rw [add_assoc]
      exact wide_mem hw ((Rec.Fibre.in_ball.mp (Rec.Fibre.step_mem hv j)).trans room)
    unfold Swap.Str.gradient
    refine sum_le_sum_of_injOn f inj.injOn sub ?_ (fun _ _ _ => sq_nonneg _)
    intro w _
    simp only [P,f,add_assoc,le_refl]
  have factor : patchFactor N ≤ 96*(1+(N:ℝ)) := by
    unfold patchFactor
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+3*(N:ℝ))]
  have count : ((ball (3*N)).card:ℝ) ≤ (6*(1+(N:ℝ)))^2 := by
    refine (ball_card _).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    push_cast
    linarith
  have nn : 0 ≤ Swap.Str.gradient D X := sum_nonneg fun _ _ => sq_nonneg _
  unfold localGap
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (patch_sum P step) (patchFactor_pos N).le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ nn
  have prod := mul_le_mul factor count (Nat.cast_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right prod (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  linarith only [show 0 ≤ (1+(N:ℝ))^3 by positivity]

end Orient.Vib.Pinned.Net
