import Order.AxisSum

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Cpl

variable {N d : ℕ} {D : Finset Lattice} {f : Lattice → Fin N}

lemma slot_norm (inj : Set.InjOn f ↑D) (A : Vec (N*2) →ₗᵢ[ℝ] Vec d)
    (F : Vec d →L[ℝ] ℝ) {B : ℝ} (hb : 0 ≤ B) (cost : ∀ w, (F w)^2 ≤ B*‖w‖^2) :
    normSq (fun i => F (A (coord D f i))) ≤ B := by
  let v := fun i => F (A (coord D f i))
  let w := ∑ i, v i • coord D f i
  have value : F (A w) = normSq v := by
    simp only [w,normSq,map_sum,map_smul,smul_eq_mul,v,pow_two]
  have eq : ‖A w‖^2 = normSq v := by rw [A.norm_map]; exact axis_inner inj _
  have h := cost (A w)
  rw [value,eq,pow_two] at h
  have nn : 0 ≤ normSq v := sum_nonneg fun _ _ => sq_nonneg _
  rcases nn.eq_or_lt with zero|pos
  · exact zero.symm.trans_le hb
  exact le_of_mul_le_mul_right h pos

end Orient.Vib.Block
