import Order.GraphLongList

noncomputable section
open LJ hiding phi
open Real Finset
open scoped Classical
namespace Orient.Vib.LatticeSymmetry
open Concrete

variable (s : LatticeSymmetry)

lemma shield_act (a : Params) (t l : ℝ) (X : Patch) :
    shield a (offsets t) (triPoint l) (s.act X) =
      shield a (offsets t) (triPoint l) X := by
  have perm : (insert 0 (offsets t)).image s.σ = insert 0 (offsets t) := by
    rw [image_insert,s.zero,s.offsets_image]
  unfold shield
  apply congrArg Real.sqrt
  conv_lhs => rw [← perm]
  rw [prod_image s.σ.injective.injOn]
  refine prod_congr rfl fun i _ => ?_
  rw [← image_erase s.σ.injective,prod_image s.σ.injective.injOn]
  refine prod_congr rfl fun j _ => ?_
  simp only [act,Equiv.symm_apply_apply,s.scaled,← map_sub,s.Q.norm_map]

theorem remainder_act {a : Params} {l L : ℝ} {U : Correction}
    (mar : Margin a l) (reg : Regular a.η L U) (k : ℕ) (X : Patch) (hz : X 0 = 0) :
    remainder a U l k (s.act X) = remainder a U l k X := by
  have gap : a.η < l := by linarith only [mar.eta,mar.gap]
  simp only [remainder,zero_smul,add_zero,s.static_covariant reg hz gap,s.shield_act]
  let V := offsets (listRadius a * 2^k)
  by_cases sep : Apart a.η (triPoint l + (√a.β)⁻¹ • X) (insert 0 V)
  · have zero : (triPoint l + (√a.β)⁻¹ • X) 0 = 0 := by simp [hz,triPoint_zero]
    rw [← s.perturb,s.phi_image reg zero sep k]
  have off : shield a V (triPoint l) X = 0 :=
    (shield_off mar V (x := (0:ℝ)) (q := fun _ : ℝ => X)
      (fun _ => continuousAt_const) sep).self_of_nhds
  rw [off,zero_mul,zero_mul]

end Orient.Vib.LatticeSymmetry
