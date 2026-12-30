import Order.MarkWeights

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def sixth (u v : Plane) := ((1+‖u-v‖)^6)⁻¹

lemma mark_pair (x y : Plane) :
    Vib.markWeight ![x,y] = sixth x y := by
  have h := Vib.tree_two ![x,y] (fun i => (i,none))
  rw [Vib.tree_marks] at h
  change Vib.markWeight ![x,y] = ((1+‖y-x‖)^6)⁻¹ at h
  rw [norm_sub_rev] at h
  exact h

private lemma sixth_symm (x y : Plane) : sixth x y = sixth y x := by
  unfold sixth
  rw [norm_sub_rev]

private lemma sixth_compare {x y z : Plane} (h : ‖x-y‖ ≤ 2*‖x-z‖) :
    sixth x z ≤ 64*sixth x y := by
  have step := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖x-y‖)
    (by linarith only [h] : 1+‖x-y‖ ≤ 2*(1+‖x-z‖)) 6
  rw [mul_pow,show (2:ℝ)^6 = 64 by norm_num,mul_comm (64:ℝ)] at step
  unfold sixth
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact step

private lemma sixth_triple (x y z : Plane) :
    27*(sixth x y*sixth x z + sixth x y*sixth y z + sixth x z*sixth y z) ≤
      2000*sixth x y*(sixth x z+sixth y z) := by
  have ha : 0 ≤ sixth x y := by unfold sixth; positivity
  have hb : 0 ≤ sixth x z := by unfold sixth; positivity
  have hc : 0 ≤ sixth y z := by unfold sixth; positivity
  have tri := norm_sub_le_norm_sub_add_norm_sub x z y
  rw [norm_sub_rev z y] at tri
  rcases le_total ‖y-z‖ ‖x-z‖ with h|h
  · have le : sixth x z ≤ 64*sixth x y := sixth_compare (by linarith only [tri,h])
    linarith only [mul_le_mul_of_nonneg_right le hc,mul_nonneg ha hb,mul_nonneg ha hc]
  have le : sixth y z ≤ 64*sixth x y := by
    rw [sixth_symm x y]
    apply sixth_compare
    rw [norm_sub_rev y x]
    linarith only [tri,h]
  linarith only [mul_le_mul_of_nonneg_left le hb,mul_nonneg ha hb,mul_nonneg ha hc]

theorem triple_weight (x y z : Plane) :
    let T := Vib.markWeight ![x,y,z]
    T ≤ 2000*sixth x y*(sixth x z+sixth y z) ∧
    T ≤ 2000*sixth x z*(sixth x y+sixth z y) := by
  intro T
  have shapes : ∀ f : Fin 3 → Fin 3, (∀ i, (i.val = 0 → f i = i) ∧ (f^[3] i).val = 0) →
      (f 1 = 0 ∧ f 2 = 0) ∨ (f 1 = 0 ∧ f 2 = 1) ∨ (f 1 = 2 ∧ f 2 = 0) := by decide
  let S := sixth x y*sixth x z + sixth x y*sixth y z + sixth x z*sixth y z
  have bound : T ≤ 27*S := by
    have ha : 0 ≤ sixth x y := by unfold sixth; positivity
    have hb : 0 ≤ sixth x z := by unfold sixth; positivity
    have hc : 0 ≤ sixth y z := by unfold sixth; positivity
    refine le_trans (b := ∑ _ : Fin 3 → Fin 3, S) ?_ (le_of_eq ?_)
    · unfold T Vib.markWeight
      refine sum_le_sum fun f _ => ?_
      split
      next good =>
        rw [Fin.prod_univ_three]
        change 1*sixth y (![x,y,z] (f 1))*sixth z (![x,y,z] (f 2)) ≤ S
        rw [one_mul]
        unfold S
        rcases shapes f good with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
        · change sixth y x*sixth z x ≤ _
          rw [sixth_symm y x,sixth_symm z x]
          exact (le_add_of_nonneg_right (mul_nonneg ha hc)).trans
            (le_add_of_nonneg_right (mul_nonneg hb hc))
        · change sixth y x*sixth z y ≤ _
          rw [sixth_symm y x,sixth_symm z y]
          exact (le_add_of_nonneg_left (mul_nonneg ha hb)).trans
            (le_add_of_nonneg_right (mul_nonneg hb hc))
        change sixth y z*sixth z x ≤ _
        rw [sixth_symm z x,mul_comm]
        exact le_add_of_nonneg_left (add_nonneg (mul_nonneg ha hb) (mul_nonneg ha hc))
      unfold S
      positivity
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin]
    norm_num
  refine ⟨bound.trans (sixth_triple x y z),bound.trans ?_⟩
  refine le_trans (le_of_eq ?_) (sixth_triple x z y)
  unfold S
  rw [sixth_symm z y]
  ring

end Orient.Swap.Str
