import Orient.Vib.Mod.Kernel

/-! A summable majorant for dropping long directed pairs independently
at each site. Its logarithmic weight also controls the tail uniformly
on tori of arbitrarily small period. -/
noncomputable section
open LJ Finset Orient.Concrete
namespace Orient.Vib.Mod

def majorant (v : Lattice) :=
  if 1 < ‖pt v‖ then lossCoeff ‖pt v‖ else 0

lemma majorant_nn (v : Lattice) : 0 ≤ majorant v := by
  unfold majorant
  split
  next h =>
    have e : 1 < ‖pt v‖^2 := one_lt_pow₀ h (by decide)
    have g : 2 ≤ OAI.SharpPlanar.hexNat v := by
      rw [pt,norm_triPoint_sq,one_pow,one_mul] at e
      exact_mod_cast (show 1 < (OAI.SharpPlanar.hexNat v:ℝ) from e)
    have a : 2 ≤ ‖pt v‖^2 := by
      rw [pt,norm_triPoint_sq,one_pow,one_mul]
      exact_mod_cast g
    have t := Real.log_le_log (by norm_num) a
    rw [Real.log_pow] at t
    push_cast at t
    exact div_nonneg (by linarith [Real.log_two_gt_d9]) (by positivity)
  exact le_rfl

private lemma majorant_sum {ι : Type} (A : Crystal ι) {s : ℝ} (hs : 1 ≤ s) :
    (∑ v ∈ offsets s, majorant v * A.grad v)/2 ≤ A.nearest := by
  let N := 2*⌈2*s⌉₊+1
  have hn : 3 ≤ N := by
    have a : 1 ≤ ⌈2*s⌉₊ := by exact_mod_cast (show (1:ℝ) ≤ ⌈2*s⌉₊ by
      linarith [Nat.le_ceil (2*s)])
    unfold N; omega
  let F := fun v => majorant v * A.grad v
  let K := shell (cut s F)
  have h : ∑ i ∈ Ico 2 N, K i ≤ (49/50)*A.nearest := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (tax_bound hn) (A.orbit_nn e))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    have u := (mem_Ico.mp hi).1
    have b := far_side u j
    have a : 1 < ‖pt (side i j)‖ := by nlinarith [norm_nonneg (pt (side i j))]
    rw [orbit_cut]
    split
    · simp only [F,orbit,majorant,norm_R,ite_eq_left a,← mul_add]
      rw [tax,mul_assoc]
      exact mul_le_mul_of_nonneg_left (A.path_bound i j (mem_range.mp hj))
        (le_trans (by positivity) (coeff_ge b))
    exact mul_nonneg (tax_nn u _) (A.orbit_nn _)
  have h₁ : K 1 = 0 := by
    rw [show K 1 = orbit (cut s F) e by
      simp only [K,shell,sum_range_one,show side 1 0 = e by decide],orbit_cut]
    simp [F,orbit,majorant]
  have h₀ : K 0 = 0 := by simp [K,shell]
  rw [sum_Ico_eq_sub _ (by omega : 2 ≤ N),sum_range_succ _ 1,sum_range_one,h₀,h₁] at h
  change (∑ v ∈ offsets s, F v)/2 ≤ _
  rw [sum_offsets s F (fun v => by simp [F,majorant,pt_neg,A.grad_neg])]
  change 2*(∑ i ∈ range N, K i)/2 ≤ _
  linarith [show 0 ≤ A.nearest from A.orbit_nn e]

theorem periodic_majorant {s : ℝ} (hs : 1 ≤ s) {M : ℕ} (hm : 0 < M) (u : Field M) :
    (∑ i, ∑ v ∈ offsets s, majorant v * ‖periodic u i v-u i‖^2)/2 ≤ edges u := by
  rw [sum_comm,edges_eq hm]
  simpa only [Crystal.grad,tsum_fintype,diff_eq,mul_sum] using majorant_sum (torus hm u) hs

theorem tail_cutoff {B δ : ℝ} (hB : 0 < B) (hd : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ v : Lattice, R < ‖pt v‖ →
      B / ‖pt v‖^8 ≤ δ * majorant v := by
  let t := (B/δ+3)/20
  have h : 1 ≤ Real.exp t := Real.one_le_exp (by unfold t; positivity)
  refine ⟨_,h,fun v hv => ?_⟩
  have a := Real.log_le_log (Real.exp_pos t) hv.le
  rw [Real.log_exp] at a
  rw [majorant,ite_eq_left (h.trans_lt hv),lossCoeff,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← div_le_iff₀' hd]
  unfold t at a
  linarith

end Orient.Vib.Mod
