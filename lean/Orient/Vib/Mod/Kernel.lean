import Orient.Vib.Complete

/-! The summation of the pair perturbation over a full radial cut uses
the same paths and orbit decomposition as the zero-displacement estimate. -/
noncomputable section
open LJ Finset Orient.Concrete
namespace Orient.Vib.Mod

variable {ι : Type} (A : Crystal ι)

private def term (v : Lattice) := A.grad v / ‖pt v‖^8

private lemma orbit_term (s : ℝ) (v : Lattice) :
    orbit (cut s (term A)) v ≤ orbit A.grad v / ‖pt v‖^8 := by
  rw [orbit_cut]
  split
  · simp only [term,orbit,norm_R,add_div]
    exact le_rfl
  exact div_nonneg (A.orbit_nn _) (by positivity)

lemma kernel_sum {s : ℝ} (hs : 1 ≤ s) :
    (∑ v ∈ offsets s, A.grad v / ‖pt v‖^8)/2 ≤ 2*A.nearest := by
  let N := 2*⌈2*s⌉₊+1
  have hn : 2 ≤ N := by
    have a : 1 ≤ ⌈2*s⌉₊ := by exact_mod_cast (show (1:ℝ) ≤ ⌈2*s⌉₊ by
      linarith [Nat.le_ceil (2*s)])
    unfold N; omega
  let K := shell (cut s (term A))
  have h : ∑ i ∈ Ico 2 N, K i ≤ (49/50)*A.nearest := by
    have hn' : 3 ≤ N := by unfold N at *; omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (tax_bound hn') (A.orbit_nn e))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    have u := (mem_Ico.mp hi).1
    refine (orbit_term A s _).trans ?_
    rw [div_eq_inv_mul,← one_div,tax,mul_assoc]
    exact mul_le_mul (coeff_ge (far_side u j)) (A.path_bound i j (mem_range.mp hj))
      (A.orbit_nn _) (le_trans (by positivity) (coeff_ge (far_side u j)))
  have h₁ : K 1 ≤ A.nearest := by
    rw [show K 1 = orbit (cut s (term A)) e by
      simp only [K,shell,sum_range_one,show side 1 0 = e by decide]]
    simpa [Crystal.nearest] using orbit_term A s e
  have h₀ : K 0 = 0 := by simp [K,shell]
  rw [sum_Ico_eq_sub _ hn,sum_range_succ _ 1,sum_range_one,h₀] at h
  change (∑ v ∈ offsets s, term A v)/2 ≤ _
  rw [sum_offsets s (term A) (fun v => by simp [term,pt_neg,A.grad_neg])]
  change 2*(∑ i ∈ range N, K i)/2 ≤ _
  linarith [show 0 ≤ A.nearest from A.orbit_nn e]

def edges {M : ℕ} (u : Field M) := orbit (fun v => ∑ i, ‖periodic u i v-u i‖^2) e

lemma edges_eq {M : ℕ} (hm : 0 < M) (u : Field M) : edges u = (torus hm u).nearest := by
  simp only [edges,Crystal.nearest,orbit,Crystal.grad,tsum_fintype,diff_eq]

lemma edges_nn {M : ℕ} (u : Field M) : 0 ≤ edges u := by
  unfold edges orbit
  positivity

lemma periodic_kernel {s : ℝ} (hs : 1 ≤ s) {M : ℕ} (hm : 0 < M) (u : Field M) :
    (∑ i, ∑ v ∈ offsets s, ‖periodic u i v-u i‖^2 / ‖pt v‖^8)/2 ≤ 2*edges u := by
  rw [sum_comm,edges_eq hm]
  simpa only [Crystal.grad,tsum_fintype,diff_eq,sum_div] using kernel_sum (torus hm u) hs

end Orient.Vib.Mod
