import Order.ChartPairs

/-! Orbit summation for inversion symmetry restricted to the cutoff. -/
noncomputable section
open LJ Finset Real
namespace Orient.Vib.Pinned
open Concrete

lemma covered_hex {s : ℝ} {N : ℕ} (size : 2*⌈2*s⌉₊ ≤ N) {v : Lattice}
    (hv : ‖pt v‖ ≤ s) : hex v ≤ N := by
  refine le_trans ?_ size
  have e : (hex v:ℝ) ≤ 2*⌈2*s⌉₊ := by
    linarith [route_length v,Nat.le_ceil (2*s),norm_nonneg (pt v)]
  exact_mod_cast e

lemma local_sum {s : ℝ} {N : ℕ} (size : 2*⌈2*s⌉₊ ≤ N)
    (F : Lattice → ℝ) (even : ∀ v, hex v ≤ N → F (-v) = F v) :
    (∑ v ∈ offsets s, F v)/2 = ∑ h ∈ range (2*⌈2*s⌉₊+1), shell (cut s F) h := by
  have e (v) : cut s F (-v) = cut s F v := by
    simp only [cut,pt_neg,norm_neg]
    split
    next h => exact even _ (covered_hex size h)
    rfl
  have f : cut s (cut s F) = cut s F := by
    funext v
    unfold cut
    split <;> rfl
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm,← f,← sum_offsets s _ e]
  exact sum_congr rfl fun v hv => by rw [cut,ite_eq_left ((offsets_iff _ _).mp hv).2]

end Orient.Vib.Pinned
