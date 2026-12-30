import Order.RootLine
import Order.AverageCoeffs
import Order.InsertEntries
import Order.MarkedChanges
import Order.SumMarks

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib
open Concrete Orient.Vib.Mod

private lemma direction_sum {V : Finset Lattice} {F : Lattice → Fin 2 → ℝ}
    (C : ℝ) (w : Lattice → ℝ) (h : ∀ j ∈ V, ∀ d, |F j d| ≤ C*w j) :
    |∑ j ∈ V, ∑ d, F j d| ≤ 2*C*∑ j ∈ V, w j := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [Fin.sum_univ_two, two_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h j hj 0) (h j hj 1))

private lemma change_G {δ M : ℝ} {U : Correction} {V S : Finset Lattice} {z v : Patch}
    {i : Lattice} (hm : 0 ≤ M) (speed : ∀ j ∈ V, ∀ d, |v j d| ≤ M)
    (bound : ∀ j ∈ V, ∀ d, |delta (rootFirst U z j d) i S| ≤ δ*(4*W₂ z i j)) :
    |delta (rootG U V z v) i S| ≤ 8*M*(δ * ∑ j ∈ V, W₂ z i j) := by
  have eq : delta (rootG U V z v) i S =
      ∑ j ∈ V, ∑ d, v j d * delta (rootFirst U z j d) i S := by
    simp only [change_at, rootG, mul_sub, sum_sub_distrib]
  rw [eq]
  refine (direction_sum (4*M*δ) (W₂ z i) ?_).trans_eq (by ring)
  intro j hj d
  rw [abs_mul]
  exact (mul_le_mul (speed j hj d) (bound j hj d) (abs_nonneg _) hm).trans_eq (by ring)

private lemma change_H {δ M : ℝ} {U : Correction} {V S : Finset Lattice} {z v : Patch}
    {i : Lattice} (hm : 0 ≤ M) (speed : ∀ j ∈ V, ∀ d, |v j d| ≤ M)
    (bound : ∀ j ∈ V, ∀ k ∈ V, ∀ d b,
      |delta (rootSecond U z j d k b) i S| ≤ δ*(27*W₃ z i j k)) :
    |delta (rootH U V z v) i S| ≤ 108*M^2*(δ * ∑ j ∈ V, ∑ k ∈ V, W₃ z i j k) := by
  have eq : delta (rootH U V z v) i S =
      ∑ j ∈ V, ∑ d, ∑ k ∈ V, ∑ b, v j d * v k b * delta (rootSecond U z j d k b) i S := by
    simp only [change_at, rootH, mul_sub, sum_sub_distrib]
  rw [eq]
  refine (direction_sum (2*(27*M^2*δ)) (fun j => ∑ k ∈ V, W₃ z i j k) ?_).trans_eq (by ring)
  intro j hj d
  refine direction_sum (27*M^2*δ) (W₃ z i j) ?_
  intro k hk b
  have s : |v j d * v k b| ≤ M^2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (speed j hj d) (speed k hk b) (abs_nonneg _) hm
  rw [abs_mul]
  exact (mul_le_mul s (bound j hj k hk d b) (abs_nonneg _) (sq_nonneg M)).trans_eq (by ring)

theorem root_charges {η δ M : ℝ} {U : Correction} {V : Finset Lattice} {z v : Patch}
    (h : PlaneNorm η U δ) (hd : 0 ≤ δ) (hm : 0 ≤ M) (hz : z 0 = 0) (hV : 0 ∉ V)
    (sep : Apart η z (insert 0 V)) (speed : ∀ i ∈ V, ‖v i‖ ≤ M) :
    Charges V M (rootDiff U z) (rootG U V z v) (rootH U V z v)
      (fun i => δ*treeCharge V z i) := by
  intro i hi
  have ni : i ≠ 0 := ne_of_mem_of_not_mem hi hV
  have apart {T : Finset Lattice} (sub : T ⊆ V) : Apart η z (insert 0 T) :=
    fun j hj k hk => sep j (insert_subset_insert 0 sub hj) k (insert_subset_insert 0 sub hk)
  have coord (j) (hj : j ∈ V) (d : Fin 2) : |v j d| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (speed j hj)
  have n₁ : 0 ≤ W₁ z i := anchored_nn _
  have n₂ : 0 ≤ ∑ j ∈ V, W₂ z i j := sum_nonneg fun _ _ => anchored_nn _
  have n₃ : 0 ≤ ∑ j ∈ V, ∑ k ∈ V, W₃ z i j k :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => anchored_nn _
  have w₁ : W₁ z i ≤ treeCharge V z i := by
    rw [treeCharge, sum_add_distrib]
    exact le_add_of_nonneg_right (add_nonneg n₂ n₃)
  have w₂ : (∑ j ∈ V, W₂ z i j) ≤ treeCharge V z i := by
    rw [treeCharge, sum_add_distrib]
    exact (le_add_of_nonneg_right n₃).trans (le_add_of_nonneg_left n₁)
  have w₃ : (∑ j ∈ V, ∑ k ∈ V, W₃ z i j k) ≤ treeCharge V z i := by
    rw [treeCharge, sum_add_distrib]
    exact (le_add_of_nonneg_left n₂).trans (le_add_of_nonneg_left n₁)
  refine ⟨mul_nonneg hd (n₁.trans w₁), ?_, fun j => δ*W₂ z i j, ?_, ?_⟩
  · intro S hs
    have sub := hs.trans (erase_subset _ _)
    have zero := notMem_mono sub hV
    have mi := notMem_mono hs (notMem_erase i V)
    have sep' := apart (insert_subset hi sub)
    refine ⟨(insert_one h hz zero ni mi sep').trans (mul_le_mul_of_nonneg_left w₁ hd), ?_, ?_⟩
    · refine (change_G hm coord ?_).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w₂ hd) (by positivity))
      exact fun j hj => first_change h hd hz zero ni mi sep' (ne_of_mem_of_not_mem hj hV)
    · refine (change_H hm coord ?_).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w₃ hd) (by positivity))
      exact fun j hj k hk => second_change h hd hz zero ni mi sep'
        (ne_of_mem_of_not_mem hj hV) (ne_of_mem_of_not_mem hk hV)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (erase_subset i V)
      (fun _ _ _ => anchored_nn _)).trans w₂) hd
  · intro j hj S hs
    obtain ⟨ne,mj⟩ := mem_erase.mp hj
    have sub := hs.trans (erase_subset _ _)
    have sv := sub.trans (erase_subset _ _)
    exact insert_two h hz (notMem_mono sv hV) ni (ne_of_mem_of_not_mem mj hV) ne.symm
      (notMem_mono sub (notMem_erase _ _)) (notMem_mono hs (notMem_erase _ _))
      (apart (insert_subset hi (insert_subset mj sv)))

end Orient.Vib
