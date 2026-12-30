import Order.LatticeWedge

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Wedge
open Concrete

def patchCost (P : Patch) (v : Lattice) := ∑ k : Fin 6, ‖P (v+eu k) - P v‖^2

def patchEnergy (P : Patch) (N : ℕ) := ∑ v ∈ ball N, patchCost P v

lemma patchCost_nn (P : Patch) (v : Lattice) : 0 ≤ patchCost P v :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma patchEnergy_nn (P : Patch) (N : ℕ) : 0 ≤ patchEnergy P N :=
  sum_nonneg fun _ _ => patchCost_nn _ _

lemma flow_patch (P : Patch) (X : Lattice → ℝ)
    (lip : ∀ v w, |X v - X w| ≤ ‖P v - P w‖)
    (x : Lattice) {d u : Lattice} (ok : gridOK d u) {n N : ℕ}
    (fit : hex x + n ≤ N) :
    ∑ w ∈ wedge n, stepCost (fun j i => X (gridL x d u j i)) w.1 w.2 ≤
      2*patchEnergy P N := by
  have edge (v z : Lattice) (hz : ∃ k, z = eu k) :
      (X (v+z) - X v)^2 ≤ patchCost P v := by
    obtain ⟨k,rfl⟩ := hz
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (lip _ _) 2).trans ?_
    exact single_le_sum (f := fun i => ‖P (v+eu i) - P v‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ k)
  let loc (w : ℕ × ℕ) := gridL x d u w.1 w.2
  have inj : Function.Injective loc := by
    have translate (w) : loc w = x + gridL 0 d u w.1 w.2 := by
      simp only [loc,gridL,zero_add,add_sub_assoc]
    intro v w eq
    rw [translate,translate] at eq
    exact ok.2.2 (add_left_cancel eq)
  have inside : (wedge n).image loc ⊆ ball N := by
    refine image_subset_iff.mpr ?_
    rintro ⟨j,i⟩ hw
    obtain ⟨hj,hi⟩ := wedge_mem.mp hw
    exact Rec.Fibre.in_ball.mpr ((gridL_inside ok x hi).trans (by omega))
  rw [patchEnergy,mul_sum]
  refine sum_le_sum_of_injOn loc inj.injOn inside ?_
    (fun _ _ _ => mul_nonneg (by norm_num) (patchCost_nn _ _))
  rintro ⟨j,i⟩ _
  have straight : gridL x d u (j+1) i = gridL x d u j i + d := by
    simp only [gridL,Nat.cast_succ,sub_smul,add_smul,one_smul]
    abel
  have diagonal : gridL x d u (j+1) (i+1) = gridL x d u j i + -u := by
    simp only [gridL,Nat.cast_succ,sub_smul,add_smul,one_smul]
    abel
  simp only [loc,stepCost,straight,diagonal,two_mul]
  exact add_le_add (edge _ _ ok.1) (edge _ _ ok.2.1)

lemma axis_patch (P : Patch) (X : Lattice → ℝ)
    (lip : ∀ v w, |X v - X w| ≤ ‖P v - P w‖)
    (x d : Lattice) (h : d = (1,0) ∨ d = (-1,0) ∨ d = (0,1) ∨ d = (0,-1))
    {n N : ℕ} (fit : hex x + 2*n ≤ N) :
    (X (x+n • d) - X x)^2 ≤ 8*(1+log (1+N))*patchEnergy P N := by
  by_cases zero : n = 0
  · rw [zero,zero_smul,add_zero,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    have hlog : 0 ≤ log (1+(N:ℝ)) := log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact mul_nonneg (by positivity) (patchEnergy_nn _ _)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr zero
  have unit : hex d = 1 := by rcases h with rfl|rfl|rfl|rfl <;> decide
  have reach (k : ℕ) : hex (x+k • d) ≤ hex x + k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,← add_assoc,Nat.add_succ]
      exact (Rec.Fibre.hex_add _ _).trans (Nat.add_le_add ih unit.le)
  obtain ⟨a,c,span,ac,ca⟩ := axis_choice d h
  let A (j i : ℕ) := X (gridL x a c j i)
  let B (j i : ℕ) := X (gridL (x+n • d) c a j i)
  have join (i : ℕ) : gridL x a c n i = gridL (x+n • d) c a n i := by
    simp only [gridL,span,sub_smul,smul_sub,natCast_zsmul]
    abel
  have equal : row A n = row B n := by simp only [row,A,B,join]
  have room : hex (x+n • d) + n ≤ N := by have := reach n; omega
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nn : 0 ≤ 1+log n := add_nonneg zero_le_one (log_nonneg np)
  have ea := (logarithmic A hn).trans (mul_le_mul_of_nonneg_left
    (flow_patch P X lip x ac (by omega : hex x + n ≤ N)) nn)
  have eb := (logarithmic B hn).trans (mul_le_mul_of_nonneg_left
    (flow_patch P X lip (x+n • d) ca room) nn)
  rw [equal,show A 0 0 = X x by simp [A,gridL]] at ea
  rw [show B 0 0 = X (x+n • d) by simp [B,gridL]] at eb
  have bound : (n:ℝ) ≤ 1+N := by exact_mod_cast (show n ≤ 1+N by omega)
  refine le_trans (b := 8*(1+log n)*patchEnergy P N) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (log_le_log (zero_lt_one.trans_le np) bound)) (by norm_num)) (patchEnergy_nn P N))
  linarith only [ea,eb,sq_nonneg (2*row B n - X x - X (x+n • d))]

end Orient.Vib.Wedge
