import Orient.Evo.Low.Tests

/-! The finite walls alone imply a uniform bound on the edge errors.
The average of a periodic first difference is zero on every parallel line. -/
noncomputable section
open LJ LJ.Local
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {M : ℕ} [NeZero M] {a : Params} {U : Correction} {l : ℝ}
  {u : Field M} {K : ℕ} {e f : Lattice}

def G (u : Field M) (e f : Lattice) (k : ℕ) (x : Lattice) :=
  (grad (patchAt u x e f) (2^k) 0).1

lemma shift_grad (X : Patch) (v : Lattice) (s : ℕ) :
    grad X s v = grad (fun w => X (v+w)) s 0 := by
  simp only [grad,Concrete.cell,zero_add,add_assoc]

lemma parent (b : 0 < a.b) (β : 0 < a.β) (h : convexEnergy a U K l M u ≠ ⊤)
    (axes : Axes e f) (x : Lattice) {k : ℕ} (hk : k ≤ K) :
    ‖G u e f k x - G u e f (k+1) x‖ ≤ tol (a.b * Real.sqrt a.β) k ∧
    ‖G u e f k (x+(2^k:ℕ) • e) - G u e f (k+1) x‖ ≤ tol (a.b * Real.sqrt a.β) k := by
  constructor
  · simpa only [G,show ((0,0):Lattice) = 0 from rfl,smul_zero,pow_succ'] using
      child_bound b β h axes x hk (d := (0,0)) (by simp)
  let y := x+(2^k:ℕ) • e
  let v := -((2^k:ℕ):ℤ) • ((1,0):Lattice)
  have eq : (fun w => patchAt u y e f (v+w)) = patchAt u x e f := by
    funext w
    have v₁ : v.1 = -((2^k:ℕ):ℤ) := by
      change -((2^k:ℕ):ℤ) • (1:ℤ) = _
      rw [smul_eq_mul,mul_one]
    have v₂ : v.2 = 0 := by
      change -((2^k:ℕ):ℤ) • (0:ℤ) = _
      rw [smul_zero]
    simp only [patchAt,y,Prod.fst_add,Prod.snd_add,v₁,v₂,zero_add,add_smul,neg_smul,natCast_zsmul]
    congr 2
    abel
  have d := child_bound b β h axes y hk (d := (1,0)) (by simp)
  dsimp only at d
  rw [shift_grad _ v,eq,← pow_succ'] at d
  exact d

def along (u : Field M) (e f x : Lattice) (k n : ℕ) :=
  G u e f k (x+(n*2^k:ℕ) • e)

lemma along_family (b : 0 < a.b) (β : 0 < a.β) (h : convexEnergy a U K l M u ≠ ⊤)
    (axes : Axes e f) (x : Lattice) :
    Family (along u e f x) (a.b * Real.sqrt a.β) K := by
  intro k hk n
  have p := parent b β h axes (x+(n/2*2^(k+1):ℕ) • e) hk
  have t : n = n/2*2 ∨ n = n/2*2+1 := by omega
  unfold along
  rcases t with hn|hn
  · rw [show n*2^k = n/2*2^(k+1) by rw [pow_succ',← mul_assoc]; exact congrArg (· * 2^k) hn]
    exact p.1
  · rw [show n*2^k = n/2*2^(k+1) + 2^k by
          rw [pow_succ',← mul_assoc,← Nat.succ_mul]; exact congrArg (· * 2^k) hn,
        add_smul,← add_assoc]
    exact p.2

lemma along_adj (b : 0 < a.b) (β : 0 < a.β) (h : convexEnergy a U K l M u ≠ ⊤)
    (axes : Axes e f) (x : Lattice) (n : ℕ) :
    ‖along u e f x K (n+1) - along u e f x K n‖ ≤ 2 * tol (a.b * Real.sqrt a.β) K := by
  have p := parent b β h axes (x+(n*2^K:ℕ) • e) le_rfl
  unfold along
  rw [Nat.succ_mul,add_smul,← add_assoc,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (G u e f (K+1) _) _).trans
    (add_le_add p.2 ((norm_sub_rev _ _).le.trans p.1))

lemma cell_eq (u : Field M) (e f x : Lattice) :
    G u e f 0 x = (2:ℝ)⁻¹ •
      ((u (red M (x+e)) - u (red M x)) + (u (red M (x+f+e)) - u (red M (x+f)))) := by
  simp [G,grad,Concrete.cell,columns,patchAt,add_assoc,add_comm e f]

lemma line_sum (u : Field M) (e f x : Lattice) :
    ∑ n ∈ Finset.range M, along u e f x 0 n = 0 := by
  have z (v : Lattice) :
      ∑ n ∈ Finset.range M, (u (red M (v+n • e+e)) - u (red M (v+n • e))) = 0 := by
    simpa only [add_smul,one_smul,← add_assoc,red_add,red_mul,zero_smul,
      show red M 0 = 0 by apply Prod.ext <;> simp [red],add_zero,sub_self] using
      Finset.sum_range_sub (fun n => u (red M (v+n • e))) M
  simp only [along,pow_zero,mul_one,cell_eq,← Finset.smul_sum,Finset.sum_add_distrib,
    add_right_comm x _ f,z,add_zero,smul_zero]

lemma edge (b : 0 < a.b) (β : 0 < a.β) (h : convexEnergy a U K l M u ≠ ⊤)
    (s : (M:ℝ)/2^K ≤ 400 * Real.sqrt (2^K)) (axes : Axes e f)
    (adj : Axes e (e-f)) (x : Lattice) :
    ‖u (red M (x+e)) - u (red M x)‖ ≤ 810 * (a.b * Real.sqrt a.β) := by
  let B := a.b * Real.sqrt a.β
  have b' : 0 < B := by unfold B; positivity
  have w : ‖along u e f x 0 0‖ ≤ 808 * B := by
    apply zero_mean (NeZero.pos M) (line_sum u e f x)
    intro n hn
    refine (line_osc (along_family b β h axes x) b'.le (along_adj b β h axes x) 0 K
      (Nat.zero_add _) n).trans ?_
    have d : (n:ℝ)/2^K ≤ 400 * Real.sqrt (2^K) :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn.le) (by positivity)).trans s
    have q : 2*((n:ℝ)/2^K)*tol B K ≤ 800*B := by
      unfold tol
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right d b'.le]
    rw [show tol B 0 = B by simp [tol]]
    linarith
  simp only [along,zero_mul,zero_smul,add_zero,cell_eq,norm_smul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2⁻¹)] at w
  have d := face_bound b β h adj x
  let A := u (red M (x+e)) - u (red M x)
  let C := u (red M (x+f+e)) - u (red M (x+f))
  have t := norm_sub_le (A+C) (C-A)
  rw [show A+C-(C-A) = A+A by abel,← two_smul ℝ,norm_smul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at t
  change ‖A‖ ≤ 810 * B
  change (2:ℝ)⁻¹ * ‖A+C‖ ≤ 808 * B at w
  change ‖C-A‖ ≤ B at d
  linarith

end Orient.Evo.Low
