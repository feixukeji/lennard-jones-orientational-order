import Orient.Swap.Str.Coordinates

/-! A logarithm squared is sufficient for the ideal rectangular means:
`(1 + log(R/h))²` grows at most linearly in the strip level. Estimate
each difference of means by the same full Dirichlet form. -/
noncomputable section
open Set LJ Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

variable {V U D : Finset Lattice} {I J : Finset ℤ} {R h n : ℕ} {p : Lattice}

lemma nested (a : Interval I) (b : Interval J) (dg : D ⊆ I ×ˢ J) (s : I ×ˢ J ⊆ V)
    (nz : D.Nonempty) {C : ℝ} (size : 2*((I.card:ℝ)^2+J.card^2) ≤ D.card*C^2)
    (z : Patch) :
    ‖mean D z-mean (I ×ˢ J) z‖^2 ≤ C^2*gradient V z := by
  let W := I ×ˢ J
  have d : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr nz)
  have t : 0 < (W.card:ℝ) := d.trans_le (Nat.cast_le.mpr (Finset.card_le_card dg))
  have u := le_of_mul_le_mul_left ((scatter W z).trans (path_sum a b z)) t
  have eq : mean D (fun i => z i-mean W z) = mean D z-mean W z := by
    rw [mean,Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,
      inv_smul_smul₀ d.ne']
    rfl
  apply le_of_mul_le_mul_left _ d
  rw [← eq,← mul_assoc]
  refine (mean_square _ _).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg dg (fun _ _ _ => sq_nonneg _)).trans (u.trans ?_)
  exact mul_le_mul size (gradient_mono s z) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)

def axisAt (i : ℤ) (n : ℕ) := Finset.Icc (i-n) (i+n)
def around (p : Lattice) (n : ℕ) := axisAt p.1 n ×ˢ axisAt p.2 n

lemma axis_interval (i n) : Interval (axisAt i n) := by
  intro x hx y hy z xz yz
  simp only [axisAt,Finset.mem_Icc] at hx hy ⊢
  omega

lemma around_iff {x : Lattice} : x ∈ around p n ↔ rad (x-p) ≤ n := by
  simp only [around,axisAt,Finset.mem_product,Finset.mem_Icc,rad,Prod.fst_sub,Prod.snd_sub]
  omega

lemma axis_count (i n) : (axisAt i n).card = 2*n+1 := by
  rw [axisAt,Int.card_Icc]
  omega

lemma around_count (p n) : (around p n).card = (2*n+1)^2 := by
  simp only [around,Finset.card_product,axis_count,pow_two]

lemma around_le (hp : rad p ≤ 50*R) (hn : n ≤ 8*R) : around p n ⊆ around 0 (60*R) := by
  intro v hv
  simp only [around_iff,sub_zero,rad,Prod.fst_sub,Prod.snd_sub] at hp hv ⊢
  omega

lemma mean_step (nz : D.Nonempty) (dg : D ⊆ around p n) (s : around p n ⊆ V)
    {C : ℝ} (c : 0 ≤ C) (size : 4*(2*(n:ℝ)+1)^2 ≤ D.card*C^2) (z : Patch) :
    ‖mean D z-mean (around p n) z‖ ≤ C*Real.sqrt (gradient V z) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ gradient V z from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply nested (axis_interval _ _) (axis_interval _ _) dg s nz
  simp only [axis_count,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith

lemma double_step (hp : rad p ≤ 50*R) (hn : n ≤ 4*R) (z : Patch) :
    ‖mean (around p n) z-mean (around p (2*n)) z‖ ≤
      4*Real.sqrt (gradient (around 0 (60*R)) z) := by
  have nz : (around p n).Nonempty := ⟨p,around_iff.mpr (by simp [rad])⟩
  apply mean_step nz (fun x hx => around_iff.mpr ((around_iff.mp hx).trans (by omega)))
    (around_le hp (by omega)) (by norm_num)
  rw [around_count]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma chain (hp : rad p ≤ 50*R) (hn : 2^n*h ≤ 8*R) (z : Patch) :
    ‖mean (around p h) z-mean (around p (2^n*h)) z‖ ≤
      4*n*Real.sqrt (gradient (around 0 (60*R)) z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hn ⊢
    have t : 2^n*h ≤ 4*R := by omega
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mean (around p (2^n*h)) z) _).trans
      ((add_le_add (ih (by omega)) (double_step hp t z)).trans_eq ?_)
    push_cast
    ring

def pins (R : ℕ) := (around 0 (60*R)).filter fun i => 20*R ≤ rad i ∧ rad i < 25*R

def control (R : ℕ) (z : Patch) := ‖mean (pins R) z‖^2 + gradient (around 0 (60*R)) z

lemma pins_count (R) : R^2 ≤ (pins R).card := by
  let B := Finset.Ico ((20:ℤ)*R) (21*R) ×ˢ Finset.Ico (0:ℤ) R
  have sub : B ⊆ pins R := by
    rintro ⟨x,y⟩ m
    simp only [B,Finset.mem_product,Finset.mem_Ico] at m
    change (x,y) ∈ pins R
    rw [pins,Finset.mem_filter,around_iff,sub_zero,rad]
    omega
  refine le_trans (le_of_eq ?_) (Finset.card_le_card sub)
  rw [show B = _ from rfl,Finset.card_product,Int.card_Ico,Int.card_Ico,pow_two]
  congr 1
  omega

lemma pinned (hr : 0 < R) (z : Patch) :
    ‖mean (around 0 (60*R)) z‖ ≤ 243 * Real.sqrt (control R z) := by
  have card : (R:ℝ)^2 ≤ (pins R).card := by exact_mod_cast pins_count R
  have nz := Finset.card_pos.mp ((pow_pos hr 2).trans_le (pins_count R))
  have big : (1:ℝ) ≤ R := by exact_mod_cast hr
  have h := mean_step (p := 0) (n := 60*R) nz (Finset.filter_subset ..) (Finset.Subset.refl _)
    (by norm_num : (0:ℝ) ≤ 242) (by
      push_cast
      nlinarith [pow_le_pow_left₀ (by positivity) (show 2*(60*(R:ℝ))+1 ≤ 121*R by linarith) 2]) z
  have g : 0 ≤ gradient (around 0 (60*R)) z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a : ‖mean (pins R) z‖ ≤ Real.sqrt (control R z) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right g)
  have b := Real.sqrt_le_sqrt (show gradient (around 0 (60*R)) z ≤ control R z from
    le_add_of_nonneg_left (sq_nonneg _))
  linarith only [a,b,h,norm_sub_norm_le (mean (around 0 (60*R)) z) (mean (pins R) z),
    norm_sub_rev (mean (around 0 (60*R)) z) (mean (pins R) z)]

theorem average_dual (hr : 0 < R) (hp : rad p ≤ 50*R) (hh : 0 < h)
    (sub : D ⊆ around p (2*h)) (card : h^2 ≤ D.card)
    (lo : R ≤ 2^n*h) (hi : 2^n*h ≤ 2*R) (z : Patch) :
    ‖mean D z‖^2 ≤ (495+4*(n:ℝ))^2*control R z := by
  have big : (1:ℝ) ≤ h := by exact_mod_cast hh
  have b : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hR : h ≤ 2*R := (Nat.le_mul_of_pos_left _ (by positivity)).trans hi
  have nz := Finset.card_pos.mp ((pow_pos hh 2).trans_le card)
  have start := mean_step nz sub (around_le hp (by omega)) (by norm_num : (0:ℝ) ≤ 10)
    (by
      have y : (h:ℝ)^2 ≤ D.card := by exact_mod_cast card
      push_cast
      nlinarith [pow_le_pow_left₀ (by positivity) (show 2*(2*(h:ℝ))+1 ≤ 5*h by linarith) 2]) z
  let m := 2^n*(2*h)
  have ml : R ≤ m := by unfold m; rw [mul_left_comm]; omega
  have mu : m ≤ 4*R := by unfold m; rw [mul_left_comm]; omega
  have step := chain (n := n) (h := 2*h) hp (by change m ≤ _; omega) z
  have endpt := mean_step (p := 0) (n := 60*R) (D := around p m)
    ⟨p,around_iff.mpr (by simp [rad])⟩ (around_le hp (by omega)) (Finset.Subset.refl _)
    (by norm_num : (0:ℝ) ≤ 242) (by
      rw [around_count]
      push_cast
      have k : (R:ℝ) ≤ 2*m+1 := by exact_mod_cast (show R ≤ 2*m+1 by omega)
      nlinarith [pow_le_pow_left₀ (by positivity) k 2,
        pow_le_pow_left₀ (by positivity) (show 2*(60*(R:ℝ))+1 ≤ 121*R by linarith) 2]) z
  have g : 0 ≤ gradient (around 0 (60*R)) z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have k := Real.sqrt_le_sqrt (show gradient (around 0 (60*R)) z ≤ control R z from
    le_add_of_nonneg_left (sq_nonneg _))
  have est : ‖mean D z‖ ≤ (495+4*(n:ℝ))*Real.sqrt (control R z) := by
    linarith only [start,step,endpt,k,mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) n),
      pinned hr z,norm_sub_norm_le (mean D z) (mean (around p (2*h)) z),
      norm_sub_norm_le (mean (around p (2*h)) z) (mean (around p m) z),
      norm_sub_norm_le (mean (around p m) z) (mean (around 0 (60*R)) z)]
  exact (pow_le_pow_left₀ (norm_nonneg _) est 2).trans_eq
    (by rw [mul_pow,Real.sq_sqrt (show 0 ≤ control R z from add_nonneg (sq_nonneg _) g)])

end Orient.Swap.Str
