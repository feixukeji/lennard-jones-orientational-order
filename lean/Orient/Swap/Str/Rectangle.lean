import Orient.Swap.Str.Gradient

/-! Discrete rectangle estimates, using just horizontal and vertical
nearest-neighbour edges. These work for either choice of corner ownership. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

def Interval (I : Finset ℤ) :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ k : ℤ, i ≤ k → k ≤ j → k ∈ I

def line (I : Finset ℤ) (u : ℤ → Plane) :=
  ∑ i ∈ I.filter (fun i => i+1 ∈ I), ‖u (i+1)-u i‖^2

variable {I J : Finset ℤ} {i j : ℤ} {V : Finset Lattice}

private lemma telescope (u : ℤ → Plane) (h : i ≤ j) :
    ∑ k ∈ Finset.Ico i j, (u (k+1)-u k) = u j-u i := by
  induction j,h using Int.leInduction with
  | base => simp
  | succ j hj ih =>
    have add : Finset.Ico i (j+1) = insert j (Finset.Ico i j) := by
      ext k
      simp only [Finset.mem_Ico,Finset.mem_insert]
      omega
    rw [add,Finset.sum_insert (by simp),ih]
    abel

lemma sq_sum {ι : Type} (s : Finset ι) (f : ι → Plane) :
    ‖∑ i ∈ s, f i‖^2 ≤ s.card * ∑ i ∈ s, ‖f i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => 1) (fun i => ‖f i‖)

lemma along (h : Interval I) (hi : i ∈ I) (hj : j ∈ I) (u : ℤ → Plane) :
    ‖u j-u i‖^2 ≤ I.card * line I u := by
  wlog le : i ≤ j generalizing i j
  · rw [norm_sub_rev]; exact this hj hi (le_of_not_ge le)
  have sub : Finset.Ico i j ⊆ I.filter (fun k => k+1 ∈ I) := by
    intro k hk
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_filter.mpr ⟨h i hi j hj _ a b.le,h i hi j hj _ (by omega) (by omega)⟩
  rw [← telescope u le]
  refine (sq_sum _ _).trans (mul_le_mul (Nat.cast_le.mpr (Finset.card_le_card
    (sub.trans (Finset.filter_subset ..)))) ?_ (by positivity) (by positivity))
  exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _

lemma rows_le (I J : Finset ℤ) (z : Patch) :
    ∑ j ∈ J, line I (fun i => z (i,j)) ≤ gradient (I ×ˢ J) z := by
  simp only [line,← Finset.sum_product_right']
  unfold gradient
  refine Finset.sum_le_sum_of_injOn (fun v => (v,0)) (fun _ _ _ _ e => congrArg Prod.fst e)
    ?_ (by rintro ⟨i,j⟩ _; simp [eu]) (fun _ _ _ => sq_nonneg _)
  intro e he
  obtain ⟨⟨i,j⟩,h,rfl⟩ := Finset.mem_image.mp he
  simp only [Finset.mem_product,Finset.mem_filter] at h
  simp [edges,eu,h]

lemma cols_le (I J : Finset ℤ) (z : Patch) :
    ∑ i ∈ I, line J (fun j => z (i,j)) ≤ gradient (I ×ˢ J) z := by
  simp only [line,← Finset.sum_product']
  unfold gradient
  refine Finset.sum_le_sum_of_injOn (fun v => (v,1)) (fun _ _ _ _ e => congrArg Prod.fst e)
    ?_ (by rintro ⟨i,j⟩ _; simp [eu]) (fun _ _ _ => sq_nonneg _)
  intro e he
  obtain ⟨⟨i,j⟩,h,rfl⟩ := Finset.mem_image.mp he
  simp only [Finset.mem_product,Finset.mem_filter] at h
  simp [edges,eu,h]

lemma tri_sq (x y z : Plane) : ‖x-z‖^2 ≤ 2*‖x-y‖^2 + 2*‖y-z‖^2 := by
  nlinarith [norm_sub_le_norm_sub_add_norm_sub x y z,norm_nonneg (x-z),
    sq_nonneg (‖x-y‖-‖y-z‖)]

def mass₂ (V : Finset Lattice) (z : Patch) := ∑ v ∈ V, ‖z v‖^2

lemma mean_square (V : Finset Lattice) (z : Patch) :
    V.card*‖mean V z‖^2 ≤ mass₂ V z := by
  rcases V.eq_empty_or_nonempty with h|h
  · simp [h,mass₂]
  have p : 0 < (V.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h)
  rw [mean,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow]
  have e := sq_sum V z
  unfold mass₂
  field_simp
  exact e

lemma scatter (V : Finset Lattice) (z : Patch) :
    V.card * (∑ x ∈ V, ‖z x-mean V z‖^2) ≤ ∑ x ∈ V, ∑ y ∈ V, ‖z x-z y‖^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have c : (V.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,hx⟩)).ne'
  have m : mean V (fun y => z x-z y) = z x-mean V z := by
    rw [mean,Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub,inv_smul_smul₀ c]
    rfl
  rw [← m]
  exact mean_square _ _

lemma path_sum (a : Interval I) (b : Interval J) (z : Patch) :
    let D := I ×ˢ J
    ∑ x ∈ D, ∑ y ∈ D, ‖z x-z y‖^2 ≤
      (D.card:ℝ) * (2*((I.card:ℝ)^2+J.card^2)*gradient D z) := by
  intro D
  let r (x : Lattice) := 2*I.card*line I (fun i => z (i,x.2))
  let s (y : Lattice) := 2*J.card*line J (fun j => z (y.1,j))
  have e (x) (hx : x ∈ D) (y) (hy : y ∈ D) : ‖z x-z y‖^2 ≤ r x + s y := by
    obtain ⟨xi,xj⟩ := Finset.mem_product.mp hx
    obtain ⟨yi,yj⟩ := Finset.mem_product.mp hy
    have f := along a yi xi (fun i => z (i,x.2))
    have g := along b yj xj (fun j => z (y.1,j))
    unfold r s
    exact (tri_sq _ (z (y.1,x.2)) _).trans (by
      rw [mul_assoc,mul_assoc (2:ℝ) (J.card:ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left f (by norm_num))
        (mul_le_mul_of_nonneg_left g (by norm_num)))
  have h : (∑ x ∈ D, r x) ≤ 2*(I.card:ℝ)^2*gradient D z := by
    rw [show D = I ×ˢ J from rfl,Finset.sum_product_right]
    simp only [r,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (rows_le I J z) (by positivity))
  have k : (∑ y ∈ D, s y) ≤ 2*(J.card:ℝ)^2*gradient D z := by
    rw [show D = I ×ˢ J from rfl,Finset.sum_product]
    simp only [s,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (cols_le I J z) (by positivity))
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum (e x hx)).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((add_le_add h k).trans_eq (by ring)) (by positivity)

theorem poincare (a : Interval I) (b : Interval J) (z : Patch) :
    let D := I ×ˢ J
    mass₂ D z ≤ 4*((I.card:ℝ)^2+J.card^2)*gradient D z + 2*D.card*‖mean D z‖^2 := by
  intro D
  rcases D.eq_empty_or_nonempty with h|h
  · rw [h]
    simp [mass₂,gradient,edges]
  have h₁ := le_of_mul_le_mul_left ((scatter D z).trans (path_sum a b z))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr h))
  have h₂ := Finset.sum_le_sum (s := D) fun v _ => tri_sq (z v) (mean D z) 0
  simp only [sub_zero,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h₂
  unfold mass₂
  linarith only [h₁,h₂]

end Orient.Swap.Str
