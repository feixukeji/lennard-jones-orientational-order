import Orient.Swap.Loc.Contrast

/-! The boundary estimate for a contrast of scale s. Telescoping the
interior differences gives the factor 1/s needed for the refill. -/
noncomputable section
open LJ Set Orient.Concrete
namespace Orient.Swap

lemma columns_add (x y u v : Plane) :
    columns (x+u) (y+v) = columns x y + columns u v := by
  apply Prod.ext <;> simp only [columns,Prod.fst_add,Prod.snd_add,smul_add,smul_sub]
  abel

lemma columns_smul (c : ℝ) (x y : Plane) :
    columns (c • x) (c • y) = c • columns x y := by
  apply Prod.ext <;> simp only [columns,Prod.smul_fst,Prod.smul_snd,smul_sub]
  module

lemma frob_le (P : Plane × Plane) : frob P ≤ ‖P.1‖ + ‖P.2‖ :=
  (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg P.1,norm_nonneg P.2]⟩)

lemma frob_add (P Q : Plane × Plane) : frob (P+Q) ≤ frob P + frob Q := by
  have c : ‖P.1‖*‖Q.1‖ + ‖P.2‖*‖Q.2‖ ≤ frob P*frob Q := by
    unfold frob
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (‖P.1‖*‖Q.2‖ - ‖P.2‖*‖Q.1‖)]
  have sqf (A : Plane × Plane) : frob A ^ 2 = ‖A.1‖^2 + ‖A.2‖^2 :=
    Real.sq_sqrt (by positivity)
  apply le_of_sq_le_sq _ (by unfold frob; positivity)
  rw [sqf,add_sq,sqf,sqf,Prod.fst_add,Prod.snd_add]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le P.1 Q.1) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le P.2 Q.2) 2]

lemma frob_smul (c : ℝ) (P : Plane × Plane) : frob (c • P) = |c| * frob P := by
  simp only [frob,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,mul_pow,← mul_add,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg _)]

lemma frob_sub (P Q : Plane × Plane) : frob (P-Q) ≤ frob P + frob Q := by
  simpa [sub_eq_add_neg,frob] using frob_add P (-Q)

lemma frob_columns (x y : Plane) : frob (columns x y) ≤ 2*‖x‖ + 2*‖y‖ := by
  refine (frob_le _).trans ?_
  simp only [columns,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt 3)⁻¹)]
  have h : (Real.sqrt 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_num)
  have e := norm_sub_le ((2:ℝ) • y) x
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at e
  linarith [mul_le_of_le_one_left (norm_nonneg ((2:ℝ) • y-x)) h]

lemma sum_columns {ι : Type} (S : Finset ι) (x y : ι → Plane) :
    (∑ i ∈ S, columns (x i) (y i)) = columns (∑ i ∈ S, x i) (∑ i ∈ S, y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [columns,Prod.ext_iff]
  | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,ih,
      columns_add]

def stripe (z : ℕ → ℕ → Plane) (i j : ℕ) :=
  z (i+1) j - z i j + (z (i+1) (j+1) - z i (j+1))

lemma stripe_sum {m : ℕ} {z : ℕ → ℕ → Plane} {D : ℝ}
    (h : ∀ i ≤ m, ∀ j ≤ m, ‖z i j‖ ≤ D) :
    ‖∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, stripe z i j‖ ≤ m*(4*D) := by
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 4*D) ?_).trans_eq (by simp))
  intro j hj
  have b := Finset.mem_range.mp hj
  unfold stripe
  rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun i => z i j),
    Finset.sum_range_sub (fun i => z i (j+1))]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans (by
    linarith [h m le_rfl j b.le,h 0 (by omega) j b.le,h m le_rfl (j+1) b,h 0 (by omega) (j+1) b])

variable {s m : ℕ} {v : Lattice} {F : Patch} {D : ℝ}

lemma grad_le (h : ∀ u, rad u ≤ 2*s → ‖F u‖ ≤ D) (hm : m ≤ 2*s) (hp : 0 < m)
    (x : -(s:ℤ) ≤ v.1 ∧ v.1 ≤ 0) (y : -(s:ℤ) ≤ v.2 ∧ v.2 ≤ 0) :
    frob (grad F m v) ≤ 8*D/m := by
  let z := fun i j : ℕ => F (v+((i:ℤ),(j:ℤ)))
  let w := fun i j => z j i
  have bound (i : ℕ) (hi : i ≤ m) (j : ℕ) (hj : j ≤ m) : ‖z i j‖ ≤ D := by
    refine h _ ?_
    simp only [rad,Prod.fst_add,Prod.snd_add]
    omega
  have c (i j : ℕ) : cell F (v+((i:ℤ),(j:ℤ))) =
      (2:ℝ)⁻¹ • columns (stripe z i j) (stripe w j i) := by
    simp only [cell,z,w,stripe,Nat.cast_add,Nat.cast_one,add_assoc]
    simp [Prod.mk_add_mk]
  unfold grad
  simp_rw [c,← Finset.smul_sum,sum_columns]
  rw [frob_smul,frob_smul,abs_of_nonneg (by positivity : 0 ≤ ((m:ℝ)^2)⁻¹),
    abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  have hw := stripe_sum (z := w) (m := m) fun i hi j hj => bound j hj i hi
  rw [Finset.sum_comm] at hw
  have p := stripe_sum bound
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (frob_columns ..)
    (by positivity)) (by positivity)).trans ?_
  calc
    _ ≤ ((m:ℝ)^2)⁻¹ * (2⁻¹ * (2*(m*(4*D)) + 2*(m*(4*D)))) := by gcongr
    _ = _ := by field_simp; ring

theorem contrast_le (hs : 0 < s) (hn : 0 ≤ D) (h : ∀ u, hex u ≤ 4*s → ‖F u‖ ≤ D)
    {t : Patch → Plane × Plane} (ht : t ∈ tests s) : frob (t F) ≤ 16*D/s := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hi
  let Y := F ∘ turn i b
  have e (u) (hu : rad u ≤ 2*s) : ‖Y u‖ ≤ D := h _ (turn_radius _ _ _ hu)
  rcases List.mem_append.mp hb with hd|hd
  · obtain ⟨d,mem,rfl⟩ := List.mem_map.mp hd
    have o := grad_le (v := 0) e (by omega) hs (by simp) (by simp)
    have shift : (-(s:ℤ) ≤ (-(s:ℤ) • d).1 ∧ (-(s:ℤ) • d).1 ≤ 0) ∧
        (-(s:ℤ) ≤ (-(s:ℤ) • d).2 ∧ (-(s:ℤ) • d).2 ≤ 0) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> simp
    have p := grad_le e le_rfl (by omega) shift.1 shift.2
    refine (frob_sub _ _).trans ((add_le_add o p).trans ?_)
    push_cast
    field_simp
    linarith
  by_cases one : s = 1
  · subst s
    rw [ite_eq_left rfl,List.mem_singleton] at hd
    subst t
    let A := Y (1,0)-Y 0
    let B := Y (0,1)-Y 0
    let C := Y (-1,1)-Y 0
    have diff (u : Lattice) (hu : rad u ≤ 2) : ‖Y u-Y 0‖ ≤ 2*D :=
      (norm_sub_le _ _).trans (by linarith [e u hu,e 0 (by decide)])
    have a : ‖A‖ ≤ 2*D := diff _ (by decide)
    have c : ‖B‖ ≤ 2*D := diff _ (by decide)
    have g : ‖B-C‖ ≤ 2*D := by
      unfold B C
      rw [sub_sub_sub_cancel_right]
      exact (norm_sub_le _ _).trans (by linarith [e (0,1) (by decide),e (-1,1) (by decide)])
    refine (frob_sub (columns A B) (columns (B-C) B)).trans ?_
    rw [Nat.cast_one,div_one]
    linarith [frob_columns A B,frob_columns (B-C) B]
  simp [one] at hd

end Orient.Swap
