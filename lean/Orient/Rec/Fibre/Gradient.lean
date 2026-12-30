import Orient.Rec.Fibre.Tests

/-! The first column of a square average telescopes to two boundary
traces. Thus the uniform error of the inverse prediction also controls the
top scale, if the square side is a fixed fraction of the leaf side. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete

def Quiet (b : ℝ) (k : ℕ) (X : Patch) :=
  ∀ f ∈ tests (2^k), Real.sqrt (2^k) * frob (f X) ≤ b

lemma fst_le (x : Plane × Plane) : ‖x.1‖ ≤ frob x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

variable {b : ℝ} {k : ℕ} {X Y : Patch}

lemma quiet_turn (h : Quiet b k X) (a : Fin 6) : Quiet b k (X ∘ turn a false) := by
  intro f hf
  have m := (rotation_perm (2^k) a X).mem_iff.mp (List.mem_map_of_mem hf)
  obtain ⟨g,hg,e⟩ := List.mem_map.mp m
  rw [← e]; exact h g hg

lemma quiet_step (h : Quiet b k X) :
    ‖(grad X (2^k) 0).1-(grad X (2^(k+1)) 0).1‖ ≤ discount k*b := by
  let s := 2^k
  let f := fun Y => grad Y s 0 - grad Y (2*s) 0
  have hf : f ∈ tests s := by
    apply List.mem_flatMap.mpr
    refine ⟨0,by simp, List.mem_flatMap.mpr ⟨false,by simp,List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨(0,0),by simp,?_⟩))⟩⟩
    simp [f,turn_id,Function.comp_def,show ((0,0) : Lattice) = 0 from rfl]
  rw [pow_succ']
  apply (fst_le (f X)).trans
  rw [discount,le_inv_mul_iff₀ (by positivity)]
  exact h _ hf

lemma quiet_bottom (h : Quiet b 0 (fun v => X ((0,1)+v))) (hb : 0 ≤ b) :
    ‖(X (1,0)-X 0)-(grad X 1 0).1‖ ≤ b := by
  let f := fun Y : Patch =>
    let Z := Y ∘ turn 0 true
    columns (Z (1,0)-Z 0) (Z (0,1)-Z 0) -
      columns ((Z (0,1)-Z 0)-(Z (-1,1)-Z 0)) (Z (0,1)-Z 0)
  have hf : f ∈ tests (2^0) := by
    apply List.mem_flatMap.mpr
    exact ⟨0,by simp,List.mem_flatMap.mpr
      ⟨true,by simp,List.mem_append.mpr (.inr (by rw [ite_eq_left (by decide)]; exact .head _))⟩⟩
  have a := h f hf
  rw [pow_zero,Real.sqrt_one,one_mul] at a
  have e := (fst_le _).trans a
  change ‖(X (1,1)-X (0,1))-((X (1,0)-X (0,1))-(X 0-X (0,1)))‖ ≤ b at e
  rw [sub_sub_sub_cancel_right,norm_sub_rev] at e
  have t : (grad X 1 0).1 = (2:ℝ)⁻¹ • ((X (1,0)-X 0)+(X (1,1)-X (0,1))) := by
    simp [grad,Concrete.cell,columns,show ((0,0) : Lattice) = 0 from rfl]
  rw [t,show ∀ a c : Plane, a - (2:ℝ)⁻¹ • (a+c) = (2:ℝ)⁻¹ • (a-c) by
    intro a c; module,norm_smul]
  norm_num
  linarith

def Accurate (b : ℝ) (n : ℕ) (X : Patch) :=
  (∀ k ≤ n, Quiet b k X) ∧ Quiet b 0 (fun v => X ((0,1)+v))

lemma to_top {n : ℕ} (h : Accurate b n X) (hb : 0 ≤ b) :
    ‖(X (1,0)-X 0)-(grad X (2^n) 0).1‖ ≤ 5*b := by
  let g (k : ℕ) := (grad X (2^k) 0).1
  have t : ‖g 0-g n‖ ≤ 4*b := by
    rw [norm_sub_rev,← Finset.sum_range_sub g]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum (g := fun k => discount k*b) ?_) ?_)
    · intro k hk
      rw [norm_sub_rev]
      exact quiet_step (h.1 k (Finset.mem_range.mp hk).le)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (discount_sum n) hb
  have a : ‖(X (1,0)-X 0)-g 0‖ ≤ b := quiet_bottom h.2 hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g 0) (g n)).trans (by linarith)

def traceRow (X : Patch) (n j : ℕ) := X ((n:ℤ),(j:ℤ))-X (0,(j:ℤ))

lemma trace_formula (X : Patch) (n : ℕ) :
    (grad X n 0).1 = ((n:ℝ)^2)⁻¹ •
      ∑ j ∈ Finset.range n, (2:ℝ)⁻¹ • (traceRow X n j + traceRow X n (j+1)) := by
  have e (j : ℕ) :
      ∑ i ∈ Finset.range n, (Concrete.cell X ((i:ℤ),(j:ℤ))).1 =
        (2:ℝ)⁻¹ • (traceRow X n j + traceRow X n (j+1)) := by
    have t (j : ℕ) : ∑ i ∈ Finset.range n, (X ((i:ℤ)+1,(j:ℤ))-X ((i:ℤ),(j:ℤ))) =
        traceRow X n j := by
      simpa [traceRow] using Finset.sum_range_sub (fun i : ℕ => X ((i:ℤ),(j:ℤ))) n
    simp only [Concrete.cell,Prod.smul_fst,columns,Prod.mk_add_mk,add_zero,
      ← Finset.smul_sum,Finset.sum_add_distrib]
    rw [t,← t (j+1)]
    simp
  simp only [grad,Prod.smul_fst,Prod.fst_sum,zero_add]
  rw [Finset.sum_comm]
  simp_rw [e]

lemma trace_diff {n : ℕ} {D : ℝ} (hn : 0 < n)
    (h : ∀ v ∈ ball (2*n), ‖X v-Y v‖ ≤ D) :
    ‖(grad X n 0).1-(grad Y n 0).1‖ ≤ 2*D/n := by
  have m (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : ‖X (i,j)-Y (i,j)‖ ≤ D :=
    h _ (in_ball.mpr (by unfold hex rad; dsimp; omega))
  have e (j) (hj : j ≤ n) : ‖traceRow X n j - traceRow Y n j‖ ≤ 2*D := by
    rw [traceRow,traceRow,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by
      simpa [two_mul] using add_le_add (m n j le_rfl hj) (m 0 j (by omega) hj))
  rw [trace_formula,trace_formula,← smul_sub,← Finset.sum_sub_distrib,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have b : (2*D/n) = ((n:ℝ)^2)⁻¹ * ∑ _j ∈ Finset.range n, 2*D := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp
  rw [b]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)) (by positivity)
  intro j hj
  have u := Finset.mem_range.mp hj
  rw [← smul_sub,add_sub_add_comm,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ (2:ℝ)⁻¹)).trans
    (by linarith [e j u.le,e (j+1) u])

theorem edge_diff {n : ℕ} {D : ℝ} (hx : Accurate b n X) (hy : Accurate b n Y) (hb : 0 ≤ b)
    (h : ∀ v ∈ ball (2*2^n), ‖X v-Y v‖ ≤ D) :
    ‖(X (1,0)-X 0)-(Y (1,0)-Y 0)‖ ≤ 10*b+2*D/2^n := by
  have g := trace_diff (by positivity) h
  push_cast at g
  have a := to_top hx hb
  have c := to_top hy hb
  rw [norm_sub_rev] at c
  exact (norm_sub_le_norm_sub_add_norm_sub _ (grad X (2^n) 0).1 _).trans
    ((add_le_add a (norm_sub_le_norm_sub_add_norm_sub _ (grad Y (2^n) 0).1 _)).trans
      (by linarith))

end Orient.Rec.Fibre
