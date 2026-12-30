import Orient.Rec.Fibre.FaceError

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre.Mesh
open Concrete

def cols (A : Rigid.Op) := (A Rigid.E,A Rigid.J)
def loss (B A : Rigid.Op) := ‖A-B‖^2

lemma cols_op (a b) : cols (op a b) = columns a b := by rw [cols,op_E,op_J]; rfl

lemma cols_dist (A B : Rigid.Op) : ‖cols A-cols B‖ ≤ ‖A-B‖ := by
  have e (x : Plane) (hx : ‖x‖ = 1) : ‖A x-B x‖ ≤ ‖A-B‖ := by
    simpa only [sub_apply,hx,mul_one] using (A-B).le_opNorm x
  exact max_le (e _ Rigid.norm_E) (e _ Rigid.norm_J)

lemma cell_pair (P : Patch) (i j : ℕ) :
    Concrete.cell P (lo i j) = (2:ℝ)⁻¹ •
      (cols (face P (lo i j)) + cols (reverseFace P (hi i j))) := by
  have h : hi i j = lo i j + (1,1) := rfl
  rw [face,reverseFace,cols_op,cols_op,h,show lo i j+(1,1)-(1,0) = lo i j+(0,1) by
    rw [add_sub_assoc]; rfl, show lo i j+(1,1)-(0,1) = lo i j+(1,0) by rw [add_sub_assoc]; rfl]
  unfold Concrete.cell columns
  simp only [Prod.mk_add_mk]
  congr 3
  module

lemma cell_loss (P : Patch) (i j : ℕ) (B : Rigid.Op) :
    ‖Concrete.cell P (lo i j)-cols B‖^2 ≤
      loss B (face P (lo i j)) + loss B (reverseFace P (hi i j)) := by
  let A := face P (lo i j)
  let D := reverseFace P (hi i j)
  rw [cell_pair,show (2:ℝ)⁻¹ • (cols A+cols D)-cols B =
      (2:ℝ)⁻¹ • ((cols A-cols B)+(cols D-cols B)) by module,norm_smul]
  have u := (norm_add_le _ _).trans (add_le_add (cols_dist A B) (cols_dist D B))
  norm_num
  change _ ≤ ‖A-B‖^2 + ‖D-B‖^2
  linarith [pow_le_pow_left₀ (norm_nonneg _) u 2,sq_nonneg (‖A-B‖-‖D-B‖),
    sq_nonneg ‖A-B‖,sq_nonneg ‖D-B‖]

lemma cell_window (P : Patch) (v w : Lattice) :
    Concrete.cell (window P v) w = Concrete.cell P (v+w) := by
  simp only [Concrete.cell,window,add_assoc]

lemma card_square (s : ℕ) : (square s).card = s^2 := by simp [square,pow_two]

lemma grad_trace (P : Patch) (s : ℕ) (v : Lattice) :
    grad P s v = ((s:ℝ)^2)⁻¹ • ∑ a ∈ square s, Concrete.cell (window P v) (lo a.1 a.2) := by
  simp only [square,Finset.sum_product,cell_window]; rfl

lemma avg_sq {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : Type} {s : Finset α} (a : α → G) (b : G) (h : 0 < s.card) :
    s.card * ‖(s.card:ℝ)⁻¹ • (∑ i ∈ s, a i) - b‖^2 ≤ ∑ i ∈ s, ‖a i-b‖^2 := by
  have t := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s (fun i => a i-b)) 2).trans
    sq_sum_le_card_mul_sum_sq
  rw [Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ] at t
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← pow_two,← mul_pow]
  conv_lhs => arg 1; lhs; rw [← Real.norm_of_nonneg hp.le]
  rw [← norm_smul,smul_sub,smul_inv_smul₀ hp.ne']
  exact t

lemma grad_loss (P : Patch) {s : ℕ} (hs : 0 < s) (v : Lattice) (B : Rigid.Op) :
    (s:ℝ)^2 * ‖grad P s v-cols B‖^2 ≤ sumFaces s (window P v) (loss B) := by
  have e := avg_sq (s := square s) (fun i => Concrete.cell (window P v) (lo i.1 i.2)) (cols B)
    (by rw [card_square]; positivity)
  rw [card_square,Nat.cast_pow,← grad_trace] at e
  exact e.trans (Finset.sum_le_sum fun _ _ => cell_loss _ _ _ _)

lemma child_loss (P : Patch) {s : ℕ} {d : Lattice} (hd : corner d) (B : Rigid.Op) :
    sumFaces s P (loss B) ≤ sumFaces (2*s) (window P (parent s d)) (loss B) := by
  let t := fun i : ℕ × ℕ => (s*d.1.toNat+i.1,s*d.2.toNat+i.2)
  have sub : (square s).image t ⊆ square (2*s) := by
    apply Finset.image_subset_iff.mpr
    rintro ⟨i,j⟩ h
    rw [index] at h
    rw [index]
    simp [corner] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> simp <;> omega
  have inj : Function.Injective t := by
    intro i j e
    exact Prod.ext (add_left_cancel (congrArg Prod.fst e)) (add_left_cancel (congrArg Prod.snd e))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [Finset.sum_image inj.injOn]
  apply le_of_eq
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rw [face_window,reverse_window]
  have e : parent s d+lo (t (i,j)).1 (t (i,j)).2 = lo i j := by
    simp [corner] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> simp [parent,t,lo]
  have f : parent s d+hi (t (i,j)).1 (t (i,j)).2 = hi i j := by
    change parent s d+(lo _ _+(1,1)) = lo i j+(1,1)
    rw [← add_assoc,e]
  rw [e,f]

lemma frob_bound (G : Plane × Plane) : frob G ^ 2 ≤ 2*‖G‖^2 := by
  rw [frob,Real.sq_sqrt (by positivity),two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)

lemma grad_diff (P : Patch) {s : ℕ} (hs : 0 < s) {d : Lattice} (hd : corner d) (B : Rigid.Op) :
    (s:ℝ)^2*frob (grad P s 0-grad P (2*s) (parent s d))^2 ≤
      8*sumFaces (2*s) (window P (parent s d)) (loss B) := by
  have c := grad_loss P hs 0 B
  have h : window P 0 = P := by funext; simp [window]
  rw [h] at c
  have a := c.trans (child_loss P hd B)
  have b := grad_loss P (by positivity : 0 < 2*s) (parent s d) B
  push_cast at b
  let x := grad P s 0
  let y := grad P (2*s) (parent s d)
  have t : frob (x-y)^2 ≤ 4*(‖x-cols B‖^2+‖y-cols B‖^2) := by
    refine (frob_bound _).trans ?_
    have u := norm_sub_le_norm_sub_add_norm_sub x (cols B) y
    rw [norm_sub_rev (cols B)] at u
    linarith [pow_le_pow_left₀ (norm_nonneg _) u 2,sq_nonneg (‖x-cols B‖-‖y-cols B‖)]
  apply (mul_le_mul_of_nonneg_left t (sq_nonneg (s:ℝ))).trans
  unfold x y
  linarith [mul_nonneg (sq_nonneg (s:ℝ)) (sq_nonneg ‖grad P (2*s) (parent s d)-cols B‖)]

end Orient.Rec.Fibre.Mesh
