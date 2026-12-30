import Orient.Vib.Mod.Grid
import Orient.Vib.Mod.Tests

/-! Square bounds on each cell and each average, in the global gradient
seminorm. Neither the rotation nor the anchor affects the bound. -/
noncomputable section
open LJ LJ.Local Real Finset Orient.Concrete Orient.Vib.FinVol
namespace Orient.Vib.Mod

lemma sub_sq {E : Type} [NormedAddCommGroup E] (x y : E) :
    ‖x-y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _).trans ?_
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

lemma columns_sq (x y : Plane) :
    ‖four (columns x y)‖^2 ≤ 4*‖x‖^2 + 4*‖y‖^2 := by
  rw [four_norm,frob,Real.sq_sqrt (by positivity)]
  simp only [columns,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (√3)⁻¹),mul_pow,
    inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have p := sub_sq ((2:ℝ) • y) x
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)] at p
  nlinarith [sq_nonneg ‖x‖,sq_nonneg ‖y‖]

def dx : Lattice := (1,0)
def dy : Lattice := (0,1)

lemma cell_sq (X : Patch) (v : Lattice) :
    ‖four (cell X v)‖^2 ≤
      2*(‖edge X dx v‖^2+‖edge X dx (v+dy)‖^2+‖edge X dy v‖^2+‖edge X dy (v+dx)‖^2) := by
  let p := edge X dx v
  let q := edge X dx (v+dy)
  let r := edge X dy v
  let s := edge X dy (v+dx)
  have e : cell X v = (2:ℝ)⁻¹ • columns (p+q) (r+s) := by
    simp only [p,q,r,s,edge,Concrete.cell,add_assoc,show dy+dx=(1,1) by decide,show dx+dy=(1,1) by decide]
    rfl
  have a (x y : Plane) : ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
    simpa only [sub_neg_eq_add,norm_neg] using sub_sq x (-y)
  rw [e,map_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  change _ ≤ 2*(‖p‖^2+‖q‖^2+‖r‖^2+‖s‖^2)
  linarith only [columns_sq (p+q) (r+s),a p q,a r s]

variable {M s : ℕ}

lemma edge_square (hm : 4*s ≤ M) (u : Field M) (i : Sites M) (k : Fin 6) (b : Bool)
    (v w d : Lattice) (j : Fin 6) (hd : turn k b d = eu j) :
    ∑ p ∈ range s ×ˢ range s,
      ‖edge (periodic u i ∘ turn k b) d (v+((p.1:ℤ),(p.2:ℤ))+w)‖^2 ≤ edges u := by
  have h := (Nat.zero_le _).trans_lt i.1.isLt
  let r := fun p : ℕ × ℕ => translation h (turn k b (v+w+((p.1:ℤ),(p.2:ℤ)))) i
  refine le_trans (le_of_eq ?_) (spoke_sum h u j _ r (rotated_inj h hm i k b (v+w)))
  apply sum_congr rfl
  intro p _
  unfold edge
  simp only [Function.comp_apply,add_right_comm v _ w,turn_add k b _ d,hd]
  rw [periodic_comp,reindex h u i]
  rfl

lemma cell_square_sum (hm : 4*s ≤ M) (u : Field M) (i : Sites M)
    (k : Fin 6) (b : Bool) (v : Lattice) :
    ∑ p ∈ range s ×ˢ range s,
      ‖four (cell (periodic u i ∘ turn k b) (v+((p.1:ℤ),(p.2:ℤ))))‖^2 ≤ 8*edges u := by
  have ex (w) := edge_square hm u i k b v w dx k (by simp [turn,dx])
  have ey (w) := edge_square hm u i k b v w dy (if b then k-1 else k+1) (by simp [turn,dy])
  refine (sum_le_sum fun p _ => cell_sq _ _).trans ?_
  have x := ex 0
  have y := ey 0
  simp only [add_zero] at x y
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib]
  linarith only [x,y,ex dy,ey dx]

theorem grad_sq (hs : 0 < s) (hm : 4*s ≤ M) (u : Field M) (i : Sites M)
    (k : Fin 6) (b : Bool) (v : Lattice) :
    ‖four (grad (periodic u i ∘ turn k b) s v)‖^2 ≤ 8*edges u/(s:ℝ)^2 := by
  have w : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [grad,map_smul,← sum_product',map_sum,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow]
  refine (mul_le_mul_of_nonneg_left (sum_square _ _) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cell_square_sum hm u i k b v)
    (by positivity)) (by positivity)).trans_eq ?_
  rw [card_product,card_range,Nat.cast_mul]
  field_simp

end Orient.Vib.Mod
