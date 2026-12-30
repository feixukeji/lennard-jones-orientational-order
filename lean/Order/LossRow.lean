import Order.AnnulusHessian
import Order.ProfileLoss
import Order.StripRadius
import Orient.Swap.Loc.Ends

/-! Sum the attenuation and sign costs against the same kernel. At a
pure endpoint a third moment suffices, since the first radius exceeds
the square of the inverse temperature. -/
noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def stripSign (R k : ℕ) (both : Bool) (i : Ring R) := sigma (coord R k both i)

def kernelRate (K : ℝ) (R k : ℕ) (both : Bool) (i : Lattice) :=
  if i ∈ strips R k both then K/(width R k:ℝ)^2 else K/(width R k:ℝ)^3

variable {R n : ℕ} {both : Bool} {B K : ℝ}

lemma coord_distance (hw : 0 < width R (n+1)) (i j : Lattice) :
    |coord R (n+1) both i - coord R (n+1) both j| ≤
      8*(1+‖Vib.pt (j-i)‖)/(width R (n+1):ℝ) := by
  have h := coord_shift (v := i) (u := j-i) (both := both) hw
    (show hex (j-i) ≤ 4*hex (j-i) by omega)
  rw [add_sub_cancel,abs_sub_comm] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have q : 0.85*1*hex (j-i) ≤ ‖Vib.pt (j-i)‖ := hex_lower one_pos _
  linarith [norm_nonneg (Vib.pt (j-i))]

private lemma row_power {A : ℝ} (ha : 0 < A) (hb : 0 < B) (hw : 0 < width R (n+1))
    (i : Ring R) {d : ℕ} (hd : d ≤ 3)
    (law : ∀ j : Ring R, lossKernel (stripSign R (n+1) both) i j ≤
        A*|coord R (n+1) both i - coord R (n+1) both j|^d) :
    (∑ j : Ring R, lossKernel (stripSign R (n+1) both) i j *
      (B*decayKernel (j.val-i.val))) ≤
      (A*8^3*B*(1+latticeMoment))/(width R (n+1):ℝ)^d := by
  let w := (width R (n+1):ℝ)
  have step (j : Ring R) : lossKernel (stripSign R (n+1) both) i j ≤
      A*8^3/w^d*(1+‖Vib.pt (j.val-i.val)‖)^3 := by
    refine (law j).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (coord_distance hw _ _) _) ha.le).trans ?_)
    rw [div_pow,mul_pow,← mul_div_assoc,div_mul_eq_mul_div,← mul_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hd) ha.le)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hd) (by positivity) (by positivity)
  have bound : (∑ j : Ring R,
      (1+‖Vib.pt (j.val-i.val)‖)^3*decayKernel (j.val-i.val)) ≤ 1+latticeMoment := by
    have e := moment_row (Ring R) i.val
    rw [← sum_attach,attach_eq_univ] at e
    exact e.trans (le_add_of_nonneg_left zero_le_one)
  have wp : 0 < w := by unfold w; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left bound
    (show 0 ≤ A*8^3/w^d*B by positivity)).trans_eq (by unfold w; ring))
  rw [mul_sum]
  exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (step j)
    (mul_nonneg hb.le (decay_nn _))).trans_eq (by ring)

theorem loss_rows (hb : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ R n, 0 < width R (n+1) → ∀ both (i : Ring R),
      (∑ j : Ring R, lossKernel (stripSign R (n+1) both) i j *
        (B*decayKernel (j.val-i.val))) ≤ kernelRate K R (n+1) both i := by
  obtain ⟨A,ha,law⟩ := profile_loss
  have := latticeMoment_nn
  refine ⟨A*8^3*B*(1+latticeMoment),by positivity,fun R n hw both i => ?_⟩
  have step (j : Ring R) := law _ (coord_unit (both := both) hw i)
    _ (coord_unit (both := both) hw j)
  rw [kernelRate]
  split
  · exact row_power ha hb hw i (by decide : 2 ≤ 3) (fun j => (step j).1)
  next miss =>
    refine row_power ha hb hw i (le_refl 3) fun j => (step j).2 ?_
    obtain ⟨l,r⟩ := coord_unit (both := both) hw i
    rcases l.eq_or_lt with e|l
    · exact Or.inl e.symm
    exact Or.inr (r.eq_or_lt.resolve_right fun h => miss (coord_inside hw ⟨l,h⟩))

def halfDifference (R : ℕ) (x y : Patch) :=
  (2:ℝ)⁻¹ • (restrict (Ring R) x - restrict (Ring R) y)

lemma rate_budget {H : ℝ} {x y : Patch} (hk : 0 < K)
    (size' : ∀ i ∈ Ring R, ‖x i-y i‖ ≤ 2*H)
    (tail : 6*(K/(width R (n+1):ℝ)^3)*(100*(R:ℝ))^2*(2*H)^2 ≤ 1) :
    (∑ i : Ring R, kernelRate K R (n+1) both i*‖halfDifference R x y i‖^2) ≤
      (6*K/(width R (n+1):ℝ)^2*mass₂ (strips R (n+1) both) (x-y)+1)/6 := by
  let I := strips R (n+1) both
  let w := (width R (n+1):ℝ)
  have sub : I ⊆ Ring R := fun _ m => (mem_filter.mp (strips_in both m)).1
  have small (i : Ring R) : ‖halfDifference R x y i‖ ≤ ‖x i-y i‖ := by
    change ‖(2:ℝ)⁻¹ • (x i-y i)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  let f (i : Lattice) := if i ∈ I then K/w^2*‖x i-y i‖^2 else 0
  have charge (i : Ring R) : kernelRate K R (n+1) both i*‖halfDifference R x y i‖^2 ≤
      f i + K/w^3*(2*H)^2 := by
    by_cases mi : i.val ∈ I
    · rw [kernelRate,ite_eq_left mi,show f i = _ from ite_eq_left mi]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (small i) _)
        (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    rw [kernelRate,ite_eq_right mi,show f i = 0 from ite_eq_right mi,zero_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((small i).trans (size' i i.property)) _) (by positivity)
  have total : ∑ i : Ring R, f i = K/w^2*mass₂ I (x-y) := by
    rw [← attach_eq_univ, sum_attach, ← sum_subset sub (fun i _ hi => show f i = 0 from
      ite_eq_right hi),mass₂,mul_sum]
    exact sum_congr rfl fun i hi => ite_eq_left hi
  have card : (Fintype.card (Ring R):ℝ) ≤ (100*(R:ℝ))^2 := by
    have e : (Ring R).card ≤ (supplied R false true).card :=
      card_le_card (by intro v hv; exact mem_filter.mpr ⟨(mem_filter.mp hv).1,by simp⟩)
    rw [complete_count] at e
    rw [Fintype.card_coe]
    exact_mod_cast e
  refine (sum_le_sum (fun i _ => charge i)).trans ?_
  rw [sum_add_distrib,total,sum_const,card_univ,nsmul_eq_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right card (by positivity))).trans ?_
  rw [le_div_iff₀ (by norm_num),mul_div_assoc (6:ℝ)]
  unfold w I
  linarith only [tail]

end Orient.Swap.Str
