import Orient.Evo.Low.Tensor
import Orient.Evo.Low.Tails

noncomputable section
open LJ LJ.Local
open scoped Classical Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {M : ℕ} [NeZero M] {U : Correction} {l η L : ℝ}

def patchField (l : ℝ) (y : Field M) (v : Lattice) : Plane :=
  triPoint l v + y (red M v) - y 0

def cloudAt (Z : Patch) (A : Finset Lattice) : Cloud := A.image fun v => (Z v,∅)

lemma patch_zero (y : Field M) (l : ℝ) : patchField l y 0 = 0 := by
  have r : red M 0 = 0 := by apply Prod.ext <;> simp [red]
  simp [patchField,r,show triPoint l 0 = 0 by ext i; fin_cases i <;> simp [triPoint]]

lemma diff_placed (reg : Regular η L U) (hl : 0 < l) (he : η < l) (A : Finset Lattice) :
    DifferentiableAt ℝ (fun y : Field M => U none (cloudAt (patchField l y) A)) 0 := by
  let e := A.equivFin.symm
  let f := fun y : Field M => fun i => patchField l y (e i).val
  let w := fun i : Fin A.card => (∅ : Bits)
  have d (y) : sector none U w (f y) Finset.univ = U none (cloudAt (patchField l y) A) := by
    unfold sector cloudAt
    apply congrArg
    ext x
    simp only [f,w,rep,id,Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,t⟩ => ⟨_,(e i).property,t⟩,fun ⟨i,hi,t⟩ => ⟨e.symm ⟨i,hi⟩,by simpa⟩⟩
  have ok (i j) (h : i ≠ j) : η < sepDist none (f 0 i) (f 0 j) := by
    have n : (e i).val ≠ (e j).val := fun t => h (e.injective (Subtype.ext t))
    simp only [sepDist,f,patchField,Pi.zero_apply,add_zero,sub_zero,triPoint_sub,norm_scaled hl.le]
    exact he.trans_le (le_mul_of_one_le_right hl.le (norm_one _ (sub_ne_zero.mpr n)))
  have g := reg.2.2 none (by simp) _ _ w ok
  have df : DifferentiableAt ℝ f 0 := by
    unfold f patchField
    fun_prop
  simp only [← d]
  exact (g.differentiableAt (by simp)).comp _ df

lemma insertion_diff (reg : Regular η L U) (hl : 0 < l) (he : η < l)
    (I : Finset Lattice) (ne : ∀ i ∈ I, i ≠ 0) (t : ℝ) :
    DifferentiableAt ℝ (fun y : Field M => insertion U I t (patchField l y)) 0 := by
  unfold insertion average
  apply Tensor.integral
  refine Tensor.sum I.powerset fun A _ => ?_
  apply Tensor.mul
  · refine Tensor.prod I fun i hi => ?_
    have diff : DifferentiableAt ℝ (fun y : Field M => patchField l y i) 0 := by
      unfold patchField
      fun_prop
    have nz : patchField l (0 : Field M) i ≠ 0 := by
      simp only [patchField,Pi.zero_apply,add_zero,sub_zero]
      exact norm_ne_zero_iff.mp (by rw [norm_scaled hl.le]
                                    exact (mul_pos hl (zero_lt_one.trans_le (norm_one _ (ne i hi)))).ne')
    have d : DifferentiableAt ℝ (fun y : Field M => fall (t/2) t ‖patchField l y i‖) 0 := by
      have q := diff.norm ℝ nz
      have a : DifferentiableAt ℝ (fun y : Field M => (t-‖patchField l y i‖)/(t-t/2)) 0 := by
        simp only [div_eq_mul_inv]
        exact ((differentiableAt_const _).fun_sub q).mul_const _
      exact (diff_step _).comp _ a
    by_cases g : i ∈ A
    · simp only [g,↓reduceIte]
      exact Tensor.pure continuous_id d
    simp only [g,↓reduceIte]
    exact (Tensor.right (differentiableAt_const _)).sub (Tensor.pure continuous_id d)
  · apply Tensor.right
    have a (y : Field M) : cloudAt (patchField l y) (insert 0 A) =
        insert (0,∅) (cloudAt (patchField l y) A) := by simp [cloudAt,patch_zero]
    have d := (diff_placed (M := M) reg hl he (insert 0 A)).fun_sub (diff_placed reg hl he A)
    simp only [a] at d
    exact d

def translated (u : Field M) (i : Site M) : Field M := fun k => u (i+k) - u i

lemma translated_sum (u : Field M) : ∑ i, translated u i = 0 := by
  funext k
  rw [Finset.sum_apply]
  simp only [translated,Pi.zero_apply,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight k) u)

lemma field_scale (l : ℝ) (u : Field M) (i : Site M) (t : ℝ) :
    patchField l (0 + t • translated u i) = triPoint l + t • delta u i := by
  funext v
  simp only [patchField,Pi.zero_apply,zero_add,Pi.smul_apply,translated,add_zero,sub_self,smul_zero,
    sub_zero,Pi.add_apply,delta,periodic_eq]

lemma phi_cancel (reg : Regular η L U) (hl : 0 < l) (he : η < l)
    (u : Field M) (d : ℝ) (k : ℕ) :
    ∑ i, deriv (fun t : ℝ => phi U (offsets d) k (triPoint l + t • delta u i)) 0 = 0 := by
  let f := fun y : Field M => phi U (offsets d) k (patchField l y)
  have diff : DifferentiableAt ℝ f 0 := by
    have a := insertion_diff (M := M) reg hl he (offsets d)
      (fun i hi => (mem_offsets.mp hi).1)
    unfold f Concrete.phi
    by_cases z : k = 0
    · simp only [z,↓reduceIte,sub_zero]; exact a _
    simp only [z,↓reduceIte]
    exact (a _).fun_sub (a _)
  simpa only [f,field_scale] using linear_zero (translated u) 0 f diff (translated_sum u)

end Orient.Evo.Low
