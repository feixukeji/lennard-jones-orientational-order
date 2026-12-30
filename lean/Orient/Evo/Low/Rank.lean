import Orient.Evo.Low.Average

noncomputable section
open MeasureTheory hiding average
open Set
open scoped Classical
namespace Orient.Evo.Low
open Concrete

variable {ι : Type}

def rank (I : Finset ι) (w : ι → ℝ) (f : Finset ι → ℝ) :=
  ∫ p in Icc (0:ℝ) 1, average I (fun i => p*w i) f

lemma avg_cont (I : Finset ι) (w : ι → ℝ) (f : Finset ι → ℝ) :
    Continuous fun p => average I (fun i => p*w i) f := by
  unfold average
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun i _ => ?_
  by_cases h : i ∈ A <;> simp only [h,↓reduceIte] <;> fun_prop

lemma uniform_cont (I : Finset ι) (f : Finset ι → ℝ) :
    Continuous fun p => average I (fun _ => p) f := by
  simpa using avg_cont I (fun _ => 1) f

lemma rank_deriv (I : Finset ι) (f : Finset ι → ℝ) (p : ℝ) :
    HasDerivAt (fun t => average I (fun _ => t) f)
      (∑ i ∈ I, average (I.erase i) (fun _ => p) (fun A => f (insert i A) - f A)) p := by
  let w := fun (A : Finset ι) (i : ι) (t : ℝ) => if i ∈ A then t else 1-t
  let d := fun (A : Finset ι) (i : ι) => if i ∈ A then (1:ℝ) else -1
  let q := fun (A : Finset ι) (i : ι) => (∏ j ∈ I.erase i, w A j p) * d A i * f A
  have v (A : Finset ι) (i : ι) (_ : i ∈ I) : HasDerivAt (w A i) (d A i) p := by
    by_cases h : i ∈ A
    · simp only [w,d,h,↓reduceIte]; exact hasDerivAt_id' _
    simp only [w,d,h,↓reduceIte]
    exact (hasDerivAt_id' p).const_sub 1
  have t (A : Finset ι) : HasDerivAt (fun u => (∏ i ∈ I, w A i u)*f A) (∑ i ∈ I, q A i) p := by
    simpa only [q,smul_eq_mul,Finset.sum_mul] using
      (HasDerivAt.fun_finsetProd (v A)).mul_const (f A)
  have e (i) (hi : i ∈ I) : ∑ A ∈ I.powerset, q A i =
      average (I.erase i) (fun _ => p) (fun A => f (insert i A)-f A) := by
    conv_lhs => arg 1; rw [← Finset.insert_erase hi]
    rw [Finset.sum_powerset_insert (Finset.notMem_erase _ _),← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    have ne : i ∉ A := fun a => Finset.notMem_erase _ _ (Finset.mem_powerset.mp hA a)
    have a : (∏ j ∈ I.erase i, w (insert i A) j p) = ∏ j ∈ I.erase i, w A j p :=
      prob_insert (fun _ => p) A (Finset.notMem_erase _ _)
    simp only [q,a,d,ne,Finset.mem_insert_self,↓reduceIte,w]
    ring
  have z := HasDerivAt.fun_sum (u := I.powerset) (fun A _ => t A)
  rw [Finset.sum_comm,Finset.sum_congr rfl e] at z
  exact z

lemma rank_sum (I : Finset ι) (f : Finset ι → ℝ) :
    ∑ i ∈ I, rank (I.erase i) (fun _ => 1) (fun A => f (insert i A)-f A) = f I - f ∅ := by
  let F := fun i p => average (I.erase i) (fun _ => p) (fun A => f (insert i A)-f A)
  have c (i) : Continuous (F i) := uniform_cont _ _
  have d : Continuous (fun p => ∑ i ∈ I, F i p) := continuous_finsetSum _ fun i _ => c i
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun p _ => rank_deriv I f p) (d.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_finsetSum I (fun i _ => (c i).integrableOn_Icc)] at h
  have a : average I (fun _ => 1) f = f I := by
    rw [average,Finset.sum_eq_single_of_mem I (Finset.mem_powerset.mpr (Finset.Subset.refl _)),
      Finset.prod_eq_one (fun i hi => ite_eq_left hi),one_mul]
    intro A ha ne
    obtain ⟨i,hi,hA⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp ha,ne⟩)
    rw [Finset.prod_eq_zero hi (by rw [ite_eq_right hA,sub_self]),zero_mul]
  have b : average I (fun _ => 0) f = f ∅ := by
    rw [avg_trim (Finset.empty_subset I) _ _ (by simp)]
    simp [average]
  rw [a,b] at h
  simpa only [rank,mul_one,F] using h

lemma rank_dist {I J : Finset ι} {p q : ι → ℝ} {f g : Finset ι → ℝ} {b : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1,
      |average I (fun i => t*p i) f - average J (fun i => t*q i) g| ≤ b) :
    |rank I p f - rank J q g| ≤ b := by
  rw [rank,rank,← integral_sub (avg_cont I p f).integrableOn_Icc (avg_cont J q g).integrableOn_Icc,
    ← Real.norm_eq_abs]
  have t := norm_setIntegral_le_of_norm_le_const
    (by simp [Real.volume_Icc] : volume (Icc (0:ℝ) 1) < ⊤)
    (f := fun t => average I (fun i => t*p i) f - average J (fun i => t*q i) g)
    (C := b) (fun u hu => by rw [Real.norm_eq_abs]; exact h u hu)
  simpa [Measure.real,Real.volume_Icc] using t

end Orient.Evo.Low
