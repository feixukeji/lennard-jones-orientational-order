import Orient.Design.Energy

/-! Appendix A, random ranks. Everything here is on finite sets, with
the independent retention law of `Concrete.average`. -/
noncomputable section
open MeasureTheory hiding average
open Finset Orient.Concrete
open scoped Classical
namespace Orient.Vib

variable {ι : Type} {I : Finset ι} {i : ι}

lemma average_empty (p : ι → ℝ) (f : Finset ι → ℝ) :
    average ∅ p f = f ∅ := by simp [average]

lemma average_insert (hi : i ∉ I) (p : ι → ℝ) (f : Finset ι → ℝ) :
    average (insert i I) p f = (1-p i)*average I p f +
      p i*average I p (fun S => f (insert i S)) := by
  rw [average,sum_powerset_insert hi]
  simp only [average,mul_sum]
  congr 1
  · refine sum_congr rfl fun S hS => ?_
    have a := notMem_mono (mem_powerset.mp hS) hi
    rw [prod_insert hi,ite_eq_right a,mul_assoc]
  · refine sum_congr rfl fun S _ => ?_
    rw [prod_insert hi,ite_eq_left (mem_insert_self _ _),mul_assoc]
    congr 2
    exact prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]

lemma average_sub (I : Finset ι) (p : ι → ℝ) (f g : Finset ι → ℝ) :
    average I p (fun S => f S-g S) = average I p f - average I p g := by
  simp only [average,mul_sub,sum_sub_distrib]

lemma average_congr (p : ι → ℝ) {f g : Finset ι → ℝ} (h : ∀ S ⊆ I, f S = g S) :
    average I p f = average I p g := by
  exact sum_congr rfl fun S hS => congrArg (_ * ·) (h S (mem_powerset.mp hS))

lemma average_zero (I : Finset ι) (f : Finset ι → ℝ) :
    average I (fun _ => 0) f = f ∅ := by
  induction I using Finset.induction_on with
  | empty => exact average_empty _ _
  | insert _ _ hi ih => rw [average_insert hi]; simp [ih]

lemma average_one (I : Finset ι) (f : Finset ι → ℝ) :
    average I (fun _ => 1) f = f I := by
  induction I using Finset.induction_on generalizing f with
  | empty => exact average_empty _ _
  | insert _ _ hi ih => rw [average_insert hi]; simp [ih]

lemma average_cont (I : Finset ι) (f : Finset ι → ℝ) {p : ℝ → ι → ℝ}
    (h : ∀ i, Continuous fun t => p t i) : Continuous fun t => average I (p t) f := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp_rw [average_empty]; exact continuous_const
  | insert i _ hi ih =>
    simp_rw [average_insert hi]
    exact ((continuous_const.sub (h i)).mul (ih f)).add ((h i).mul (ih _))

def delta (f : Finset ι → ℝ) (i : ι) (S : Finset ι) := f (insert i S) - f S

/-- Differentiating in one retention probability removes that entry
from the random set and takes its insertion difference. -/
lemma average_deriv (I : Finset ι) (f : Finset ι → ℝ) (p : ℝ → ι → ℝ) (d : ι → ℝ)
    (t : ℝ) (h : ∀ i, HasDerivAt (fun x => p x i) (d i) t) :
    HasDerivAt (fun x => average I (p x) f)
      (∑ i ∈ I, d i * average (I.erase i) (p t) (delta f i)) t := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp only [sum_empty,average_empty]; exact hasDerivAt_const _ _
  | @insert i I hi ih =>
    let g := fun S => f (insert i S)
    have w := (((hasDerivAt_const t (1:ℝ)).sub (h i)).mul (ih f)).add ((h i).mul (ih g))
    simp_rw [average_insert hi]
    convert w using 1
    rw [sum_insert hi,erase_insert hi,show delta f i = fun S => g S - f S from rfl,
      average_sub]
    have a : ∀ j ∈ I, average ((insert i I).erase j) (p t) (delta f j) =
        (1-p t i)*average (I.erase j) (p t) (delta f j) +
          p t i*average (I.erase j) (p t) (delta g j) := by
      intro j hj
      have ne := ne_of_mem_of_not_mem hj hi
      rw [erase_insert_of_ne ne.symm,average_insert (notMem_mono (erase_subset _ _) hi)]
      simp only [delta,g,insert_comm j i]
      rfl
    simp_rw [sum_congr (s₁ := I) (s₂ := I) rfl
      (fun j hj => congrArg (d j * ·) (a j hj))]
    simp only [mul_add,sum_add_distrib,mul_sum,Pi.sub_apply]
    have b (x y : ℝ) : x*((1-p t i)*y) = (1-p t i)*(x*y) := by ring
    have c (x y : ℝ) : x*(p t i*y) = p t i*(x*y) := by ring
    simp only [b,c]
    ring

def ranked (I : Finset ι) (f : Finset ι → ℝ) (i : ι) :=
  ∫ t in Set.Icc (0:ℝ) 1, average (I.erase i) (fun _ => t) (delta f i)

theorem rank_expansion (I : Finset ι) (f : Finset ι → ℝ) :
    ∑ i ∈ I, ranked I f i = f I - f ∅ := by
  let g := fun i (t : ℝ) => average (I.erase i) (fun _ => t) (delta f i)
  have c (i) : Continuous (g i) := average_cont _ _ fun _ => continuous_id
  have d (t : ℝ) : HasDerivAt (fun x => average I (fun _ => x) f)
      (∑ i ∈ I, g i t) t := by
    simpa only [one_mul,g] using average_deriv I f (fun x _ => x) (fun _ => 1) t
      (fun _ => hasDerivAt_id' t)
  have u : Continuous fun t => ∑ i ∈ I, g i t := continuous_finsetSum _ fun i _ => c i
  unfold ranked
  rw [← integral_finsetSum I (fun i _ => (c i).integrableOn_Icc),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (u.intervalIntegrable _ _)).trans (by rw [average_zero,average_one])

lemma average_bound {p : ι → ℝ} (hp : ∀ i ∈ I, p i ∈ Set.Icc (0:ℝ) 1)
    {f : Finset ι → ℝ} {B : ℝ} (hf : ∀ S ⊆ I, |f S| ≤ B) : |average I p f| ≤ B := by
  induction I using Finset.induction_on generalizing f with
  | empty => rw [average_empty]; exact hf _ (by simp)
  | @insert i I hi ih =>
    obtain ⟨a,b⟩ := hp i (mem_insert_self _ _)
    have h := @ih (fun j hj => hp j (mem_insert_of_mem hj))
    have v := h (f := f) fun S hS => hf S (hS.trans (subset_insert _ _))
    have w := h (f := fun S => f (insert i S)) fun S hS => hf _ (insert_subset_insert i hS)
    rw [average_insert hi]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr b),abs_of_nonneg a]
    linarith [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr b),mul_le_mul_of_nonneg_left w a]

lemma average_change {p q : ι → ℝ} (hp : ∀ i ∈ I, p i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i ∈ I, q i ∈ Set.Icc (0:ℝ) 1)
    {f : Finset ι → ℝ} {B : ι → ℝ}
    (hf : ∀ i ∈ I, ∀ S ⊆ I.erase i, |delta f i S| ≤ B i) :
    |average I p f - average I q f| ≤ ∑ i ∈ I, |p i-q i| * B i := by
  let r := fun (x : ℝ) i => q i+x*(p i-q i)
  have d (x : ℝ) i : HasDerivAt (fun y => r y i) (p i-q i) x := by
    simpa [r] using (((hasDerivAt_id' x).mul_const (p i-q i)).const_add (q i))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x _ => (average_deriv I f r _ x (d x)).hasDerivWithinAt)
    (C := ∑ i ∈ I, |p i-q i| * B i) (by
      intro x hx
      rw [Real.norm_eq_abs]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (average_bound ?_ (hf i hi)) (abs_nonneg _)
      intro j hj
      have a := hp j (mem_of_mem_erase hj)
      have b := hq j (mem_of_mem_erase hj)
      rw [show r x j = (1-x) • q j+x • p j by simp [r,smul_eq_mul]; ring]
      exact convex_Icc (0:ℝ) 1 b a (sub_nonneg.mpr hx.2.le) hx.1 (by ring))
  simpa only [Real.norm_eq_abs,r,one_mul,zero_mul,add_zero,add_sub_cancel] using h

end Orient.Vib
