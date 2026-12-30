import Orient.Evo.Low.Mixed
import Orient.Evo.Low.Rank

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Low
open Concrete

variable {ι : Type} {I : Finset ι} {U : Correction} {L η b : ℝ}

lemma prod_unit {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    s*t ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hs.1 ht.1,(mul_le_of_le_one_right hs.1 ht.2).trans hs.2⟩

lemma truncate (h : opBound η L U 2 b) (p : Option Period)
    (hp : ∀ q, p = some q → L ≤ q.L) (x : ι → Plane) (i : ι) (hi : i ∉ I)
    (sep : ∀ k ∈ insert i I, ∀ l ∈ insert i I, k ≠ l → η < sepDist p (x k) (x l))
    {u v : ι → ℝ} (hu : ∀ j ∈ I, u j ∈ Icc (0:ℝ) 1) (hv : ∀ j ∈ I, v j ∈ Icc (0:ℝ) 1)
    {t : ℝ} (ht : 0 < t) (same : ∀ j ∈ I, sepDist p (x j) (x i) < t → u j = v j)
    (hb : b ≤ 1) :
    |rank I u (increment p U x i) - rank I v (increment p U x i)| ≤ I.card * (t^6)⁻¹ := by
  apply rank_dist
  intro s hs
  let B := fun j => b * ((1+sepDist p (x j) (x i))^6)⁻¹
  have d (j) (hj : j ∈ I) (A) (ha : A ⊆ I.erase j) :
      |increment p U x i (insert j A)-increment p U x i A| ≤ B j := by
    have sub := ha.trans (Finset.erase_subset _ _)
    have m : insert i (insert j A) ⊆ insert i I :=
      Finset.insert_subset_insert i (Finset.insert_subset hj sub)
    exact second h p hp x A i j (ne_of_mem_of_not_mem hj hi).symm (fun e => hi (sub e))
      (fun e => Finset.notMem_erase _ _ (ha e)) (fun _ z _ w => sep _ (m z) _ (m w))
  refine (avg_change (fun j hj => prod_unit hs (hu j hj)) (fun j hj => prod_unit hs (hv j hj))
    d).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases e : u j = v j
  · rw [e,sub_self,abs_zero,zero_mul]
    positivity
  have a := prod_unit hs (hu j hj)
  have c := prod_unit hs (hv j hj)
  have y : |s*u j-s*v j| ≤ 1 := abs_le.mpr ⟨by linarith [a.1,c.2],by linarith [a.2,c.1]⟩
  have w : t ≤ sepDist p (x j) (x i) := le_of_not_gt (mt (same j hj) e)
  unfold B
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) hb) (abs_nonneg _)) ?_
  exact (mul_le_of_le_one_left (by positivity) y).trans (inv_anti₀
    (by positivity) (pow_le_pow_left₀ ht.le (by linarith) 6))

def radiusWeight (Z : Patch) (t : ℝ) (v : Lattice) := fall (t/2) t ‖Z v‖

lemma radius_mem (Z : Patch) (t : ℝ) (v : Lattice) : radiusWeight Z t v ∈ Icc (0:ℝ) 1 :=
  step_unit _

lemma radius_small {Z : Patch} {t : ℝ} (ht : 0 < t) {v : Lattice}
    (h : radiusWeight Z t v ≠ 0) : ‖Z v‖ < t := by
  by_contra! d
  have e := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr d) (by linarith : 0 ≤ t-t/2)
  simp [radiusWeight,fall,step01,stepFn,not_lt.mpr e] at h

lemma rank_trim {J : Finset ι} (sub : J ⊆ I) (u : ι → ℝ) (f : Finset ι → ℝ)
    (h : ∀ i ∈ I, i ∉ J → u i = 0) : rank I u f = rank J u f := by
  unfold rank
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t =>
    avg_trim sub _ f fun i hi n => by rw [h i hi n,mul_zero])

lemma insertion_rank (Z : Patch) (zero : Z 0 = 0) (U : Correction) (I : Finset Lattice)
    (t : ℝ) :
    insertion U I t Z = rank I (radiusWeight Z t) (increment none U Z 0) := by
  unfold increment
  simp only [sampleAt,Finset.image_insert,rep,id,zero]
  rfl

lemma offset_steps {d e : ℝ} (h : d ≤ e) : offsets d ⊆ offsets e :=
  fun _ hv => mem_offsets.mpr ⟨(mem_offsets.mp hv).1,(mem_offsets.mp hv).2.trans h⟩

lemma offset_trim {Z : Patch} (zero : Z 0 = 0) {R t : ℝ} (hr : 0 < R) (ht : 0 < t)
    (d : ∀ v, ‖Rigid.T v‖ ≤ R*‖Z v‖) (U : Correction) :
    insertion U (offsets (R*(2*t))) t Z = insertion U (offsets (R*t)) t Z := by
  rw [insertion_rank Z zero,insertion_rank Z zero]
  apply rank_trim (offset_steps (by nlinarith))
  intro i hi ne
  by_contra e
  exact ne (mem_offsets.mpr ⟨(mem_offsets.mp hi).1,(d i).trans
    (mul_le_mul_of_nonneg_left (radius_small ht e).le hr.le)⟩)

def value (R : ℝ) (U : Correction) (Z : Patch) (k : ℕ) :=
  insertion U (offsets (R*2^k)) (2^k) Z

lemma collapse {Z : Patch} (zero : Z 0 = 0) {R : ℝ} (hr : 0 < R)
    (d : ∀ v, ‖Rigid.T v‖ ≤ R*‖Z v‖) (U : Correction) (K : ℕ) :
    ∑ k ∈ Finset.range (K+1), Concrete.phi U (offsets (R*2^k)) k Z = value R U Z K := by
  induction K with
  | zero => simp [Concrete.phi,value]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Concrete.phi,ite_eq_right (Nat.succ_ne_zero _),pow_succ',
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),offset_trim zero hr (by positivity) d,
      value,add_sub_cancel,value,pow_succ']

end Orient.Evo.Low
