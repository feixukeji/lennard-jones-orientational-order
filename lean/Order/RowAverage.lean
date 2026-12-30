import Order.CollarWalls

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Mod
open FinVol Cpl

theorem restricted_budget {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {M k : ℕ} {a : Params} {n : ℕ} {A h : ℝ} (ha : 0 < A) (hh : 1 ≤ h)
    (X : Ω → Vec (dim M)) (J : Finset (Idx M k))
    (meas : Measurable X)
    (est : ∀ j ∈ J, Budget P (fun z => strength a n j (X z)^26)
      (A*exp (-h*2^j.2.1.val))) (i : Sites M) :
    Budget P (fun z => localRows a n J i (X z)^26)
      ((24300:ℝ)^26*(A*((8*26+4).factorial:ℝ)*24300)) := by
  have total : ∑ j ∈ incident i k ∩ J, (1/16:ℝ)^j.2.1.val ≤ 24300 :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => by positivity)).trans
      (incidence i k)
  have power (z : Ω) : localRows a n J i (X z)^26 ≤ (24300:ℝ)^26 *
      ∑ j ∈ incident i k ∩ J, (((2:ℝ)^j.2.1.val)^8)^26 * strength a n j (X z)^26 := by
    let f (j : Idx M k) := ((2:ℝ)^j.2.1.val)^(4+4) * strength a n j (X z)
    let w (j : Idx M k) := (1/16:ℝ)^j.2.1.val
    have cancel (j) : w j * f j = ((2:ℝ)^j.2.1.val)^4 * strength a n j (X z) := by
      unfold w f
      rw [pow_add, pow_right_comm _ _ 4, ← mul_assoc, mul_left_comm, ← mul_pow]
      norm_num
    have bound := weighed_pow _ f w
      (fun j => mul_nonneg (by positivity) (strength_nn _ _ j _))
      (fun _ => by unfold w; positivity) total (by decide : 26 ≠ 0)
    simp_rw [cancel] at bound
    simpa only [f, mul_pow, localRows] using bound
  let b := ((8*26+4:ℕ).factorial:ℝ)
  have pay (j) (hj : j ∈ incident i k ∩ J) :
      Budget P (fun z => (((2:ℝ)^j.2.1.val)^8)^26 * strength a n j (X z)^26)
        (A*b*(1/16:ℝ)^j.2.1.val) := by
    refine ((est j (mem_inter.mp hj).2).mul (by positivity)).mono ?_
    rw [mul_left_comm, mul_assoc A b]
    exact mul_le_mul_of_nonneg_left (incidence_decay j.2.1.val 4 26 hh) ha.le
  have budget := ((Budget.sum pay).mono (show _ ≤ A*b*24300 by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left total (by unfold b; positivity))).mul
      (by positivity : 0 ≤ (24300:ℝ)^26)
  have cont : Continuous (localRows a n J i) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (strength_cont _ _ j)
  refine budget.major ?_ power
  exact budget.1.mono_nonneg ((cont.pow 26).measurable.comp meas).aestronglyMeasurable
    (.of_forall fun z => pow_nonneg (localRows_nn a n J i (X z)) 26) (.of_forall power)

end Orient.Vib.Mod
