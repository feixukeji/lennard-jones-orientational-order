import Orient.Vib.Gra.PeriodRoot

/-! Per-root volume and truncation errors (A.1). Bounding the number of
omitted labels by the total number of particles is sufficient here: the
outermost radius is proportional to the period. -/
noncomputable section
open LJ Finset Orient.Concrete
open MeasureTheory hiding average
open scoped Classical
namespace Orient.Vib.Root

variable {ι : Type} {I : Finset ι} {p : Period} {η L δ t : ℝ} {U : Correction}

lemma average_support {f : Finset ι → ℝ} {w : ι → ℝ} {B : ℝ}
    (hp : ∀ i ∈ I, w i ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ B)
    (hf : ∀ S ⊆ I, (∀ i ∈ S, w i ≠ 0) → |f S| ≤ B) :
    |average I w f| ≤ B := by
  let g := fun S => if ∀ i ∈ S, w i ≠ 0 then f S else 0
  have e : average I w f = average I w g := by
    apply sum_congr rfl
    intro S hS
    by_cases h : ∀ i ∈ S, w i ≠ 0
    · rw [show g S = f S from ite_eq_left h]
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    have z : (∏ i ∈ I, if i ∈ S then w i else 1-w i) = 0 :=
      prod_eq_zero (mem_powerset.mp hS hi) (by simp [hi,he])
    rw [z,zero_mul,zero_mul]
  rw [e]
  refine average_bound hp fun S hs => ?_
  unfold g
  split
  · exact hf _ hs ‹_›
  simpa using hb

def weights (x : ι → Plane) (i : ι) (t u : ℝ) (j : ι) :=
  u*fall (t/2) t ‖x j-x i‖

def cost (δ t : ℝ) (m : ℕ) := m*(δ*((t/2)^6)⁻¹) + δ/(1+t)^4

variable {x : ι → Plane} {i : ι}

lemma rank_error (h : small η L δ U) (hp : L ≤ p.L) (r : 8*t ≤ p.L)
    (hd : 0 ≤ δ) (ht : 0 < t) (hi : i ∈ I)
    (sep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → η < sepDist p (x j) (x k))
    (close : ∀ j ∈ I, sepDist p (x j) (x i) < t/2 → ‖x j-x i‖ ≤ t/2)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |average (I.erase i) (fun _ => u) (delta (eval p U x) i) -
      average (I.erase i) (weights x i t u) (delta (eval none U x) i)| ≤
        cost δ t I.card := by
  let J := I.erase i
  let w := weights x i t u
  have prob (j) (_ : j ∈ J) : w j ∈ Set.Icc (0:ℝ) 1 := retention hu _ _ _
  have sub : J ⊆ I := erase_subset _ _
  have a := average_change (I := J) (f := delta (eval p U x) i)
    (p := fun _ => u) (fun _ _ => hu) prob
    (B := fun j => δ*((1+sepDist p (x j) (x i))^6)⁻¹) (by
      intro j hj S hS
      have w := hS.trans (erase_subset _ _)
      have g := insert_subset hi (insert_subset (sub hj) (w.trans sub))
      exact mixed_difference h hp (mem_erase.mp hj).1
        (notMem_mono w (notMem_erase _ _)) (notMem_mono hS (notMem_erase _ _))
        fun j hj k hk => sep _ (g hj) _ (g hk))
  have b : (∑ j ∈ J, |u-w j| * (δ*((1+sepDist p (x j) (x i))^6)⁻¹)) ≤
      I.card*(δ*((t/2)^6)⁻¹) := by
    have e (j) (hj : j ∈ J) :
        |u-w j| * (δ*((1+sepDist p (x j) (x i))^6)⁻¹) ≤ δ*((t/2)^6)⁻¹ := by
      by_cases z : sepDist p (x j) (x i) < t/2
      · unfold w weights
        rw [fall_one (half_lt_self ht) (close _ (sub hj) z),mul_one,sub_self,abs_zero,zero_mul]
        positivity
      have e : |u-w j| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hu.1,hu.2,(prob j hj).1,(prob j hj).2]
      apply (mul_le_of_le_one_left (by positivity) e).trans
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith : t/2 ≤ 1+sepDist p (x j) (x i)) 6)) hd
    refine (sum_le_sum e).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) (by positivity)
  apply (abs_sub_le _ (average J w (delta (eval p U x) i)) _).trans
  apply add_le_add (a.trans b)
  rw [← average_sub]
  apply average_support prob (by positivity)
  intro S hS hs
  have g := insert_subset hi (hS.trans sub)
  refine volume_difference h hp r (notMem_mono hS (notMem_erase _ _)) ?_ ?_
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa using ht.le
    by_contra! h
    exact hs _ hj (by unfold w weights; rw [fall_zero (half_lt_self ht) h.le,mul_zero])
  intro j hj k hk ne
  have a := sep_le p (x j) (x k) 0
  rw [Period.shift,triPoint_zero,map_zero,add_zero] at a
  exact (sep _ (g hj) _ (g hk) ne).trans_le a

def planeRank (U : Correction) (x : ι → Plane) (I : Finset ι) (i : ι) (t : ℝ) :=
  ∫ u in Set.Icc (0:ℝ) 1, average (I.erase i) (weights x i t u) (delta (eval none U x) i)

lemma ranked_plane (h : small η L δ U) (hp : L ≤ p.L) (r : 8*t ≤ p.L)
    (hd : 0 ≤ δ) (ht : 0 < t) (hi : i ∈ I)
    (sep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → η < sepDist p (x j) (x k))
    (close : ∀ j ∈ I, sepDist p (x j) (x i) < t/2 → ‖x j-x i‖ ≤ t/2) :
    |ranked I (eval p U x) i - planeRank U x I i t| ≤ cost δ t I.card := by
  have a := (average_cont (I.erase i) (delta (eval p U x) i) (p := fun u _ => u)
    (fun _ => continuous_id)).integrableOn_Icc (μ := volume) (a := 0) (b := 1)
  have b := (average_cont (I.erase i) (delta (eval none U x) i) (p := weights x i t)
    (fun _ => continuous_id.mul continuous_const)).integrableOn_Icc (μ := volume) (a := 0) (b := 1)
  rw [ranked,planeRank,← integral_sub a b]
  exact avg_integral_bound fun u hu => rank_error h hp r hd ht hi sep close hu

end Orient.Vib.Root
