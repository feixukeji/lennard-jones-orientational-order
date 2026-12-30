import Orient.Vib.Rank
import Orient.Vib.Marks

noncomputable section
open MeasureTheory hiding average
open LJ hiding phi
open Finset Orient.Concrete
open scoped Classical
namespace Orient.Vib

lemma step_unit (x : ℝ) : step01 x ∈ Set.Icc (0:ℝ) 1 := by
  have pos (t : ℝ) : 0 ≤ stepFn t := by unfold stepFn; split <;> positivity
  have a := pos x
  have b := pos (1-x)
  unfold step01
  exact ⟨div_nonneg a (add_nonneg a b),div_le_one_of_le₀ (by linarith) (add_nonneg a b)⟩

lemma fall_one {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : fall a b x = 1 := by
  have h : 1 ≤ (b-x)/(b-a) := (one_le_div (by linarith)).mpr (by linarith)
  simp [fall,step01,stepFn,show 0 < (b-x)/(b-a) by linarith,
    show ¬ 0 < 1-(b-x)/(b-a) by linarith]

lemma fall_zero {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : fall a b x = 0 := by
  have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le)
  simp [fall,step01,stepFn,not_lt.mpr h]

lemma retention {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (a b x : ℝ) :
    p*fall a b x ∈ Set.Icc (0:ℝ) 1 := by
  have r : fall a b x ∈ Set.Icc (0:ℝ) 1 := step_unit _
  exact ⟨mul_nonneg hp.1 r.1,(mul_le_of_le_one_right hp.1 r.2).trans hp.2⟩

def integrand (U : Correction) (V : Finset Lattice) (t : ℝ) (z : Patch) (p : ℝ) :=
  average V (fun i => p*fall (t/2) t ‖z i‖) (rootDiff U z)

lemma insertion_eq (U : Correction) (V : Finset Lattice) (t : ℝ) (z : Patch) :
    insertion U V t z = ∫ p in Set.Icc (0:ℝ) 1, integrand U V t z p := rfl

lemma integrable_rank (U : Correction) (V : Finset Lattice) (t : ℝ) (z : Patch) :
    IntegrableOn (integrand U V t z) (Set.Icc (0:ℝ) 1) :=
  (average_cont V (rootDiff U z) (p := fun p i => p*fall (t/2) t ‖z i‖)
    (fun _ => continuous_id.mul continuous_const)).integrableOn_Icc

lemma insertion_sub (U W : Correction) (V : Finset Lattice) (t : ℝ) (z : Patch) :
    insertion (U-W) V t z = insertion U V t z - insertion W V t z := by
  have h : rootDiff (U-W) z = fun S => rootDiff U z S - rootDiff W z S := by
    funext S
    simp only [rootDiff,listed,Pi.sub_apply]; ring
  simp only [insertion_eq]
  rw [← integral_sub (integrable_rank U V t z) (integrable_rank W V t z)]
  simp only [integrand,h,average_sub]

lemma phi_sub (U W : Correction) (V : Finset Lattice) (k : ℕ) (z : Patch) :
    phi (U-W) V k z = phi U V k z - phi W V k z := by
  simp only [phi,insertion_sub]
  split <;> ring

lemma phi_sum (U : Correction) (V : Finset Lattice) (k : ℕ) (z : Patch) :
    ∑ j ∈ range (k+1), phi U V j z = insertion U V (2^k) z := by
  induction k with
  | zero => simp [phi]
  | succ k ih =>
    rw [sum_range_succ,ih,phi,ite_eq_right (Nat.succ_ne_zero _),pow_succ,
      mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    ring

private lemma translated {η L : ℝ} {U : Correction} (h : Regular η L U)
    (z : Patch) {S : Finset Lattice} (sep : Apart η z S) (x : Plane) :
    listed U (fun i => z i-x) S = listed U z S := by
  have a : separated none η (S.image fun i => (z i,(∅:Bits))) := by
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact sep i hi j hj (by rintro rfl; contradiction)
  have e := h.2.1 _ a (IsometryEquiv.addRight (-x))
  rw [image_image] at e
  simp only [listed,sub_eq_add_neg]
  exact e

/-- Full-radius finite-cloud identity; the inner lists are in coordinates
relative to the current root. -/
theorem finite_expansion {η L : ℝ} {U : Correction} (h : Regular η L U)
    (z : Patch) (S : Finset Lattice) (sep : Apart η z S) (k : ℕ)
    (cover : ∀ i ∈ S, ∀ j ∈ S, ‖z j-z i‖ ≤ 2^k/2) :
    ∑ i ∈ S, ∑ j ∈ range (k+1), phi U (S.erase i) j (fun v => z v-z i) =
      listed U z S := by
  have a := rank_expansion S (listed U z)
  rw [show listed U z ∅ = 0 by simp [listed,h.1],sub_zero] at a
  rw [← a]
  apply sum_congr rfl
  intro i hi
  rw [phi_sum,ranked,insertion]
  let y : Patch := fun v => z v-z i
  have d (A : Finset Lattice) (hA : A ⊆ S) : listed U y A = listed U z A :=
    translated h z (fun u hu v hv => sep _ (hA hu) _ (hA hv)) _
  congr 1
  funext p
  have r : average (S.erase i) (fun j => p*fall (2^k/2) (2^k) ‖y j‖) (rootDiff U y) =
      average (S.erase i) (fun _ => p) (rootDiff U y) := by
    apply sum_congr rfl
    intro A _
    congr 1
    refine prod_congr rfl fun v hv => ?_
    dsimp only [y]
    rw [fall_one (show (2:ℝ)^k/2 < 2^k from half_lt_self (by positivity))
      (cover i hi _ (mem_of_mem_erase hv)),mul_one]
  refine r.trans ?_
  refine (average_congr (I := S.erase i) (fun _ => p)
    (g := fun A => listed U z (insert i A) - listed U z A) ?_).trans ?_
  swap
  · unfold delta
    congr! 6
  intro A hA
  have g := hA.trans (erase_subset _ _)
  rw [← d _ (insert_subset hi g),← d _ g]
  simp [rootDiff,listed,y]

end Orient.Vib
