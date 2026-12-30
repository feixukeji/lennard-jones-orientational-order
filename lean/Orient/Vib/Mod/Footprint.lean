import Orient.Vib.Mod.LongWall

/-! Counting the coordinates in the support of one wall. The cutoff
estimate is stated in terms of its oscillation on that support. -/
noncomputable section
open LJ hiding box
open Finset hiding box
open Orient.Concrete Orient.Vib.FinVol
open scoped Classical
namespace Orient.Vib.Mod

variable {k m M : ℕ}

def footprint (p : Idx M k) :=
  let h := (Nat.zero_le _).trans_lt p.1.1.isLt
  (box (4*2^p.2.1.val)).image (fun v => translation h v p.1)

lemma in_footprint (i : Sites M) (p : Idx M k) :
    i ∈ footprint p ↔ p ∈ incident i k := by
  simp only [footprint,incident,mem_filter,mem_univ,true_and,nearRoots,mem_image,
    Equiv.symm_apply_eq]
  simp only [eq_comm]

lemma footprint_size (p : Idx M k) :
    ((footprint p).card:ℝ) ≤ 81*((2:ℝ)^p.2.1.val)^2 := by
  have q (n : ℕ) : (box n).card = (2*n+1)^2 := by
    rw [box,card_product,Int.card_Icc,show (↑n+1-(-(n:ℤ))).toNat = 2*n+1 by omega,pow_two]
  refine le_trans (Nat.cast_le.mpr (card_image_le (s := box (4*2^p.2.1.val)))) ?_
  rw [q]
  push_cast
  rw [show (81:ℝ) = 9^2 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p.2.1.val)]) _

def Twice (r : Fin m → Sites M) := ∀ i, (univ.filter fun j => r j = i).card ≤ 2

lemma coordinate_count {r : Fin m → Sites M} (h : Twice r) (p : Idx M k) :
    ((univ.filter fun j => p ∈ incident (r j) k).card:ℝ) ≤
      162*((2:ℝ)^p.2.1.val)^2 := by
  simp_rw [← in_footprint]
  rw [← sum_card_fiberwise_eq_card_filter univ (footprint p) r]
  have e := sum_le_sum (s := footprint p) (fun i _ => h i)
  rw [sum_const,smul_eq_mul] at e
  refine (Nat.cast_le.mpr e).trans ?_
  push_cast
  linarith [footprint_size p]

def Oscillation (s : ℝ) (ζ : Fin m → ℝ) (r : Fin m → Sites M) (p : Idx M k) :=
  ∀ i j, p ∈ incident (r i) k → p ∈ incident (r j) k →
    (ζ i-ζ j)^2 ≤ s*((2:ℝ)^p.2.1.val)^2

variable {ι : Type} {S : Finset ι} {r : Fin m → Sites M} {s : ℝ} {ζ : Fin m → ℝ}
    {a : Params}

def impact (ζ : Fin m → ℝ) (i : Fin m) (Y : Fin m → Vec 4) :=
  if Y i = 0 then 0 else ∑ j ∈ univ.filter (fun j => Y j ≠ 0), (ζ i-ζ j)^2

lemma impact_nn (i : Fin m) (Y : Fin m → Vec 4) : 0 ≤ impact ζ i Y := by
  unfold impact; split <;> positivity

lemma impact_bound (h : Twice r) (p : Idx M k) (hs : 0 ≤ s) (hw : Oscillation s ζ r p)
    {Y : Fin m → Vec 4} (hy : ∀ j, Y j ≠ 0 → p ∈ incident (r j) k) (i : Fin m) :
    impact ζ i Y ≤ 162*s*((2:ℝ)^p.2.1.val)^4 := by
  unfold impact
  split
  · positivity
  rename_i hi
  let T := univ.filter (fun j => Y j ≠ 0)
  have sub : T ⊆ univ.filter fun j => p ∈ incident (r j) k :=
    fun j hj => mem_filter.mpr ⟨mem_univ _,hy j (mem_filter.mp hj).2⟩
  have q := (Nat.cast_le.mpr (card_le_card sub)).trans (coordinate_count h p)
  refine (sum_le_sum (s := T) fun j hj => hw i j (hy i hi) (hy j (mem_filter.mp hj).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right q (by positivity)).trans_eq (by ring)

lemma weighted_impact (h : Twice r) (hs : 0 ≤ s) (n : ℕ) (x : Vec (dim M))
    (g : ι → Idx M k) (inj : Set.InjOn g ↑S) (hw : ∀ j ∈ S, Oscillation s ζ r (g j))
    (Y : ι → Fin m → Vec 4) (hy : ∀ j ∈ S, ∀ i, Y j i ≠ 0 → g j ∈ incident (r i) k)
    (i : Fin m) :
    ∑ j ∈ S, strength a n (g j) x * impact ζ i (Y j) ≤
      162*s*multiplierAt a n k 4 (r i) x := by
  classical
  let T := S.filter fun j => Y j i ≠ 0
  have sub : T.image g ⊆ incident (r i) k := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact hy _ (mem_filter.mp hj).1 _ (mem_filter.mp hj).2
  rw [← sum_subset (show T ⊆ S from filter_subset _ _) (by
    intro j hj he
    have z : Y j i = 0 := by by_contra u; exact he (mem_filter.mpr ⟨hj,u⟩)
    simp [impact,z])]
  unfold multiplierAt
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun j _ _ =>
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (strength_nn _ _ _ _)))
  rw [sum_image (inj.mono (Finset.coe_subset.mpr (filter_subset _ _)))]
  apply sum_le_sum
  intro j hj
  have w := (mem_filter.mp hj).1
  exact (mul_le_mul_of_nonneg_left (impact_bound h _ hs (hw j w) (hy j w) i)
    (strength_nn _ _ _ _)).trans_eq (by ring)

end Orient.Vib.Mod
