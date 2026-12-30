import Order.WeightedSubtraction

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete Swap.Str

variable {D : Finset Lattice} {ζ : Lattice → ℝ}

lemma relative_mass (pos : 0 < weightSum D ζ) (size : D.card ≤ 4*weightSum D ζ)
    (unit : ∀ v, ζ v^2 ≤ 1) (P : Patch) (a : Plane) :
    mass₂ D (relativeField D ζ P) ≤ 34*mass₂ D (fun v => P v-a) := by
  let X : Patch := fun v => P v - a
  have weighted : ‖∑ v ∈ D, ζ v^2 • X v‖^2 ≤ D.card * mass₂ D X := by
    refine (Swap.Str.sq_sum D (fun v => ζ v^2 • X v)).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine sum_le_sum fun v _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (unit v)
  have center : D.card * ‖cutMean D ζ X‖^2 ≤ 16*mass₂ D X := by
    have ratio : (D.card:ℝ) / weightSum D ζ ≤ 4 := (div_le_iff₀ pos).mpr size
    have nn : 0 ≤ mass₂ D X := sum_nonneg fun _ _ => sq_nonneg _
    rw [cutMean, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left weighted (sq_nonneg _))
      (Nat.cast_nonneg _)).trans ?_
    calc
      _ = ((D.card:ℝ) / weightSum D ζ)^2 * mass₂ D X := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) ratio 2).trans_eq (by norm_num)) nn
  have tri := sum_le_sum (s := D) fun v _ => tri_sq (P v) a (cutMean D ζ P)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, norm_sub_rev a, ← cut_shift pos P a] at tri
  refine tri.trans ?_
  change 2*mass₂ D X + D.card*(2*‖cutMean D ζ X‖^2) ≤ 34*mass₂ D X
  linarith only [center]

lemma collar_scatter {r h : ℕ} (hr : 0 < r) (P : Patch) :
    let S := enlarged r h
    mass₂ S (fun v => P v - Concrete.mean S P) ≤
      4*((r:ℝ)+2*h)^2 * gradient S P := by
  intro S
  let J := Ico (-(h:ℤ)) ((r:ℤ)+h)
  have interval : Swap.Str.Interval J := by
    intro a ha b hb k lo hi
    exact mem_Ico.mpr ⟨(mem_Ico.mp ha).1.trans lo, hi.trans_lt (mem_Ico.mp hb).2⟩
  have length : J.card = r+2*h := by
    unfold J
    rw [Int.card_Ico]
    omega
  have pos : 0 < (S.card:ℝ) := by
    unfold S
    rw [enlarged_card]
    positivity
  have bound := le_of_mul_le_mul_left ((Swap.Str.scatter S P).trans
    (path_sum interval interval P)) pos
  rw [length, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at bound
  exact bound.trans_eq (by unfold S enlarged J; ring)

end Orient.Vib.Block
