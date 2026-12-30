import Orient.Thin.Tensor

open LJ Finset
noncomputable section
namespace Orient.Thin.Cluster

variable {k : ℕ}

def productSector (F : Fin k → Plane → ℝ) : SectorFn k :=
  fun x A => ∏ i ∈ A, F i (x i)

def coordinate (i : Fin k) (f : Plane → ℝ) : SectorFn k :=
  fun x A => if i ∈ A then f (x i) else 1

-- After a deletion the value at an absent coordinate need no longer be 1.
private lemma delta_prod_of_local (L : Grid k) (G : Fin k → SectorFn k)
    (hG : ∀ i (z w : Args k) (B C : Finset (Fin k)),
      z i = w i → (i ∈ B ↔ i ∈ C) → G i z B = G i w C)
    (x : Args k) (A : Finset (Fin k)) :
    delta L (fun z B => ∏ i, G i z B) x A =
      ∏ i : Fin k, delta (L.filter (fun q => decide (q.1.1 = i))) (G i) x A := by
  induction L generalizing G with
  | nil => rfl
  | cons q L ih =>
    let U (i : Fin k) := if q.1.1 = i then endpoints q (G i) else G i
    have step : endpoints q (fun z B => ∏ i, G i z B) = fun z B => ∏ i, U i z B := by
      funext z B
      have factor (y : Args k) (C : Finset (Fin k))
          (h : ∀ i, i ≠ q.1.1 → G i y C = G i z B) :
          (∏ i, G i y C) = G q.1.1 y C * ∏ i ∈ univ.erase q.1.1, U i z B := by
        rw [← mul_prod_erase _ _ (mem_univ q.1.1)]
        refine congrArg (_ * ·) (prod_congr rfl fun i hi => ?_)
        have hi' := (mem_erase.mp hi).1
        simpa only [U, ite_eq_right hi'.symm] using h i hi'
      have hu (i : Fin k) (hi : i ≠ q.1.1) : G i (z + shift q) B = G i z B := by
        refine hG i _ _ _ _ ?_ Iff.rfl
        cases h : q.1.2 <;> simp [shift, h, dir, Function.update_of_ne hi]
      have hl (i : Fin k) (hi : i ≠ q.1.1) : G i z (omitAt q B) = G i z B := by
        refine hG i _ _ _ _ rfl ?_
        unfold omitAt
        split <;> simp [hi]
      rw [endpoints, factor _ _ hu, factor _ _ hl,
        ← mul_prod_erase _ (fun i => U i z B) (mem_univ q.1.1),
        ← sub_mul, ← div_mul_eq_mul_div]
      simp only [U, ite_true, endpoints]
    have hU (i : Fin k) (z w : Args k) (B C : Finset (Fin k))
        (hz : z i = w i) (hB : i ∈ B ↔ i ∈ C) : U i z B = U i w C := by
      unfold U
      split
      · have hs : (z + shift q) i = (w + shift q) i := by simp only [Pi.add_apply, hz]
        have ho : i ∈ omitAt q B ↔ i ∈ omitAt q C := by
          unfold omitAt
          split <;> simp [hB]
        rw [endpoints, endpoints, hG i _ _ _ _ hs hB, hG i _ _ _ _ hz ho]
      · exact hG i z w B C hz hB
    rw [delta, step, ih U hU]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : q.1.1 = i <;> simp [hi, U, delta]

theorem delta_product (L : Grid k) (F : Fin k → Plane → ℝ)
    (x : Args k) (A : Finset (Fin k)) :
    delta L (productSector F) x A =
      ∏ i : Fin k, delta (L.filter (fun q => decide (q.1.1 = i))) (coordinate i (F i)) x A := by
  have e : productSector F = fun z B => ∏ i, coordinate i (F i) z B := by
    funext z B
    simp only [productSector, coordinate, ← prod_filter, filter_mem_eq_inter, univ_inter]
  rw [e]
  refine delta_prod_of_local L (fun i => coordinate i (F i)) ?_ x A
  intro i z w B C hz hB
  simp [coordinate, hz, hB]

end Orient.Thin.Cluster
