import Order.DeltaProduct

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Thin.Cluster

variable {k : ℕ}

def column (L : Grid k) (i : Fin k) := L.filter fun q => decide (q.1.1 = i)

def columnValue (L : Grid k) (x : Args k) (A : Finset (Fin k)) (i : Fin k) (f : Plane → ℝ) :=
  delta (column L i) (coordinate i f) x A

theorem factor_activity {ι α : Type} [LinearOrder α] (w : Window) (β η : ℝ)
    (p : Period) (x : Args k) (A : Finset (Fin k)) (y : ι → Plane)
    (a : ι) (t : Fin k ⊕ ι → α) (L : Grid k) :
    let T := touched (L.map Prod.fst)
    let U := A \ T
    let f := fun z => pair w.m w.n β p (z-y a)
    let g := fun i z => f z * (if t (.inl i) < t (.inr a) then edge η p z (y a) else 1)
    delta L (fun z B => activity w β η p z B y a t) x A =
      external w β p x U (y a) *
        ((∏ i ∈ T, columnValue L x A i f) - ∏ i ∈ T, columnValue L x A i (g i)) +
      activity w β η p x U y a t * ∏ i ∈ T, columnValue L x A i (g i) := by
  intro T U f g
  have hact (z : Args k) (B : Finset (Fin k)) :
      activity w β η p z B y a t =
        productSector (fun _ => f) z B - productSector g z B := by
    simp only [activity, external, rejectAt, productSector, g, f, prod_mul_distrib,
      mul_sub, mul_one]
  have split_prod (F : Fin k → Plane → ℝ) :
      delta L (productSector F) x A =
        productSector F x U * ∏ i ∈ T, columnValue L x A i (F i) := by
    rw [delta_product]
    change (∏ i, columnValue L x A i (F i)) = _
    rw [← prod_sdiff (subset_univ T)]
    refine congrArg (· * ∏ i ∈ T, columnValue L x A i (F i)) ?_
    calc
      _ = ∏ i ∈ univ \ T, coordinate i (F i) x A := by
        refine prod_congr rfl fun i hi => ?_
        have hnil : column L i = [] := by
          refine List.filter_eq_nil_iff.mpr fun q hq hqi => (mem_sdiff.mp hi).2 ?_
          exact List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨q.1, List.mem_map.mpr ⟨q, hq, rfl⟩, of_decide_eq_true hqi⟩)
        rw [columnValue, hnil, delta]
      _ = productSector F x U := by
        have hU : (univ \ T) ∩ A = U := by ext i; simp [U, and_comm]
        simp only [coordinate, ← prod_filter, filter_mem_eq_inter, hU, productSector]
  have hext : external w β p x U (y a) = productSector (fun _ => f) x U := rfl
  simp only [hact, delta_sub, split_prod, hext]
  ring

theorem telescope_activity {ι : Type} (T : Finset ι) (F G d : ι → ℝ)
    (b c : ℝ) (hc : 0 ≤ c) (hd : ∀ i ∈ T, 0 ≤ d i)
    (hf : ∀ i ∈ T, |F i| ≤ d i) (hg : ∀ i ∈ T, |G i| ≤ d i)
    (hfg : ∀ i ∈ T, |b * (F i - G i)| ≤ c * d i) :
    |b * ((∏ i ∈ T, F i) - ∏ i ∈ T, G i)| ≤ T.card * c * ∏ i ∈ T, d i := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    simp only [forall_mem_insert] at hd hf hg hfg
    have hF : |∏ j ∈ T, F j| ≤ ∏ j ∈ T, d j := by
      rw [Finset.abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) hf.2
    rw [prod_insert hi, prod_insert hi, prod_insert hi, card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one]
    calc
      _ = |b * (F i - G i) * (∏ j ∈ T, F j) +
          G i * (b * ((∏ j ∈ T, F j) - ∏ j ∈ T, G j))| := by congr 1; ring
      _ ≤ c * d i * (∏ j ∈ T, d j) + d i * (T.card * c * ∏ j ∈ T, d j) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul (G i)]
        exact add_le_add (mul_le_mul hfg.1 hF (abs_nonneg _) (mul_nonneg hc hd.1))
          (mul_le_mul hg.1 (ih hd.2 hf.2 hg.2 hfg.2) (abs_nonneg _) hd.1)
      _ = _ := by ring

end Orient.Thin.Cluster
