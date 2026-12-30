import Order.BitMass

noncomputable section
open LJ Real Finset
open scoped Classical ENNReal
namespace Orient.Rec

def zeros (r : Run) (j : ℕ) (p : Period) (b : Record) (y : b.Space) :
    Finset (b.Label × Fin (r.a.topBit j+1)) :=
  ((univ : Finset (Fin b.free × Fin (r.a.topBit j+1))).filter
    (fun u => deep r j p b y u.1 u.2.val)).image fun u => (Sum.inr u.1,u.2)

theorem wall_product {B : Book} {r : Run} {j : ℕ} {p : Period} {b : Record} {y x : b.Space}
    (t : b.Label × Fin (r.a.topBit j+1) → ℝ)
    (eq : ∀ i (k : Fin (r.a.topBit j+1)), deep r j p b y i k.val →
      1-t (Sum.inr i,k) = ((B.tests j p b i k.val).map (fun f => wallWeight (f x))).prod)
    (ok : ∀ i (k : Fin (r.a.topBit j+1)), deep r j p b y i k.val →
      ∀ f ∈ B.tests j p b i k.val, f x < 1) :
    let L := B.walls r j p b y
    (∀ i : Fin L.length, L.get i x ≠ ⊤) ∧
    (∏ i ∈ zeros r j p b y, (1-t i)) =
      exp (-(∑ i : Fin L.length, (L.get i x).toReal)) := by
  intro L
  have finite (g) (hg : g ∈ L) : g x ≠ ⊤ := by
    simp only [L, Book.walls, List.mem_flatMap] at hg
    obtain ⟨i, _, k, hk, hg⟩ := hg
    split at hg
    · rename_i hd
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      have lt := ok i ⟨k, List.mem_range.mp hk⟩ hd f hf
      change wall (f x) ≠ ⊤
      rw [wall, ite_eq_left lt]
      split <;> simp
    contradiction
  have fin (i : Fin L.length) := finite _ (List.get_mem L i)
  refine ⟨fin, ?_⟩
  let F (g : b.Space → ℝ≥0∞) := if g x = ⊤ then (0:ℝ) else exp (-(g x).toReal)
  have flat {α : Type} (xs : List α) (g : α → List (b.Space → ℝ≥0∞)) :
      ((xs.flatMap g).map F).prod = (xs.map fun i => ((g i).map F).prod).prod := by
    rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    rfl
  have range_prod (n : ℕ) (f : ℕ → ℝ) :
      ((List.range n).map f).prod = ∏ k ∈ range n, f k := by
    rw [← List.map_coe_finRange_eq_range, List.map_map, ← Fin.prod_univ_def]
    exact Fin.prod_univ_eq_prod_range f n
  have inj : Function.Injective (fun u : Fin b.free × Fin (r.a.topBit j+1) =>
      ((Sum.inr u.1 : b.Label), u.2)) :=
    fun _ _ h => Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have product : (∏ i ∈ zeros r j p b y, (1-t i)) = (L.map F).prod := by
    unfold zeros L Book.walls
    rw [prod_image inj.injOn, prod_filter, Fintype.prod_prod_type, flat, ← Fin.prod_univ_def]
    refine prod_congr rfl fun i _ => ?_
    rw [flat, range_prod, ← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun k _ => ?_
    by_cases hd : deep r j p b y i k.val
    · simp only [ite_eq_left hd, List.map_map]
      exact eq i k hd
    simp only [ite_eq_right hd, List.map_nil, List.prod_nil]
  have indexed : (L.map F).prod = ∏ i : Fin L.length, F (L.get i) := by
    rw [← List.prod_ofFn]
    exact congrArg List.prod ((congrArg (List.map F) (List.ofFn_get L)).symm.trans List.map_ofFn)
  rw [product, indexed, ← sum_neg_distrib, Real.exp_sum]
  exact prod_congr rfl fun i _ => ite_eq_right (fin i)

end Orient.Rec
