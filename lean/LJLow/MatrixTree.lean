import LJLow.Forest
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The matrix-tree theorem

For a finite connected graph with Laplacian `Δ` and any vertex `o`,
`det (Δ + e_o e_oᵀ) = tau G` (`det_lap_add_single`).

Proof: the row `x` of the matrix is the sum of `e_x - e_y` over the neighbours `y` of `x`, plus `e_o`
if `x = o`.  By multilinearity the determinant is a sum over maps `f : V → Option V`, where `f x` is
the chosen neighbour, or `none`.  The determinant which belongs to `f` is `1` if following `f` always
ends at `none`, and `0` otherwise; the maps of the first kind correspond to the spanning trees.
-/

namespace LJ.Low

open SimpleGraph Finset Matrix

variable {V : Type*}

/-- Following `f` one never runs into a cycle. -/
def Terminates (f : V → Option V) : Prop := ∃ d : V → ℕ, ∀ x y, f x = some y → d y < d x

lemma terminates_or_trap (f : V → Option V) :
    Terminates f ∨ ∃ Z : Set V, Z.Nonempty ∧ (∀ x ∈ Z, ∃ y ∈ Z, f x = some y) ∧
      ∀ x ∉ Z, ∀ y, f x = some y → y ∉ Z := by
  classical
  let g : Option V → Option V := fun a => a.bind f
  by_cases h : ∀ x, ∃ k, g^[k] (some x) = none
  · left
    refine ⟨fun x => Nat.find (h x), fun x y hxy => ?_⟩
    have h1 := Nat.find_spec (h x)
    obtain ⟨k, hk⟩ : ∃ k, Nat.find (h x) = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      rw [h0] at h1
      simp at h1
    show Nat.find (h y) < Nat.find (h x)
    rw [hk]
    refine Nat.lt_succ_of_le (Nat.find_min' (h y) ?_)
    rw [hk, Function.iterate_succ_apply] at h1
    have : g (some x) = some y := hxy
    rwa [this] at h1
  · right
    push Not at h
    refine ⟨{x | ∀ k, g^[k] (some x) ≠ none}, h, ?_, ?_⟩
    · intro x hx
      have h1 := hx 1
      have h2 : g (some x) = f x := rfl
      rw [Function.iterate_one, h2] at h1
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp h1
      refine ⟨y, fun k => ?_, hy⟩
      have := hx (k + 1)
      rwa [Function.iterate_succ_apply, h2, hy] at this
    · intro x hx y hxy hy
      refine hx fun k => ?_
      rcases k with _ | k
      · simp
      · have h2 : g (some x) = some y := hxy
        rw [Function.iterate_succ_apply, h2]
        exact hy k

set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

variable [Fintype V] [DecidableEq V]

/-- The matrix with the rows `e_x - e_{f x}`, where `e_none = 0`. -/
def mapMatrix (f : V → Option V) : Matrix V V ℝ := fun x y =>
  (if x = y then 1 else 0) - if f x = some y then 1 else 0

lemma det_mapMatrix_of_terminates {f : V → Option V} (h : Terminates f) :
    (mapMatrix f).det = 1 := by
  obtain ⟨d, hd⟩ := h
  have hself : ∀ x, f x ≠ some x := fun x hx => lt_irrefl _ (hd x x hx)
  rw [Matrix.det_apply, Finset.sum_eq_single 1]
  · simp [mapMatrix, hself]
  · intro σ _ hσ
    -- some factor vanishes
    suffices h : ∃ i, mapMatrix f (σ i) i = 0 by
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (f := fun i => mapMatrix f (σ i) i) (Finset.mem_univ i) hi, smul_zero]
    by_contra hn
    push Not at hn
    have h1 : ∀ i, σ i = i ∨ d i < d (σ i) := by
      intro i
      by_cases h : σ i = i
      · exact Or.inl h
      · right
        have := hn i
        simp only [mapMatrix, h, ite_false, zero_sub, ne_eq, neg_eq_zero, ite_eq_right_iff,
          one_ne_zero, imp_false, not_not] at this
        exact hd _ _ this
    have h2 : ∑ i, d (σ i) = ∑ i, d i := Equiv.sum_comp σ d
    refine hσ (Equiv.ext fun i => ?_)
    rcases h1 i with h | h
    · exact h
    · exfalso
      have : ∑ i, d i < ∑ i, d (σ i) := Finset.sum_lt_sum
        (fun j _ => (h1 j).elim (fun h => by rw [h]) le_of_lt) ⟨i, Finset.mem_univ i, h⟩
      omega
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma det_mapMatrix_of_not_terminates {f : V → Option V} (h : ¬ Terminates f) :
    (mapMatrix f).det = 0 := by
  classical
  obtain ⟨Z, ⟨x0, hx0⟩, hZ1, hZ2⟩ := (terminates_or_trap f).resolve_left h
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun x => if x ∈ Z then 1 else 0, fun h => ?_, ?_⟩
  · have := congrFun h x0
    simp [hx0] at this
  · ext x
    simp only [Matrix.mulVec, dotProduct, mapMatrix, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    have e1 : ∀ x, ∑ y, (if x = y then (1 : ℝ) else 0) * (if y ∈ Z then 1 else 0) =
        if x ∈ Z then 1 else 0 := by
      intro x
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [e1]
    by_cases hx : x ∈ Z
    · obtain ⟨y, hy, hxy⟩ := hZ1 x hx
      simp only [hxy, Option.some.injEq]
      rw [e1, ite_eq_left hx, ite_eq_left hy, sub_self]
    · cases hf : f x with
      | none => simp [hx]
      | some y =>
        simp only [Option.some.injEq]
        rw [e1, ite_eq_right hx, ite_eq_right (hZ2 x hx y hf), sub_self]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (o : V)

/-- The admissible values of `f x`. -/
def targets (x : V) : Finset (Option V) :=
  (G.neighborFinset x).image some ∪ if x = o then {none} else ∅

lemma mem_targets {x : V} {t : Option V} :
    t ∈ targets G o x ↔ (∃ y, t = some y ∧ G.Adj x y) ∨ (t = none ∧ x = o) := by
  unfold targets
  split_ifs with h <;> simp [h, eq_comm, and_comm, or_comm]

/-- The Laplacian with a unit mass at `o`. -/
def lapO : Matrix V V ℝ := G.lapMatrix ℝ + Matrix.diagonal fun x => if x = o then 1 else 0

lemma lapO_row (x : V) : lapO G o x = ∑ t ∈ targets G o x, fun y =>
    (if x = y then (1 : ℝ) else 0) - if t = some y then 1 else 0 := by
  ext y
  rw [Finset.sum_apply, targets, Finset.sum_union]
  · rw [Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    simp only [lapO, Matrix.add_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      Finset.sum_sub_distrib, Option.some.injEq, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    · congr 1
      · by_cases h : x = y <;> simp [h]
      · simp [SimpleGraph.mem_neighborFinset]
    · by_cases h : x = o <;> simp [h]
  · rw [Finset.disjoint_left]
    intro t ht
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
    split_ifs <;> simp

open Classical in
/-- Expansion of the determinant over the maps `f`. -/
lemma det_lapO_eq_card : (lapO G o).det =
    (((Fintype.piFinset (targets G o)).filter Terminates).card : ℝ) := by
  have h1 : (lapO G o).det = Matrix.detRowAlternating (R := ℝ) (fun x => lapO G o x) := rfl
  have h2 : (fun x => lapO G o x) = fun x => ∑ t ∈ targets G o x, fun y =>
      (if x = y then (1 : ℝ) else 0) - if t = some y then 1 else 0 := funext (lapO_row G o)
  rw [h1, h2]
  have h3 := (Matrix.detRowAlternating (R := ℝ) (n := V)).toMultilinearMap.map_sum_finset
    (fun x (t : Option V) => fun y => (if x = y then (1 : ℝ) else 0) - if t = some y then 1 else 0)
    (targets G o)
  refine h3.trans ?_
  have h4 : ∀ f : V → Option V, (Matrix.detRowAlternating (R := ℝ) (n := V)).toMultilinearMap
      (fun x => fun y => (if x = y then (1 : ℝ) else 0) - if f x = some y then 1 else 0) =
      if Terminates f then 1 else 0 := by
    intro f
    split_ifs with h
    · exact det_mapMatrix_of_terminates h
    · exact det_mapMatrix_of_not_terminates h
  rw [Finset.sum_congr rfl fun f _ => h4 f, Finset.sum_boole]

/-! ### Maps and trees -/

variable {G o}

lemma exists_closer {T : SimpleGraph V} (hT : T.Connected) {x : V} (hx : x ≠ o) :
    ∃ y, T.Adj x y ∧ T.dist y o + 1 = T.dist x o := by
  obtain ⟨p, hp⟩ := hT.exists_walk_length_eq_dist x o
  cases p with
  | nil => exact (hx rfl).elim
  | @cons _ y _ h q =>
    refine ⟨y, h, ?_⟩
    rw [Walk.length_cons] at hp
    have h1 := T.dist_le q
    have h2 : T.dist x o ≤ T.dist y o + 1 := by
      obtain ⟨q', hq'⟩ := hT.exists_walk_length_eq_dist y o
      have := T.dist_le (Walk.cons h q')
      rwa [Walk.length_cons, hq'] at this
    omega

lemma closer_unique {T : SimpleGraph V} (hT : T.IsTree) {x y z : V} (hy : T.Adj x y)
    (hyd : T.dist y o + 1 = T.dist x o) (hz : T.Adj x z) (hzd : T.dist z o + 1 = T.dist x o) :
    y = z := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist y o
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist z o
  have h1 : (Walk.cons hy p).IsPath := Walk.isPath_of_length_eq_dist _ (by
    rw [Walk.length_cons, hp, hyd])
  have h2 : (Walk.cons hz q).IsPath := Walk.isPath_of_length_eq_dist _ (by
    rw [Walk.length_cons, hq, hzd])
  have h3 := (hT.existsUnique_path x o).unique h1 h2
  have h4 := congrArg (fun w => w.getVert 1) h3
  simpa using h4

open Classical in
/-- The map which sends `x ≠ o` to the next vertex on the way to `o`. -/
noncomputable def treeMap (o : V) (T : SimpleGraph V) (x : V) : Option V :=
  if h : ∃ y, T.Adj x y ∧ T.dist y o + 1 = T.dist x o then some h.choose else none

lemma treeMap_some {T : SimpleGraph V} {x y : V} (h : treeMap o T x = some y) :
    T.Adj x y ∧ T.dist y o + 1 = T.dist x o := by
  unfold treeMap at h
  split_ifs at h with h1
  rw [← Option.some_injective _ h]
  exact h1.choose_spec

lemma treeMap_ne {T : SimpleGraph V} (hT : T.Connected) {x : V} (hx : x ≠ o) :
    ∃ y, treeMap o T x = some y := by
  have h := exists_closer hT hx
  exact ⟨h.choose, dite_eq_left h⟩

lemma treeMap_root (T : SimpleGraph V) : treeMap o T o = none := by
  refine dite_eq_right ?_
  rintro ⟨y, _, h⟩
  rw [SimpleGraph.dist_self] at h
  omega

/-- The graph with the edges `{x, f x}`. -/
def mapGraph (f : V → Option V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => f x = some y

lemma mapGraph_adj {f : V → Option V} (hf : Terminates f) {x y : V} (h : f x = some y) :
    (mapGraph f).Adj x y := by
  obtain ⟨d, hd⟩ := hf
  rw [mapGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun e => by subst e; exact lt_irrefl _ (hd x x h), Or.inl h⟩

lemma mapGraph_reachable {f : V → Option V} (hf : Terminates f) (h0 : ∀ x, f x = none → x = o)
    (x : V) : (mapGraph f).Reachable x o := by
  have hf' := hf
  obtain ⟨d, hd⟩ := hf
  induction hn : d x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    cases h : f x with
    | none => rw [h0 x h]
    | some y => exact (mapGraph_adj hf' h).reachable.trans (ih _ (hd x y h) y rfl)

lemma mapGraph_root {f : V → Option V} (hf : Terminates f) (h0 : ∀ x, f x = none → x = o) :
    f o = none := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ d ⟨o, Finset.mem_univ o⟩
  cases h : f x with
  | none => rwa [← h0 x h]
  | some y => exact absurd (hd x y h) (not_lt.mpr (hx y (Finset.mem_univ y)))

lemma mapGraph_isTree {f : V → Option V} (hf : Terminates f) (h0 : ∀ x, f x = none → x = o) :
    (mapGraph f).IsTree := by
  classical
  have hc : (mapGraph f).Connected := by
    have : Nonempty V := ⟨o⟩
    exact ⟨fun x y => (mapGraph_reachable hf h0 x).trans (mapGraph_reachable hf h0 y).symm⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hc, ?_⟩
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  -- every edge is of the form `{x, f x}` with `x ≠ o`
  have h2 : Nat.card (mapGraph f).edgeSet ≤ (Finset.univ.erase o).card := by
    have h3 : (mapGraph f).edgeSet ⊆ ((Finset.univ.erase o).image
        fun x => s(x, (f x).getD x) : Finset (Sym2 V)) := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet, mapGraph, SimpleGraph.fromRel_adj] at he
        rw [Finset.mem_coe, Finset.mem_image]
        have hne : ∀ {x y}, f x = some y → x ∈ Finset.univ.erase o := by
          intro x y h
          rw [Finset.mem_erase]
          refine ⟨fun e => ?_, Finset.mem_univ _⟩
          rw [e, mapGraph_root hf h0] at h
          exact nomatch h
        rcases he.2 with h | h
        · exact ⟨x, hne h, by rw [h]; rfl⟩
        · exact ⟨y, hne h, by rw [h]; exact Sym2.eq_swap⟩
    have h4 := Set.ncard_le_ncard h3 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h4
    exact h4.trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ] at h2
  have h5 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  rw [Nat.card_eq_fintype_card (α := V)] at h1 ⊢
  omega

lemma treeMap_terminates (T : SimpleGraph V) : Terminates (treeMap o T) :=
  ⟨fun x => T.dist x o, fun x y h => by
    have := (treeMap_some h).2
    show T.dist y o < T.dist x o
    omega⟩

lemma mapGraph_treeMap {T : SimpleGraph V} (hT : T.IsTree) : mapGraph (treeMap o T) = T := by
  have h0 : ∀ x, treeMap o T x = none → x = o := by
    intro x h
    by_contra hx
    obtain ⟨y, hy⟩ := treeMap_ne hT.connected hx
    rw [h] at hy
    exact nomatch hy
  have hle : mapGraph (treeMap o T) ≤ T := by
    intro x y h
    rw [mapGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact (treeMap_some h).1
    · exact (treeMap_some h).1.symm
  exact le_antisymm hle ((isTree_iff_minimal_connected.mp hT).2
    (mapGraph_isTree (treeMap_terminates T) h0).connected hle)

/-- In the tree of `f` the vertex `f x` is closer to the root than `x`. -/
lemma mapGraph_closer {f : V → Option V} (hf : Terminates f) (h0 : ∀ x, f x = none → x = o)
    {x y : V} (h : f x = some y) :
    (mapGraph f).dist y o + 1 = (mapGraph f).dist x o := by
  have hT := mapGraph_isTree hf h0
  have hf' := hf
  obtain ⟨d, hd⟩ := hf
  induction hn : d x using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    subst hn
    have hxy := mapGraph_adj hf' h
    have h1 := hT.dist_eq_dist_add_one_of_adj o hxy
    rw [SimpleGraph.dist_comm (u := o) (v := x), SimpleGraph.dist_comm (u := o) (v := y)] at h1
    rcases h1 with h1 | h1
    · exact h1.symm
    · exfalso
      cases hy : f y with
      | none =>
        rw [h0 y hy, SimpleGraph.dist_self] at h1
        omega
      | some z =>
        have h2 := ih _ (hd x y h) hy rfl
        have h3 := closer_unique hT hxy.symm h1.symm (mapGraph_adj hf' hy) h2
        have h4 := hd x y h
        have h5 := hd y z hy
        rw [← h3] at h5
        omega

lemma treeMap_mapGraph {f : V → Option V} (hf : Terminates f) (h0 : ∀ x, f x = none → x = o) :
    treeMap o (mapGraph f) = f := by
  have hT := mapGraph_isTree hf h0
  funext x
  by_cases hx : x = o
  · rw [hx, treeMap_root, mapGraph_root hf h0]
  · obtain ⟨y, hy⟩ := treeMap_ne hT.connected hx
    cases h : f x with
    | none => exact (hx (h0 x h)).elim
    | some z =>
      rw [hy]
      have h1 := treeMap_some hy
      rw [closer_unique hT h1.1 h1.2 (mapGraph_adj hf h) (mapGraph_closer hf h0 h)]

/-- **Matrix-tree theorem.** -/
theorem det_lapO (hG : G.Connected) (o : V) : (lapO G o).det = tau G := by
  classical
  rw [det_lapO_eq_card, tau]
  congr 1
  have hfin : {T | IsSpanForest G T}.Finite := finite_spanForest (Set.toFinite _)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  symm
  refine Finset.card_bij (fun T _ => treeMap o T) ?_ ?_ ?_
  · intro T hT
    rw [Set.Finite.mem_toFinset] at hT
    have hT' := (isSpanForest_iff_isTree hG T).mp hT
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun x => ?_, treeMap_terminates T⟩
    rw [mem_targets]
    by_cases hx : x = o
    · exact Or.inr ⟨by rw [hx]; exact treeMap_root T, hx⟩
    · obtain ⟨y, hy⟩ := treeMap_ne hT'.2.connected hx
      exact Or.inl ⟨y, hy, hT'.1 (treeMap_some hy).1⟩
  · intro T hT T' hT' h
    rw [Set.Finite.mem_toFinset] at hT hT'
    rw [← mapGraph_treeMap (o := o) ((isSpanForest_iff_isTree hG T).mp hT).2,
      ← mapGraph_treeMap (o := o) ((isSpanForest_iff_isTree hG T').mp hT').2, h]
  · intro f hf
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
    have h0 : ∀ x, f x = none → x = o := by
      intro x hx
      rcases (mem_targets G o).mp (hf.1 x) with ⟨y, hy, _⟩ | ⟨_, h⟩
      · rw [hx] at hy; exact nomatch hy
      · exact h
    refine ⟨mapGraph f, ?_, treeMap_mapGraph hf.2 h0⟩
    rw [Set.Finite.mem_toFinset]
    refine (isSpanForest_iff_isTree hG _).mpr ⟨?_, mapGraph_isTree hf.2 h0⟩
    intro x y h
    have hadj : ∀ {x y}, f x = some y → G.Adj x y := by
      intro x y h
      rcases (mem_targets G o).mp (hf.1 x) with ⟨z, hz, h1⟩ | ⟨h1, _⟩
      · rw [h] at hz; rwa [Option.some_injective _ hz]
      · rw [h] at h1; exact nomatch h1
    rw [mapGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact hadj h
    · exact (hadj h).symm

end LJ.Low
