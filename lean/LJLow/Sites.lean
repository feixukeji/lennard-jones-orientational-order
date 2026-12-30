import LJLow.Planar
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Finite sets of sites: components, holes and the number of boundary bonds

Section 12 of the paper.  `bd A` is the number `b(A)` of boundary bonds.

* `pconn_compl_scomp`, `mem_of_star_scomp`, `bd_fill`: Lemma 12.2 (one hole at a time);
* `pconn_fill`: the union of a connected set and one of its holes is connected;
* `exists_finite_scomp`: if the complement of a finite set is not `*`-connected, there is a hole.
-/

namespace LJ.Low

open SimpleGraph

/-! ### Components -/

/-- The graph of the edges of `K` in `A`. -/
def rest (K : SimpleGraph Site) (A : Set Site) : SimpleGraph Site :=
  ⟨fun x y => x ∈ A ∧ y ∈ A ∧ K.Adj x y, ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩,
    ⟨fun _ h => h.2.2.ne rfl⟩⟩

/-- The graph of the `*`-bonds. -/
def sgrid : SimpleGraph Site := ⟨Star, ⟨fun _ _ h => h.symm⟩, ⟨not_star_self⟩⟩

lemma rest_grid (A : Set Site) : rest grid A = gr A := rfl

lemma rest_sgrid (A : Set Site) : rest sgrid A = sgr A := rfl

lemma rest_mono (K : SimpleGraph Site) {A B : Set Site} (h : A ⊆ B) : rest K A ≤ rest K B :=
  fun _ _ hxy => ⟨h hxy.1, h hxy.2.1, hxy.2.2⟩

lemma gr_mono {A B : Set Site} (h : A ⊆ B) : gr A ≤ gr B := rest_mono grid h

lemma sgr_mono {A B : Set Site} (h : A ⊆ B) : sgr A ≤ sgr B := rest_mono sgrid h

lemma gr_le_sgr (A : Set Site) : gr A ≤ sgr A := fun _ _ h => ⟨h.1, h.2.1, h.2.2.star⟩

lemma PConn.sconn {A : Set Site} (h : PConn A) : SConn A := fun x hx y hy =>
  (h x hx y hy).mono (gr_le_sgr A)

/-- The component of `q` in `A` for the graph `K` (empty if `q ∉ A`). -/
def compOf (K : SimpleGraph Site) (A : Set Site) (q : Site) : Set Site :=
  {x | x ∈ A ∧ (rest K A).Reachable q x}

/-- The component of `q` in `A`. -/
abbrev pcomp (A : Set Site) (q : Site) : Set Site := compOf grid A q

/-- The `*`-component of `q` in `A`. -/
abbrev scomp (A : Set Site) (q : Site) : Set Site := compOf sgrid A q

section comp

variable {K : SimpleGraph Site} {A : Set Site} {q x y : Site}

lemma compOf_subset : compOf K A q ⊆ A := fun _ h => h.1

lemma self_mem_compOf (h : q ∈ A) : q ∈ compOf K A q := ⟨h, Reachable.refl _⟩

lemma compOf_adj (hx : x ∈ compOf K A q) (hy : y ∈ A) (h : K.Adj x y) : y ∈ compOf K A q :=
  ⟨hy, hx.2.trans (Adj.reachable (G := rest K A) ⟨hx.1, hy, h⟩)⟩

lemma mem_of_mem_compOf (h : x ∈ compOf K A q) : q ∈ A := by
  obtain ⟨hx, hr⟩ := h
  have h1 := (reachable_iff_reflTransGen _ _).mp hr.symm
  cases h1 with
  | refl => exact hx
  | tail _ h => exact h.2.1

lemma compOf_conn (hx : x ∈ compOf K A q) (hy : y ∈ compOf K A q) :
    (rest K (compOf K A q)).Reachable x y := by
  have hq := mem_of_mem_compOf hx
  have key : ∀ z, (rest K A).Reachable q z → (rest K (compOf K A q)).Reachable q z := by
    intro z hz
    rw [reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact Reachable.refl _
    | @tail b c hb hbc ih =>
      have hb' : b ∈ compOf K A q := ⟨hbc.1, (reachable_iff_reflTransGen _ _).mpr hb⟩
      exact ih.trans (Adj.reachable (G := rest K (compOf K A q))
        ⟨hb', compOf_adj hb' hbc.2.1 hbc.2.2, hbc.2.2⟩)
  exact (key x hx.2).symm.trans (key y hy.2)

lemma compOf_eq (hx : x ∈ compOf K A q) : compOf K A x = compOf K A q := by
  ext z
  exact ⟨fun h => ⟨h.1, hx.2.trans h.2⟩, fun h => ⟨h.1, hx.2.symm.trans h.2⟩⟩

end comp

lemma pcomp_pconn (A : Set Site) (q : Site) : PConn (pcomp A q) := fun _ hx _ hy =>
  compOf_conn hx hy

lemma scomp_sconn (A : Set Site) (q : Site) : SConn (scomp A q) := fun _ hx _ hy =>
  compOf_conn hx hy

/-! ### Rows and columns -/

lemma reach_row {A : Set Site} {b a a' : ℤ} (haa : a ≤ a')
    (h : ∀ t, a ≤ t → t ≤ a' → ((t, b) : Site) ∈ A) : (gr A).Reachable (a, b) (a', b) := by
  induction a', haa using Int.leInduction with
  | base => exact Reachable.refl _
  | succ n hn ih =>
    refine (ih fun t h1 h2 => h t h1 (by omega)).trans (Adj.reachable (G := gr A)
      ⟨h n hn (by omega), h (n + 1) (by omega) le_rfl, ?_⟩)
    exact nbr_iff.mpr (Or.inl rfl)

lemma reach_col {A : Set Site} {a b b' : ℤ} (hbb : b ≤ b')
    (h : ∀ t, b ≤ t → t ≤ b' → ((a, t) : Site) ∈ A) : (gr A).Reachable (a, b) (a, b') := by
  induction b', hbb using Int.leInduction with
  | base => exact Reachable.refl _
  | succ n hn ih =>
    refine (ih fun t h1 h2 => h t h1 (by omega)).trans (Adj.reachable (G := gr A)
      ⟨h n hn (by omega), h (n + 1) (by omega) le_rfl, ?_⟩)
    exact nbr_iff.mpr (Or.inr (Or.inl rfl))

lemma reach_row' {A : Set Site} {b a a' : ℤ}
    (h : ∀ t, min a a' ≤ t → t ≤ max a a' → ((t, b) : Site) ∈ A) :
    (gr A).Reachable (a, b) (a', b) := by
  rcases le_total a a' with h1 | h1
  · exact reach_row h1 fun t h2 h3 => h t (by omega) (by omega)
  · exact (reach_row h1 fun t h2 h3 => h t (by omega) (by omega)).symm

lemma reach_col' {A : Set Site} {a b b' : ℤ}
    (h : ∀ t, min b b' ≤ t → t ≤ max b b' → ((a, t) : Site) ∈ A) :
    (gr A).Reachable (a, b) (a, b') := by
  rcases le_total b b' with h1 | h1
  · exact reach_col h1 fun t h2 h3 => h t (by omega) (by omega)
  · exact (reach_col h1 fun t h2 h3 => h t (by omega) (by omega)).symm

lemma grid_reachable (x y : Site) : (gr Set.univ).Reachable x y :=
  (reach_row' (A := Set.univ) (b := x.2) (a := x.1) (a' := y.1) fun _ _ _ => trivial).trans
    (reach_col' fun _ _ _ => trivial)

/-- The outside of a large box is connected. -/
lemma outside_reachable (R : ℤ) (hR : 0 ≤ R) {x y : Site}
    (hx : R < |x.1| ∨ R < |x.2|) (hy : R < |y.1| ∨ R < |y.2|) :
    (gr {z : Site | R < |z.1| ∨ R < |z.2|}).Reachable x y := by
  suffices key : ∀ x : Site, (R < |x.1| ∨ R < |x.2|) →
      (gr {z : Site | R < |z.1| ∨ R < |z.2|}).Reachable x (R + 1, R + 1) from
    (key x hx).trans (key y hy).symm
  rintro ⟨a, b⟩ h
  have h1 : |R + 1| = R + 1 := abs_of_nonneg (by omega)
  simp only at h
  rcases h with h | h
  · refine (reach_col' (b' := R + 1) fun t _ _ => Or.inl h).trans (reach_row' fun t _ _ => Or.inr ?_)
    show R < |R + 1|
    omega
  · refine (reach_row' (a' := R + 1) fun t _ _ => Or.inr h).trans (reach_col' fun t _ _ => Or.inl ?_)
    show R < |R + 1|
    omega

lemma exists_box {C : Set Site} (hC : C.Finite) :
    ∃ R : ℤ, 0 ≤ R ∧ ∀ x ∈ C, |x.1| ≤ R ∧ |x.2| ≤ R := by
  obtain ⟨M, hM⟩ := (hC.image fun x => max |x.1| |x.2|).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
  have h : max |x.1| |x.2| ≤ M := hM (Set.mem_image_of_mem _ hx)
  exact ⟨(le_max_left _ _).trans (h.trans (le_max_left _ _)),
    (le_max_right _ _).trans (h.trans (le_max_left _ _))⟩

lemma infinite_outside (R : ℤ) : {z : Site | R < |z.1| ∨ R < |z.2|}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((|R| + 1 + n, 0) : Site)) ?_ ?_
  · intro m n h
    simp only [Prod.mk.injEq, and_true] at h
    omega
  · intro n
    refine Or.inl ?_
    show R < |(|R| + 1 + n)|
    have := le_abs_self (|R| + 1 + n)
    have := le_abs_self R
    omega

/-- If the complement of the finite set `C` is not `*`-connected, then `C` has a hole. -/
lemma exists_finite_scomp {C : Set Site} (hC : C.Finite) (h : ¬ SConn Cᶜ) :
    ∃ q ∈ Cᶜ, (scomp Cᶜ q).Finite := by
  by_contra hn
  push Not at hn
  refine h fun x hx y hy => ?_
  obtain ⟨R, hR, hRC⟩ := exists_box hC
  have hsub : {z : Site | R < |z.1| ∨ R < |z.2|} ⊆ Cᶜ := by
    intro z hz hzC
    have := hRC z hzC
    rcases hz with hz | hz <;> omega
  have key : ∀ x ∈ Cᶜ, ∃ z, (R < |z.1| ∨ R < |z.2|) ∧ (sgr Cᶜ).Reachable x z := by
    intro x hx
    by_contra hc
    push Not at hc
    refine hn x hx (Set.Finite.subset (s := (Set.Icc (-R) R) ×ˢ (Set.Icc (-R) R))
      ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)) ?_)
    intro z hz
    by_contra hz2
    refine hc z ?_ hz.2
    by_contra h3
    push Not at h3
    exact hz2 ⟨abs_le.mp h3.1, abs_le.mp h3.2⟩
  obtain ⟨z, hz, hxz⟩ := key x hx
  obtain ⟨w, hw, hyw⟩ := key y hy
  exact hxz.trans ((((outside_reachable R hR hz hw).mono (gr_mono hsub)).mono
    (gr_le_sgr _)).trans hyw.symm)

/-! ### Lemma 12.2 -/

/-- Every site outside a `*`-component of `Cᶜ` which is `*`-adjacent to it belongs to `C`. -/
lemma mem_of_star_scomp {C : Set Site} {q x y : Site} (hx : x ∉ scomp Cᶜ q)
    (hy : y ∈ scomp Cᶜ q) (h : Star x y) : x ∈ C := by
  by_contra hxC
  exact hx (compOf_adj hy hxC h.symm)

/-- The complement of a `*`-component of the complement of a connected set is connected. -/
theorem pconn_compl_scomp {C : Set Site} (hC : PConn C) (hne : C.Nonempty) (q : Site) :
    PConn (scomp Cᶜ q)ᶜ := by
  obtain ⟨c, hc⟩ := hne
  have hCs : C ⊆ (scomp Cᶜ q)ᶜ := fun x hx h => h.1 hx
  have key : ∀ x, x ∉ scomp Cᶜ q → ∃ z ∈ C, (gr (scomp Cᶜ q)ᶜ).Reachable x z := by
    intro x
    have h1 := (reachable_iff_reflTransGen _ _).mp (grid_reachable x c)
    induction h1 using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => ⟨c, hc, Reachable.refl _⟩
    | @head x y hxy _ ih =>
      intro hx
      by_cases hxC : x ∈ C
      · exact ⟨x, hxC, Reachable.refl _⟩
      · have hy : y ∉ scomp Cᶜ q := fun hy => hxC (mem_of_star_scomp hx hy hxy.2.2.star)
        obtain ⟨z, hz, h2⟩ := ih hy
        exact ⟨z, hz, (Adj.reachable (G := gr (scomp Cᶜ q)ᶜ) ⟨hx, hy, hxy.2.2⟩).trans h2⟩
  intro x hx y hy
  obtain ⟨z, hz, h1⟩ := key x hx
  obtain ⟨w, hw, h2⟩ := key y hy
  exact h1.trans (((hC z hz w hw).mono (gr_mono hCs)).trans h2.symm)

/-- Filling a hole of a connected set gives a connected set. -/
theorem pconn_fill {C : Set Site} (hC : PConn C) (hne : C.Nonempty) (q : Site) :
    PConn (C ∪ scomp Cᶜ q) := by
  obtain ⟨c, hc⟩ := hne
  have key : ∀ x, x ∈ scomp Cᶜ q → ∃ z ∈ C, (gr (C ∪ scomp Cᶜ q)).Reachable x z := by
    intro x
    have h1 := (reachable_iff_reflTransGen _ _).mp (grid_reachable x c)
    induction h1 using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => ⟨c, hc, Reachable.refl _⟩
    | @head x y hxy _ ih =>
      intro hx
      by_cases hyC : y ∈ C
      · exact ⟨y, hyC, Adj.reachable (G := gr (C ∪ scomp Cᶜ q)) ⟨Or.inr hx, Or.inl hyC, hxy.2.2⟩⟩
      · have hy : y ∈ scomp Cᶜ q := compOf_adj hx hyC hxy.2.2.star
        obtain ⟨z, hz, h2⟩ := ih hy
        exact ⟨z, hz, (Adj.reachable (G := gr (C ∪ scomp Cᶜ q))
          ⟨Or.inr hx, Or.inr hy, hxy.2.2⟩).trans h2⟩
  have key' : ∀ x ∈ C ∪ scomp Cᶜ q, ∃ z ∈ C, (gr (C ∪ scomp Cᶜ q)).Reachable x z := by
    rintro x (hx | hx)
    · exact ⟨x, hx, Reachable.refl _⟩
    · exact key x hx
  intro x hx y hy
  obtain ⟨z, hz, h1⟩ := key' x hx
  obtain ⟨w, hw, h2⟩ := key' y hy
  exact h1.trans (((hC z hz w hw).mono (gr_mono Set.subset_union_left)).trans h2.symm)

/-! ### Boundary bonds -/

/-- The four unit vectors. -/
def dirs : Finset Site := {(1, 0), (0, 1), (-1, 0), (0, -1)}

lemma mem_dirs {d : Site} : d ∈ dirs ↔ IsDir d := by
  simp [dirs, IsDir]

lemma IsDir.ne_zero {d : Site} (h : IsDir d) : d ≠ 0 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- `b(A)`, the number of boundary bonds. -/
noncomputable def bd (A : Set Site) : ℕ := (bondsOf A).ncard

lemma bondsOf_finite {A : Set Site} (hA : A.Finite) : (bondsOf A).Finite :=
  (hA.prod dirs.finite_toSet).subset fun _ h => ⟨h.2.1, mem_dirs.mpr h.1⟩

/-- Reversal of bonds. -/
def flip (e : Site × Site) : Site × Site := (e.1 + e.2, -e.2)

lemma flip_flip (e : Site × Site) : flip (flip e) = e := by
  simp [flip]

lemma flip_injective : Function.Injective flip := Function.Involutive.injective flip_flip

lemma flip_mem {A : Set Site} {e : Site × Site} (h : e ∈ bondsOf A) : flip e ∈ bondsOf Aᶜ := by
  refine ⟨h.1.neg, h.2.2, ?_⟩
  show e.1 + e.2 + -e.2 ∉ Aᶜ
  rw [add_neg_cancel_right]
  exact fun hn => hn h.2.1

lemma bondsOf_compl (A : Set Site) : bondsOf Aᶜ = flip '' bondsOf A := by
  ext e
  constructor
  · intro h
    refine ⟨flip e, ?_, flip_flip e⟩
    have := flip_mem h
    rwa [compl_compl] at this
  · rintro ⟨e, h, rfl⟩
    exact flip_mem h

lemma bd_compl (A : Set Site) : bd Aᶜ = bd A := by
  rw [bd, bondsOf_compl, Set.ncard_image_of_injective _ flip_injective, bd]

/-- One term of the third statement of Lemma 12.2. -/
theorem bd_fill {C : Set Site} (hC : C.Finite) (q : Site) (hH : (scomp Cᶜ q).Finite) :
    bd C = bd (C ∪ scomp Cᶜ q) + bd (scomp Cᶜ q) := by
  set H := scomp Cᶜ q with hHdef
  have h1 : bondsOf C = bondsOf (C ∪ H) ∪ flip '' bondsOf H := by
    ext ⟨x, d⟩
    constructor
    · rintro ⟨hd, hx, hy⟩
      by_cases h : x + d ∈ H
      · right
        refine ⟨flip (x, d), ⟨hd.neg, h, ?_⟩, flip_flip _⟩
        show x + d + -d ∉ H
        rw [add_neg_cancel_right]
        exact fun hn => hn.1 hx
      · left
        exact ⟨hd, Or.inl hx, fun hn => hn.elim hy h⟩
    · rintro (⟨hd, hx, hy⟩ | ⟨⟨y, d'⟩, ⟨hd, hx, hy⟩, he⟩)
      · refine ⟨hd, hx.resolve_right fun hx => hy (Or.inl ?_), fun h => hy (Or.inl h)⟩
        exact mem_of_star_scomp (fun h => hy (Or.inr h)) hx (hd.nbr x).symm.star
      · simp only [flip, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨hd.neg, mem_of_star_scomp hy hx (hd.nbr y).symm.star, ?_⟩
        show y + d' + -d' ∉ C
        rw [add_neg_cancel_right]
        exact hx.1
  have h2 : Disjoint (bondsOf (C ∪ H)) (flip '' bondsOf H) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, hy⟩ ⟨⟨y, d'⟩, ⟨hd, hx, _⟩, rfl⟩
    refine hy (Or.inr ?_)
    show y + d' + -d' ∈ H
    rwa [add_neg_cancel_right]
  rw [bd, h1, Set.ncard_union_eq h2 (bondsOf_finite (hC.union hH)) ((bondsOf_finite hH).image _),
    Set.ncard_image_of_injective _ flip_injective, bd, bd]

/-! ### Projections -/

/-- Walking in a fixed direction one leaves a finite set. -/
lemma exists_exit {A : Set Site} (hA : A.Finite) {d x : Site} (hd : d ≠ 0) (hx : x ∈ A) :
    ∃ n : ℕ, (∀ k ≤ n, x + k • d ∈ A) ∧ x + (n + 1) • d ∉ A := by
  classical
  have hex : ∃ n : ℕ, x + (n + 1) • d ∉ A := by
    by_contra hn
    push Not at hn
    refine (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x + (n + 1) • d) ?_ hn) hA
    intro m n h
    have h1 : (m + 1) • d = (n + 1) • d := add_left_cancel h
    obtain ⟨a, b⟩ := d
    simp only [Prod.smul_mk, Prod.mk.injEq, nsmul_eq_mul] at h1
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hd (by rw [ha, hb]; rfl)
      have := mul_right_cancel₀ hb h1.2
      push_cast at this
      omega
    · have := mul_right_cancel₀ ha h1.1
      push_cast at this
      omega
  refine ⟨Nat.find hex, fun k hk => ?_, Nat.find_spec hex⟩
  rcases k with _ | k
  · simpa using hx
  · exact not_not.mp (Nat.find_min hex (by omega))

/-- Projections to the axes. -/
lemma proj_le {A : Set Site} (hA : A.Finite) {d : Site} (hd : IsDir d) (f : Site → ℤ)
    (hf : ∀ (x : Site) (n : ℕ), f (x + n • d) = f x) :
    (f '' A).ncard ≤ {e ∈ bondsOf A | e.2 = d}.ncard := by
  refine (Set.ncard_le_ncard (t := (fun e : Site × Site => f e.1) '' {e ∈ bondsOf A | e.2 = d}) ?_
    (((bondsOf_finite hA).subset (Set.sep_subset _ _)).image _)).trans
    (Set.ncard_image_le ((bondsOf_finite hA).subset (Set.sep_subset _ _)))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, hn, hn'⟩ := exists_exit hA hd.ne_zero hx
  refine ⟨(x + n • d, d), ⟨⟨hd, hn n le_rfl, ?_⟩, rfl⟩, hf x n⟩
  show x + n • d + d ∉ A
  rwa [add_assoc, ← succ_nsmul]

/-- `b(A) ≥ 2(|π₁ A| + |π₂ A|)`. -/
theorem proj_bd {A : Set Site} (hA : A.Finite) :
    2 * ((Prod.fst '' A).ncard + (Prod.snd '' A).ncard) ≤ bd A := by
  have h1 := proj_le hA (d := (0, 1)) (by simp [IsDir]) Prod.fst (by simp)
  have h2 := proj_le hA (d := (0, -1)) (by simp [IsDir]) Prod.fst (by simp)
  have h3 := proj_le hA (d := (1, 0)) (by simp [IsDir]) Prod.snd (by simp)
  have h4 := proj_le hA (d := (-1, 0)) (by simp [IsDir]) Prod.snd (by simp)
  have hfin : ∀ d, {e ∈ bondsOf A | e.2 = d}.Finite := fun d =>
    (bondsOf_finite hA).subset (Set.sep_subset _ _)
  have hdis : ∀ {S : Set (Site × Site)} {d : Site}, (∀ e ∈ S, e.2 ≠ d) →
      Disjoint S {e ∈ bondsOf A | e.2 = d} := by
    intro S d h
    rw [Set.disjoint_left]
    exact fun e he he' => h e he he'.2
  have h5 : ({e ∈ bondsOf A | e.2 = (0, 1)} ∪ {e ∈ bondsOf A | e.2 = (0, -1)} ∪
      {e ∈ bondsOf A | e.2 = (1, 0)} ∪ {e ∈ bondsOf A | e.2 = (-1, 0)}).ncard ≤ bd A := by
    refine Set.ncard_le_ncard ?_ (bondsOf_finite hA)
    rintro e (((h | h) | h) | h) <;> exact h.1
  rw [Set.ncard_union_eq (hdis ?_) (((hfin _).union (hfin _)).union (hfin _)) (hfin _),
    Set.ncard_union_eq (hdis ?_) ((hfin _).union (hfin _)) (hfin _),
    Set.ncard_union_eq (hdis ?_) (hfin _) (hfin _)] at h5
  · omega
  · rintro e h h'
    rw [h.2] at h'
    exact absurd h' (by decide)
  · rintro e (h | h) h' <;> rw [h.2] at h' <;> exact absurd h' (by decide)
  · rintro e ((h | h) | h) h' <;> rw [h.2] at h' <;> exact absurd h' (by decide)

lemma four_le_bd {A : Set Site} (hA : A.Finite) (hne : A.Nonempty) : 4 ≤ bd A := by
  have h1 := proj_bd hA
  have h2 : 0 < (Prod.fst '' A).ncard := (Set.ncard_pos (hA.image _)).mpr (hne.image _)
  have h3 : 0 < (Prod.snd '' A).ncard := (Set.ncard_pos (hA.image _)).mpr (hne.image _)
  omega

end LJ.Low
