import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Partitions of `ℤ²` into a connected and a `*`-connected set

Lemma 12.1 of the paper.  The paper uses closed surfaces in the sphere and Jordan curves.  Here the
argument is discrete: a function on the bonds with values in `ℤ/2` whose sum around every unit
square vanishes is a gradient (`exists_potential`).

* `succB D e`: the bond which follows the boundary bond `e` when one walks along the boundary of `D`;
* `bond_induction`: a property of boundary bonds which is invariant under `succB` holds for all
  boundary bonds or for none;
* `outer_connected`: the sites of `D` which are `*`-adjacent to `Dᶜ` form a connected set;
* `diag_not_reachable`: Lemma 12.1 (c).
-/

namespace LJ.Low

/-- Sites of the square lattice. -/
abbrev Site := ℤ × ℤ

/-- Adjacent sites, `|x - y|₁ = 1`. -/
def Nbr (x y : Site) : Prop := |x.1 - y.1| + |x.2 - y.2| = 1

/-- `*`-adjacent sites, `|x - y|_∞ = 1`. -/
def Star (x y : Site) : Prop := max |x.1 - y.1| |x.2 - y.2| = 1

lemma Nbr.symm {x y : Site} (h : Nbr x y) : Nbr y x := by
  unfold Nbr at *; rwa [abs_sub_comm y.1, abs_sub_comm y.2]

lemma Star.symm {x y : Site} (h : Star x y) : Star y x := by
  unfold Star at *; rwa [abs_sub_comm y.1, abs_sub_comm y.2]

lemma not_nbr_self (x : Site) : ¬ Nbr x x := by simp [Nbr]

lemma not_star_self (x : Site) : ¬ Star x x := by simp [Star]

/-- The square lattice as a graph. -/
def grid : SimpleGraph Site := ⟨Nbr, ⟨fun _ _ h => h.symm⟩, ⟨not_nbr_self⟩⟩

/-- The graph of the bonds in `A`, on the vertex set `ℤ²`. -/
def gr (A : Set Site) : SimpleGraph Site :=
  ⟨fun x y => x ∈ A ∧ y ∈ A ∧ Nbr x y, ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩,
    ⟨fun x h => not_nbr_self x h.2.2⟩⟩

/-- The graph of the `*`-bonds in `A`. -/
def sgr (A : Set Site) : SimpleGraph Site :=
  ⟨fun x y => x ∈ A ∧ y ∈ A ∧ Star x y, ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩,
    ⟨fun x h => not_star_self x h.2.2⟩⟩

/-- `A` is connected (or empty). -/
def PConn (A : Set Site) : Prop := ∀ x ∈ A, ∀ y ∈ A, (gr A).Reachable x y

/-- `A` is `*`-connected (or empty). -/
def SConn (A : Set Site) : Prop := ∀ x ∈ A, ∀ y ∈ A, (sgr A).Reachable x y

lemma nbr_iff {x y : Site} : Nbr x y ↔
    y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1) ∨ y = (x.1 - 1, x.2) ∨ y = (x.1, x.2 - 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [Nbr, Prod.mk.injEq]
  rcases abs_cases (a - c) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases abs_cases (b - d) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;> omega

lemma star_iff {x y : Site} : Star x y ↔ Nbr x y ∨
    y = (x.1 + 1, x.2 + 1) ∨ y = (x.1 - 1, x.2 + 1) ∨ y = (x.1 - 1, x.2 - 1) ∨
      y = (x.1 + 1, x.2 - 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [Nbr, Star, Prod.mk.injEq]
  rcases abs_cases (a - c) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases abs_cases (b - d) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;> omega

/-! ### Potentials -/

lemma exists_prim {A : Type*} [AddCommGroup A] (g : ℤ → A) :
    ∃ F : ℤ → A, ∀ n, F (n + 1) = F n + g n := by
  refine ⟨fun n => match n with
    | Int.ofNat n => ∑ i ∈ Finset.range n, g i
    | Int.negSucc n => -∑ i ∈ Finset.range (n + 1), g (-(i : ℤ) - 1), ?_⟩
  intro n
  rcases n with n | n
  · show ∑ i ∈ Finset.range (n + 1), g i = _
    rw [Finset.sum_range_succ]; rfl
  · rcases n with _ | n
    · show ∑ i ∈ Finset.range 0, g i = -∑ i ∈ Finset.range (0 + 1), g (-(i : ℤ) - 1) + g (-1)
      simp
    · have : Int.negSucc (n + 1) + 1 = Int.negSucc n := by lia
      rw [this]
      show -∑ i ∈ Finset.range (n + 1), g (-(i : ℤ) - 1) =
        -∑ i ∈ Finset.range (n + 1 + 1), g (-(i : ℤ) - 1) + g (Int.negSucc (n + 1))
      rw [Finset.sum_range_succ _ (n + 1)]
      have h2 : Int.negSucc (n + 1) = -((n + 1 : ℕ) : ℤ) - 1 := by lia
      rw [h2]; abel

/-- A function on the bonds of `ℤ²` whose sum around each unit square vanishes is a gradient:
`h m n` belongs to the bond from `(m, n)` to `(m+1, n)`, `v m n` to that to `(m, n+1)`. -/
theorem exists_potential {A : Type*} [AddCommGroup A] (h v : ℤ → ℤ → A)
    (hc : ∀ m n, h m n + v (m + 1) n = v m n + h m (n + 1)) :
    ∃ f : ℤ → ℤ → A, (∀ m n, f (m + 1) n = f m n + h m n) ∧
      ∀ m n, f m (n + 1) = f m n + v m n := by
  obtain ⟨F, hF⟩ := exists_prim fun m => h m 0
  choose G hG using fun m => exists_prim (v m)
  refine ⟨fun m n => F m + (G m n - G m 0), ?_, fun m n => by
    show F m + (G m (n + 1) - G m 0) = F m + (G m n - G m 0) + v m n
    rw [hG]; abel⟩
  intro m n
  show F (m + 1) + (G (m + 1) n - G (m + 1) 0) = F m + (G m n - G m 0) + h m n
  suffices hs : ∀ n : ℤ, G (m + 1) n - G (m + 1) 0 + h m 0 = G m n - G m 0 + h m n by
    have := hs n
    rw [hF]
    calc F m + h m 0 + (G (m + 1) n - G (m + 1) 0)
        = F m + (G (m + 1) n - G (m + 1) 0 + h m 0) := by abel
      _ = _ := by rw [this]; abel
  intro n
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [hG, hG]
    have := hc m n
    calc G (m + 1) n + v (m + 1) n - G (m + 1) 0 + h m 0
        = (G (m + 1) n - G (m + 1) 0 + h m 0) + v (m + 1) n := by abel
      _ = G m n - G m 0 + (h m n + v (m + 1) n) := by rw [ih]; abel
      _ = _ := by rw [this]; abel
  | pred n ih =>
    have h1 := hG m (-(n : ℤ) - 1)
    have h2 := hG (m + 1) (-(n : ℤ) - 1)
    have h3 := hc m (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2 h3
    rw [h1, h2] at ih
    have h4 : G (m + 1) (-(n : ℤ) - 1) - G (m + 1) 0 + h m 0 + v (m + 1) (-(n : ℤ) - 1) =
        G m (-(n : ℤ) - 1) - G m 0 + h m (-(n : ℤ) - 1) + v (m + 1) (-(n : ℤ) - 1) := by
      calc _ = G (m + 1) (-(n : ℤ) - 1) + v (m + 1) (-(n : ℤ) - 1) - G (m + 1) 0 + h m 0 := by abel
        _ = G m (-(n : ℤ) - 1) - G m 0 + (v m (-(n : ℤ) - 1) + h m (-(n : ℤ))) := by rw [ih]; abel
        _ = _ := by rw [← h3]; abel
    exact add_right_cancel h4

/-! ### Boundary bonds -/

/-- Rotation by a right angle. -/
def rot (d : Site) : Site := (-d.2, d.1)

/-- The four unit vectors. -/
def IsDir (d : Site) : Prop := d = (1, 0) ∨ d = (0, 1) ∨ d = (-1, 0) ∨ d = (0, -1)

lemma IsDir.rot {d : Site} (h : IsDir d) : IsDir (rot d) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [IsDir, LJ.Low.rot]

lemma IsDir.neg {d : Site} (h : IsDir d) : IsDir (-d) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [IsDir]

lemma IsDir.nbr {d : Site} (h : IsDir d) (x : Site) : Nbr x (x + d) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [Nbr]

lemma nbr_iff_dir {x y : Site} : Nbr x y ↔ ∃ d, IsDir d ∧ y = x + d := by
  constructor
  · intro h
    refine ⟨y - x, ?_, by abel⟩
    obtain ⟨a, b⟩ := x
    rcases nbr_iff.mp h with rfl | rfl | rfl | rfl <;> simp [IsDir]
  · rintro ⟨d, hd, rfl⟩
    exact hd.nbr x

/-- The boundary bonds of `D`: the pair `(x, d)` is the bond from `x ∈ D` to `x + d ∉ D`. -/
def bondsOf (D : Set Site) : Set (Site × Site) := {e | IsDir e.2 ∧ e.1 ∈ D ∧ e.1 + e.2 ∉ D}

lemma rot_rot (d : Site) : rot (rot d) = -d := rfl

lemma rot_neg (d : Site) : rot (-d) = -rot d := rfl

lemma rot_injective : Function.Injective rot := fun d d' h => by
  have := congrArg rot h
  rwa [rot_rot, rot_rot, neg_inj] at this

open Classical in
/-- The next boundary bond.  The bonds `e` and `succB D e` are sides of the unit square to the left
of `e`. -/
noncomputable def succB (D : Set Site) (e : Site × Site) : Site × Site :=
  if e.1 + rot e.2 ∈ D then
    if e.1 + e.2 + rot e.2 ∈ D then (e.1 + e.2 + rot e.2, -rot e.2) else (e.1 + rot e.2, e.2)
  else (e.1, rot e.2)

lemma succB_A {D : Set Site} {x d : Site} (h : x + rot d ∉ D) : succB D (x, d) = (x, rot d) :=
  ite_eq_right h

lemma succB_B {D : Set Site} {x d : Site} (h : x + rot d ∈ D) (h' : x + d + rot d ∉ D) :
    succB D (x, d) = (x + rot d, d) := (ite_eq_left h).trans (ite_eq_right h')

lemma succB_C {D : Set Site} {x d : Site} (h : x + rot d ∈ D) (h' : x + d + rot d ∈ D) :
    succB D (x, d) = (x + d + rot d, -rot d) := (ite_eq_left h).trans (ite_eq_left h')

/-- The three cases of Lemma 12.1 (a); the cases (1) and (4) there are the first one here. -/
lemma succB_cases (D : Set Site) (x d : Site) :
    (x + rot d ∉ D ∧ succB D (x, d) = (x, rot d)) ∨
    (x + rot d ∈ D ∧ x + d + rot d ∉ D ∧ succB D (x, d) = (x + rot d, d)) ∨
    (x + rot d ∈ D ∧ x + d + rot d ∈ D ∧ succB D (x, d) = (x + d + rot d, -rot d)) := by
  by_cases h : x + rot d ∈ D
  · by_cases h' : x + d + rot d ∈ D
    · exact Or.inr (Or.inr ⟨h, h', succB_C h h'⟩)
    · exact Or.inr (Or.inl ⟨h, h', succB_B h h'⟩)
  · exact Or.inl ⟨h, succB_A h⟩

lemma succB_mem {D : Set Site} {e : Site × Site} (he : e ∈ bondsOf D) : succB D e ∈ bondsOf D := by
  obtain ⟨x, d⟩ := e
  obtain ⟨h1, h2, h3⟩ := he
  simp only at h1 h2 h3
  rcases succB_cases D x d with ⟨h, h4⟩ | ⟨h, h', h4⟩ | ⟨h, h', h4⟩ <;> rw [h4]
  · exact ⟨h1.rot, h2, h⟩
  · refine ⟨h1, h, ?_⟩
    show x + rot d + d ∉ D
    rwa [add_right_comm]
  · refine ⟨h1.rot.neg, h', ?_⟩
    show x + d + rot d + -rot d ∉ D
    rwa [add_neg_cancel_right]

lemma succB_injOn (D : Set Site) : Set.InjOn (succB D) (bondsOf D) := by
  rintro ⟨x, d⟩ ⟨_, h2, h3⟩ ⟨x', d'⟩ ⟨_, h2', h3'⟩ h
  simp only at h2 h3 h2' h3'
  -- two of the mixed cases are used twice
  have hAB : ∀ {x d x' d' : Site}, x' ∈ D → x + d ∉ D → x = x' + rot d' → rot d = d' → False := by
    intro x d x' d' hx' hx h h'
    subst h'
    rw [rot_rot] at h
    exact hx (by rw [h, neg_add_cancel_right]; exact hx')
  have hAC : ∀ {x d x' d' : Site}, x' + rot d' ∈ D → x + d ∉ D → x = x' + d' + rot d' →
      rot d = -rot d' → False := by
    intro x d x' d' hx' hx h h'
    rw [← rot_neg] at h'
    have := rot_injective h'
    subst this
    refine hx ?_
    rw [h, show x' + d' + rot d' + -d' = x' + rot d' by abel]; exact hx'
  have hBC : ∀ {x d x' d' : Site}, x' ∈ D → x + d ∉ D → x + rot d = x' + d' + rot d' →
      d = -rot d' → False := by
    intro x d x' d' hx' hx h h'
    subst h'
    rw [rot_neg, rot_rot, neg_neg] at h
    refine hx ?_
    rw [show x + -rot d' = x' from by
      have : x = x' + d' + rot d' - d' := by rw [← h]; abel
      rw [this]; abel]
    exact hx'
  rcases succB_cases D x d with ⟨h4, h5⟩ | ⟨h4, h4', h5⟩ | ⟨h4, h4', h5⟩ <;>
  rcases succB_cases D x' d' with ⟨h6, h7⟩ | ⟨h6, h6', h7⟩ | ⟨h6, h6', h7⟩ <;>
    rw [h5, h7, Prod.mk.injEq] at h <;> obtain ⟨h8, h9⟩ := h
  · rw [h8, rot_injective h9]
  · exact (hAB h2' h3 h8 h9).elim
  · exact (hAC h6 h3 h8 h9).elim
  · exact (hAB h2 h3' h8.symm h9.symm).elim
  · subst h9; rw [add_right_cancel h8]
  · exact (hBC h2' h3 h8 h9).elim
  · exact (hAC h4 h3' h8.symm h9.symm).elim
  · exact (hBC h2 h3' h8.symm h9.symm).elim
  · have := rot_injective (neg_inj.mp h9)
    subst this
    rw [add_right_cancel (add_right_cancel h8)]

/-! ### The boundary is one cycle -/

/-- The four relations between the bonds of one unit square which follow from the invariance of `P`
under `succB`. -/
lemma square_rel {D : Set Site} {P : Site × Site → Prop}
    (hP : ∀ e ∈ bondsOf D, P e ↔ P (succB D e)) {x d : Site} (hd : IsDir d)
    (h1 : x ∈ D) (h2 : x + d ∉ D) :
    (x + rot d ∉ D → (P (x, d) ↔ P (x, rot d))) ∧
    (x + rot d ∈ D → x + d + rot d ∉ D → (P (x, d) ↔ P (x + rot d, d))) ∧
    (x + rot d ∈ D → x + d + rot d ∈ D → (P (x, d) ↔ P (x + d + rot d, -rot d))) := by
  have h := hP (x, d) ⟨hd, h1, h2⟩
  exact ⟨fun h3 => by rwa [succB_A h3] at h, fun h3 h4 => by rwa [succB_B h3 h4] at h,
    fun h3 h4 => by rwa [succB_C h3 h4] at h⟩

/-- A property of the boundary bonds which is invariant under `succB` defines a potential. -/
lemma exists_parity {D : Set Site} {P : Site × Site → Prop}
    (hP : ∀ e ∈ bondsOf D, P e ↔ P (succB D e)) :
    ∃ g : Site → ZMod 2, (∀ x y, Nbr x y → (x ∈ D ↔ y ∈ D) → g x = g y) ∧
      (∀ e ∈ bondsOf D, P e → g (e.1 + e.2) = g e.1 + 1) ∧
      ∀ e ∈ bondsOf D, ¬ P e → g (e.1 + e.2) = g e.1 := by
  classical
  let w : Site → Site → ZMod 2 := fun x d =>
    if (x ∈ D ∧ x + d ∉ D ∧ P (x, d)) ∨ (x ∉ D ∧ x + d ∈ D ∧ P (x + d, -d)) then 1 else 0
  have hw0 : ∀ x d, (x ∈ D ↔ x + d ∈ D) → w x d = 0 := by
    intro x d h
    refine ite_eq_right ?_
    rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
    · exact h2 (h.mp h1)
    · exact h1 (h.mpr h2)
  have hcurl : ∀ m n : ℤ, w (m, n) (1, 0) + w (m + 1, n) (0, 1) =
      w (m, n) (0, 1) + w (m, n + 1) (1, 0) := by
    intro m n
    have d1 : IsDir ((1, 0) : Site) := by simp [IsDir]
    have d2 : IsDir ((0, 1) : Site) := by simp [IsDir]
    have d3 : IsDir ((-1, 0) : Site) := by simp [IsDir]
    have d4 : IsDir ((0, -1) : Site) := by simp [IsDir]
    have c1 := square_rel hP (x := (m, n)) d1
    have c2 := square_rel hP (x := (m + 1, n)) d2
    have c3 := square_rel hP (x := (m + 1, n + 1)) d3
    have c4 := square_rel hP (x := (m, n + 1)) d4
    simp only [rot, Prod.mk_add_mk, Prod.neg_mk, add_zero, zero_add, neg_zero, neg_neg,
      add_neg_cancel_right] at c1 c2 c3 c4
    simp only [w, Prod.mk_add_mk, Prod.neg_mk, add_zero, zero_add, neg_zero]
    by_cases hp : ((m, n) : Site) ∈ D <;> by_cases hq : ((m + 1, n) : Site) ∈ D <;>
    by_cases hr : ((m + 1, n + 1) : Site) ∈ D <;> by_cases hs : ((m, n + 1) : Site) ∈ D <;>
      simp only [hp, hq, hr, hs, true_and, false_and, and_false, or_false, false_or, not_true_eq_false,
        not_false_eq_true, ite_false, forall_const, IsEmpty.forall_iff, and_true, true_or,
        or_true, add_zero, zero_add] at c1 c2 c3 c4 ⊢ <;>
      first
      | rfl
      | (simp only [c1, c2, c3, c4]; done)
      | (split_ifs <;> first | rfl | (exfalso; tauto) | decide)
  obtain ⟨f, hf1, hf2⟩ := exists_potential (fun m n => w (m, n) (1, 0))
    (fun m n => w (m, n) (0, 1)) hcurl
  have hf1' : ∀ m n : ℤ, f (m + 1) n = f m n + w (m, n) (1, 0) := hf1
  have hf2' : ∀ m n : ℤ, f m (n + 1) = f m n + w (m, n) (0, 1) := hf2
  -- the general step
  have hwsymm : ∀ x d, w (x + d) (-d) = w x d := by
    intro x d
    simp only [w, add_neg_cancel_right, neg_neg]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inr ⟨h2, h1, h3⟩
      · exact Or.inl ⟨h2, h1, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inr ⟨h2, h1, h3⟩
      · exact Or.inl ⟨h2, h1, h3⟩
  have h2 : ∀ a b c : ZMod 2, a = b + c → b = a + c := by decide
  have hstep : ∀ x d, IsDir d → f (x + d).1 (x + d).2 = f x.1 x.2 + w x d := by
    rintro ⟨a, b⟩ d (rfl | rfl | rfl | rfl)
    · simpa using hf1' a b
    · simpa using hf2' a b
    · have h3 := hf1' (a - 1) b
      rw [sub_add_cancel] at h3
      have h4 := hwsymm (a - 1, b) (1, 0)
      simp only [Prod.mk_add_mk, Prod.neg_mk, sub_add_cancel, add_zero, neg_zero] at h4
      rw [← h4] at h3
      simpa [sub_eq_add_neg] using h2 _ _ _ h3
    · have h3 := hf2' a (b - 1)
      rw [sub_add_cancel] at h3
      have h4 := hwsymm (a, b - 1) (0, 1)
      simp only [Prod.mk_add_mk, Prod.neg_mk, sub_add_cancel, add_zero, neg_zero] at h4
      rw [← h4] at h3
      simpa [sub_eq_add_neg] using h2 _ _ _ h3
  refine ⟨fun x => f x.1 x.2, ?_, ?_, ?_⟩
  · intro x y hxy hD
    obtain ⟨d, hd, rfl⟩ := nbr_iff_dir.mp hxy
    show f x.1 x.2 = f (x + d).1 (x + d).2
    rw [hstep x d hd, hw0 x d hD, add_zero]
  · rintro ⟨x, d⟩ ⟨hd, h3, h4⟩ hPe
    show f (x + d).1 (x + d).2 = f x.1 x.2 + 1
    rw [hstep x d hd]
    congr 1
    exact ite_eq_left (Or.inl ⟨h3, h4, hPe⟩)
  · rintro ⟨x, d⟩ ⟨hd, h3, h4⟩ hPe
    show f (x + d).1 (x + d).2 = f x.1 x.2
    rw [hstep x d hd, show w x d = 0 from ite_eq_right ?_, add_zero]
    rintro (⟨_, _, h5⟩ | ⟨h5, _⟩)
    · exact hPe h5
    · exact h5 h3

/-- A diagonal step is `d + rot d` for a unit vector `d`. -/
lemma star_cases {x y : Site} (h : Star x y) : Nbr x y ∨ ∃ d, IsDir d ∧ y = x + d + rot d := by
  rcases star_iff.mp h with h | rfl | rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr ⟨(1, 0), by simp [IsDir], by ext <;> simp [rot]⟩
  · exact Or.inr ⟨(0, 1), by simp [IsDir], by ext <;> simp [rot, sub_eq_add_neg]⟩
  · exact Or.inr ⟨(-1, 0), by simp [IsDir], by ext <;> simp [rot, sub_eq_add_neg]⟩
  · exact Or.inr ⟨(0, -1), by simp [IsDir], by ext <;> simp [rot, sub_eq_add_neg]⟩

/-- Lemma 12.1 (a), abstract form: a property of the boundary bonds which is invariant under `succB`
holds for all of them or for none. -/
theorem bond_induction {D : Set Site} (hD : PConn D) (hH : SConn Dᶜ) {P : Site × Site → Prop}
    (hP : ∀ e ∈ bondsOf D, P e ↔ P (succB D e)) {e e' : Site × Site} (he : e ∈ bondsOf D)
    (he' : e' ∈ bondsOf D) (h : P e) : P e' := by
  obtain ⟨g, hg0, hg1, hg2⟩ := exists_parity hP
  have hconstD : ∀ x ∈ D, ∀ y ∈ D, g x = g y := by
    intro x hx y hy
    have hr := hD x hx y hy
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => rfl
    | @tail b c _ hbc ih => exact (ih hbc.1).trans (hg0 b c hbc.2.2 ⟨fun _ => hbc.2.1, fun _ => hbc.1⟩)
  have hstar : ∀ x y, x ∉ D → y ∉ D → Star x y → g x = g y := by
    intro x y hx hy hxy
    rcases star_cases hxy with hxy | ⟨d, hd, rfl⟩
    · exact hg0 x y hxy ⟨fun h => (hx h).elim, fun h => (hy h).elim⟩
    · by_cases hs : x + d ∈ D
      · by_cases ht : x + rot d ∈ D
        · -- both other corners are in `D`
          have b1 : (x + d, rot d) ∈ bondsOf D := ⟨hd.rot, hs, hy⟩
          have b2 : (x + d, -d) ∈ bondsOf D := ⟨hd.neg, hs, by
            show x + d + -d ∉ D
            rwa [add_neg_cancel_right]⟩
          have h3 : P (x + d, rot d) ↔ P (x + d, -d) := by
            have := hP _ b1
            rwa [succB_A (by rwa [rot_rot, add_neg_cancel_right]), rot_rot] at this
          by_cases h4 : P (x + d, rot d)
          · have h5 := hg1 _ b1 h4
            have h6 := hg1 _ b2 (h3.mp h4)
            simp only [add_neg_cancel_right] at h5 h6
            rw [h5, h6]
          · have h5 := hg2 _ b1 h4
            have h6 := hg2 _ b2 (fun h => h4 (h3.mpr h))
            simp only [add_neg_cancel_right] at h5 h6
            rw [h5, h6]
        · refine (hg0 x (x + rot d) (hd.rot.nbr x) ⟨fun h => (hx h).elim, fun h => (ht h).elim⟩).trans
            (hg0 _ _ ?_ ⟨fun h => (ht h).elim, fun h => (hy h).elim⟩)
          rw [add_right_comm]; exact hd.nbr _
      · exact (hg0 x (x + d) (hd.nbr x) ⟨fun h => (hx h).elim, fun h => (hs h).elim⟩).trans
          (hg0 _ _ (hd.rot.nbr _) ⟨fun h => (hs h).elim, fun h => (hy h).elim⟩)
  have hconstH : ∀ x ∉ D, ∀ y ∉ D, g x = g y := by
    intro x hx y hy
    have hr := hH x hx y hy
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => rfl
    | @tail b c _ hbc ih => exact (ih hbc.1).trans (hstar b c hbc.1 hbc.2.1 hbc.2.2)
  by_contra hn
  have h1 := hg1 e he h
  have h2 := hg2 e' he' hn
  rw [hconstH _ he.2.2 _ he'.2.2, h2, hconstD _ he'.2.1 _ he.2.1] at h1
  exact absurd h1 (by generalize g e.1 = a; revert a; decide)

/-- Lemma 12.1 (b): the sites of `D` which are `*`-adjacent to the complement. -/
def outer (D : Set Site) : Set Site := {x | x ∈ D ∧ ∃ y, y ∉ D ∧ Star x y}

lemma Nbr.star {x y : Site} (h : Nbr x y) : Star x y := star_iff.mpr (Or.inl h)

lemma star_diag {d : Site} (hd : IsDir d) (x : Site) : Star x (x + d + rot d) := by
  rcases hd with rfl | rfl | rfl | rfl <;> simp [Star, rot]

theorem outer_connected {D : Set Site} (hD : PConn D) (hH : SConn Dᶜ) : PConn (outer D) := by
  have hb : ∀ e ∈ bondsOf D, e.1 ∈ outer D := fun e he =>
    ⟨he.2.1, _, he.2.2, (he.1.nbr e.1).star⟩
  -- consecutive boundary bonds have connected ends in `D`
  have hstep : ∀ e ∈ bondsOf D, (gr (outer D)).Reachable e.1 (succB D e).1 := by
    rintro ⟨x, d⟩ he
    have h2 := hb _ (succB_mem he)
    have h1 := hb _ he
    rcases succB_cases D x d with ⟨h, h4⟩ | ⟨h, h', h4⟩ | ⟨h, h', h4⟩ <;> rw [h4] at h2 ⊢
    · exact SimpleGraph.Adj.reachable ⟨h1, h2, he.1.rot.nbr x⟩
    · have h5 : x + rot d ∈ outer D := by
        refine ⟨h, x + d, he.2.2, ?_⟩
        have := star_diag he.1.rot.neg (x + rot d)
        rw [rot_neg, rot_rot, neg_neg, add_neg_cancel_right] at this
        exact this
      refine (SimpleGraph.Adj.reachable (G := gr (outer D)) ⟨h1, h5, he.1.rot.nbr x⟩).trans
        (SimpleGraph.Adj.reachable ⟨h5, h2, ?_⟩)
      show Nbr (x + rot d) (x + d + rot d)
      rw [add_right_comm]; exact he.1.nbr _
  have hbb : ∀ e ∈ bondsOf D, ∀ e' ∈ bondsOf D, (gr (outer D)).Reachable e.1 e'.1 := by
    intro e he e' he'
    refine bond_induction hD hH (P := fun e' => (gr (outer D)).Reachable e.1 e'.1) ?_ he he'
      (SimpleGraph.Reachable.refl _)
    exact fun f hf => ⟨fun h => h.trans (hstep f hf), fun h => h.trans (hstep f hf).symm⟩
  -- every site of the outer boundary is connected to the end of a bond
  have hend : ∀ x ∈ outer D, ∃ e ∈ bondsOf D, (gr (outer D)).Reachable x e.1 := by
    rintro x ⟨hx, y, hy, hxy⟩
    rcases star_cases hxy with h | ⟨d, hd, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := nbr_iff_dir.mp h
      exact ⟨(x, d), ⟨hd, hx, hy⟩, SimpleGraph.Reachable.refl _⟩
    · by_cases hs : x + d ∈ D
      · have hbd : (x + d, rot d) ∈ bondsOf D := ⟨hd.rot, hs, hy⟩
        exact ⟨_, hbd, SimpleGraph.Adj.reachable ⟨⟨hx, _, hy, hxy⟩, hb _ hbd, hd.nbr x⟩⟩
      · exact ⟨(x, d), ⟨hd, hx, hs⟩, SimpleGraph.Reachable.refl _⟩
  intro x hx y hy
  obtain ⟨e, he, h1⟩ := hend x hx
  obtain ⟨e', he', h2⟩ := hend y hy
  exact h1.trans ((hbb e he e' he').trans h2.symm)

/-- Lemma 12.1 (a): if the set of boundary bonds is finite, it is one cycle of `succB`. -/
theorem bonds_cycle {D : Set Site} (hD : PConn D) (hH : SConn Dᶜ) (hfin : (bondsOf D).Finite)
    {e : Site × Site} (he : e ∈ bondsOf D) :
    ∀ e' ∈ bondsOf D, ∃ k < (bondsOf D).ncard, (succB D)^[k] e = e' := by
  classical
  have := hfin.to_subtype
  have : Fintype (bondsOf D) := Fintype.ofFinite _
  let s : bondsOf D → bondsOf D := fun e => ⟨succB D e.1, succB_mem e.2⟩
  have hs : Function.Injective s := fun a b h =>
    Subtype.ext (succB_injOn D a.2 b.2 (congrArg Subtype.val h))
  let σ : Equiv.Perm (bondsOf D) := Equiv.ofBijective s hs.bijective_of_finite
  have hσ : ∀ a, (σ a).1 = succB D a.1 := fun a => rfl
  have hiter : ∀ (k : ℕ) (a : bondsOf D), ((σ ^ k) a).1 = (succB D)^[k] a.1 := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih, Function.iterate_succ_apply']
  have hcyc : ∀ b : bondsOf D, σ.SameCycle ⟨e, he⟩ b := by
    intro b
    have := bond_induction hD hH
      (P := fun f => ∀ hf : f ∈ bondsOf D, σ.SameCycle ⟨e, he⟩ ⟨f, hf⟩) ?_ he b.2
      (fun _ => Equiv.Perm.SameCycle.refl _ _)
    · exact this b.2
    · intro f hf
      have h1 : σ ⟨f, hf⟩ = ⟨succB D f, succB_mem hf⟩ := rfl
      constructor
      · intro h _
        rw [← h1, Equiv.Perm.sameCycle_apply_right]; exact h hf
      · intro h _
        have := h (succB_mem hf)
        rwa [← h1, Equiv.Perm.sameCycle_apply_right] at this
  have hon : σ.IsCycleOn ((Finset.univ : Finset (bondsOf D)) : Set (bondsOf D)) := by
    refine ⟨by simp [Set.bijOn_univ], fun a _ b _ => ?_⟩
    exact (hcyc a).symm.trans (hcyc b)
  intro e' he'
  obtain ⟨k, hk, hk'⟩ := hon.exists_pow_eq (Finset.mem_univ ⟨e, he⟩) (Finset.mem_univ ⟨e', he'⟩)
  refine ⟨k, ?_, ?_⟩
  · rwa [Set.ncard_eq_toFinset_card', ← Finset.card_univ.trans (Set.toFinset_card _).symm]
  · rw [← hiter k ⟨e, he⟩, hk']

end LJ.Low
