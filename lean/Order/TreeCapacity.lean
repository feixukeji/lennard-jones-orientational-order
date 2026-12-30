import Order.MeanResidual

noncomputable section
open LJ Set Real
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

private lemma bin_distance {d : ℝ} (hd : 0 < d) {A B : Plane × Plane}
    (e : bin d A = bin d B) : ‖A - B‖ ≤ 2 * d := by
  have coord {x y : Plane} (eq : Code.round d x = Code.round d y) : ‖x - y‖ ≤ 2 * d := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [Local.norm_sq_lt_of_cellIdx_eq hd (u := x) (v := y) eq, sq_nonneg d]
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  exact max_le (coord (Prod.mk.inj e).1) (coord (Prod.mk.inj e).2)

theorem Capacity.forest {α : Type} (V : Finset Cell) (p : Period)
    (u : Cell → ℝ) (γ : ℝ) (g : 0 < γ) (small : γ ≤ 1)
    (pos : ∀ Q ∈ V, 0 < u Q)
    (ratio : ∀ Q ∈ V, Q ≠ Code.root V p Q → u Q ≤ 2*u (parent V p Q))
    (F : α → Cell → Plane × Plane) (E : α → Cell → ℝ)
    (base : ∀ x, ∀ Q ∈ V, Q = Code.root V p Q → u Q*‖F x Q‖ ≤ E x Q)
    (step : ∀ x, ∀ Q ∈ V, Q ≠ Code.root V p Q →
      u Q*‖F x Q-F x (parent V p Q)‖ ≤ E x Q) :
    Capacity (fun x => V.image fun Q => (Q,bin (γ/u Q) (F x Q))) fun x =>
      ∑ Q ∈ V, 4*(12+Real.log (1/γ)+E x Q) := by
  let code (S : Finset Cell) (x : α) := fun Q : S => bin (γ/u Q.val) (F x Q.val)
  let cost (x : α) (Q : Cell) := 4 * (12 + Real.log (1/γ) + E x Q)
  have main (S : Finset Cell) (sub : S ⊆ V)
      (closed : ∀ Q ∈ S, Q ≠ Code.root V p Q → parent V p Q ∈ S) :
      Capacity (code S) fun x => ∑ Q ∈ S, cost x Q := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | ne
      · refine (Capacity.finite (fun _ : α => ())).weaken ?_ (by simp)
        intro x y _
        funext Q
        exact (Finset.notMem_empty _ Q.property).elim
      obtain ⟨Q, hQ, deepest⟩ := S.exists_max_image (Code.depth V p) ne
      have q := sub hQ
      let T := S.erase Q
      -- Every non-root in S still has its parent in T, including Q itself.
      have keep (B : Cell) (hb : B ∈ S) (nr : B ≠ Code.root V p B) :
          parent V p B ∈ T := by
        refine Finset.mem_erase.mpr ⟨?_, closed B hb nr⟩
        intro eq
        have d := (parent_step (sub hb) nr).2
        rw [eq] at d
        have m := deepest B hb
        omega
      have prev := ih T (Finset.erase_ssubset hQ) ((Finset.erase_subset _ _).trans sub)
        (fun B hb => keep B (Finset.mem_erase.mp hb).2)
      refine (prev.conditional (g := code S) (d := fun x => cost x Q) ?_).weaken
        (fun _ _ e => e) (fun x => (Finset.sum_erase_add S (cost x) hQ).le)
      intro x₀
      let A := {x // code T x = code T x₀}
      have ref : ∃ G : Plane × Plane, ∀ x : A, u Q * ‖F x.val Q - G‖ ≤ E x.val Q + 4 := by
        by_cases nr : Q = Code.root V p Q
        · refine ⟨0, fun x => ?_⟩
          rw [sub_zero]
          linarith only [base x.val Q q nr]
        let P := parent V p Q
        have hp := pos P (sub (closed Q hQ nr))
        refine ⟨F x₀ P, fun x => ?_⟩
        have same : bin (γ/u P) (F x.val P) = bin (γ/u P) (F x₀ P) :=
          congrFun x.property ⟨P, keep Q hQ nr⟩
        have err : u Q * ‖F x.val P - F x₀ P‖ ≤ 4 := by
          calc
            _ ≤ (2 * u P) * (2 * (γ/u P)) :=
              mul_le_mul (ratio Q q nr) (bin_distance (div_pos g hp) same)
                (norm_nonneg _) (by positivity)
            _ = 4 * γ := by field_simp; ring
            _ ≤ 4 := by linarith only [small]
        refine (mul_le_mul_of_nonneg_left
          (norm_sub_le_norm_sub_add_norm_sub _ (F x.val P) _) (pos Q q).le).trans ?_
        rw [mul_add]
        exact add_le_add (step x.val Q q nr) err
      obtain ⟨G, bound⟩ := ref
      refine (Capacity.quantized (pos Q q) g small (fun x : A => F x.val Q) G
        (fun x => E x.val Q + 4) bound).weaken ?_ ?_
      · intro x y e
        funext B
        by_cases h : B.val = Q
        · change bin (γ/u B.val) (F x.val B.val) = bin (γ/u B.val) (F y.val B.val)
          rwa [h]
        exact congrFun (x.property.trans y.property.symm) ⟨B.val, Finset.mem_erase.mpr ⟨h, B.property⟩⟩
      · intro x
        unfold cost
        exact le_of_eq (by ring)
  refine (main V (Finset.Subset.refl _) (fun Q h nr => (parent_step h nr).1.2.1)).weaken
    (fun x y e => ?_) (fun _ => le_rfl)
  exact Finset.image_congr fun Q h => Prod.ext rfl (congrFun e ⟨Q, h⟩)

end Orient.Rec.Fibre
