import Order.DualTorus
import Order.ChartMoves

noncomputable section
open Finset
open scoped Classical
namespace Orient.Rec.Fibre

def squareLaw {N : ℕ} (f : Bonds N → Move) (z : Grid N) :=
  join (f (East z,true)) (f (z,false)) = join (f (North z,false)) (f (z,true))

private lemma join_left_cancel {a b c : Move} (e : join a b = join a c) : b = c := by
  unfold join act at e
  obtain ⟨rot, shift⟩ := Prod.mk.inj e
  exact Prod.ext (add_left_cancel rot) (turn_inj _ (add_left_cancel shift))

private lemma join_right_cancel {a b c : Move} (e : join a c = join b c) : a = b := by
  unfold join act at e
  obtain ⟨rot, shift⟩ := Prod.mk.inj e
  have r : a.1 = b.1 := add_right_cancel rot
  rw [r] at shift
  exact Prod.ext r (add_right_cancel shift)

private lemma pair_rule {N : ℕ} (f g : Bonds N → Move) {x y : Bonds N} (hxy : x ≠ y) :
    let n := (({x,y} : Finset (Bonds N)).filter fun e => f e ≠ g e).card
    (n = 0 → join (f y) (f x) = join (g y) (g x)) ∧
    (n = 1 → join (f y) (f x) ≠ join (g y) (g x)) := by
  dsimp only
  rw [filter_insert, filter_singleton]
  by_cases hx : f x = g x <;> by_cases hy : f y = g y <;> simp [hx, hy, hxy]
  · exact fun e => hy (join_right_cancel e)
  · exact fun e => hx (join_left_cancel e)

theorem square_rule {N : ℕ} [NeZero N] (f g : Bonds N → Move)
    (h : ∀ z, (squareLaw f z ∧ squareLaw g z) ∨
      (f (z,false) = g (z,false) ∧ f (East z,true) = g (East z,true) ∧
       f (z,true) = g (z,true) ∧ f (North z,false) = g (North z,false))) :
    FaceRule f g := by
  intro z
  have same : join (f (East z,true)) (f (z,false)) = join (g (East z,true)) (g (z,false)) ↔
      join (f (North z,false)) (f (z,true)) = join (g (North z,false)) (g (z,true)) := by
    rcases h z with ⟨hf, hg⟩ | ⟨a, b, c, d⟩
    · unfold squareLaw at hf hg
      rw [hf, hg]
    · simp only [a, b, c, d, eq_self]
  have L := pair_rule f g (x := (z,false)) (y := (East z,true)) (by simp)
  have R := pair_rule f g (x := (z,true)) (y := (North z,false)) (by simp)
  have bad_eq : BadEdges f g = univ.filter (fun e => f e ≠ g e) := by
    unfold BadEdges
    apply filter_congr_decidable
  dsimp only
  rw [bad_eq, filter_comm, facesL, filter_comm, facesR]
  intro bad
  rcases Nat.add_eq_one_iff.mp bad with ⟨u, v⟩ | ⟨u, v⟩
  · exact R.2 v (same.mp (L.1 u))
  · exact L.2 u (same.mpr (R.1 v))

end Orient.Rec.Fibre
