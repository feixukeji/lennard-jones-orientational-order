import Order.BoundaryMoves
import Order.CornerRule
import Order.CellTouch
import Order.MoveSize

/-! Transport on the uniform refinement, including the two diagonal
contacts at each vertex. Boundary vertices need no additional symbols. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

abbrev gridLevel (r : Run) (j : ℕ) := Nat.clog 2 (r.a.M j)
abbrev tiles (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  leaves r.a (r.a.M j) p (fixed r j p X)

def tileAt (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  owner (gridLevel r j) (tiles r j p X)

def bondMove (r : Run) (j : ℕ) (p : Period) (X : Cloud) (e : Bonds (2^gridLevel r j)) :=
  move r j p X (tileAt r j p X e.1) (tileAt r j p X (endpoint e))

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud} {Q B : Cell} {z : Plane}

lemma Ready.factor (R : Ready r j) : 0 < r.a.deepFactor := by linarith [R.int.1]

lemma tile_mem (R : Ready r j) (p : Period) (X : Cloud) (z : Board (gridLevel r j)) :
    tileAt r j p X z ∈ tiles r j p X := (owner_spec R.factor _ _ _ _).1

lemma tile_meets (R : Ready r j) (p : Period) (X : Cloud)
    (z : Board (gridLevel r j)) (t : Bool × Bool) :
    meets p (tileAt r j p X (cornerPos z t)) (cornerAt p (gridLevel r j) z) := by
  obtain ⟨q,h⟩ := owner_spec R.factor (r.a.M j) p (fixed r j p X) (cornerPos z t)
  apply block_corner _ _ (valid_cell q).1
  rcases t with ⟨_|_,_|_⟩
  · exact Or.inl h
  · exact Or.inr (.inr (.inl h))
  · exact Or.inr (.inl h)
  exact Or.inr (.inr (.inr h))

lemma bond_meets (R : Ready r j) (p : Period) (X : Cloud) (e : Bonds (2^gridLevel r j)) :
    ∃ z, meets p (tileAt r j p X e.1) z ∧ meets p (tileAt r j p X (endpoint e)) z := by
  rcases e with ⟨z,_|_⟩
  · exact ⟨_,tile_meets R p X z (false,false),tile_meets R p X z (true,false)⟩
  exact ⟨_,tile_meets R p X z (false,false),tile_meets R p X z (false,true)⟩

lemma Paired.tiles (h : Paired r j p X Y) : tileAt r j p X = tileAt r j p Y :=
  congrArg (owner (gridLevel r j)) h.leaves_eq

lemma move_square (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (z : Board (gridLevel r j))
    (all : ∀ t, tileAt r j p X (cornerPos z t) ∈ vertices r j p X) :
    squareLaw (bondMove r j p X) z := by
  have u := tile_meets R p X z
  have comp (b) := move_compose R hx pr (all (false,false)) (all b) (all (true,true))
    (u _) (u _) (u _)
  exact (comp (true,false)).trans (comp (false,true)).symm

lemma Paired.rule (h : Paired r j p X Y) (R : Ready r j)
    (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000) :
    FaceRule (bondMove r j p X) (bondMove r j p Y) := by
  apply square_rule
  intro z
  by_cases all : ∀ t, tileAt r j p X (cornerPos z t) ∈ vertices r j p X
  · exact Or.inl ⟨move_square R h.1 h.2.2.1 _ all,move_square R h.2.1 h.2.2.2.1 _
      (by rw [← h.tiles,← h.vertices_eq]; exact all)⟩
  push Not at all
  obtain ⟨t,ne⟩ := all
  have e (u v : Bool × Bool) := h.boundary R hp hs (tile_meets R p X z u)
    (tile_meets R p X z v) (tile_meets R p X z t) (tile_mem R _ _ _) ne
  right
  unfold bondMove
  rw [← h.tiles]
  exact ⟨e (false,false) (true,false),e (true,false) (true,true),
    e (false,false) (false,true),e (false,true) (true,true)⟩

lemma Paired.corner (h : Paired r j p X Y) (R : Ready r j)
    (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000)
    (bonds : bondMove r j p X = bondMove r j p Y)
    (z : Board (gridLevel r j)) (u v : Bool × Bool) :
    let F := fun t => tileAt r j p X (cornerPos z t)
    move r j p X (F u) (F v) = move r j p Y (F u) (F v) := by
  intro F
  have hit (t) : meets p (F t) (cornerAt p (gridLevel r j) z) := tile_meets R p X z t
  by_cases all : ∀ t, F t ∈ vertices r j p X
  swap
  · push Not at all
    obtain ⟨t,ne⟩ := all
    exact h.boundary R hp hs (hit _) (hit _) (hit t) (tile_mem R _ _ _) ne
  have all' (t) : F t ∈ vertices r j p Y := h.vertices_eq ▸ all t
  have bond (e) : move r j p X (tileAt r j p X e.1) (tileAt r j p X (endpoint e)) =
      move r j p Y (tileAt r j p X e.1) (tileAt r j p X (endpoint e)) := by
    have f := congrFun bonds e
    unfold bondMove at f
    rwa [← h.tiles] at f
  let o := (false,false)
  have fromCorner (t) : move r j p X (F o) (F t) = move r j p Y (F o) (F t) := by
    rcases t with ⟨_|_,_|_⟩
    · exact (move_self R h.1 h.2.2.1 (all o) (hit o)).trans
        (move_self R h.2.1 h.2.2.2.1 (all' o) (hit o)).symm
    · exact bond (z,true)
    · exact bond (z,false)
    have comp := move_compose R h.1 h.2.2.1 (all o) (all (true,false)) (all (true,true))
      (hit _) (hit _) (hit _)
    have comp' := move_compose R h.2.1 h.2.2.2.1 (all' o) (all' (true,false)) (all' (true,true))
      (hit _) (hit _) (hit _)
    exact comp.symm.trans ((congrArg₂ join (bond (East z,true)) (bond (z,false))).trans comp')
  rw [← move_compose R h.1 h.2.2.1 (all u) (all o) (all v) (hit _) (hit _) (hit _),
    ← move_compose R h.2.1 h.2.2.2.1 (all' u) (all' o) (all' v) (hit _) (hit _) (hit _),
    move_reverse R h.1 h.2.2.1 (all u) (all o) (hit _) (hit _),
    move_reverse R h.2.1 h.2.2.2.1 (all' u) (all' o) (hit _) (hit _),fromCorner,fromCorner]

end Orient.Rec.Fibre
