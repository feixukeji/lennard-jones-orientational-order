import Order.FollowTurn
import Order.TurnRemainder
import Order.TurnTests
import Order.GraphPairSum

/-! Reindexing a collar by a lattice position and a first spoke.
Changes of first spoke act on both the lattice and the field. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R : ℝ}
    (G : Net b p y l q) {s : G.Sites} {M : ℕ} {D : Finset Lattice}

def oriented (s : G.Sites) (j : Lattice × Fin 6) : G.Sites :=
  adjust G.ext.layout j.2 (move G.frame j.1 s)

def narrow (D : Finset Lattice) (M : ℕ) := ∀ x ∈ D, 2*hex x ≤ M

lemma narrow_enlarged {a : ℕ} (hm : 16 ≤ M) (half : 2*a ≤ Block.patchSize M) :
    narrow (Block.enlarged (Block.patchSize M) a) M := by
  intro x hx
  have length := (Block.scale_bounds hm).1
  simp only [Block.enlarged,mem_product,mem_Ico] at hx
  unfold hex rad
  omega

lemma narrow.sub (size : narrow D M) : D ⊆ ball M := by
  intro x hx
  exact Rec.Fibre.in_ball.mpr (by have := size x hx; omega)

lemma narrow.room (size : narrow D M) (hr : 2*R ≤ M) {x v : Lattice}
    (hx : x ∈ D) (hv : (hex v:ℝ) ≤ R) : hex x + hex v ≤ M := by
  have dx := size x hx
  have dv : 2*hex v ≤ M := by exact_mod_cast (show 2*(hex v:ℝ) ≤ M by linarith only [hr,hv])
  omega

lemma oriented_inj (chart : G.chartAt s M) (sub : D ⊆ ball M) :
    Set.InjOn (G.oriented s) ↑(D ×ˢ (univ : Finset (Fin 6))) := by
  rintro ⟨x,a⟩ hx ⟨y,b⟩ hy eq
  have same : x = y := chart.2 (sub (mem_product.mp hx).1) (sub (mem_product.mp hy).1)
    (show (G.oriented s (x,a)).1 = (G.oriented s (y,b)).1 from congrArg Prod.fst eq)
  subst y
  exact Prod.ext rfl (add_left_cancel
    (show (move G.frame x s).2+a = (move G.frame x s).2+b from congrArg Prod.snd eq))

lemma oriented_fiber {x : Lattice} {i : G.Sites}
    (hi : i.1 = (move G.frame x s).1) :
    ∃ h : Fin 6, i = G.oriented s (x,h) := by
  refine ⟨i.2-(move G.frame x s).2,Prod.ext hi ?_⟩
  change i.2 = (move G.frame x s).2 + (i.2-(move G.frame x s).2)
  abel

lemma lattice_distance (v : Lattice) : Block.distance 0 v ≤ (hex v:ℝ) := by
  have e (x : ℤ) : |(x:ℝ)| = (x.natAbs:ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp only [Block.distance,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,zero_sub,abs_neg,e,
    ← Nat.cast_max]
  exact Nat.cast_le.mpr (le_max_left ..)

lemma protected_shift {ζ : Lattice → ℝ} (safe : Block.Protected D R ζ)
    {x v : Lattice} (hx : ζ x ≠ 0) (hv : Block.distance 0 v ≤ R) :
    x-v ∈ Block.interior D R := by
  have pos := (abs_nonneg _).trans ((le_max_left ..).trans hv)
  have inside (z) (hz : Block.distance 0 z ≤ R) : x-v+z ∈ D := by
    apply safe x hx
    simp only [Block.distance,max_le_iff,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
      Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,Int.cast_add,Int.cast_sub] at hv hz ⊢
    constructor <;> constructor <;> linarith
  exact mem_filter.mpr ⟨by simpa using inside 0 (by simpa [Block.distance]),inside⟩

def supported (s : G.Sites) (D : Finset Lattice) (ζ : Lattice → ℝ) (u : b.Space) :=
  ∀ i, G.lift u i ≠ 0 → ∃ x ∈ D, ζ x ≠ 0 ∧ i = (move G.frame x s).1

lemma sees_root (chart : G.chartAt s M) (size : narrow D M) (hr : 2*R ≤ M)
    {ζ : Lattice → ℝ} (safe : Block.Protected D R ζ)
    {u : b.Space} (supp : G.supported s D ζ u)
    {i : G.Sites} {v : Lattice} (hv : (hex v:ℝ) ≤ R)
    (live : G.lift u (move G.frame v i).1 ≠ 0) :
    i ∈ (Block.interior D R ×ˢ univ).image (G.oriented s) := by
  obtain ⟨x,_,nx,eq⟩ := supp _ live
  obtain ⟨h,align⟩ := G.oriented_fiber (s := s) (x := x) (i := move G.frame v i) eq
  have dist : Block.distance 0 (turn h false v) ≤ R := (lattice_distance _).trans (by
    rw [Rec.Fibre.turn_hex]; exact hv)
  have base := protected_shift safe nx dist
  refine mem_image.mpr ⟨(x-turn h false v,h),mem_product.mpr ⟨base,mem_univ _⟩,?_⟩
  apply (move G.frame v).injective
  unfold oriented
  rw [follow_turn G.frame chart.1 h _ v (size.room hr (mem_filter.mp base).1 hv),
    sub_add_cancel,align]
  rfl

lemma sample_turn (chart : G.chartAt s M) (u : b.Space)
    (x v : Lattice) (h : Fin 6) (space : hex x + hex v ≤ M) :
    (symmetry h false).Q (G.diff false u (G.oriented s (x,h)) v) =
      G.readPatch s u (x+turn h false v) - G.readPatch s u x := by
  rw [diff_eq,oriented,follow_turn _ chart.1 h x v space,G.adjusted_components,
    G.adjusted_components,← map_sub,LinearIsometryEquiv.apply_symm_apply]
  rfl

end Orient.Vib.Pinned.Net
