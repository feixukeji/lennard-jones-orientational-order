import Order.TerminalForms

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q c C t B : ℝ}
    {F : b.Space → ℝ} {a : Params} {G : Net b p y l q}
    {s : G.Sites} {m n M N h d L : ℕ} {I : Finset (TestIndex b m)}
    {f : Lattice → Fin N} {A : Vec (N*2) →ₗᵢ[ℝ] InputVec b}
    {U : Correction} {e E : ℝ} {i : Vib.Sites L} {j : Fin N ↪ Vib.Sites L}

lemma graph_form (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (pt : 0 < t)
    {D : Finset Lattice} (openP : G.openAt s d) (sub : D ⊆ ball d)
    (read : G.Reads D s f A) (z w : InputVec b) :
    let X := Block.field f (evaluate A w)
    c/12*Swap.Str.gradient D X + 2*t*Swap.Str.mass₂ D X ≤ Mod.D₂ (P.energy t) z w w :=
  bounds_of_read D f (P.chart pt A) pt hc
    (fun w => G.gradient false ((flatten b).symm w))
    (lattice_lower bound hc hC P pt) (read_any openP sub read) z w

lemma torus_form (ref : Mod.Valid a U l e E L) (pt : 0 < t)
    {D : Finset Lattice} (fit : Fits D L) (cover : Covers D f j i)
    (top reg : ℕ) (z w : Vec (Mod.dim L)) :
    let X := Block.field f (evaluate (Mod.embed j) w)
    e/12*Swap.Str.gradient D X + 2*t*Swap.Str.mass₂ D X ≤
      Mod.D₂ (Mod.potential a U top l reg t 0) z w w := by
  refine bounds_of_read D f (ref.chart top reg pt (Mod.embed j)) pt ref.forms.lo
    (fun w => Mod.edges ((Mod.pack L).symm w)) (ref.lower top reg t 0) ?_ z w
  intro v
  obtain ⟨mass,grad⟩ := read_torus fit cover v
  exact ⟨mass,grad.trans (mul_le_mul_of_nonneg_right (by norm_num) (Mod.edges_nn _))⟩

set_option maxHeartbeats 800000 in
lemma graph_rough (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (pt : 0 < t)
    (hm : 16 ≤ M) (half : 2*h ≤ patchSize M) (openP : G.openAt s M)
    (read : G.Reads (enlarged (patchSize M) h) s f A)
    (ref : Mod.Valid a U l e E L) (le : M ≤ L)
    (cover : Covers (enlarged (patchSize M) h) f j i)
    (top reg : ℕ) (big : 6 ≤ B) (graph : 48 ≤ B*c) (torus : 48 ≤ B*e) :
    (region (enlarged (patchSize M) h) f).Rough (P.chart pt A)
      (ref.chart top reg pt (Mod.embed j)) B M (√(2*t)) := by
  have h₁ : 1 ≤ B := by linarith only [big]
  have size := (scale_bounds hm).1
  have left := terminal_read hm pt hc half h₁ graph f (P.chart pt A)
    (graph_form bound hc hC P pt openP (expand_fit hm half) read)
  have right := terminal_read hm pt ref.forms.lo half h₁ torus f
    (ref.chart top reg pt (Mod.embed j)) (torus_form ref pt (enlarged_fits (by omega)) cover top reg)
  refine ⟨?_,?_,fun i => ⟨left.1 i,right.1 i⟩,fun i => ⟨left.2 i,right.2 i⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right big (sq_nonneg _))
    change ((Swap.Str.edges (enlarged (patchSize M) h)).card:ℝ) ≤ _
    exact_mod_cast collar_edges hm half
  refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) h₁)
  change ((enlarged (patchSize M) h).card:ℝ) ≤ _
  exact_mod_cast collar_count hm half

end Orient.Vib.Pinned.Net
