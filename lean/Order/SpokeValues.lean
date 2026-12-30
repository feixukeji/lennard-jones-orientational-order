import Order.SpokeChart

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q R r L : ℝ}
    (G : Net b p y l q) {s : G.Sites} {M K : ℕ} {D : Finset Lattice}
    {a : Params} {U : Correction}

lemma chart_relative (chart : G.chartAt s M) (size : narrow D M) (hr : 2*R ≤ M)
    (p₀ : Block.Frame D K) (u : b.Space) (Y : Field K)
    (align : ∀ v ∈ D, G.readPatch s u v = Y (p₀.atSite v))
    {x : Lattice} (hx : x ∈ Block.interior D R) (h : Fin 6)
    (v : Lattice) (hv : (hex v:ℝ) ≤ R) :
    (symmetry h false).Q (G.diff false u (G.oriented s (x,h)) v) =
      relative (p₀.atSite x) Y (turn h false v) := by
  obtain ⟨mem,room⟩ := mem_filter.mp hx
  have dist : Block.distance 0 (turn h false v) ≤ R := (lattice_distance _).trans (by
    rw [Rec.Fibre.turn_hex]; exact hv)
  rw [G.sample_turn chart u x v h (size.room hr mem hv),align _ (room _ dist),align _ mem,
    relative,FinVol.reindex p₀.pos,p₀.shift]

lemma chart_item (chart : G.chartAt s M) (size : narrow D M) (hr : 2*R ≤ M)
    (p₀ : Block.Frame D K) (u : InputVec b) (Y : Field K)
    (align : ∀ v ∈ D, G.readPatch s ((flatten b).symm u) v = Y (p₀.atSite v))
    {x : Lattice} (hx : x ∈ Block.interior D R) (h : Fin 6)
    (mar : Margin a l) (reg : Regular a.η L U) {k : ℕ}
    (inside : ∀ v ∈ Mod.listSites (listRadius a) k, (hex v:ℝ) ≤ R) :
    G.itemAt a U k (G.oriented s (x,h)) u = Mod.item a U l k (p₀.atSite x) Y := by
  let T := symmetry h false
  rw [itemAt,item,show G.reference false (G.oriented s (x,h)) = triPoint l from rfl,
    extended_ideal,Mod.item]
  refine (T.remainder_act mar reg k _ (G.diff_zero _ _ _)).symm.trans ?_
  refine Mod.remainder_agree a U l k ?_
  intro v hv
  have back : turn h false (T.σ.symm v) = v :=
    (symmetry_index h false _).symm.trans (T.σ.apply_symm_apply v)
  have bound : (hex (T.σ.symm v):ℝ) ≤ R := by
    rw [← Rec.Fibre.turn_hex h false (T.σ.symm v),back]
    exact inside v hv
  exact (G.chart_relative chart size hr p₀ _ Y align hx h _ bound).trans
    (congrArg (relative (p₀.atSite x) Y) back)

lemma chart_pairs (chart : G.chartAt s M) (size : narrow D M) (hr : 2*R ≤ M)
    (p₀ : Block.Frame D K) (u : InputVec b) (Y : Field K)
    (align : ∀ v ∈ D, G.readPatch s ((flatten b).symm u) v = Y (p₀.atSite v))
    {x : Lattice} (hx : x ∈ Block.interior D R) (h : Fin 6) (a : Params)
    (inside : ∀ v ∈ offsets r, (hex v:ℝ) ≤ R) :
    (∑ v ∈ offsets r, G.pairTerm a (G.oriented s (x,h)) v u) =
      ∑ v ∈ offsets r, pair a (triPoint l v) (relative (p₀.atSite x) Y v) := by
  let T := symmetry h false
  have invariant (z q : Plane) : pair a (T.Q z) (T.Q q) = pair a z q := by
    simp only [pair,← map_smul,← map_add,T.Q.norm_map]
  conv_rhs => arg 1; rw [← T.offsets_image r]
  rw [sum_image T.σ.injective.injOn]
  refine sum_congr rfl fun v hv => ?_
  have rel : T.Q (G.sampleMap false (G.oriented s (x,h)) v u) =
      relative (p₀.atSite x) Y (T.σ v) := by
    rw [show T.σ v = turn h false v from symmetry_index h false v]
    exact G.chart_relative chart size hr p₀ _ Y align hx h v (inside v hv)
  rw [pairTerm,T.scaled,← rel,invariant]

end Orient.Vib.Pinned.Net
