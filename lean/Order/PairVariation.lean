import Order.PlaceSpokes
import Order.SpokeValues
import Order.GraphCut

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q R r T : ℝ}
    (G : Net b p y l q) {s : G.Sites} {M K : ℕ} {D : Finset Lattice}
    {ζ : Lattice → ℝ}

def shortPairs (a : Params) (T r : ℝ) (z : InputVec b) :=
  (∑ v ∈ offsets r, ∑ i ∈ G.pairRoots T v, G.pairTerm a i v z) / 12

lemma pair_variation (hl : 0 < l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (deep : 150*M ≤ G.distance s)
    (chart : G.chartAt s M) (size : narrow D M) (hr : 2*R ≤ M)
    (safe : Block.Protected D R ζ) (p₀ : Block.Frame D K)
    (a : Params) (small : r ≤ M) (inside : ∀ v ∈ offsets r, (hex v:ℝ) ≤ R)
    (u w : InputVec b) (Y Z : Field K)
    (supp : G.supported s D ζ ((flatten b).symm w)) (tz : p₀.Supported ζ Z)
    (align : ∀ v ∈ D, G.readPatch s ((flatten b).symm u) v = Y (p₀.atSite v))
    (align' : ∀ v ∈ D, G.readPatch s ((flatten b).symm (u+w)) v = (Y+Z) (p₀.atSite v)) :
    G.shortPairs a T r (u+w) - G.shortPairs a T r u =
      Mod.pairs a l r (Y+Z) - Mod.pairs a l r Y := by
  let F (v : Lattice) (i : G.Sites) := G.pairTerm a i v (u+w) - G.pairTerm a i v u
  let H (V : Field K) (i : Fin K × Fin K) :=
    ∑ v ∈ offsets r, pair a (triPoint l v) (relative i V v)
  let B (i : Fin K × Fin K) := H (Y+Z) i - H Y i
  have roots (v) (hv : v ∈ offsets r) :
      (∑ i ∈ G.pairRoots T v, F v i) =
        ∑ x ∈ Block.interior D R, ∑ h : Fin 6, F v (G.oriented s (x,h)) := by
    refine G.inner_sum chart size _ _ ?_ ?_
    · intro x hx h
      exact G.open_pair hl pin fixed size deep (mem_filter.mp hx).1 h
        (((offsets_iff v r).mp hv).2.trans small)
    intro i _ out
    have miss := G.sample_miss chart size hr safe supp out (inside v hv)
    unfold F pairTerm
    rw [map_add,miss,add_zero,sub_self]
  have spoke (x) (hx : x ∈ Block.interior D R) (h : Fin 6) :
      (∑ v ∈ offsets r, F v (G.oriented s (x,h))) = B (p₀.atSite x) := by
    unfold F B H
    rw [sum_sub_distrib,G.chart_pairs chart size hr p₀ (u+w) (Y+Z) align' hx h a inside,
      G.chart_pairs chart size hr p₀ u Y align hx h a inside]
  have graph : G.shortPairs a T r (u+w) - G.shortPairs a T r u =
      (∑ x ∈ Block.interior D R, B (p₀.atSite x))/2 := by
    simp only [shortPairs,← sub_div,← sum_sub_distrib]
    change (∑ v ∈ offsets r, ∑ i ∈ G.pairRoots T v, F v i)/12 = _
    rw [sum_congr rfl roots,sum_comm,sum_div,sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm,sum_congr rfl (fun h _ => spoke x hx h),sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  rw [graph,Mod.pairs,Mod.pairs,← sum_div,← sum_div,← sub_div,← sum_sub_distrib]
  change (∑ x ∈ Block.interior D R, B (p₀.atSite x))/2 = (∑ i, B i)/2
  rw [← sum_image p₀.inj_inner]
  congr 1
  refine sum_subset (subset_univ _) fun i _ out => ?_
  refine sub_eq_zero.mpr (sum_congr rfl fun v hv => ?_)
  have h0 : (hex (0:Lattice):ℝ) ≤ R :=
    (Nat.cast_le.mpr (Nat.zero_le (hex v))).trans (inside v hv)
  have center := p₀.misses safe tz out ((lattice_distance 0).trans h0)
  have tip := p₀.misses safe tz out ((lattice_distance v).trans (inside v hv))
  rw [at_zero] at center
  rw [FinVol.reindex p₀.pos] at tip
  simp only [relative,FinVol.reindex p₀.pos,Pi.add_apply,center,tip,add_zero]

end Orient.Vib.Pinned.Net
