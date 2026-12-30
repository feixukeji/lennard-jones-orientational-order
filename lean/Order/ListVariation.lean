import Order.PlaceSpokes
import Order.SpokeValues
import Order.GraphCut

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q R H : ℝ}
    (G : Net b p y l q) {s : G.Sites} {M K : ℕ} {D : Finset Lattice}
    {ζ : Lattice → ℝ} {a : Params} {U : Correction}

def groupAt (a : Params) (U : Correction) (k : ℕ) (z : InputVec b) :=
  (∑ i ∈ G.core (listRadius a) k, G.itemAt a U k i z) / 6

lemma list_variation (hl : 0 < l) (pin : b.K.Nonempty) (deep : 150*M ≤ G.distance s)
    (openP : G.openAt s M) (size : narrow D M) (hr : 2*R ≤ M)
    (safe : Block.Protected D R ζ) (p₀ : Block.Frame D K)
    (mar : Margin a l) (reg : Regular a.η H U) (k : ℕ) (small : 8*listRadius a*2^k ≤ M)
    (inside : ∀ v ∈ Mod.listSites (listRadius a) k, (hex v:ℝ) ≤ R)
    (u w : InputVec b) (Y Z : Field K)
    (supp : G.supported s D ζ ((flatten b).symm w)) (tz : p₀.Supported ζ Z)
    (align : ∀ v ∈ D, G.readPatch s ((flatten b).symm u) v = Y (p₀.atSite v))
    (align' : ∀ v ∈ D, G.readPatch s ((flatten b).symm (u+w)) v = (Y+Z) (p₀.atSite v)) :
    G.groupAt a U k (u+w) - G.groupAt a U k u =
      (∑ i, Mod.item a U l k i (Y+Z)) - ∑ i, Mod.item a U l k i Y := by
  let F (i : G.Sites) := G.itemAt a U k i (u+w) - G.itemAt a U k i u
  let T (i : Vib.Sites K) := Mod.item a U l k i (Y+Z) - Mod.item a U l k i Y
  have roots (x) (hx : x ∈ Block.interior D R) (h : Fin 6) :
      G.oriented s (x,h) ∈ G.core (listRadius a) k :=
    G.open_list hl pin openP size deep (mem_filter.mp hx).1 h small
  have off (i) (_ : i ∈ G.core (listRadius a) k) (out : i ∉ G.innerSpokes s D R) :
      F i = 0 := by
    unfold F
    apply sub_eq_zero.mpr
    obtain ⟨_,j,L,eq,agree⟩ := G.relative_item a U k i
    rw [eq,Function.comp_apply,Function.comp_apply]
    apply Mod.remainder_agree
    intro v hv
    rw [agree _ _ hv,agree _ _ hv,map_add,
      G.sample_miss openP.1 size hr safe supp out (inside v hv),add_zero]
  have torus : (∑ i, T i) = ∑ x ∈ Block.interior D R, T (p₀.atSite x) := by
    rw [← sum_image p₀.inj_inner]
    symm
    refine sum_subset (subset_univ _) fun i _ out => ?_
    have miss (v) (hv : v ∈ Mod.listSites (listRadius a) k) : periodic Z i v = 0 :=
      p₀.misses safe tz out ((lattice_distance v).trans (inside v hv))
    have center := miss 0 (mem_insert_self ..)
    rw [at_zero] at center
    unfold T
    apply sub_eq_zero.mpr
    apply Mod.remainder_agree
    intro v hv
    have zero : relative i Z v = 0 := by rw [relative,miss v hv,center,sub_zero]
    simpa only [one_smul,zero,add_zero] using Mod.relative_line Y Z i v 1
  have each (x) (hx : x ∈ Block.interior D R) (h : Fin 6) :
      F (G.oriented s (x,h)) = T (p₀.atSite x) := by
    unfold F T
    rw [G.chart_item openP.1 size hr p₀ (u+w) (Y+Z) align' hx h mar reg inside,
      G.chart_item openP.1 size hr p₀ u Y align hx h mar reg inside]
  rw [groupAt,groupAt,← sub_div,← sum_sub_distrib,← sum_sub_distrib]
  change (∑ i ∈ G.core (listRadius a) k, F i)/6 = ∑ i, T i
  rw [G.inner_sum openP.1 size _ F roots off,torus,sum_div]
  refine sum_congr rfl fun x hx => ?_
  simp only [each x hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Orient.Vib.Pinned.Net
