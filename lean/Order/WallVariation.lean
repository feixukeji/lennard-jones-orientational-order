import Order.GroupTests

/-! Restrict wall increments to common roots before differentiating.
The orientation of the tests can change from one root to another. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q r R : ℝ}
    (G : Net b p y l q) {s : G.Sites} {M L m : ℕ} {D : Finset Lattice}
    {I : Finset (TestIndex b m)} {ζ : Lattice → ℝ} {a : Params}

def nearTests (I : Finset (TestIndex b m)) (r : ℝ) :=
  I.filter fun j => (2:ℝ)^j.2.1.val < r

def allTests (s : G.Sites) (D : Finset Lattice) (R r : ℝ) (I : Finset (TestIndex b m)) :=
  ∀ x ∈ Block.interior D R, ∀ i, G.ext.map i = (move G.frame x s).1 →
    ∀ j : Block.WallCode m, (2:ℝ)^j.1.val < r → (i,j) ∈ I

lemma wall_group_sum (hb : 0 < a.b) (chart : G.chartAt s M) (size : narrow D M)
    (hr : 2*R ≤ M) (hs : 4*r ≤ R) (p₀ : Block.Frame D L) (n : ℕ)
    (u : InputVec b) (Y : Field L)
    (align : ∀ v ∈ D, G.readPatch s ((flatten b).symm u) v = Y (p₀.atSite v))
    (f : Lattice → Fin b.free) (mapped : ∀ x ∈ D, G.ext.map (f x) = (move G.frame x s).1) :
    ∑ j ∈ Block.wallSet D R r m, G.fee a n (m := m) (f j.1,j.2) u =
      ∑ j ∈ Block.wallSet D R r m, Mod.single a n (p₀.placeWall j) Y := by
  unfold Block.wallSet
  rw [sum_product,sum_product]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_filter,sum_filter,Fintype.sum_sigma,Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  by_cases small : (2:ℝ)^k.val < r
  · simp only [ite_eq_left small]
    exact G.grouped_tests hb chart size hr p₀ u Y align hx (mapped x (mem_filter.mp hx).1)
      k (by linarith only [small,hs]) (Radial.cut (Radial.join n))
  simp only [ite_eq_right small]

lemma wall_variation (hb : 0 < a.b) (openP : G.openAt s M) (size : narrow D M)
    (live : D.Nonempty) (hr : 2*R ≤ M) (hs : 4*r ≤ R)
    (safe : Block.Protected D R ζ) (full : G.allTests s D R r I)
    (p₀ : Block.Frame D L) (n : ℕ) (u w : InputVec b) (Y Z : Field L)
    (supp : G.supported s D ζ ((flatten b).symm w))
    (align : ∀ v ∈ D, G.readPatch s ((flatten b).symm u) v = Y (p₀.atSite v))
    (align' : ∀ v ∈ D, G.readPatch s ((flatten b).symm (u+w)) v = (Y+Z) (p₀.atSite v)) :
    (∑ j ∈ nearTests I r, G.fee a n j (u+w)) - (∑ j ∈ nearTests I r, G.fee a n j u) =
      (∑ j ∈ Block.wallSet D R r m, Mod.single a n (p₀.placeWall j) (Y+Z)) -
      (∑ j ∈ Block.wallSet D R r m, Mod.single a n (p₀.placeWall j) Y) := by
  obtain ⟨f,inj,mapped⟩ := G.labels_on openP size.sub live
  let g (j : Lattice × Block.WallCode m) : TestIndex b m := (f j.1,j.2)
  let S := Block.wallSet D R r m
  have unique : Set.InjOn g ↑S := by
    intro i hi j hj e
    obtain ⟨e,t⟩ := Prod.mk.inj e
    exact Prod.ext (inj (mem_filter.mp (mem_product.mp hi).1).1
      (mem_filter.mp (mem_product.mp hj).1).1 e) t
  have sub : S.image g ⊆ nearTests I r := by
    refine image_subset_iff.mpr fun j hj => ?_
    obtain ⟨hx,hk⟩ := mem_product.mp hj
    have small := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨full _ hx _ (mapped _ (mem_filter.mp hx).1) _ small,small⟩
  rw [← G.wall_group_sum hb openP.1 size hr hs p₀ n _ _ align' f mapped,
      ← G.wall_group_sum hb openP.1 size hr hs p₀ n _ _ align f mapped,
      ← sum_sub_distrib,← sum_sub_distrib]
  let F (j : TestIndex b m) := G.fee a n j (u+w) - G.fee a n j u
  change ∑ j ∈ nearTests I r, F j = ∑ j ∈ S, F (g j)
  rw [← sum_image unique]
  refine (sum_subset sub ?_).symm
  intro j hj out
  have small := (mem_filter.mp hj).2
  have miss : G.root j.1 ∉ G.innerSpokes s D R := by
    intro mem
    obtain ⟨⟨x,h⟩,mem,eq⟩ := mem_image.mp mem
    have hx := (mem_product.mp mem).1
    have mapx : G.ext.map (f x) = G.ext.map j.1 :=
      (mapped _ (mem_filter.mp hx).1).trans (congrArg Prod.fst eq)
    exact out (mem_image.mpr ⟨(x,j.2),mem_product.mpr
      ⟨hx,mem_filter.mpr ⟨mem_univ _,small⟩⟩,Prod.ext (G.ext.map.injective mapx) rfl⟩)
  have zero := G.zero_test (a := a) openP.1 size hr safe supp j miss
    (by linarith only [small,hs])
  unfold F fee
  rw [map_add,zero,add_zero,sub_self]

end Orient.Vib.Pinned.Net
