import Order.JetLabels
import Orient.Swap.Jet.Count

/-! For old selections an address determines the chart, then the boundary
assignment and the interior subset. Only positive selections are counted. -/
noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Jet.Prelim
open Concrete

variable {a : Params} {U : Correction} {i : ℕ} {p : Period} {z : Plane}
  {Y A B : Cloud} {f g : Patch} {l : ℕ → ℝ}

private lemma old_broad (sc : SpokeScale (wider a)) (ht : 0 < a.τ)
    (hl : l i ∈ Set.Ioc (0:ℝ) (K₀ a))
    (pos : 0 < weight a l i p (z,Y \ A,f) A true) :
    ∃ F, broad a i p (z,Y \ A,f) A true F := by
  obtain ⟨F,h⟩ := live_exists pos
  exact ⟨F,broad_perturb ht (h.faces sc ht hl) h.1 (fun _ _ => by
    rw [sub_self,norm_zero]; positivity)⟩

private lemma same_old (sc : SpokeScale (wider a)) (wide : SpokeScale (wider (wider a)))
    (ht : 0 < a.τ) (hr : 0 < a.R i) (hl : l i ∈ Set.Ioc (0:ℝ) (K₀ a))
    (ha : A ⊆ Y) (hb : B ⊆ Y)
    (pa : 0 < weight a l i p (z,Y \ A,f) A true)
    (pb : 0 < weight a l i p (z,Y \ B,g) B true)
    (e : address (a.R i) f = address (a.R i) g) : A = B ∧ f = g := by
  obtain ⟨F,hF⟩ := old_broad sc ht hl pa
  obtain ⟨G,hG⟩ := old_broad sc ht hl pb
  have eq := broad_unique wide ht hr hF hG
    ((Finset.sdiff_union_of_subset ha).trans (Finset.sdiff_union_of_subset hb).symm) rfl e
  subst G
  have fg : f = g := by
    funext w
    by_cases hw : w ∈ band a i
    · obtain ⟨x,hx,h⟩ := hF.1.2.2.1.2.1 _ hw
      obtain ⟨y,hy,k⟩ := hG.1.2.2.1.2.1 _ hw
      have r : liftAt p z (f w) = liftAt p z (g w) :=
        (hF.1.2.2.2.2.2.1 _ hw).symm.trans (hG.1.2.2.2.2.2.1 _ hw)
      change f w = x.1 at h
      change g w = y.1 at k
      rw [h,k] at r ⊢
      rw [← wrap_liftAt z (hF.1.2.2.2.2.1 _ hx).1,r,wrap_liftAt _ (hG.1.2.2.2.2.1 _ hy).1]
    exact (hF.1.2.2.1.2.2 _ hw).trans (hG.1.2.2.1.2.2 _ hw).symm
  subst g
  refine ⟨Finset.Subset.antisymm ?_ ?_,rfl⟩
  · intro x hx
    by_contra out
    exact (hG.1.2.2.2.2.1 _ (mem_sdiff.mpr ⟨ha hx,out⟩)).2 (hF.1.2.2.2.1 _ hx)
  intro x hx
  by_contra out
  exact (hF.1.2.2.2.2.1 _ (mem_sdiff.mpr ⟨hb hx,out⟩)).2 (hG.1.2.2.2.1 _ hx)

def value (a : Params) (U : Correction) (i : ℕ) (p : Period) (z : Plane) (Y : Cloud)
    (b : OutputIndex (run a U) i Y) : Fun :=
  labelValue a U i p z Y b.1.val b.2

private lemma at_id (hy : (run a U).sectorOK i p Y) (z : Plane)
    (b : OutputIndex (run a U) i Y) :
    value a U i p z Y b id =
      weight a (run a U).spacing i p (z,Y \ b.1.val,b.2.val) b.1.val true := by
  have sub := mem_powerset.mp b.1.property
  unfold value labelValue
  rw [moved_self (fun x h => (hy.2 x (mem_sdiff.mp h).1).1) z b.2,
    move_id fun x h => (hy.2 x (sub h)).1]

theorem count (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (sc : SpokeScale (wider a)) (wide : SpokeScale (wider (wider a)))
    (hl : (run a U).spacing i ∈ Set.Ioc (0:ℝ) (K₀ a)) (hy : (run a U).sectorOK i p Y)
    (T : Finset (OutputIndex (run a U) i Y))
    (on' : ∀ b ∈ T, 0 < value a U i p z Y b id) : T.card ≤ (a.R i)^6 := by
  let r := run a U
  let P := (pool a i p z Y).image Prod.fst
  let tag := fun b : OutputIndex r i Y => address (a.R i) b.2.val
  have hr : 0 < a.R i := Nat.cast_pos.mp (zero_lt_one.trans_le (rs.one n i))
  have pos (b) (h : b ∈ T) :
      0 < weight a r.spacing i p (z,Y \ b.1.val,b.2.val) b.1.val true :=
    (on' b h).trans_eq (at_id hy z b)
  have mem (b) (h : b ∈ T) (w : Lattice) (hw : w ∈ band a i) : b.2.val w ∈ P := by
    obtain ⟨x,hx,e⟩ := b.2.property.2.1 w hw
    have near := band_near hr (pos b h) hw
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,?_⟩,e.symm⟩
    rw [← e]
    exact near
  have inj : Set.InjOn tag ↑T := by
    rintro ⟨⟨A,hA⟩,f⟩ pa ⟨⟨B,hB⟩,g⟩ pb e
    obtain ⟨rfl,fg⟩ := same_old (a := a) (i := i) (p := p) (z := z) (l := r.spacing)
      (Y := Y) (A := A) (B := B) (f := f.val) (g := g.val)
      sc wide v.2.2.2.2.2.2.1 hr hl (mem_powerset.mp hA) (mem_powerset.mp hB)
      (pos ⟨⟨A,hA⟩,f⟩ pa) (pos ⟨⟨B,hB⟩,g⟩ pb) e
    have eq : f = g := Subtype.ext fg
    subst g
    rfl
  obtain ⟨ba,bb⟩ := anchor_band a i hr
  have sub : T.image tag ⊆ P ×ˢ P := by
    intro y hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    exact mem_product.mpr ⟨mem x hx _ ba,mem x hx _ bb⟩
  have cnt : P.card ≤ a.R i ^ 3 := card_image_le.trans (pool_card rs n v hy)
  rw [← card_image_of_injOn inj]
  refine (card_le_card sub).trans ?_
  rw [card_product,show 6 = 3+3 from rfl,pow_add]
  exact Nat.mul_le_mul cnt cnt

end Orient.Swap.Jet.Prelim
