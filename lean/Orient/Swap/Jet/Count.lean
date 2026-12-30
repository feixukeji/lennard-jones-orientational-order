import Orient.Swap.Loc.Unique
import Orient.Swap.Loc.Channels
import Orient.Swap.Incoming

/-! Effective output channels. Encode an interior and its entire assignment
by two members of the local particle pool. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {z : Plane} {X A B : Cloud}
  {f g : Patch}

lemma same_output (s : SpokeScale a) (v : a.Valid) (hr : 0 < a.R j)
    (sp : (run a U).Spaced j) (ha : A ⊆ X) (hb : B ⊆ X)
    (pa : 0 < (run a U).refill j p (z,X \ A,f) A)
    (pb : 0 < (run a U).refill j p (z,X \ B,g) B)
    (e : address (a.R j) f = address (a.R j) g) : A = B ∧ f = g := by
  let l := (run a U).spacing
  change 0 < refill a l j p (z,X \ A,f) A at pa
  change 0 < refill a l j p (z,X \ B,g) B at pb
  obtain ⟨F,hF,t⟩ := refill_witness pa
  obtain ⟨G,hG,u⟩ := refill_witness pb
  have eq := refill_unique s v hr (spacing_range v sp le_rfl) hF hG
    ((Finset.sdiff_union_of_subset ha).trans (Finset.sdiff_union_of_subset hb).symm) rfl t u e
  subst G
  have fg : f = g := by
    ext1 w
    by_cases hw : w ∈ band a j
    · obtain ⟨x,hx,h⟩ := hF.2.2.1.2.1 _ hw
      obtain ⟨y,hy,k⟩ := hG.2.2.1.2.1 _ hw
      have r : liftAt p z (f w) = liftAt p z (g w) :=
        (hF.2.2.2.2.2.1 _ hw).symm.trans (hG.2.2.2.2.2.1 _ hw)
      change f w = x.1 at h
      change g w = y.1 at k
      rw [h,k] at r ⊢
      rw [← wrap_liftAt z (hF.2.2.2.2.1 _ hx).1,r,wrap_liftAt _ (hG.2.2.2.2.1 _ hy).1]
    exact (hF.2.2.1.2.2 _ hw).trans (hG.2.2.1.2.2 _ hw).symm
  subst g
  refine ⟨Finset.Subset.antisymm ?_ ?_,rfl⟩
  · intro x hx
    by_contra h
    exact (hG.2.2.2.2.1 _ (Finset.mem_sdiff.mpr ⟨ha hx,h⟩)).2 (hF.2.2.2.1 _ hx)
  intro x hx
  by_contra h
  exact (hF.2.2.2.2.1 _ (Finset.mem_sdiff.mpr ⟨hb hx,h⟩)).2 (hG.2.2.2.1 _ hx)

def pool (a : Params) (j : ℕ) (p : Period) (z : Plane) (X : Cloud) :=
  X.filter fun x => ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j

lemma pool_card (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (hx : (run a U).sectorOK j p X) :
    (pool a j p z X).card ≤ a.R j ^ 3 := by
  let Y := pool a j p z X
  have sub : Y ⊆ X := Finset.filter_subset _ _
  have hs : separated p a.η Y := fun x h y k => hx.1 _ (sub h) _ (sub k)
  have dom : ∀ x ∈ Y, x.1 ∈ p.domain := fun x h => (hx.2 _ (sub h)).1
  have hk := zero_lt_one.trans_le (K_large a)
  change Y.card ≤ _
  rw [← Finset.card_image_of_injOn (up_inj (z := z) dom)]
  refine rs.card n v (z := z) (up_sep hs z) ?_
  intro u hu
  obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp hu
  exact (Finset.mem_filter.mp h).2.trans (by gcongr; norm_num)

abbrev OutputIndex (r : Run) (j : ℕ) (X : Cloud) :=
  Σ A : X.powerset, r.labels j (X \ A.val)

def active (r : Run) (j : ℕ) (p : Period) (z : Plane) (X : Cloud) :=
  {b : OutputIndex r j X | 0 < r.refill j p (z,X \ b.1.val,b.2.val) b.1.val}

lemma active_count (rs : RefillScale a) (n : Numeric a) (v : a.Valid) (s : SpokeScale a)
    (sp : (run a U).Spaced j) (hx : (run a U).sectorOK j p X)
    (T : Finset (active (run a U) j p z X)) : T.card ≤ (a.R j)^6 := by
  let r := run a U
  let P := (pool a j p z X).image Prod.fst
  let I := active r j p z X
  let tag := fun b : I => address (a.R j) b.val.2.val
  have hr : 0 < a.R j := Nat.cast_pos.mp (zero_lt_one.trans_le (rs.one n j))
  have mem (b : I) (w : Lattice) (hw : w ∈ band a j) : b.val.2.val w ∈ P := by
    obtain ⟨x,hx',e⟩ := b.val.2.property.2.1 w hw
    have near := band_near (l := r.spacing) (p := p) (ν := (z,X \ b.val.1.val,b.val.2.val))
      (o := false) (A := b.val.1.val) (a := a) (j := j) hr b.property hw
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx').1,?_⟩,e.symm⟩
    rw [← e]
    exact near
  have inj : Function.Injective tag := by
    rintro ⟨⟨⟨A,hA⟩,f⟩,pa⟩ ⟨⟨⟨B,hB⟩,g⟩,pb⟩ e
    obtain ⟨rfl,fg⟩ := same_output (p := p) (z := z) (f := f.val) (g := g.val) s v hr sp
      (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) pa pb e
    have eq : f = g := Subtype.ext fg
    subst g
    rfl
  obtain ⟨b,c⟩ := anchor_band a j hr
  have sub : T.image tag ⊆ P ×ˢ P := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨mem x _ b,mem x _ c⟩
  have cnt : P.card ≤ a.R j ^ 3 := Finset.card_image_le.trans (pool_card rs n v hx)
  rw [← Finset.card_image_of_injective T inj]
  refine (Finset.card_le_card sub).trans ?_
  rw [Finset.card_product,show 6 = 3+3 from rfl,pow_add]
  exact Nat.mul_le_mul cnt cnt

theorem active_sum (rs : RefillScale a) (n : Numeric a) (v : a.Valid) (s : SpokeScale a)
    (sp : (run a U).Spaced j) (hx : (run a U).sectorOK j p X)
    (w : ∀ A : Cloud, (run a U).labels j (X \ A) → ℝ≥0∞) {K : ℝ≥0∞}
    (off : ∀ A ∈ X.powerset, ∀ f, ¬ 0 < (run a U).refill j p (z,X \ A,f.val) A → w A f = 0)
    (fee : ∀ A ∈ X.powerset, ∀ f, 0 < (run a U).refill j p (z,X \ A,f.val) A → w A f ≤ K) :
    (∑ A ∈ X.powerset, ∑' f, w A f) ≤ ((a.R j:ℝ≥0∞)^6)*K := by
  let r := run a U
  let I := active r j p z X
  let g := fun b : OutputIndex r j X => w b.1.val b.2
  let _ := fintypeOfFinsetCardLe _ (active_count (p := p) (z := z) rs n v s sp hx)
  have sub : Function.support g ⊆ I := fun b h =>
    Classical.byContradiction fun h' => h (off _ b.1.property b.2 h')
  have eq : (∑ A ∈ X.powerset, ∑' f, w A f) = ∑' b : I, g b := by
    rw [tsum_subtype_eq_of_support_subset sub,ENNReal.tsum_sigma' g]
    exact (X.powerset.tsum_subtype (fun A => ∑' f, w A f)).symm
  rw [eq,tsum_fintype]
  refine (Finset.sum_le_sum (g := fun _ => K)
    (fun b _ => fee _ b.val.1.property b.val.2 b.property)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast active_count rs n v s sp hx (Finset.univ : Finset I)) _

end Orient.Swap
