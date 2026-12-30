import Order.LeafTables

/-! A transition only has to decide equality of the wrapped positions
of two candidates. Once all such decisions are known the minimum label
specified by the book is forced. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud} {Q B : Cell}
  {i k : Lattice} {x y : Plane}

def entryIds (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (entries r j p X).image Prod.fst

def identified (p : Period) (A : Finset (ℕ × Plane)) (i k : ℕ) :=
  ∃ x y, (i,x) ∈ A ∧ (k,y) ∈ A ∧ p.wrap x = p.wrap y

lemma entryIds_eq (R : Ready r j) (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (px : Predictions r j p X) (py : Predictions r j p Y) (hs : prec r.a ≤ 1/1000)
    (lay : layout r j p X = layout r j p Y) :
    entryIds r j p X = entryIds r j p Y := by
  have formula (X : Cloud) : entryIds r j p X =
      (leaves r.a (r.a.M j) p (fixed r j p X)).biUnion (fun Q =>
        ((candidates r j p X Q).image Prod.fst).image fun i => Encodable.encode (Q,i)) := by
    simp only [entryIds,entries,Finset.biUnion_image,Finset.image_image,Function.comp_def]
  rw [formula,formula]
  have leavesEq := (Prod.mk.inj (Prod.mk.inj lay).2).1
  conv_rhs => rw [← leavesEq]
  exact Finset.biUnion_congr rfl fun Q q => by rw [table_eq R hx hy px py hs lay q]

private lemma first_preimage {A : Finset (ℕ × Plane)} (unique : UniqueLift A)
    {a : ℕ} (h : (a,x) ∈ A) :
    ((A.filter fun t => p.wrap t.2 = p.wrap x).image Prod.fst : Set ℕ) =
      {b | identified p A a b} := by
  ext b
  constructor
  · intro m
    obtain ⟨⟨n,y⟩,k,e⟩ := Finset.mem_image.mp m
    subst b
    exact ⟨x,y,h,(Finset.mem_filter.mp k).1,(Finset.mem_filter.mp k).2.symm⟩
  rintro ⟨u,v,a',b',w⟩
  rw [unique _ _ _ a' h] at w
  exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨b',w.symm⟩,rfl⟩

lemma labels_of_matches (ox : AtlasOK r j p X) (oy : AtlasOK r j p Y)
    (ids : entryIds r j p X = entryIds r j p Y)
    (connect : ∀ i k, identified p (entries r j p X) i k ↔ identified p (entries r j p Y) i k) :
    labelSet r j p X = labelSet r j p Y := by
  have force {A C : Finset (ℕ × Plane)} (a : UniqueLift A) (b : UniqueLift C)
      (eq : A.image Prod.fst = C.image Prod.fst)
      (e : ∀ i k, identified p A i k ↔ identified p C i k) :
      (A.image fun i => (i.1,first p A (p.wrap i.2))) ⊆
        (C.image fun i => (i.1,first p C (p.wrap i.2))) := by
    intro z hz
    obtain ⟨⟨i,x⟩,m,rfl⟩ := Finset.mem_image.mp hz
    have mi : i ∈ C.image Prod.fst := eq ▸ Finset.mem_image_of_mem Prod.fst m
    obtain ⟨⟨k,y⟩,n,w⟩ := Finset.mem_image.mp mi
    change k = i at w
    subst k
    refine Finset.mem_image.mpr ⟨(i,y),n,Prod.ext rfl ?_⟩
    have q : (A.filter fun t => p.wrap t.2 = p.wrap x).image Prod.fst =
        (C.filter fun t => p.wrap t.2 = p.wrap y).image Prod.fst := by
      apply Finset.coe_injective
      rw [first_preimage a m,first_preimage b n]
      exact Set.ext (e i)
    have ha : (A.filter fun t => p.wrap t.2 = p.wrap x).Nonempty :=
      ⟨_,Finset.mem_filter.mpr ⟨m,rfl⟩⟩
    have hb : (C.filter fun t => p.wrap t.2 = p.wrap y).Nonempty :=
      ⟨_,Finset.mem_filter.mpr ⟨n,rfl⟩⟩
    change first p C (p.wrap y) = first p A (p.wrap x)
    rw [first,first,dite_eq_left hb,dite_eq_left ha]
    congr 1
    exact q.symm
  exact Finset.Subset.antisymm (force ox.2 oy.2 ids connect)
    (force oy.2 ox.2 ids.symm fun i k => (connect i k).symm)

lemma candidate_gauge (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X)
    (a : (i,x) ∈ candidates r j p X Q) :
    gauge p (x-ctr p Q) ≤ 0.58*width p Q := by
  let u := side (r.a.M j) Q
  let v := predictedOffset r.a u (prediction r j p Q X) i
  let y := (r.spacing j)⁻¹ • (x-ctr p Q)
  have reg := vertex_reg q
  obtain ⟨mx,ex⟩ := candidate_index reg a
  have g : gauge p v ≤ 0.5625*u := by
    dsimp only [candidates] at a
    rw [ite_eq_right reg.2.not_gt] at a
    obtain ⟨w,mw,eq⟩ := Finset.mem_image.mp a
    unfold v
    rw [← (Prod.mk.inj eq).1]
    exact (Finset.mem_filter.mp mw).2.2
  have d := image_close pr q mx
  rw [ex,norm_sub_rev] at d
  have e : gauge p y ≤ 0.58*u := by
    have t := gauge_add p (y-v) v
    rw [sub_add_cancel] at t
    have w : ‖y-v‖ ≤ 10*prec r.a*u := d
    have up : 0 ≤ u := by unfold u side; positivity
    linarith only [t,g,w,gauge_bound p (y-v),mul_le_mul_of_nonneg_right hs up,up]
  unfold y at e
  rw [gauge_smul p (inv_pos.mpr (spacing_pos hx)).le,
    inv_mul_le_iff₀ (spacing_pos hx)] at e
  exact e.trans_eq (by change _ = 0.58 * (p.L/2^Q.1); rw [← side_eq hx.1]; unfold u; ring)

end Orient.Rec.Fibre
