import Order.PhysicalCut

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R t : ℝ} (G : Net b p y l q)

lemma tag_sum (card : (b.placed p y).card = b.fixed+b.free) (a : Params)
    (R t : ℝ) (u : b.Space) :
    G.routedPairs true a R (G.farList R t) u =
      (∑ x ∈ G.tags R t, pair a (offset G.frame x.1 x.2) (G.diff true u x.1 x.2))/2/6 := by
  let F (x : G.Tag) := pair a (offset G.frame x.1 x.2) (G.diff true u x.1 x.2)
  let row (i : G.Sites) := (G.allList R t i).image fun v => (i,v)
  have fixed (e : Bond b) (off : ¬ mobile e) : jump b e.1 e.2 u = 0 := by
    rcases e with ⟨i,j⟩
    cases i <;> cases j <;> simp [mobile,jump,value] at off ⊢
  have tagged : ∑ x ∈ G.tags R t, F x = ∑ x ∈ univ.biUnion row, F x := by
    unfold tags
    refine sum_filter_of_ne fun x _ ne => ?_
    by_contra off
    apply ne
    unfold F
    rw [G.true_diff card u x,fixed _ off]
    simp [pair]
  have sep : Set.PairwiseDisjoint ↑(univ : Finset G.Sites) row := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨v,_,hv⟩ := mem_image.mp hi
    obtain ⟨w,_,hw⟩ := mem_image.mp hj
    exact ne (congrArg Prod.fst (hv.trans hw.symm))
  have parts (i : G.Sites) : ∑ x ∈ row i, F x =
      (∑ v ∈ offsets R, F (i,v)) + ∑ v ∈ G.farList R t i, F (i,v) := by
    have dis : Disjoint (offsets R) (G.farList R t i) :=
      disjoint_left.mpr fun v hv hw =>
        (G.far_cut R t i v hw).1.not_ge ((offsets_iff v R).mp hv).2
    have inj : Function.Injective (fun v : Lattice => (i,v)) := fun _ _ h => (Prod.mk.inj h).2
    unfold row
    rw [sum_image inj.injOn,allList,sum_union dis]
  change _ = (∑ x ∈ G.tags R t, F x)/2/6
  rw [tagged,sum_biUnion sep]
  simp_rw [parts]
  rw [sum_add_distrib,sum_comm,add_div,add_div]
  simp only [routedPairs,short,long,edge,reference,↓reduceIte,offset_zero,sub_zero,F]

lemma tag_weight {v : Copies b} (card : (b.placed p y).card = b.fixed+b.free)
    (hit : ∀ x ∈ G.tags R t, G.bondOf x ∈ bonds p b y v t ∧
      vectorAt p b y v (G.bondOf x) = offset G.frame x.1 x.2)
    (a : Params) (u : b.Space) :
    G.routedPairs true a R (G.farList R t) u =
      (∑ e ∈ bonds p b y v t, (G.multiplicity R t e:ℝ)/6 * term a p b y v u e)/2 := by
  have each (x : G.Tag) (hx : x ∈ G.tags R t) :
      pair a (offset G.frame x.1 x.2) (G.diff true u x.1 x.2) =
        term a p b y v u (G.bondOf x) := by
    rw [term,(hit x hx).2,G.true_diff card u x]
  have grouped := sum_fiberwise_of_maps_to' (s := G.tags R t) (t := bonds p b y v t)
    (g := G.bondOf) (fun x hx => (hit x hx).1) (term a p b y v u)
  rw [G.tag_sum card,sum_congr rfl each,← grouped,div_right_comm]
  simp only [sum_const,nsmul_eq_mul,multiplicity,div_mul_eq_mul_div,sum_div]

end Orient.Vib.Pinned.Net
