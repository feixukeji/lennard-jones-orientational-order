import Order.LeafImage
import Order.EdgeCount

/-! The candidate list is a function of the outline. The remaining
identifications are local pairs of candidate indices. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud} {Q B : Cell}
  {i k : Lattice} {x y : Plane}

lemma small_table (s : side (r.a.M j) Q < Code.threshold r.a)
    (q : Q ∈ leaves r.a (r.a.M j) p (fixed r j p X)) :
    (Q,i) ∈ dots r j p X ↔ i ∈ (candidates r j p X Q).image Prod.fst := by
  constructor
  · intro m
    obtain ⟨q,_,t⟩ := Finset.mem_biUnion.mp m
    obtain ⟨⟨v,x⟩,a,e⟩ := Finset.mem_image.mp t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Finset.mem_image_of_mem _ a
  intro m
  obtain ⟨⟨v,x⟩,h,e⟩ := Finset.mem_image.mp m
  subst i
  exact Finset.mem_biUnion.mpr ⟨Q,Finset.mem_filter.mpr ⟨q,s⟩,Finset.mem_image_of_mem _ h⟩

lemma table_eq (R : Ready r j) (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (px : Predictions r j p X) (py : Predictions r j p Y) (hs : prec r.a ≤ 1/1000)
    (lay : layout r j p X = layout r j p Y)
    (q : Q ∈ leaves r.a (r.a.M j) p (fixed r j p X)) :
    (candidates r j p X Q).image Prod.fst = (candidates r j p Y Q).image Prod.fst := by
  simp only [layout,Prod.mk.injEq] at lay
  obtain ⟨_,l,v,_,d,h⟩ := lay
  have q' := l ▸ q
  ext i
  rcases lt_or_ge (side (r.a.M j) Q) (Code.threshold r.a) with a|a
  · rw [← small_table a q,← small_table a q',d]
  by_cases m : Q ∈ vertices r j p X
  · rw [predicted_iff R hx px hs m,predicted_iff R hy py hs (v ▸ m),congrFun h Q]
  have none {Z : Cloud} (t : Q ∈ leaves r.a (r.a.M j) p (fixed r j p Z))
      (k : Q ∉ vertices r j p Z) : i ∉ (candidates r j p Z Q).image Prod.fst := by
    intro n
    obtain ⟨⟨w,z⟩,mz,_⟩ := Finset.mem_image.mp n
    exact k (Finset.mem_filter.mpr ⟨t,a,_,(candidate_index ⟨t,a⟩ mz).1⟩)
  exact iff_of_false (none q m) (none q' (v ▸ m))

lemma index_distance (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (m : Q ∈ vertices r j p X)
    (h : (i,x) ∈ candidates r j p X Q) :
    ‖x-ctr p Q‖ ≤ 1.2*width p Q := by
  let v := predictedOffset r.a (side (r.a.M j) Q) (prediction r j p Q X) i
  have reg := vertex_reg m
  obtain ⟨l,e⟩ := candidate_index reg h
  have d : gauge p v ≤ 0.5625*side (r.a.M j) Q := by
    dsimp only [candidates] at h
    rw [ite_eq_right reg.2.not_gt] at h
    obtain ⟨w,mw,eq⟩ := Finset.mem_image.mp h
    unfold v
    rw [← (Prod.mk.inj eq).1]
    exact (Finset.mem_filter.mp mw).2.2
  have err := image_close pr m l
  rw [e,norm_sub_rev] at err
  have a := (norm_le_norm_sub_add _ v).trans (add_le_add err ((norm_gauge p v).trans
    (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2))))
  have t : 0 ≤ side (r.a.M j) Q := by unfold side; positivity
  have u := a.trans (show _ ≤ 1.2*side (r.a.M j) Q by
    linarith only [t,mul_le_mul_of_nonneg_right hs t])
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (spacing_pos hx)).le,
    inv_mul_le_iff₀ (spacing_pos hx)] at u
  exact u.trans_eq (by unfold width; rw [← side_eq hx.1]; ring)

lemma near_centres (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X)
    (a : (i,x) ∈ candidates r j p X Q) (c : (k,y) ∈ candidates r j p X B)
    (eq : p.wrap x = p.wrap y) : B ∈ neighbours p (vertices r j p X) Q := by
  refine Finset.mem_filter.mpr ⟨b,?_⟩
  have t : sepDist p (ctr p Q) x ≤ 1.2*width p Q := by
    rw [p.sep_symm]; exact (p.sep_le_norm _ _).trans (index_distance hx pr hs q a)
  have u := (p.sep_le_norm _ _).trans (index_distance hx pr hs b c)
  rw [← p.sep_wrap _ x,eq] at t
  rw [← p.sep_wrap y _] at u
  rw [← p.sep_wrap]
  refine (p.sep_triangle _ (p.wrap y) _).trans ?_
  linarith [width_pos p Q,width_pos p B]

end Orient.Rec.Fibre
