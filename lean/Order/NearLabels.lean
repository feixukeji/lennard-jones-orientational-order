import Orient.Rec.Fibre.Small

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def nearLabels (r : Run) (j : ℕ) (p : Period) (L : Finset Cell) (z : Plane) :=
  let A := L.filter fun Q => side (r.a.M j) Q < Code.threshold r.a ∧
    sepDist p (ctr p Q) z < 8*width p Q
  (A ×ˢ grid r.a).image Encodable.encode

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {x y z : Plane}

theorem nearLabels_card (r : Run) (j : ℕ) (p : Period) (K : Finset Plane) (z : Plane) :
    (nearLabels r j p (leaves r.a (r.a.M j) p K) z).card ≤ 35^2*(grid r.a).card := by
  unfold nearLabels
  dsimp only
  apply Finset.card_image_le.trans
  rw [Finset.card_product]
  apply Nat.mul_le_mul_right
  set A := (leaves r.a (r.a.M j) p K).filter fun Q =>
    side (r.a.M j) Q < Code.threshold r.a ∧ sepDist p (ctr p Q) z < 8*width p Q
  rcases A.eq_empty_or_nonempty with h | ⟨T,hT⟩
  · simp [h]
  have sub : A ⊆ leaves r.a (r.a.M j) p K := Finset.filter_subset _ _
  refine level_near A sub z 8 ?_ (l := T.1) ?_
  · intro Q hQ
    simpa using (Finset.mem_filter.mp hQ).2.2
  intro Q hQ
  exact small_level (sub hQ) (sub hT) (Finset.mem_filter.mp hQ).2.1
    (Finset.mem_filter.mp hT).2.1

theorem label_near (R : Ready r j) (hx : r.admissible j p X) (ok : AtlasOK r j p X)
    (hp : 0 < prec r.a) (pinx : x ∈ fixed r j p X)
    (cell : Record.cellIndex p (2^Nat.clog 2 (r.a.M j)) x =
      Record.cellIndex p (2^Nat.clog 2 (r.a.M j)) z)
    (mem : y ∈ X.image Prod.fst) (d : sepDist p y x ≤ 3*r.spacing j) :
    first p (entries r j p X) y ∈
      nearLabels r j p (leaves r.a (r.a.M j) p (fixed r j p X)) z := by
  obtain ⟨w,hw,he⟩ := first_spec ok.1 mem
  obtain ⟨Q,q,t⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨⟨v,u⟩,hu,e⟩ := Finset.mem_image.mp t
  have wrap : p.wrap u = y := (congrArg p.wrap (Prod.mk.inj e).2).trans he
  have small := tiny_near_pin R hx q hu pinx (by rwa [wrap])
  obtain ⟨hv,dist⟩ := small_grid R hx hp small hu
  refine Finset.mem_image.mpr ⟨(Q,v),Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨q,small,?_⟩,hv⟩,(Prod.mk.inj e).1⟩
  have dy : sepDist p (ctr p Q) y ≤ 2*width p Q := by
    rw [p.sep_symm,← wrap,← p.wrap_eq (centre_domain q),p.sep_wrap]
    exact (p.sep_le_norm _ _).trans dist
  have dz : sepDist p x z ≤ 2*r.spacing j := by
    refine (p.sep_le_norm _ _).trans ((p.same_cell (by positivity) cell).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)
    rw [div_le_iff₀ (by positivity),hx.1,mul_comm (r.spacing j)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_pow_clog (by decide : 1 < 2) _))
      (spacing_pos hx).le
  have lower : 1 ≤ side (r.a.M j) Q := by
    rcases Nat.eq_zero_or_pos Q.1 with h | h
    · have m : r.a.M j ≠ 0 := by
        intro hm
        apply p.pos.ne'
        rw [hx.1,hm,Nat.cast_zero,zero_mul]
      rw [side,h,pow_zero,div_one]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr m
    · linarith only [R.threshold,leaf_lower q h]
  have wide : r.spacing j ≤ width p Q := by
    rw [show width p Q = _ from (side_eq hx.1 Q).symm]
    exact le_mul_of_one_le_left (spacing_pos hx).le lower
  refine (p.sep_triangle _ y _).trans_lt ?_
  linarith only [dy,p.sep_triangle y x z,d,dz,wide,width_pos p Q]

end Orient.Rec.Fibre
