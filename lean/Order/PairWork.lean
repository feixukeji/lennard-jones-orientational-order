import Order.PairCompare
import Order.PairSeparation

noncomputable section
open LJ LJ.Local Real Filter Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma pair_read (θ : G.Angles) (s : G.Sites) (v : Lattice) (z : InputVec b) :
    G.movedRead θ s z v = (G.sampleMap false s v + G.tiltMap θ s v) z := by
  simp only [movedRead,naturalRead,shiftRead,Pi.add_apply,add_apply,tiltMap_apply]

lemma pair_work (θ : G.Angles) (s : G.Sites) (v : Lattice)
    (first : ContDiff ℝ 2 (pair a (triPoint l v)))
    (last : ContDiff ℝ 2 (pair a (triPoint l v + G.chartError θ s v))) :
    ContDiff ℝ 2 (G.pairChange a θ s v) ∧ ∀ z u,
      fderiv ℝ (G.pairChange a θ s v) z u - G.pairScore θ s v z u =
        fderiv ℝ (pair a (triPoint l v + G.chartError θ s v)) (G.movedRead θ s z v)
          (G.movedRead θ s u v) -
        fderiv ℝ (pair a (triPoint l v)) (G.naturalRead s z v) (G.movedRead θ s u v) := by
  let L := G.sampleMap false s v
  let H := L + G.tiltMap θ s v
  let F := pair a (triPoint l v)
  let J := pair a (triPoint l v + G.chartError θ s v)
  have e : G.pairChange a θ s v = fun z => J (H z) - F (L z) := by
    funext z
    rw [pairChange,movedPair,G.pair_read]
    rfl
  rw [e]
  refine ⟨(last.comp H.contDiff).sub (first.comp L.contDiff),fun z u => ?_⟩
  have front := ((last.differentiable (by norm_num)) (H z)).hasFDerivAt.comp z H.hasFDerivAt
  have back := ((first.differentiable (by norm_num)) (L z)).hasFDerivAt.comp z L.hasFDerivAt
  rw [show fderiv ℝ (fun z => J (H z) - F (L z)) z = _ from (front.sub back).fderiv,
    sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,G.pair_read,G.pair_read,pairScore,ContinuousLinearMap.comp_apply]
  simp only [H,L,naturalRead,add_apply,map_add,sub_add_eq_sub_sub]

set_option maxHeartbeats 900000 in
theorem pair_table (w : Window) (R : ℝ) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      (G : Net b p y l a.analytic), Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free → b.K = univ.image (fun j => p.wrap (b.pin j)) →
      ∀ (θ : G.Angles) {v : Lattice}, v ≠ 0 → ∀ s ∈ G.pairRoots R v,
      ContDiff ℝ 2 (G.pairChange a θ s v) ∧ ∀ z,
      |G.pairChange a θ s v z - G.pairDrift a θ s v z| ≤ K/‖pt v‖^8*G.pairSize θ s v z ∧
      ∀ u, |fderiv ℝ (G.pairChange a θ s v) z u - G.pairScore θ s v z u| ≤
        K/‖pt v‖^8 * √(G.pairSize θ s v z) * ‖G.diff true (axesBack (G.toFrames θ) u) s v‖ := by
  obtain ⟨K,hk,cmp⟩ := Mod.pair_compare w (base_pos w)
  obtain ⟨_,_,model⟩ := Mod.pair_base w (base_pos w)
  refine ⟨K,hk,?_⟩
  filter_upwards [cmp,model,price_range w R,analytic_range w,tight_range w]
    with a estimate energy range small tc
  intro l mem b p y G ok card fixed θ v hv s hs
  rw [range.1] at mem
  have low := base_le mem
  have hl : 0 < l := by linarith only [low,base_pos w]
  have len : 1 ≤ ‖pt v‖ := Mod.tri_le hv 1
  have lp := zero_lt_one.trans_le len
  by_cases touch : G.touches s v
  · have bound := mul_le_mul_of_nonneg_right low (norm_nonneg (pt v))
    have left : baseLength w * ‖pt v‖ ≤ ‖triPoint l v‖ := by
      rw [pt_scale,norm_smul,Real.norm_of_nonneg hl.le]
      exact bound.trans (mul_le_mul_of_nonneg_right (half_le_self hl.le) (norm_nonneg _))
    have right := bound.trans (G.moved_length hl small.1 tc ok range.2.1 θ hv hs touch)
    have floor := le_mul_of_one_le_right (base_pos w).le len
    obtain ⟨sm,eq⟩ := G.pair_work θ s v (energy _ (floor.trans left)).1 (energy _ (floor.trans right)).1
    refine ⟨sm,fun z => ?_⟩
    have cost := estimate _ len _ _ (G.naturalRead s z v) (G.shiftRead θ s z v)
      left right (G.pairDeep s v)
    refine ⟨cost.1,fun u => ?_⟩
    rw [eq]
    have bill := cost.2 (G.movedRead θ s u v)
    have same : ‖G.movedRead θ s u v‖ = ‖G.diff true (axesBack (G.toFrames θ) u) s v‖ := by
      rw [G.moved_read,Function.comp_apply,LinearIsometryEquiv.norm_map]
    rw [same] at bill
    exact bill
  have shallow : ¬G.pairDeep s v := fun h =>
    touch (.inl (G.positive_active hl fixed card s (lt_of_lt_of_le (by positivity) h)))
  have off : G.pairChange a θ s v = fun _ => 0 := by
    funext z
    obtain ⟨x,y,_⟩ := G.pair_inactive θ s v touch z
    change pair a _ (G.movedRead θ s z v) - pair a _ (G.naturalRead s z v) = 0
    rw [x,y]
    simp [pair]
  rw [off]
  refine ⟨contDiff_const,fun z => ⟨?_,fun u => ?_⟩⟩
  · rw [pairDrift,ite_eq_right shallow,sub_zero,abs_zero]
    exact mul_nonneg (by positivity) (G.pairSize_nn ..)
  have zero : G.tiltMap θ s v u = 0 := (G.tiltMap_apply ..).trans
    (G.pair_inactive θ s v touch u).2.2
  rw [fderiv_const_apply,pairScore,ContinuousLinearMap.comp_apply,zero,map_zero,
    zero_apply,sub_zero,abs_zero]
  positivity

end Orient.Vib.Pinned.Net
