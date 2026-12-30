import Order.RingPatch
import Order.LossRegion

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code

theorem ring_live {r : Run} {j i : ℕ} {p : Period} {X Y : Cloud} {P W : Patch}
    {N : ℕ → Finset Plane} {c : Plane} {γ : ℝ} {B : Book}
    {b : Record} {x : b.Space}
    (R : Fibre.Ready r j) (hr : LargeR r.a)
    (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (net : Hierarchy p (step r j) (active r j p X) N)
    (hc : c ∈ clean r j p X N i) (hij : i < j)
    (enc : Encoding r j B) (eq : B.encode = encode r) (lo : 0 < γ) (hi : γ < 1)
    (src : B.encode γ j p X = b) (dst : B.encode γ j p Y = {b with lift := x})
    (h : ringPatch r j p X i c P) :
    let V := patch (r.a.R i) true
    let Z := keepBits (r.a.topBit i) Y
    (∀ v ∈ extend V, W v = moved p b x (P v)) →
    Set.InjOn P ↑(extend V) →
    (∀ v ∈ extend V, W v ∈ support p Z) ∧ Set.InjOn W ↑(extend V) ∧
    (∀ v ∈ V, ∀ z ∈ Z, z.1 = p.wrap (W v) → z.2 = ∅) := by
  intro V Z agree inj
  have left := (enc γ lo hi p).2 X hx
  have right := (enc γ lo hi p).2 Y hy
  rw [src] at left
  rw [dst] at right
  obtain ⟨sel,_,_,pins,dom,card,pl,_,piece,_⟩ := left
  have d : Discrete r j B γ p X b := ⟨sel,pins,dom,card,pl⟩
  have rel := piece x ⟨Y,hy,dst⟩
  have placed : b.placed p x = Y.image (fun z => (z.1,∅)) := right.2.2.2.2.2.2.1
  obtain ⟨maps,control⟩ := Fibre.moves d R.valid hx rel
  rw [Fibre.same_support placed] at maps
  have mem (v) (hv : v ∈ extend V) : P v ∈ support p X := by
    apply (h v _).1
    rcases mem_union.mp hv with m | m
    · exact patch_zone hr m
    obtain ⟨⟨u,k⟩,hu,rfl⟩ := mem_image.mp m
    exact zone_spoke hr (mem_product.mp hu).1 k
  refine ⟨?_,?_,?_⟩
  · have keep : points Z = points Y := by
      apply Subtype.ext
      simp [Z,keepBits,points,Finset.coe_image,Set.image_image]
    intro v hv
    rw [agree v hv,support,keep]
    exact maps (mem v hv)
  · intro v hv u hu e
    rw [agree v hv,agree u hu] at e
    have bound := control _ (mem v hv) _ (mem u hu)
    rw [e,sub_self,zero_sub,norm_neg] at bound
    apply inj hv hu
    by_contra ne
    exact bound.not_gt (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr ne)
      (by linarith only [R.int.2.1]))
  rw [eq] at src dst
  have key : fixed r j p X = b.K := congrArg Record.K src
  obtain ⟨_,sels,act⟩ := equal_active (γ := γ) hx hy
    ((congrArg Record.word src).trans (congrArg Record.word dst.symm))
    (key.trans (congrArg Record.K dst.symm))
  have fixed_c : c ∈ fixed r j p X := by
    have active_c := (net.net i).sub (mem_filter.mp (mem_filter.mp hc).1).1
    rcases mem_union.mp active_c with bad | selected
    · exact failures_subset hx bad
    obtain ⟨a,ha,rfl⟩ := mem_image.mp selected
    exact selected_fixed (mem_filter.mp ha).1
  have cleanY : c ∈ clean r j p Y N i := by
    rw [clean,← sels]
    exact hc
  rw [act] at net
  intro v hv z hz wrap
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  change a.1 = p.wrap (W v) at wrap
  have dist : sepDist p c a.1 = sepDist p c (moved p b x (P v)) := by
    rw [wrap,← agree v (mem_union_left _ hv),← p.sep_wrap c (W v),
      p.wrap_eq (fixed_domain hx fixed_c)]
  obtain ⟨m,low,high,_⟩ := h v (patch_zone hr hv)
  obtain ⟨lower,upper⟩ := ring_pin_distance R hx d rel (key ▸ fixed_c) m
  have drift := mul_le_mul_of_nonneg_right R.int.2.1 (p.sep_nonneg c (P v))
  have room : 8*step r j i ≤ sepDist p c a.1 ∧ sepDist p c a.1 ≤ 100000*step r j i := by
    constructor <;> linarith only [dist,lower,upper,drift,low,high,net.pos i]
  have hb : 1 < r.a.B := R.valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  have clear := (clean_band hy hb hr net hij.le cleanY a ha
    (by linarith only [room.1,net.pos i]) (by linarith only [room.2,net.pos i])).2.1
  exact filter_eq_empty_iff.mpr fun k hk le => clear k le hk

end Orient.Rec
