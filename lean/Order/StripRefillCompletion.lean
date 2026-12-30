import Order.StripRefillGeometry
import Orient.Swap.Loc.Insert

/-! Project the prescribed disc, identify nearby lifts and certify its padded completion. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Swap.Str.Prescribed.Joined
open Concrete

variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel} {A B : Cloud}
  {F Y Z : Patch} {v : Lattice} {x y : Plane × Bits}
  (h : Joined a j l p ν B F Y)
include h

lemma sew (fit : fitField a j (l j) false false Z)
    (inner : ∀ v, rad v < 5*a.R j → Y v = physical a j (l j) p ν Z v)
    (cloud : A = (supplied (a.R j) false false).image
      (fun v => (p.wrap (physical a j (l j) p ν Z v),∅))) :
    sewing a j (l j) p ν false false A Z ∅ ∧ Interior (a.R j) p ν.1 Y A := by
  subst A
  let V := supplied (a.R j) false false
  let f := fun v => (p.wrap (physical a j (l j) p ν Z v), (∅ : Bits))
  have lift (v) (hv : v ∈ V) : Y v = liftAt p ν.1 (f v).1 := by
    have m := disc_mem.mp hv
    have le := h.src.long_center (v := v) (by omega) (h.near _ (by omega))
    change Y v = liftAt p ν.1 (p.wrap (physical a j (l j) p ν Z v))
    rw [← inner v m,End.lift_wrap (by linarith [h.src.size.pos] : ‖Y v-ν.1‖ ≤ p.L/8)]
  have ext (v) (hv : v ∈ V) : v ∈ extend (patch (a.R j) false) := by
    have m := disc_mem.mp hv
    exact Finset.mem_union_left _ (refill_patch.mpr (by omega))
  have inj : InjOn f ↑V := fun v hv w hw eq =>
    h.field_inj (ext v hv) (ext w hw) (by rw [lift v hv,lift w hw,eq])
  constructor
  · simp only [sewing,Bool.false_eq_true,↓reduceIte,Finset.image_empty,Finset.union_empty,
      Finset.card_empty,add_zero]
    exact ⟨fit.1,fun _ => trivial,by simp,trivial,Finset.card_image_of_injOn inj,fit.2⟩
  constructor
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(p.wrap_spec _).1,rfl,v,disc_mem.mp hv,lift _ hv⟩
  intro v hv
  have m := disc_mem.mpr hv
  exact ⟨f v,Finset.mem_image_of_mem f m,lift v m⟩

variable (ins : Interior (a.R j) p ν.1 Y A)
include ins

private lemma poly (hx : x ∈ A) : x.1 ∈ polygon a j p ν := by
  obtain ⟨dom,_,w,hw,e⟩ := ins.all x hx
  have r := h.src.rp
  refine ⟨dom,inside_congr (by omega) (fun _ g => h.src.fixed_boundary g) ?_⟩
  rw [← e]
  exact h.filled_inside hw

private lemma apart : Disjoint ν.2.1 A :=
  Finset.disjoint_left.mpr fun _ hx hy => (h.src.good.2.2.2.2.1 _ hx).2 (h.poly ins hy)

private lemma lift_label (hv : v ∈ patch (a.R j) false) (hy : y ∈ ν.2.1 ∪ A) {d : Lattice}
    (near : ‖y.1+p.shift d-Y v‖ < 1.4*l j) :
    ∃ w, rad w ≤ 6*a.R j ∧ Y w = y.1+p.shift d ∧ (y ∈ A ↔ rad w < 5*a.R j) := by
  rcases Finset.mem_union.mp hy with outside|inside
  · obtain ⟨w,lo,hi,e⟩ := h.exterior_label hv outside near
    exact ⟨w,hi,e,iff_of_false (Finset.disjoint_left.mp (h.apart ins) outside) lo.not_gt⟩
  obtain ⟨_,_,w,hw,e⟩ := ins.all y inside
  have g := refill_patch.mp hv
  have b := h.src.long_center (v := v) (by omega) (h.near _ (by omega))
  have lp := h.src.size.pos
  have t : liftAt p ν.1 y.1 = y.1+p.shift d := centered d (by
    linarith [norm_sub_le_norm_sub_add_norm_sub (y.1+p.shift d) (Y v) ν.1])
  exact ⟨w,by omega,e.trans t,iff_of_true inside hw⟩

private lemma interior_sep (hx : x ∈ A) (hy : y ∈ ν.2.1 ∪ A) (ne : x ≠ y) :
    a.η < sepDist p x.1 y.1 := by
  obtain ⟨dom,off,v,hv,eq⟩ := ins.all x hx
  have g : v ∈ patch (a.R j) false := refill_patch.mpr (by omega)
  have lp := h.src.size.pos
  refine lt_of_lt_of_le (show a.η < 0.99*l j by linarith [h.src.size.gap]) (le_ciInf fun k => ?_)
  let d := -liftIndex p x.1 ν.1-k
  have e : ‖x.1-y.1+p.shift k‖ = ‖y.1+p.shift d-Y v‖ := by
    change Y v = x.1-p.shift (liftIndex p x.1 ν.1) at eq
    unfold d
    rw [eq,shift_sub,shift_neg,← norm_neg (x.1-y.1+p.shift k)]
    congr 1
    abel
  rw [e]
  by_contra! bad
  obtain ⟨w,hw,r,inside⟩ := h.lift_label ins g hy (d := d) (by linarith)
  have diff : w ≠ v := by
    rintro rfl
    obtain ⟨dy,oy,_⟩ := ins.all y (inside.mpr hv)
    apply ne
    have t : p.wrap (y.1+p.shift d) = y.1 := by
      simpa only [shift_neg,sub_neg_eq_add] using wrap_shift dy (-d)
    rw [← r,eq,wrap_liftAt _ dom] at t
    exact Prod.ext t (off.trans oy.symm)
  rw [← r] at bad
  exact bad.not_ge (h.field_sep (by omega) hw diff)

private lemma sep_new : separated p a.η (ν.2.1 ∪ A) := by
  intro x hx y hy ne
  rcases Finset.mem_union.mp hx with outside|inside
  · rcases Finset.mem_union.mp hy with out|ins'
    · exact h.src.good.1 _ (Finset.mem_union_left _ outside) _ (Finset.mem_union_left _ out) ne
    rw [p.sep_symm]
    exact h.interior_sep ins ins' (Finset.mem_union_left _ outside) ne.symm
  exact h.interior_sep ins inside hy ne

private lemma nearby (hv : v ∈ patch (a.R j) false) {z : Plane} (hz : z ∈ support p (ν.2.1 ∪ A))
    (near : ‖z-Y v‖ < 1.4*l j) : z = Y v ∨ ∃ i, Y (v+eu i) = z := by
  obtain ⟨u,hu,d,rfl⟩ := mem_iUnion₂.mp hz
  obtain ⟨y,hy,rfl⟩ := hu.1
  dsimp only at near ⊢
  rw [add_comm (p.shift d)] at near ⊢
  obtain ⟨w,hw,e,_⟩ := h.lift_label ins hv hy near
  rw [← e] at near ⊢
  have b := h.field_close ((refill_patch.mp hv).trans (Nat.le_succ _)) hw near
  rcases lt_or_eq_of_le b with t|t
  · have eq : w = v := by simp [hex,rad] at t; simp [Prod.ext_iff]; omega
    exact .inl (congrArg Y eq)
  obtain ⟨i,hi⟩ := Rigid.hex_one.mp t
  exact .inr ⟨i,congrArg Y (sub_eq_iff_eq_add'.mp hi).symm⟩

private lemma pad_labels (hv : v ∈ extend (patch (a.R j) false)) :
    ∃ x ∈ ν.2.1 ∪ A, liftAt p ν.1 x.1 = pad (a.R j) Y v ∧
      (x ∈ A ↔ rad v < 5*a.R j) ∧ (v ∈ patch (a.R j) false → ∀ k ∈ x.2, a.topBit j < k) := by
  rw [pad,ite_eq_left hv]
  by_cases b : rad v < 5*a.R j
  · obtain ⟨x,hx,e⟩ := ins.each _ b
    refine ⟨x,Finset.mem_union_right _ hx,e.symm,iff_of_true hx b,?_⟩
    simp [(ins.all _ hx).2.1]
  have r := h.src.size.big
  have bound := ext_new hv
  have m : v ∈ patch (a.R j) true := in_patch (by omega) (by omega)
  obtain ⟨x,hx,e,mem,off⟩ := h.src.good.2.2.2.2.2.2.1 v (in_extended m)
  have g := (Finset.mem_union.mp hx).resolve_right (fun u => b (mem.mp u))
  exact ⟨x,Finset.mem_union_left _ g,e.trans (h.fixed _ (by omega)).symm,
    iff_of_false (Finset.disjoint_left.mp (h.apart ins) g) b,fun _ => off m⟩

private lemma pad_star (v) (hv : v ∈ patch (a.R j) false) :
    let P := pad (a.R j) Y
    Concrete.star (support p (ν.2.1 ∪ A)) (l j) (a.τ/10) (a.τ/8) 1.3 (P v)
      (fun i => P (v+eu i)) = 1 := by
  intro P
  have b := refill_patch.mp hv
  have r := h.src.size.big
  have ht := h.src.size.τ.τ
  have lp := h.src.size.pos
  have eq : (fun i => P (v+eu i)) = fun i => Y (v+eu i) := funext (pad_spoke hv)
  rw [eq,show P v = Y v from pad_eq hv]
  refine star_perfect (θ := angle (a.R j) p ν) lp lp ht (by
    rw [sub_self,abs_zero]; have := ht.1; positivity)
    (fun i => h.field_edge (by omega) i (by have := spoke_rad v i; omega))
      ?_ le_rfl (by linarith [ht.1])
  intro x hx ne out
  exact le_of_not_gt fun bad => out ((h.nearby ins hv hx bad).resolve_left ne)

private lemma pad_embedded :
    embedded (patch (a.R j) false) (pad (a.R j) Y) (support p (ν.2.1 ∪ A)) := by
  have r := h.src.size.big
  have lp := h.src.size.pos
  refine mesh_embedded lp ?_ ?_ ?_
  · intro v hv
    obtain ⟨x,hx,e,_⟩ := h.pad_labels ins (Finset.mem_union_left _ hv)
    rw [← e]
    refine in_support hx ?_ _
    rcases Finset.mem_union.mp hx with h'|h'
    · exact (h.src.good.2.2.2.2.1 _ h').1
    exact (ins.all _ h').1
  · intro v hv i hw
    rw [pad_eq hw,pad_eq hv]
    have b := refill_patch.mp hv
    have c := refill_patch.mp hw
    exact (h.edge_length (by omega) i (by omega)).2
  intro v hv x hx ne
  rw [pad_eq hv] at ne ⊢
  by_contra! bad
  obtain ⟨i,rfl⟩ := (h.nearby ins hv hx (by linarith)).resolve_left ne
  have b := refill_patch.mp hv
  exact bad.not_ge (h.edge_length (by omega) i (by have := spoke_rad v i; omega)).1

lemma pad_completion : pad (a.R j) Y ∈ completions a j p ν A false := by
  have r := h.src.size.big
  have fixed (w : Lattice) (hw : w ∈ band a j) : pad (a.R j) Y w = F w :=
    (pad_eq (refill_patch.mpr hw.2)).trans (h.fixed _ (by have := hw.1; omega))
  refine ⟨h.sep_new ins,h.apart ins,h.src.good.2.2.1,fun _ hx =>
    h.poly ins hx,h.src.good.2.2.2.2.1,
    fun w hw => (fixed w hw).trans (h.src.good.2.2.2.2.2.1 w hw),fun _ hv =>
    h.pad_labels ins hv,?_,fun _ hv => ite_eq_right hv,?_,h.pad_embedded ins,?_⟩
  · intro _ x hx
    obtain ⟨_,_,w,b,e⟩ := ins.all _ hx
    have m : w ∈ patch (a.R j) false := refill_patch.mpr (by omega)
    exact ⟨w,m,(pad_eq m).trans e⟩
  · intro v hv w hw e
    rw [pad,ite_eq_left (Finset.mem_coe.mp hv),pad,ite_eq_left (Finset.mem_coe.mp hw)] at e
    exact h.field_inj hv hw e
  have same (w) (hw : w ∈ Concrete.boundary (5*a.R j)) : pad (a.R j) Y w = F w :=
    fixed _ ⟨(boundary_iff.mp hw).ge,by rw [boundary_iff.mp hw]; omega⟩
  refine lt_of_lt_of_eq h.src.good.2.2.2.2.2.2.2.2.2.2.2 (Finset.sum_congr rfl fun w hw => ?_)
  rw [same w hw,same _ (next_step (by omega) hw).1]

lemma pad_unit : refillTerm a l j p ν A (pad (a.R j) Y) = 1 := by
  have bound : l j ≤ Gen.spacing a.w.m a.w.n := by
    have b := h.src.size.upper
    unfold K₀ at b
    linarith
  have cap := cap_band h.src.size.τ h.src.one ⟨h.src.size.pos,bound⟩ h.src.good h.src.on'
    (h.pad_completion ins)
  unfold refillTerm
  dsimp only
  rw [Finset.prod_eq_one (fun w hw => cap w (Finset.mem_filter.mp hw).2),
    Finset.prod_eq_one (h.pad_star ins),one_mul,one_mul]

end Orient.Swap.Str.Prescribed.Joined
