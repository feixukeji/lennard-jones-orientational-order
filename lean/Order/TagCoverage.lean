import Order.BondDepth
import Order.TagChart

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R t r : ℝ}
  (G : Net b p y l q) {v : Copies b}

theorem tag_coverage (hl : 0 < l) (hq : q ≤ 1/100) (cover : TightCoverage q)
    (card : (b.placed p y).card = b.fixed+b.free)
    (hr : 1 ≤ r) (size : r ≤ t/(2*l)) {e : Bond b} (m : e ∈ bonds p b y v t)
    (len : ‖vectorAt p b y v e‖ ≤ r*l/4) (deep : G.room r e.1) (R : ℝ) :
    6 ≤ G.multiplicity R t e := by
  obtain ⟨ne,mob,_⟩ := (mem_filter.mp m).2
  obtain ⟨i,hi,depth⟩ := G.label_root hl hr card deep
  have root : p.wrap (G.ext.layout.lift i) = p.wrap (b.pos y e.1) := by
    rw [G.label_pos,hi]
  let z := G.ext.layout.lift i + vectorAt p b y v e
  have copy : ∃ d, z = b.pos y e.2 + p.shift d := by
    obtain ⟨a,ha⟩ := (p.wrap_spec (G.ext.layout.lift i)).2
    obtain ⟨c,hc⟩ := (p.wrap_spec (b.pos y e.1)).2
    refine ⟨a-c+v e.1 e.2,?_⟩
    unfold z vectorAt
    rw [ha,hc,root,p.shift_add,p.shift_sub]
    abel
  obtain ⟨d,hd⟩ := copy
  have mem : z ∈ lifted b p y := hd.symm ▸ Root.vertex_shift b p y e.2 d
  have hz : p.wrap z = p.wrap (b.pos y e.2) := by rw [hd,wrap_add]
  have nz : z ≠ G.ext.layout.lift i := by
    intro eq
    rw [eq] at hz
    exact ne (labels_injective card (Prod.ext (root.symm.trans hz) rfl))
  have close : ‖z - G.ext.layout.lift i‖ ≤ r*l/4 := by
    simpa only [z,add_sub_cancel_left] using len
  have each (k : Fin 6) :
      ∃ w, ((i,k),w) ∈ G.tags R t ∧ G.bondOf ((i,k),w) = e := by
    let s : G.Sites := (i,k)
    obtain ⟨_,hit,find⟩ := G.tag_chart hl hq cover hr s depth
    obtain ⟨w,hw,hwz⟩ := find z mem nz close
    have arrive := hit w hw
    rw [hwz] at arrive
    have dest : G.label (move G.frame w s).1 = e.2 :=
      labels_injective card (Prod.ext ((G.label_pos _).symm.trans (arrive.symm.trans hz)) rfl)
    have bond : G.bondOf (s,w) = e := Prod.ext hi dest
    refine ⟨w,(G.tag_iff (s,w)).mpr ⟨?_,by rw [bond]; exact mob⟩,bond⟩
    obtain ⟨nonzero,bound⟩ := (offsets_iff w r).mp hw
    change w ∈ G.allList R t s
    apply mem_union.mpr
    rcases le_or_gt ‖pt w‖ R with short | far
    · exact Or.inl ((offsets_iff _ _).mpr ⟨nonzero,short⟩)
    refine Or.inr (mem_filter.mpr ⟨(offsets_iff _ _).mpr ⟨nonzero,bound.trans size⟩,far,?_⟩)
    intro bad
    obtain ⟨x,hx,dist⟩ := (mem_filter.mp bad).2
    exact depth (mem_filter.mpr ⟨mem_univ _,x,hx,dist.trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by norm_num)) hl.le)⟩)
  choose w hw he using each
  have six : (univ : Finset (Fin 6)).card = 6 := by simp
  unfold multiplicity
  refine six.symm.le.trans (card_le_card_of_injOn (fun k => ((i,k),w k))
    (fun k _ => mem_filter.mpr ⟨hw k,he k⟩) ?_)
  intro k _ j _ eq
  exact congrArg (fun x : G.Tag => x.1.2) eq

end Orient.Vib.Pinned.Net
