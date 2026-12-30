import Order.PhysicalCut

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R t : ℝ} (G : Net b p y l q)

lemma offset_length (hl : 0 < l) (s : G.Sites) (v : Lattice) :
    ‖offset G.frame s v‖ ≤ 2*‖pt v‖*l := by
  have bound (x : G.Sites) : ‖vector G.fans x‖ ≤ 13/10*l := by
    rw [vector]
    split
    · exact ((G.fans x.1).spoke x.2).2
    rw [norm_zero]
    positivity
  unfold offset
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun _ _ => bound _)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_range]
  linarith only [mul_le_mul_of_nonneg_right (route_length v) hl.le,
    mul_nonneg (norm_nonneg (pt v)) hl.le]

lemma label_pos (i : Fin G.ext.layout.free) :
    p.wrap (G.ext.layout.lift i) = p.wrap (b.pos y (G.label i)) :=
  (G.has_label i).choose_spec

lemma label_dist (i : Fin G.ext.layout.free) (z : Plane) :
    sepDist p (G.ext.layout.lift i) z = sepDist p (b.pos y (G.label i)) z := by
  rw [← p.sep_wrap,G.label_pos,p.sep_wrap]

lemma tag_length (hl : 0 < l) (big : 2*R*l ≤ t) (ht : 0 < t)
    {x : G.Tag} (m : x ∈ G.tags R t) :
    x.2 ≠ 0 ∧ ‖offset G.frame x.1 x.2‖ < 2*t := by
  have h := (G.tag_iff x).mp m
  have small : x.2 ∈ offsets (t/(2*l)) := by
    rcases mem_union.mp h.1 with short|far
    · obtain ⟨nz,le⟩ := (offsets_iff _ _).mp short
      exact (offsets_iff _ _).mpr ⟨nz,le.trans ((le_div_iff₀ (by positivity)).mpr
        (by linarith only [big]))⟩
    exact (mem_filter.mp far).1
  obtain ⟨nz,le⟩ := (offsets_iff _ _).mp small
  exact ⟨nz,(G.offset_length hl _ _).trans_lt
    (by linarith only [ht,(le_div_iff₀ (by positivity)).mp le])⟩

lemma tag_index {v : Copies b} {x : G.Tag} (choice : Root.LiftChoice p b y v t)
    (hr : 8*t ≤ p.L) (short : ‖offset G.frame x.1 x.2‖ < 2*t)
    (hit : p.wrap (G.ext.layout.lift x.1.1 + offset G.frame x.1 x.2) =
        p.wrap (G.ext.layout.lift (move G.frame x.2 x.1).1)) :
    vectorAt p b y v (G.bondOf x) = offset G.frame x.1 x.2 := by
  let o := offset G.frame x.1 x.2
  let i := (G.bondOf x).1
  let j := (G.bondOf x).2
  have shift : ∃ w, b.pos y j - b.pos y i + p.shift w = o := by
    obtain ⟨s,hs⟩ := (p.wrap_spec (G.ext.layout.lift x.1.1)).2
    obtain ⟨r,hr⟩ := (p.wrap_spec (G.ext.layout.lift x.1.1+o)).2
    obtain ⟨a,ha⟩ := (p.wrap_spec (b.pos y i)).2
    obtain ⟨c,hc⟩ := (p.wrap_spec (b.pos y j)).2
    have h₁ : p.wrap (G.ext.layout.lift x.1.1) = p.wrap (b.pos y i) := G.label_pos _
    have h₂ : p.wrap (G.ext.layout.lift x.1.1+o) = p.wrap (b.pos y j) :=
      hit.trans (G.label_pos _)
    rw [h₁] at hs
    rw [h₂] at hr
    refine ⟨r-s-(c-a),?_⟩
    rw [p.shift_sub,p.shift_sub,p.shift_sub]
    linear_combination (norm := abel) hc - ha + hs - hr
  obtain ⟨w,hw⟩ := shift
  have small : ‖b.pos y j - b.pos y i + p.shift w‖ < 2*t := hw.symm ▸ short
  have close := choice.2 i j ((p.sep_le _ _ w).trans_lt small)
  rw [Root.copyAt,add_sub_right_comm] at close
  have eq : v i j = w := by
    by_contra ne
    have gap := Root.period_gap (p := p) ne
    have h := norm_sub_le (b.pos y j-b.pos y i+p.shift (v i j)) (b.pos y j-b.pos y i+p.shift w)
    rw [add_sub_add_left_eq_sub] at h
    linarith only [gap,hr,h,small,close,p.pos]
  change b.pos y j-b.pos y i+p.shift (v i j) = o
  rw [eq,hw]

variable {a : Params} (H : Net b p y l a.analytic)

lemma tag_depth (hl : 0 < l) (big : 64*R ≤ (a.buffer:ℝ)) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) {x : H.Tag} (mem : x ∈ H.tags R t) :
    x.1.1 ∉ shallow p H.ext.layout H.ext.layout.lift (50*max R ‖pt x.2‖*l) := by
  obtain ⟨list,touch⟩ := (H.tag_iff x).mp mem
  rcases mem_union.mp list with short|far
  swap
  · obtain ⟨_,lt,h⟩ := mem_filter.mp far
    rw [max_eq_right lt.le]
    exact h
  have len := ((offsets_iff _ _).mp short).2
  rw [max_eq_left len]
  have walk := move_dist H.frame hl x.1 x.2
  have travel : sepDist p (H.ext.layout.lift x.1.1)
      (H.ext.layout.lift (move H.frame x.2 x.1).1) ≤ 3*R*l := by
    refine walk.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [route_length x.2,len,norm_nonneg (pt x.2)])
      hl.le
  intro near
  obtain ⟨z,hz,dist⟩ := (mem_filter.mp near).2
  have cap := mul_le_mul_of_nonneg_right big hl.le
  have nn := mul_nonneg ((norm_nonneg _).trans len) hl.le
  rcases touch with left|right
  · have h := H.ext.pin_distance ok _ ((H.active_iff card x.1.1).mp left) _ hz
    linarith only [dist,cap,nn,h]
  have h := H.ext.pin_distance ok _ ((H.active_iff card (move H.frame x.2 x.1).1).mp right) _ hz
  rw [p.sep_symm] at travel
  exact h.not_ge ((p.sep_triangle _ (H.ext.layout.lift x.1.1) _).trans
    (by linarith only [dist,travel,cap,nn]))

end Orient.Vib.Pinned.Net
