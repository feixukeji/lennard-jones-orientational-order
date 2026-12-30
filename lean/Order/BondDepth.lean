import Order.TagRadius

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q r t : ℝ} (G : Net b p y l q)
  {v : Copies b} {e : Bond b}

def room (r : ℝ) (i : b.Label) :=
  ∀ z ∈ G.ext.layout.K, 50*r*l ≤ sepDist p (b.pos y i) z

lemma label_root (hl : 0 < l) (hr : 1 ≤ r) (card : (b.placed p y).card = b.fixed+b.free)
    {i : b.Label} (h : G.room r i) :
    ∃ j, G.label j = i ∧ j ∉ shallow p G.ext.layout G.ext.layout.lift (50*r*l) := by
  have member : vertex b p y i ∈ G.ext.layout.placed p G.ext.layout.lift := by
    rw [G.ext.same,vertices_eq]
    exact mem_image_of_mem _ (mem_univ i)
  rw [vertices_eq] at member
  obtain ⟨j,_,eq⟩ := mem_image.mp member
  cases j with
  | inl j =>
    have mem : p.wrap (b.pos y i) ∈ G.ext.layout.K := by
      rw [G.ext.fixed]
      exact mem_image.mpr ⟨j,mem_univ _,congrArg Prod.fst eq⟩
    have far := h _ mem
    rw [← p.sep_wrap,p.wrap_eq (p.wrap_spec _).1,p.sep_self] at far
    exact (not_le.mpr (by have := zero_lt_one.trans_le hr; positivity) far).elim
  | inr j =>
    have e : G.label j = i := labels_injective card (Prod.ext
      ((G.label_pos j).symm.trans (congrArg Prod.fst eq)) rfl)
    refine ⟨j,e,?_⟩
    intro bad
    obtain ⟨z,hz,hz'⟩ := (mem_filter.mp bad).2
    rw [G.label_dist,e] at hz'
    exact (h z hz).not_gt hz'

lemma fixed_subset (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) :
    G.ext.layout.K ⊆ b.K := by
  intro z hz
  obtain ⟨mem,bad⟩ := G.ext.bad z hz
  rcases mem_union.mp mem with pin|active
  · obtain ⟨i,_,he⟩ := mem_image.mp pin
    rw [fixed]
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Prod.fst he⟩
  obtain ⟨i,_,he⟩ := mem_image.mp active
  have eq : p.wrap (y i) = z := congrArg Prod.fst he
  have g := G.ext.good (G.ext.map i)
  rw [G.ext.positions,eq] at g
  exact (bad g).elim

lemma bond_dist (p : Period) (b : Record) (y : b.Space) (v : Copies b) (e : Bond b) :
    sepDist p (b.pos y e.1) (b.pos y e.2) ≤ ‖vectorAt p b y v e‖ := by
  rw [p.sep_symm]
  exact p.sep_le ..

lemma far_room (hl : 0 < l) (hi : l ≤ 1) (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (pin : b.K.Nonempty) (width : p.L ≤ 16*t)
    (len : 1 ≤ ‖vectorAt p b y v e‖) {D : ℝ} (up : ‖vectorAt p b y v e‖ < 2*D)
    (far : ¬ (closePin p b y D e.1 ∧ closePin p b y D e.2)) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ t/(2*l) ∧ ‖vectorAt p b y v e‖ ≤ r*l/4 ∧ G.room r e.1 := by
  let d := ‖vectorAt p b y v e‖
  have deep (z) (hz : z ∈ b.K) : 500*d ≤ sepDist p (b.pos y e.1) z := by
    by_contra! near
    apply far
    refine ⟨⟨z,hz,by unfold d at near; linarith only [near,up,len]⟩,z,hz,?_⟩
    apply lt_of_le_of_lt (p.sep_triangle _ (b.pos y e.1) _)
    rw [p.sep_symm (b.pos y e.2)]
    unfold d at near
    linarith only [near,up,len,bond_dist p b y v e]
  obtain ⟨z,hz⟩ := pin
  have small : 500*d ≤ 2*p.L := (deep z hz).trans (Rec.diameter p _ _)
  refine ⟨4*d/l,(le_div_iff₀ hl).mpr (by change 1 ≤ d at len; linarith only [len,hi]),?_,?_,?_⟩
  · rw [div_le_div_iff₀ hl (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right small hl.le,
      mul_le_mul_of_nonneg_right width hl.le,mul_nonneg (norm_nonneg (vectorAt p b y v e)) hl.le,
      show 0 ≤ d*l by unfold d; positivity]
  · rw [div_mul_cancel₀ _ hl.ne']
    change d ≤ _
    linarith
  intro w hw
  rw [mul_assoc,div_mul_cancel₀ _ hl.ne']
  exact le_trans (by linarith only [show 0 ≤ d from norm_nonneg _] : 50*(4*d) ≤ 500*d)
    (deep w (G.fixed_subset fixed hw))

variable {a : Params} (H : Net b p y l a.analytic)

lemma small_room (hl : 0 < l) (hr : 1 ≤ r) (buf : 64*r ≤ (a.buffer:ℝ))
    (ok : Buffered a p b y l) (active : mobile e) (short : ‖vectorAt p b y v e‖ ≤ r*l/4) :
    H.room r e.1 := by
  have nn := mul_nonneg (zero_le_one.trans hr) hl.le
  have cap := mul_le_mul_of_nonneg_right buf hl.le
  intro z hz
  have far (j : Fin b.free) : a.buffer*l < sepDist p (y j) z := by
    rw [p.sep_symm]
    exact lt_of_not_ge fun near => (H.ext.bad z hz).2 (ok j (z,∅) (H.ext.bad z hz).1 near)
  rcases active with ⟨i,h⟩|⟨j,h⟩
  · rw [h]
    exact le_trans (by linarith only [nn,cap]) (far i).le
  have f := (far j).trans_le (p.sep_triangle _ (b.pos y e.1) z)
  have d := (bond_dist p b y v e).trans short
  rw [p.sep_symm,h] at d
  change sepDist p (y j) _ ≤ _ at d
  linarith only [f,d,nn,cap]

end Orient.Vib.Pinned.Net
