import Orient.Vib.Gra.Discs
import Orient.Vib.Gra.InChart

/-! Move a point of the mean lift by the displacement of its label.
The choice of label is unique by `Encoding`. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib.Root

variable {b : Record} {p : Period} {y x : b.Space} {ε η t : ℝ}

def displace (p : Period) (b : Record) (y x : b.Space) (a : Plane) :=
  if h : ∃ j, p.wrap (b.pos y j) = p.wrap a then
    a + (b.pos x h.choose - b.pos y h.choose) else a

lemma vertex_shift (b : Record) (p : Period) (y : b.Space) (i : Labels b) (v : Lattice) :
    b.pos y i + p.shift v ∈ lifted b p y := by
  apply (lift_shift p _ _ _).mpr
  obtain ⟨w,hw⟩ := (wrap_spec p (b.pos y i)).2
  rw [hw]
  apply (lift_shift p _ _ _).mpr
  simp only [Period.lift,Set.mem_iUnion,Set.mem_range]
  have h : vertex b p y i ∈ b.placed p y := by
    rw [vertices_eq]; exact mem_image_of_mem _ (mem_univ i)
  exact ⟨_,⟨⟨_,h,rfl⟩,(wrap_spec _ _).1⟩,0,by simp [vertex,Period.shift,triPoint_zero]⟩

lemma shifted_label {z : Plane} (hz : z ∈ lifted b p y) :
    ∃ j : Labels b, ∃ v, z = b.pos y j + p.shift v := by
  obtain ⟨j,v,e⟩ := lift_labels hz
  obtain ⟨w,hw⟩ := (wrap_spec p (b.pos y j)).2
  refine ⟨j,v-w,?_⟩
  rw [show p.shift (v-w) = p.shift v-p.shift w by
    simp only [Period.shift,← triPoint_sub,map_sub]]
  linear_combination (norm := abel) e - hw

lemma displace_at (card : (b.placed p y).card = b.fixed+b.free)
    (x : b.Space) (i : Labels b) (v : Lattice) :
    displace p b y x (b.pos y i+p.shift v) = b.pos x i+p.shift v := by
  have h : ∃ j, p.wrap (b.pos y j) = p.wrap (b.pos y i+p.shift v) :=
    ⟨i,(wrap_add _ _ _).symm⟩
  have e : h.choose = i := labels_injective card (Prod.ext
    (h.choose_spec.trans (wrap_add _ _ _)) rfl)
  rw [displace,dite_eq_left h,e]
  abel

lemma displace_bound (card : (b.placed p y).card = b.fixed+b.free)
    (h : b.rel p ε y x) {a c : Plane} (ha : a ∈ lifted b p y) (hc : c ∈ lifted b p y) :
    ‖(displace p b y x a-a)-(displace p b y x c-c)‖ ≤ ε*‖a-c‖ := by
  obtain ⟨i,v,rfl⟩ := shifted_label ha
  obtain ⟨j,w,rfl⟩ := shifted_label hc
  rw [displace_at card,displace_at card,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,
    add_sub_add_comm,show p.shift v-p.shift w = p.shift (v-w) by
      simp only [Period.shift,← map_sub,triPoint_sub]]
  exact h _ _ _

lemma displace_lower (card : (b.placed p y).card = b.fixed+b.free)
    (h : b.rel p ε y x) (small : ε ≤ 1/2)
    {a c : Plane} (ha : a ∈ lifted b p y) (hc : c ∈ lifted b p y) :
    ‖a-c‖ ≤ 2*‖displace p b y x a-displace p b y x c‖ := by
  let F := displace p b y x
  have t := displace_bound card h ha hc
  rw [sub_sub_sub_comm] at t
  have q := norm_le_norm_sub_add (a-c) (F a-F c)
  rw [norm_sub_rev (a-c) (F a-F c)] at q
  unfold F at q
  linarith [mul_le_mul_of_nonneg_right small (norm_nonneg (a-c))]

lemma copies_sep (card : (b.placed p x).card = b.fixed+b.free)
    (sep : separated p η (b.placed p x)) (v : Labels b → Labels b → Lattice)
    (i j k : Labels b) (ne : j ≠ k) :
    η < ‖copyAt b p x v i j-copyAt b p x v i k‖ := by
  have m (i) : vertex b p x i ∈ b.placed p x := by
    rw [vertices_eq]; exact mem_image_of_mem _ (mem_univ i)
  have a := sep _ (m j) _ (m k) ((labels_injective card).ne ne)
  have h := sep_le_wrap p (copyAt b p x v i j) (copyAt b p x v i k)
  simp only [copyAt,wrap_add] at h
  exact a.trans_le h

def LiftChoice (p : Period) (b : Record) (y : b.Space)
    (v : Labels b → Labels b → Lattice) (t : ℝ) :=
  (∀ i, v i i = 0) ∧ ∀ i j, sepDist p (b.pos y j) (b.pos y i) < 2*t →
    ‖copyAt b p y v i j-b.pos y i‖ < 2*t

lemma LiftChoice.hit {v : Labels b → Labels b → Lattice}
    (h : LiftChoice p b y v t) (hr : 8*t ≤ p.L) (ht : 0 < t) (i : Labels b)
    (a : Plane) (ha : a ∈ lifted b p y) (d : ‖a-b.pos y i‖ < 2*t) :
    ∃ j ∈ (univ : Finset (Labels b)), copyAt b p y v i j = a := by
  obtain ⟨j,w,rfl⟩ := shifted_label ha
  refine ⟨j,mem_univ _,?_⟩
  rw [add_sub_right_comm] at d
  have u := h.2 i j ((sep_le p _ _ w).trans_lt d)
  rw [copyAt,add_sub_right_comm] at u
  have e : v i j = w := by
    by_contra ne
    have z := period_gap (p := p) ne
    let g := b.pos y j-b.pos y i
    have s := norm_sub_le (g+p.shift (v i j)) (g+p.shift w)
    rw [add_sub_add_left_eq_sub] at s
    unfold g at s
    linarith
  rw [copyAt,e]

end Orient.Vib.Root
