import Orient.Vib.Fixed

/-! Pass the buffer in `Encoding` from representatives to the infinite
periodic lift. The free coordinates of the record need not be central. -/
noncomputable section
open LJ LJ.Local LJ.Exp Set
namespace Orient.Vib

lemma wrap_spec (p : Period) (x : Plane) :
    p.wrap x ∈ p.domain ∧ ∃ v, x = p.wrap x+p.shift v := by
  let y := (rotP p.angle).symm x
  let s := (y 0-y 1/Real.sqrt 3)/p.L
  let t := 2*y 1/(Real.sqrt 3*p.L)
  have h : ∃ z ∈ p.domain, ∃ v, x = z+p.shift v := by
    refine ⟨_,⟨Int.fract s,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,Int.fract t,
      ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,rfl⟩,(⌊s⌋,⌊t⌋),?_⟩
    apply (rotP p.angle).symm.injective
    change y = _
    simp only [Period.shift,map_add,map_smul,LinearIsometryEquiv.symm_apply_apply]
    have := p.pos
    apply plane_ext <;> simp [triPoint,Int.fract,s,t,-Int.self_sub_floor] <;> field_simp <;> ring
  rw [Period.wrap,dite_eq_left h]
  exact h.choose_spec

lemma lift_shift (p : Period) (X : Config) (x : Plane) (v : Lattice) :
    x+p.shift v ∈ (p.lift X).val ↔ x ∈ (p.lift X).val := by
  simp only [Period.lift,Set.mem_iUnion,Set.mem_range]
  constructor
  · rintro ⟨y,hy,w,e⟩
    refine ⟨y,hy,w-v,?_⟩
    rw [show p.shift (w-v) = p.shift w - p.shift v by
      simp only [Period.shift,← triPoint_sub,map_sub]]
    linear_combination (norm := abel) e
  · rintro ⟨y,hy,w,rfl⟩
    refine ⟨y,hy,w+v,?_⟩
    rw [show p.shift (w+v) = p.shift w + p.shift v by
      simp only [Period.shift,triPoint_add,map_add]]
    abel

lemma good_shift {p : Period} {X : Config} {x : Plane} {l q : ℝ}
    (h : Good l q (p.lift X).val x) (v : Lattice) :
    Good l q (p.lift X).val (p.shift v+x) := by
  have a (z) : p.shift v+z ∈ (p.lift X).val ↔ z ∈ (p.lift X).val := by
    rw [add_comm,lift_shift]
  obtain ⟨hx,f,hf,m,c,e⟩ := h
  refine ⟨(a _).mpr hx,fun i => p.shift v+f i,fun _ _ eq => hf (add_left_cancel eq),
    fun i => ⟨(a _).mpr (m i).1,by simpa [near] using (m i).2⟩,?_,fun i => by simpa using e i⟩
  intro y hy hn
  obtain ⟨i,hi⟩ := c (y-p.shift v) ((a _).mp (by simpa using hy)) (by
    rw [near,sub_sub]
    exact ⟨fun eq => hn.1 (by rw [← eq,add_sub_cancel]),hn.2⟩)
  exact ⟨i,by simp [hi]⟩

lemma buffer_lift {p : Period} {X : Cloud} {l q R : ℝ} {y : Plane}
    (h : ∀ z ∈ X, sepDist (some p) z.1 y ≤ R → Good l q (p.lift (points X)).val z.1)
    {z : Plane} (hz : z ∈ (p.lift (points X)).val) (d : ‖z-p.wrap y‖ ≤ R) :
    Good l q (p.lift (points X)).val z := by
  simp only [Period.lift,mem_iUnion,mem_range] at hz
  obtain ⟨x,⟨⟨u,hu,rfl⟩,_⟩,v,rfl⟩ := hz
  apply good_shift _ v
  apply h _ hu
  obtain ⟨w,hw⟩ := (wrap_spec p y).2
  rw [sepDist]
  refine (ciInf_le (show BddBelow (Set.range (fun i => ‖u.1-y+p.shift i‖)) from
    ⟨0,by rintro _ ⟨i,rfl⟩; exact norm_nonneg _⟩) (v+w)).trans ?_
  rw [show p.shift (v+w) = p.shift v+p.shift w by simp only [Period.shift,triPoint_add,map_add],
    show u.1-y+(p.shift v+p.shift w) = p.shift v+u.1-p.wrap y by
      linear_combination (norm := abel) -hw]
  exact d

lemma placed_mem {p : Period} {b : Record} {y : b.Space} (i : Fin b.free) :
    (p.wrap (y i),∅) ∈ b.placed p y :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma free_buffer {p : Period} {b : Record} {y : b.Space} {l q R : ℝ}
    (hl : 0 < l) (hr : 13/10*l ≤ R)
    (h : ∀ i, ∀ z ∈ b.placed p y, sepDist (some p) z.1 (y i) ≤ R →
      Good l q (p.lift (points (b.placed p y))).val z.1) (i : Fin b.free) :
    let S := (p.lift (points (b.placed p y))).val
    Good l q S (p.wrap (y i)) ∧
      ∀ z ∈ S, near l (p.wrap (y i)) z → Good l q S z := by
  have hmem : p.wrap (y i) ∈ (p.lift (points (b.placed p y))).val := by
    simp only [Period.lift,mem_iUnion,mem_range]
    exact ⟨_,⟨⟨_,placed_mem i,rfl⟩,(wrap_spec _ _).1⟩,0,by simp [Period.shift,triPoint_zero]⟩
  exact ⟨buffer_lift (h i) hmem (by rw [sub_self,norm_zero]; linarith),
    fun _ hz hn => buffer_lift (h i) hz (hn.2.trans hr)⟩

end Orient.Vib
