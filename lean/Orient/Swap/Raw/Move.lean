import Orient.Swap.Raw.Reference
import Orient.Swap.Loc.Representative

/-! Recentering an output move, including points at the boundary of the
fundamental domain. The fixed particles in `A` are never reindexed. -/
noncomputable section
open LJ Set Filter Topology Orient.Concrete
open scoped Classical
namespace Orient.Swap.Jet

variable {p : Period} {C X : Cloud} {x y : Plane} {u : Map} {r : Run} {j : ℕ}

lemma wrap_mem (p : Period) (x : Plane) : p.wrap x ∈ p.domain := by
  let t := fun i => projection p.angle i x
  let v : Lattice := (⌊t true/p.L⌋,⌊t false/p.L⌋)
  have hu : x - p.shift v ∈ p.domain := by
    apply coords_mem
    intro i
    have e : latticeCoord i v = ⌊t i/p.L⌋ := by cases i <;> rfl
    have a := (le_div_iff₀ p.pos).mp (Int.floor_le (t i/p.L))
    have b := (div_lt_iff₀ p.pos).mp (Int.lt_floor_add_one (t i/p.L))
    rw [map_sub,coords_shift,e]
    change t i-p.L*↑⌊t i/p.L⌋ ∈ Ico (0:ℝ) p.L
    constructor <;> linarith
  have h : ∃ y ∈ p.domain, ∃ w, x = y+p.shift w :=
    ⟨_,hu,v,(sub_add_cancel ..).symm⟩
  rw [Period.wrap,dite_eq_left h]
  exact h.choose_spec.1

lemma wrap_periodic (p : Period) (x : Plane) (v : Lattice) :
    p.wrap (x+p.shift v) = p.wrap x := by
  obtain ⟨w,hw⟩ := wrap_lift p x
  conv_lhs => rw [hw,add_assoc,← shift_add,← sub_neg_eq_add,← shift_neg]
  exact wrap_shift (wrap_mem ..) _

lemma near_sep {η : ℝ} (h : η < sepDist p x y) :
    ∀ᶠ u in 𝓝 (id : Map), η < sepDist p (p.wrap (u x)) (p.wrap (u y)) := by
  let g := fun u : Map => ‖x-y-(u x-u y)‖
  have e : Continuous g := by unfold g; fun_prop
  have lt : g id < sepDist p x y - η := by simpa [g] using sub_pos.mpr h
  filter_upwards [e.continuousAt.eventually (gt_mem_nhds lt)] with u hu
  refine lt_of_lt_of_le (show η < sepDist p x y - g u from by
    change g u < _ at hu; linarith) (le_ciInf fun v => ?_)
  obtain ⟨b,hb⟩ := wrap_lift p (u x)
  obtain ⟨c,hc⟩ := wrap_lift p (u y)
  let d := p.shift (v-(b-c))
  have l := (sep_le p x y (v-(b-c))).trans (show ‖x-y+d‖ ≤ g u + ‖u x-u y+d‖ by
    simpa only [add_sub_add_right_eq_sub,g] using
      (norm_le_norm_sub_add (x-y+d) (u x-u y+d)))
  have eq : u x-u y+d = p.wrap (u x)-p.wrap (u y)+p.shift v := by
    unfold d
    rw [shift_sub,shift_sub]
    conv_lhs => rw [hb,hc]
    abel
  rw [eq] at l
  linarith

def Ready (p : Period) (C : Cloud) (u : Map) :=
  InjOn (p.wrap ∘ u) (↑(C.image Prod.fst) : Set Plane)

lemma sector_near (hc : r.sectorOK j p C) (hη : 0 < r.a.η) :
    ∀ᶠ u in 𝓝 (id : Map), Ready p C u ∧ r.sectorOK j p (Run.move p u C) := by
  have near : ∀ᶠ u in 𝓝 (id : Map), ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      r.a.η < sepDist p (p.wrap (u x.1)) (p.wrap (u y.1)) := by
    refine C.eventually_all.mpr fun x hx => C.eventually_all.mpr fun y hy => ?_
    by_cases e : x = y
    · exact .of_forall fun _ ne => (ne e).elim
    exact (near_sep (hc.1 x hx y hy e)).mono fun _ h _ => h
  filter_upwards [near] with u hu
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    by_contra ne
    have l := (hu a ha b hb (fun h => ne (congrArg Prod.fst h))).trans_le (sep_norm p _ _)
    change p.wrap (u a.1) = p.wrap (u b.1) at he
    rw [he,sub_self,norm_zero] at l
    exact hη.not_ge l.le
  · intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact hu a ha b hb (fun e => ne (by rw [e]))
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨wrap_mem ..,(hc.2 a ha).2⟩

def relabel (r : Run) (j : ℕ) (p : Period) (f : Patch) (u : Map) : Patch :=
  fun i => if i ∈ r.band j then p.wrap (u (f i)) else 0

lemma label_ready (h : Ready p C u) (f : r.labels j C) :
    relabel r j p f.val u ∈ r.labels j (Run.move p u C) := by
  have mem (i) (hi : i ∈ r.band j) : f.val i ∈ C.image Prod.fst := by
    obtain ⟨x,hx,e⟩ := f.property.2.1 i hi
    exact Finset.mem_image.mpr ⟨x,hx,e.symm⟩
  refine ⟨fun i hi l hl e => f.property.1 hi hl (h (mem i hi) (mem l hl) ?_),?_,?_⟩
  · simpa only [relabel,ite_eq_left hi,ite_eq_left hl,Function.comp_apply] using e
  · intro i hi
    obtain ⟨x,hx,e⟩ := f.property.2.1 i hi
    exact ⟨_,Finset.mem_image_of_mem _ hx,by rw [relabel,ite_eq_left hi,e]⟩
  exact fun i hi => ite_eq_right hi

/- The map on the moved sector corresponding to an arbitrary map on the
original sector. Its unused coordinates are fixed, with no choice of lift
required there. -/
def rebase (p : Period) (C : Cloud) (u v : Map) : Map := fun y =>
  if h : ∃ x ∈ C.image Prod.fst, p.wrap (u x) = y then y + (v h.choose - u h.choose) else y

lemma rebase_self (p : Period) (C : Cloud) (u : Map) : rebase p C u u = id := by
  ext1 y
  simp [rebase]

lemma rebase_apply (h : Ready p C u) (hx : x ∈ C.image Prod.fst) (v : Map) :
    p.wrap (rebase p C u v (p.wrap (u x))) = p.wrap (v x) := by
  have g : ∃ y ∈ C.image Prod.fst, p.wrap (u y) = p.wrap (u x) := ⟨x,hx,rfl⟩
  have e := h g.choose_spec.1 hx g.choose_spec.2
  rw [rebase,dite_eq_left g,e]
  obtain ⟨w,hw⟩ := wrap_lift p (u x)
  rw [show p.wrap (u x) + (v x-u x) = v x + p.shift (-w) by
    rw [shift_neg]
    nth_rw 2 [hw]
    abel]
  exact wrap_periodic ..

lemma rebase_line (h : Ready p C u) (o : Dir) (v : Map) (t : ℝ) :
    rebase p C u (line v o t) =
      if o.1 ∈ C.image Prod.fst then line (rebase p C u v) (p.wrap (u o.1),o.2) t
      else rebase p C u v := by
  ext1 y
  by_cases ho : o.1 ∈ C.image Prod.fst
  · rw [ite_eq_left ho]
    by_cases e : y = p.wrap (u o.1)
    · subst y
      have g : ∃ x ∈ C.image Prod.fst, p.wrap (u x) = p.wrap (u o.1) := ⟨_,ho,rfl⟩
      have he := h g.choose_spec.1 ho g.choose_spec.2
      simp only [line,Function.update_self,rebase,dite_eq_left g,he]
      abel
    simp only [line,Function.update_of_ne e,rebase]
    split
    next g =>
      have ne : g.choose ≠ o.1 := fun eq => e (g.choose_spec.2.symm.trans (by rw [eq]))
      rw [Function.update_of_ne ne]
    rfl
  rw [ite_eq_right ho]
  unfold rebase
  split
  next g =>
    have ne : g.choose ≠ o.1 := fun e => ho (e ▸ g.choose_spec.1)
    rw [line,Function.update_of_ne ne]
  rfl

lemma integrand_rebase (h : Ready p C u) (z : Plane) (A : Cloud) (f : r.labels j C) (v : Map) :
    integrand r j p z C f.val A v = integrand r j p z (Run.move p u C)
      (relabel r j p f.val u) A (rebase p C u v) := by
  have e : Run.move p (rebase p C u v) (Run.move p u C) = Run.move p v C := by
    rw [Run.move,Run.move,Finset.image_image]
    exact Finset.image_congr fun x hx => Prod.ext (rebase_apply h (Finset.mem_image_of_mem _ hx) v) rfl
  have l : relabel r j p (relabel r j p f.val u) (rebase p C u v) = relabel r j p f.val v := by
    ext1 i
    by_cases hi : i ∈ r.band j
    · obtain ⟨x,hx,g⟩ := f.property.2.1 i hi
      simp only [relabel,ite_eq_left hi,g]
      exact rebase_apply h (Finset.mem_image_of_mem _ hx) v
    simp [relabel,hi]
  unfold integrand moved
  rw [e]
  exact congrArg (fun g => newDensity r j p (z,Run.move p v C,g) A) l.symm

end Orient.Swap.Jet
