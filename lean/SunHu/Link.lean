import SunHu.PeriodicRigidity
import SunHu.EvoExpected

/-! Coordinates on the quotient by a period. Edges always retain
their full plane displacement, including across the period seam. -/
open LJ LJ.Local Finset
open scoped Classical
noncomputable section
namespace SunHu.Rigid

theorem spoke_iff (l : ℝ) (X : Config) (x u : Plane) :
    u ∈ spokes l X x ↔ x+u ∈ X.1 ∧ u ≠ 0 ∧ ‖u‖ ≤ 1.3*l := by
  have a : u ∈ (X.shift (-x)).1 ↔ x+u ∈ X.1 := by
    simpa [add_comm x u] using X.mem_shift (x:=u+x) (z:=-x)
  rw [spokes,Window.mem_points,a]
  change _ ∧ (u ∈ Metric.closedBall (0:Plane) (1.3*l) ∧ u ≠ 0) ↔ _
  rw [mem_closedBall_zero_iff,and_comm (b:=u ≠ 0)]

def Clean (l q : ℝ) (X : Config) := ∀ x ∈ X.1, good l q (X.shift (-x))

theorem Clean.sep {X : Config} {l q : ℝ} (h : Clean l q X)
    (lp : 0 < l) (sm : q ≤ 1/50) {x y : Plane} (a : x ∈ X.1) (b : y ∈ X.1)
    (t : ‖x-y‖ < 0.9*l) : x = y := by
  by_contra e
  have k : x-y ∈ spokes l X y := (spoke_iff _ _ _ _).mpr
    ⟨by simpa using a,sub_ne_zero.mpr e,by linarith⟩
  linarith [(length_range lp sm ((h y b).2 _ k).1).1]

theorem Clean.separated {X : Config} {l q : ℝ} (h : Clean l q X)
    (lp : 0 < l) (sm : q ≤ 1/50) (x : Plane) : separated (spokes l X x) l := by
  intro u a v b t
  exact add_left_cancel (h.sep lp sm ((spoke_iff _ _ _ _).mp a).1
    ((spoke_iff _ _ _ _).mp b).1 (by rw [add_sub_add_left_eq_sub]; exact t))

namespace Grid
variable (p : Evo.Period) (X : Config)
abbrev Vertex := ↥(p.W.points X)
def represents (z : Plane) (i : Vertex p X) := ∃ g : p.Γ, (g:Plane)+i.val=z

theorem rep_self (i : Vertex p X) : represents p X i.val i := ⟨0,by simp⟩
theorem rep_unique {z : Plane} {i j : Vertex p X}
    (a : represents p X z i) (b : represents p X z j) : i=j := by
  obtain ⟨_,h⟩ := a
  obtain ⟨_,e⟩ := b
  exact Subtype.ext (p.canonical ((Window.mem_points _ _ _).mp i.property).2
    ((Window.mem_points _ _ _).mp j.property).2 (h.trans e.symm)).2

theorem rep_mem {z : Plane} {i : Vertex p X} (a : represents p X z i) :
    z ∈ (p.extend X).1 := ⟨_,i.property,a⟩
theorem get_rep {z : Plane} (h : z ∈ (p.extend X).1) :
    ∃ i : Vertex p X, represents p X z i := by
  obtain ⟨x,m,e⟩ := h
  exact ⟨⟨x,m⟩,e⟩

theorem rep_translate {z : Plane} {i : Vertex p X} (h : represents p X z i)
    (g : p.Γ) : represents p X ((g:Plane)+z) i := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨g+v,by rw [AddSubgroup.coe_add,add_assoc]⟩

def star (l : ℝ) (i : Vertex p X) := spokes l (p.extend X) i.val

theorem rep_spoke {z : Plane} {i : Vertex p X} (h : represents p X z i)
    (u : Plane) (l : ℝ) :
    u ∈ star p X l i ↔ z+u ∈ (p.extend X).1 ∧ u ≠ 0 ∧ ‖u‖ ≤ 1.3*l := by
  obtain ⟨g,rfl⟩ := h
  have t := (p.extend X).mem_shift (z:=(g:Plane)) (x:=i.val+u)
  rw [p.periodic,add_comm _ (g:Plane),←add_assoc] at t
  rw [star,spoke_iff,t]

def go (i : Vertex p X) (u : Plane) :=
  if e : i.val+u ∈ (p.extend X).1 then (get_rep p X e).choose else i

theorem reached {z : Plane} {i : Vertex p X} (r : represents p X z i)
    {l : ℝ} {u : Plane} (h : u ∈ star p X l i) :
    represents p X (z+u) (go p X i u) := by
  obtain ⟨g,rfl⟩ := r
  have m := ((spoke_iff _ _ _ _).mp h).1
  rw [add_assoc,go,dite_eq_left m]
  exact rep_translate p X (get_rep p X m).choose_spec _




theorem reverse (l : ℝ) (i : Vertex p X) (u) (h : u ∈ star p X l i) :
    -u ∈ star p X l (go p X i u) ∧ go p X (go p X i u) (-u) = i := by
  have r := reached p X (rep_self p X i) h
  have e := (spoke_iff _ _ _ _).mp h
  have a : -u ∈ star p X l (go p X i u) := by
    rw [rep_spoke p X r,add_neg_cancel_right,norm_neg]
    exact ⟨rep_mem p X (rep_self p X i),neg_ne_zero.mpr e.2.1,e.2.2⟩
  have j := reached p X r a
  rw [add_neg_cancel_right] at j
  exact ⟨a,rep_unique p X j (rep_self p X i)⟩

theorem triangle (l : ℝ) (i : Vertex p X) (u) (h : u ∈ star p X l i)
    (v) (k : v ∈ star p X l i) (ne : v ≠ u) (b : ‖v-u‖ ≤ 1.3*l) :
    v-u ∈ star p X l (go p X i u) ∧ go p X (go p X i u) (v-u) = go p X i v := by
  have r := reached p X (rep_self p X i) h
  have t := reached p X (rep_self p X i) k
  have a : v-u ∈ star p X l (go p X i u) := by
    rw [rep_spoke p X r,add_assoc,add_sub_cancel]
    exact ⟨rep_mem p X t,sub_ne_zero.mpr ne,b⟩
  have j := reached p X r a
  rw [add_assoc,add_sub_cancel] at j
  exact ⟨a,rep_unique p X j t⟩

theorem nearest_site (P : Vertex p X → Prop) (e : ∃ i, P i) (y : Plane) :
    ∃ z : Plane, (∃ i, P i ∧ represents p X z i) ∧
      ∀ x, (∃ i, P i ∧ represents p X x i) → ‖y-z‖ ≤ ‖y-x‖ := by
  obtain ⟨j,a⟩ := e
  let T := {x | (∃ i, P i ∧ represents p X x i) ∧ ‖y-x‖ ≤ ‖y-j.val‖}
  have fin : T.Finite := by
    refine ((p.extend X).2 (‖y-j.val‖+‖y‖)).subset ?_
    rintro x ⟨⟨i,_,r⟩,t⟩
    have b := norm_le_norm_sub_add x y
    rw [norm_sub_rev] at b
    exact ⟨rep_mem p X r,mem_closedBall_zero_iff.mpr (by linarith)⟩
  have nn : fin.toFinset.Nonempty :=
    ⟨j.val,fin.mem_toFinset.mpr ⟨⟨_,a,rep_self p X j⟩,le_rfl⟩⟩
  obtain ⟨z,h,q⟩ := exists_min_image fin.toFinset (fun z => ‖y-z‖) nn
  have k := fin.mem_toFinset.mp h
  refine ⟨z,k.1,?_⟩
  intro x u
  rcases le_total ‖y-x‖ ‖y-j.val‖ with w|w
  · exact q x (fin.mem_toFinset.mpr ⟨u,w⟩)
  · exact k.2.trans w

theorem connected {l : ℝ} {q : Vertex p X → ℝ}
    (d : ∀ i, Rosette l (q i) (star p X l i))
    (P : Vertex p X → Prop) (e : ∃ i, P i)
    (h : ∀ i, P i → ∀ u ∈ star p X l i, P (go p X i u)) :
    ∀ j, P j := by
  intro j
  obtain ⟨z,⟨i,a,r⟩,k⟩ := nearest_site p X P e j.val
  have j₀ := rep_self p X j
  by_cases zero : j.val = z
  · subst z
    rwa [←rep_unique p X r j₀]
  rcases le_total ‖j.val-z‖ (1.3*l) with c|c
  · have t : j.val-z ∈ star p X l i := by
      rw [rep_spoke p X r,add_sub_cancel]
      exact ⟨rep_mem p X j₀,sub_ne_zero.mpr zero,c⟩
    have w := reached p X r t
    rw [add_sub_cancel] at w
    rw [←rep_unique p X w j₀]
    exact h _ a _ t
  · obtain ⟨v,sm⟩ := (d i).towards _ c
    let u := (d i).v v
    have t := (d i).mem v
    have m := k (z+u) ⟨_,h _ a _ t,reached p X r t⟩
    rw [sub_add_eq_sub_sub] at m
    exact (not_lt_of_ge m sm).elim

end Grid
end SunHu.Rigid

