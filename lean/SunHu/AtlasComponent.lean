import SunHu.AtlasPath
open LJ LJ.Local Finset
open scoped Classical
noncomputable section
namespace SunHu.Rigid.Atlas

variable {ι : Type*} {l : ℝ} (g : Atlas ι l)

def Invariant (f : State ι → Plane) :=
  (∀ i, f (g.step 0 i) = f i) ∧ ∀ i, f (g.step 1 i) = f i

def component (a : State ι) : Set (State ι) := {i | ∀ f, g.Invariant f → f i = f a}

theorem invariant_steps (f : State ι → Plane) (h : g.Invariant f) (i : State ι) (k) :
    f (g.step k i) = f i := by
  have rev (j : Fin 6) (eq : ∀ i, f (g.step j i) = f i) (i) :
      f (g.step (j+3) i) = f i := by
    rw [←eq (g.step (j+3) i)]
    have a := g.step_back (j+3) i
    rw [show j+3+3=j by omega] at a
    rw [a]
  have c (u) : f (g.step 2 u) = f u := by
    have a : g.step 0 (g.step 3 u) = u := g.step_back 3 u
    have t : g.step 2 (g.step 0 (g.step 3 u)) = g.step 1 (g.step 3 u) :=
      (g.face (g.step 3 u) 0).2
    rw [a] at t
    rw [t,h.2]
    exact rev 0 h.1 u
  fin_cases k
  · exact h.1 _
  · exact h.2 _
  · exact c _
  · exact rev 0 h.1 _
  · exact rev 1 h.2 _
  · exact rev 2 c _

variable (a : State ι)

theorem self : a ∈ g.component a := fun _ _ => rfl
theorem step_mem (k : Fin 6) (i : State ι) :
    g.step k i ∈ g.component a ↔ i ∈ g.component a := by
  exact ⟨fun e f h => (g.invariant_steps _ h i k).symm.trans (e f h),
    fun e f h => (g.invariant_steps _ h i k).trans (e f h)⟩

theorem covers (x : ι) : ∃ i : g.component a, i.val.1 = x := by
  apply g.connected (fun x => ∃ i : g.component a, i.val.1 = x) ⟨_,⟨_,g.self a⟩,rfl⟩
  rintro _ ⟨i,rfl⟩ v hv
  obtain ⟨k,rfl⟩ := g.all i.val hv
  exact ⟨⟨_,(g.step_mem a k _).mpr i.property⟩,g.step_base k _⟩

def move (k : Fin 6) : Equiv.Perm (g.component a) where
  toFun i := ⟨g.step k i.val,(g.step_mem _ _ _).mpr i.property⟩
  invFun i := ⟨g.step (k+3) i.val,(g.step_mem _ _ _).mpr i.property⟩
  left_inv i := Subtype.ext (g.step_back _ _)
  right_inv i := Subtype.ext (by
    have t := g.step_back (k+3) i.val
    rw [show k+3+3=k by omega] at t
    exact t)

theorem constant (f : g.component a → Plane)
    (u : ∀ i, f (g.move a 0 i) = f i) (v : ∀ i, f (g.move a 1 i) = f i) :
    ∀ i j, f i = f j := by
  let F := fun i => if h : i ∈ g.component a then f ⟨i,h⟩ else 0
  have e (k : Fin 6) (t : ∀ i, f (g.move a k i) = f i) (i) : F (g.step k i) = F i := by
    by_cases b : i ∈ g.component a
    · unfold F
      rw [dite_eq_left ((g.step_mem a _ _).mpr b),dite_eq_left b]
      exact t ⟨i,b⟩
    · simp [F,b,g.step_mem]
  have inv : g.Invariant F := ⟨e 0 u,e 1 v⟩
  intro i j
  have t := (i.property F inv).trans (j.property F inv).symm
  simpa only [F,dite_eq_left i.property,dite_eq_left j.property] using t

def net : Net (g.component a) where
  A := g.move a 0
  B := g.move a 1
  x i := g.edge i.val 0
  y i := g.edge i.val 1
  commute i := Subtype.ext (g.path i.val).1
  curl i := (g.path i.val).2
  connected := g.constant a

end SunHu.Rigid.Atlas

