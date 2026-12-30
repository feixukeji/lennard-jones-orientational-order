import Order.FlowExponentDefs
import Order.MixedExpProduct
import Order.FlowDensity
import Orient.Evo.Flow

/-! All faces have a common open neighbourhood of regularity. Only the
deletions in the chosen set of labels act on the change of energy. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow.Exponent
open Concrete Thin

variable {r : Run} {j k : ℕ} {p : Period} {t : ℝ} {z : Plane} {x : Args k}
  {σ : Fin k → Bits} {I J F : Finset (Fin k)} {A : Cloud} {V : Correction}

def gas (r : Run) : Correction := fun q X => -r.a.β * gasEnergy r.a.w q X

def Smooth (r : Run) (p : Period) (V : Correction) :=
  ∀ k (y : Args k) (τ : Fin k → Bits), y ∈ SectorSpace.domain r p k →
    ContDiffAt ℝ 7 (fun w => sector p V τ w Finset.univ) y

def diff (p : Period) (σ : Fin k → Bits) (I J : Finset (Fin k)) (A : Cloud)
    (V : Correction) (x : Args k) (l : List (Op k)) (B : Finset (Fin k)) :=
  mixed l (face p σ J A V) x B - mixed l (face p σ I ∅ V) x B

private lemma coords_smooth {m : ℕ} (e : Restrict.Numbering J A m) :
    ContDiff ℝ 7 (Restrict.coords e) := by
  apply contDiff_pi.mpr
  intro i
  obtain ⟨a,rfl⟩ := e.surjective i
  rcases a with a|a
  · simp only [Restrict.coords_old]
    exact contDiff_apply _ _ _
  simp only [Restrict.coords_new]
  exact contDiff_const

private lemma face_at (hη : 0 < r.a.η) (hx : x ∈ SectorSpace.domain r p k)
    (sep : separated p r.a.η (sites p σ x J ∪ A)) (dis : Disjoint (sites p σ x J) A)
    (dom : ∀ a ∈ A, a.1 ∈ p.domain) (sm : Smooth r p V) (B : Finset (Fin k)) :
    ContDiffAt ℝ 7 (fun y => face p σ J A V y B) x := by
  let T := J ∩ B
  let e := Fintype.equivFin (↥T ⊕ ↥A)
  have incl : sites p σ x T ⊆ sites p σ x J := Finset.image_mono _ Finset.inter_subset_left
  have sub : sites p σ x T ∪ A ⊆ sites p σ x J ∪ A :=
    Finset.union_subset_union incl (Finset.Subset.refl _)
  have sp : separated p r.a.η (sites p σ x T ∪ A) :=
    fun _ hu _ hv => sep _ (sub hu) _ (sub hv)
  have d := Restrict.coords_sep e hη hx sp (dis.mono_left incl) dom
  have eq (y) : face p σ J A V y B =
      sector p V (Restrict.colours e σ) (Restrict.coords e y) Finset.univ := by
    have a := Restrict.sector_eq dom (Finset.Subset.refl A) (Restrict.full e) σ y V
    simpa only [face,Finset.inter_univ] using a
  simp only [eq]
  exact (sm _ _ _ d).comp x (coords_smooth e).contDiffAt

private def masked (F : Finset (Fin k)) (f : SectorFn k) : SectorFn k :=
  fun y B => f y (vertex Finset.univ F B)

private lemma masked_mixed (f : SectorFn k) {l : List (Op k)}
    (del : ∀ o ∈ l, o.2 = none → o.1 ∈ F) (x : Args k) (B) :
    mixed l (masked F f) x B = mixed l f x (vertex Finset.univ F B) := by
  induction l generalizing x B with
  | nil => rfl
  | cons o l ih =>
    have h := ih (fun a ha => del a (List.mem_cons_of_mem _ ha))
    rcases o with ⟨i,_|d⟩
    · have hi : i ∈ F := del (i,none) (by simp) rfl
      have e : vertex Finset.univ F (B.erase i) = (vertex Finset.univ F B).erase i := by
        ext u
        by_cases he : u = i <;> simp [vertex,he,hi]
      simp only [mixed,h,e]
    simp only [mixed,h]

private lemma change_eq (r : Run) (j : ℕ) (p : Period) (t : ℝ) (σ : Fin k → Bits)
    (I J F : Finset (Fin k)) (A : Cloud) :
    changeLog r j p t σ I J F A = masked F (fun y B =>
      (face p σ J A (gas r) y B - face p σ I ∅ (gas r) y B) +
      (face p σ J A (r.flow j t) y B - face p σ I ∅ (r.flow j t) y B)) := by
  funext y B
  have e (D : Finset (Fin k)) : D ∩ vertex Finset.univ F B = vertex D F B := by
    ext; simp [vertex]
  simp only [changeLog,masked,face,e,Finset.union_empty,ActionMeasure.energy,gas,gasEnergy]
  ring

private def Near (x : Args k) (u : SectorFn k) :=
  ∀ B, ContDiffAt ℝ 7 (fun y => u y B) x

private lemma stay {u : SectorFn k} (h : Near x u) : ∀ᶠ y in 𝓝 x, Near y u :=
  eventually_all.mpr fun B => (h B).eventually (by norm_num)

private lemma on_set {u : SectorFn k} {s : Set (Args k)} (h : ∀ y ∈ s, Near y u) :
    SmoothOn 7 s u := fun B y hy => (h y hy B).contDiffWithinAt

theorem prepare (hη : 0 < r.a.η) (hx : x ∈ SectorSpace.domain r p k)
    (reg : regional r j p z x σ I J A)
    (g : Smooth r p (gas r)) (v : Smooth r p (r.flow j t)) (F : Finset (Fin k)) :
    (∃ s : Set (Args k), IsOpen s ∧ x ∈ s ∧ SmoothOn 7 s (changeLog r j p t σ I J F A)) ∧
    ∀ l : List (Op k), l.length ≤ 7 → (∀ o ∈ l, o.2 = none → o.1 ∈ F) → ∀ B,
      mixed l (changeLog r j p t σ I J F A) x B =
        diff p σ I J A (gas r) x l (vertex Finset.univ F B) +
        diff p σ I J A (r.flow j t) x l (vertex Finset.univ F B) := by
  obtain ⟨_,_,_,dom,sep,dis⟩ := reg
  have left {W : Correction} (sw : Smooth r p W) : Near x (face p σ J A W) :=
    face_at hη hx sep dis dom sw
  have right {W : Correction} (sw : Smooth r p W) : Near x (face p σ I ∅ W) :=
    face_at hη hx (Restrict.old_sep hx) (by simp) (by simp) sw
  have all := ((stay (left g)).and (stay (right g))).and ((stay (left v)).and (stay (right v)))
  obtain ⟨s,sub,hs,hxs⟩ := mem_nhds_iff.mp all
  have lg : SmoothOn 7 s (face p σ J A (gas r)) := on_set fun _ hy => (sub hy).1.1
  have rg : SmoothOn 7 s (face p σ I ∅ (gas r)) := on_set fun _ hy => (sub hy).1.2
  have lv : SmoothOn 7 s (face p σ J A (r.flow j t)) := on_set fun _ hy => (sub hy).2.1
  have rv : SmoothOn 7 s (face p σ I ∅ (r.flow j t)) := on_set fun _ hy => (sub hy).2.2
  have dg : SmoothOn 7 s (fun y B => face p σ J A (gas r) y B - face p σ I ∅ (gas r) y B) :=
    fun B => (lg B).sub (rg B)
  have dv : SmoothOn 7 s (fun y B => face p σ J A (r.flow j t) y B -
      face p σ I ∅ (r.flow j t) y B) := fun B => (lv B).sub (rv B)
  rw [change_eq]
  refine ⟨⟨s,hs,hxs,fun B => (dg (vertex Finset.univ F B)).add (dv _)⟩,?_⟩
  intro l hl del B
  rw [masked_mixed _ del,MixedExp.add hs dg dv _ hl hxs,mixed_sub hs lg rg _ hl hxs,
    mixed_sub hs lv rv _ hl hxs]
  rfl

end Orient.Evo.Flow.Exponent
