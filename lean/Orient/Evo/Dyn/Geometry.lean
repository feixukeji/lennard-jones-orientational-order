import Orient.Evo.Dyn.Bits
import Orient.Evo.Dyn.Hulls

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient.Evo.Dyn
open Concrete

variable {α : Type} [MeasurableSpace α] {x y z : α → Plane}
  {V Y : α → Patch} {A C : α → Cloud}

@[fun_prop] lemma liftAt_meas (p : Period) (a : Measurable z) (b : Measurable x) :
    Measurable fun i => liftAt p (z i) (x i) := by
  have t : Measurable p.shift := measurable_of_countable _
  unfold liftAt
  dsimp only
  refine b.sub (t.comp ?_)
  have r := (rotP p.angle).symm.continuous.measurable.comp (b.sub a)
  fun_prop

lemma segment_meas (a : Measurable x) (b : Measurable y) (c : Measurable z) :
    MeasurableSet {i | z i ∈ segment ℝ (x i) (y i)} := by
  have e : IsClosed {t : Plane × Plane × Plane | t.2.2 ∈ segment ℝ t.1 t.2.1} := by
    let _ := isCompact_iff_compactSpace.mp (isCompact_Icc (a := (0:ℝ)) (b := 1))
    have q (v w u : Plane) : u ∈ segment ℝ v w ↔
        ∃ s : Icc (0:ℝ) 1, (1-s.val) • v + s.val • w = u := by
      rw [segment_eq_image]
      exact ⟨fun ⟨s,hs,h⟩ => ⟨⟨s,hs⟩,h⟩,fun ⟨s,h⟩ => ⟨s,s.property,h⟩⟩
    simp only [q]
    apply project
    apply isClosed_eq <;> fun_prop
  exact (a.prodMk (b.prodMk c)) e.measurableSet

@[fun_prop] lemma arg_meas {u v : α → ℝ} (a : Measurable u) (b : Measurable v) :
    Measurable fun i => Complex.arg ⟨u i,v i⟩ := by
  have e : (fun i => (⟨u i,v i⟩ : ℂ)) = fun i => (u i : ℂ) + (v i : ℂ)*Complex.I := by
    funext i
    exact (Complex.re_add_im _).symm
  exact Complex.measurable_arg.comp (by rw [e]; fun_prop)

lemma inside_meas (m : Measurable Y) (u : Measurable x) (n : ℕ) :
    MeasurableSet {i | inside n (Y i) (x i)} := by
  have d (v) := (measurable_pi_apply v).comp m
  let F := fun v i =>
    let a := Y i v - x i
    let b := Y i (Concrete.next v) - x i
    Complex.arg ⟨a 0*b 0+a 1*b 1,Local.cross a b⟩
  have q (v) : Measurable (F v) := by
    unfold F
    dsimp only
    apply arg_meas <;> fun_prop
  refine (forall_on (boundary n) fun i _ =>
    (segment_meas (d i) (d (Concrete.next i)) u).compl).inter
      (measurableSet_lt (measurable_const (a := Real.pi))
        (Finset.measurable_fun_sum (boundary n) (f := F) fun i _ => q i))

lemma polygon_meas (a : Params) (j : ℕ) (p : Period) (m : Measurable z)
    (W : α → Cloud) (v : Measurable V) (u : Measurable x) :
    MeasurableSet {i | x i ∈ polygon a j p (z i,W i,V i)} :=
  (u p.domain_measurable).inter (inside_meas
    (Y := fun i => liftAt p (z i) ∘ V i)
    (Measurable.of_eval fun k => liftAt_meas p m ((measurable_pi_apply k).comp v))
    (liftAt_meas p m u) _)

lemma sep_meas (p : Option Period) (m : Measurable x) (n : Measurable y) :
    Measurable fun a => sepDist p (x a) (y a) := by
  cases p with
  | none => exact (m.sub n).norm
  | some p => exact Measurable.iInf fun v => ((m.sub n).add_const (p.shift v)).norm

lemma separated_meas (p : Option Period) (η : ℝ) (m : Many C) :
    MeasurableSet {a | separated p η (C a)} := by
  apply m.list.all
  intro u hu
  apply m.list.all
  intro v hv
  exact (measurableSet_eq_fun hu hv).compl.imp
    (measurableSet_lt measurable_const (sep_meas p hu.fst hv.fst))

lemma disjoint_meas (m : Many C) (n : Many A) :
    MeasurableSet {a | Disjoint (C a) (A a)} := by
  simp only [Finset.disjoint_left]
  exact m.list.all fun _ h => (n.list.item _ h).compl

lemma domain_meas (p : Period) (m : Many C) :
    MeasurableSet {a | ∀ x ∈ C a, x.1 ∈ p.domain} :=
  m.list.all fun _ u => u.fst p.domain_measurable

lemma marks_le_meas (k : ℕ) (m : Many C) :
    MeasurableSet {a | ∀ z ∈ C a, ∀ i ∈ z.2, i ≤ k} :=
  m.list.all fun _ u => u.snd (Set.to_countable {w : Bits | ∀ i ∈ w, i ≤ k}).measurableSet

lemma sector_meas (r : Run) (j : ℕ) (p : Period) (m : Many C) :
    MeasurableSet {a | r.sectorOK j p (C a)} :=
  (separated_meas _ _ m).inter (m.list.all fun _ u =>
    (u.fst p.domain_measurable).inter (u.snd (Set.to_countable
      {w : Bits | ∀ i ∈ w, i ≤ r.a.topBit j}).measurableSet))

end Orient.Evo.Dyn
