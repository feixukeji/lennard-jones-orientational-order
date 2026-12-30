import Orient.Evo.Dyn.Selection
import Orient.Evo.Dyn.Regular

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {α : Type} [MeasurableSpace α] {C A : α → Cloud}
  {z : α → Plane} {V : α → Patch}
  {r : Run} {p : Period} {a : Params} {U : Correction}

lemma retained_meas (a : Params) (j : ℕ) (p : Period)
    (z : α → Plane) (c : Many C) (v : Measurable V) :
    Many fun i => retained a j p (z i,C i,V i) := by
  unfold retained
  apply c.filter
  intro δ _ _ mg _ mx
  exact ex_meas fun w => (fixed_pred _).inter ((fixed_pred _).inter
    (measurableSet_eq_fun ((measurable_pi_apply w).comp (v.comp mg)) mx.fst))

lemma hard_meas (p : Period) (η : ℝ) (c : Many C) :
    Measurable fun i => hardFactor η p (C i) := by
  unfold hardFactor
  apply Measurable.sqrt
  apply c.prod
  intro δ _ _ g _ x
  apply (many_erase (c.comp g) x).prod
  intro κ _ _ f _ y
  exact step_meas.comp (((sep_meas p (x.fst.comp f) y.fst).sub_const η).div_const _)

lemma crossFactor_meas (r : Run) (p : Period) (c : Many C) (d : Many A) :
    Measurable fun i => r.crossFactor p (C i) (A i) := by
  unfold Run.crossFactor
  refine (hard_meas p _ d).mul ?_
  apply d.prod
  intro δ _ _ g _ x
  apply (c.comp g).prod
  intro κ _ _ f _ y
  exact step_meas.comp (((sep_meas p (x.fst.comp f) y.fst).sub_const _).div_const _)

lemma bits_meas (h : BitMeas r p) (j : ℕ) (c : Many C) (d : Many A) :
    Measurable fun i => r.bits j p (C i) (A i) := by
  unfold Run.bits
  apply d.prod
  intro δ _ _ g _ x
  exact Finset.measurable_fun_prod _ fun i _ => h _ (c.comp g) x i

lemma exit_meas (a : Params) (U : Correction) (j : ℕ) (p : Period) (c : Many C) :
    Measurable fun i => (run a U).exitRate j p (C i) := by
  let r := run a U
  have m : Measurable fun i : α × Plane => r.prelim j p i.2 (C i.1) :=
    prelim_meas a r.spacing j p measurable_snd (c.comp measurable_fst)
  have t : Measurable fun i : α × Plane =>
      a.κ*a.β*r.prelim j p i.2 (C i.1)/(1+r.prelim j p i.2 (C i.1)) :=
    (m.const_mul _).div ((measurable_const (a := (1:ℝ))).add m)
  exact (t.stronglyMeasurable.integral_prod_right' (ν := volume.restrict p.domain)).measurable.div_const _

lemma chem_meas (a : Params) (U : Correction) (j : ℕ) (p : Period) (c : Many C) :
    Measurable fun i => (run a U).chem j p (C i) :=
  (((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp c.card).const_mul (a.β*a.μ)).sub
    (Finset.measurable_fun_sum _ fun k _ => exit_meas a U k p c)

lemma gamma_meas (b : BitMeas (run a U) p) (j : ℕ) (z : α → Plane)
    (v : Measurable V) (c : Many C) (d : Many A) :
    Measurable fun i => (run a U).gamma j p (z i,C i,V i) (A i) := by
  let r := run a U
  have t : Many fun i => r.retained j p (z i,C i,V i) := retained_meas a j p z c v
  have m := (chem_meas a U j p (c.union d)).sub (chem_meas a U j p c)
  exact Measurable.ite ((separated_meas p a.η (c.union d)).inter (disjoint_meas c d))
    ((m.exp.mul (crossFactor_meas r p c d)).mul (bits_meas b j (c.union d) (d.union t)))
    measurable_const

lemma masked_energy (w : Window) (p : Period) (η : ℝ) (hη : 0 < η) (c : Many C) :
    Measurable fun i => if separated p η (C i) ∧ inCell p (C i) then
      p.energy w.m w.n (points (C i)) else 0 := by
  have mc : MeasurableSet {a | inCell p (C a)} := by
    simp only [inCell,Option.some.injEq,forall_eq']
    exact domain_meas _ c
  have md := (separated_meas p η c).inter mc
  apply c.enumerate
  intro D n x m inj e
  let y := fun a i => (x i a).1
  have dy : Measurable y := Measurable.of_eval fun i => (m i).fst
  have d (a : D) (s : separated p η (C a.val) ∧ inCell p (C a.val)) :
      p.energy w.m w.n (points (C a.val)) = energyAt p w.m w.n (y a) := by
    have mem (i) : x i a ∈ C a.val := by rw [e]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hit : p.central (points (C a.val)) = range (y a) := by
      ext z
      constructor
      · rintro ⟨⟨q,hq,rfl⟩,_⟩
        rw [e] at hq
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
        exact ⟨i,rfl⟩
      rintro ⟨i,rfl⟩
      exact ⟨⟨_,mem i,rfl⟩,s.2 _ rfl _ (mem i)⟩
    exact energy_eq (fun i k t => inj a (p.separated_proj hη.le s.1 (mem i) (mem k) t)) hit _ _
  convert Measurable.ite (measurable_subtype_coe md) ((energy_measurable p w.m w.n n).comp dy)
    (measurable_const (a := (0:ℝ))) using 1
  funext i
  split
  · rename_i h
    exact (d i h).trans (ite_eq_left h).symm
  rename_i h
  exact (ite_eq_right h).symm

end Orient.Evo.Dyn
