import Orient.Evo.Dyn.SelectChart

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {α β : Type} [MeasurableSpace α]

lemma list_meas (I : List β) (f : β → α → ℝ)
    (m : ∀ b ∈ I, Measurable (f b)) :
    Measurable fun a => (I.map (fun b => f b a)).prod := by
  induction I with
  | nil => exact measurable_const
  | cons b I ih =>
    exact (m b List.mem_cons_self).mul (ih fun c hc => m c (List.mem_cons_of_mem _ hc))

@[fun_prop] lemma columns_meas {x y : α → Plane} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => columns (x a) (y a) := by unfold columns; fun_prop

@[fun_prop] lemma frob_meas : Measurable frob := by unfold frob; fun_prop

@[fun_prop] lemma cell_meas (v : Lattice) : Measurable fun X : Patch => Concrete.cell X v := by
  unfold Concrete.cell
  fun_prop

@[fun_prop] lemma grad_meas {Y : α → Patch} (h : Measurable Y) (s : ℕ) (v : Lattice) :
    Measurable fun a => grad (Y a) s v := by
  unfold grad
  exact (measurable_const (a := ((s:ℝ)^2)⁻¹)).smul (Finset.measurable_fun_sum (Finset.range s)
    fun i _ => Finset.measurable_fun_sum (Finset.range s)
      fun j _ => (cell_meas (v+((i:ℤ),(j:ℤ)))).comp h)

lemma test_meas (s : ℕ) {f : Patch → Plane × Plane} (hf : f ∈ tests s) : Measurable f := by
  obtain ⟨k,_,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨b,_,hf⟩ := List.mem_flatMap.mp hf
  have d : Measurable fun X : Patch => X ∘ turn k b :=
    Measurable.of_eval fun i => measurable_pi_apply _
  rcases List.mem_append.mp hf with a|a
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp a
    exact (grad_meas d _ _).sub (grad_meas d _ _)
  dsimp only at a
  split at a
  · rw [List.mem_singleton] at a
    rw [a]
    simp only [Function.comp_apply]
    fun_prop
  simp at a

lemma lengths_meas {Y : α → Patch} (m : Measurable Y) (v : Lattice) (k : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun a => ((lengths (Y a) v k).map f).prod := by
  simp only [lengths,List.map_map,Function.comp_def]
  have u : Measurable (fun a => fun w => Y a (v+w)) :=
    Measurable.of_eval fun w => (measurable_pi_apply _).comp m
  exact list_meas _ _ fun g hg => hf.comp (frob_meas.comp ((test_meas _ hg).comp u))

lemma weight_meas : Measurable wallWeight := by
  have d : Measurable wall := by
    unfold wall
    refine Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      ?_ measurable_const)
    fun_prop
  exact Measurable.ite (measurableSet_eq_fun d measurable_const) measurable_const
    d.ennreal_toReal.neg.exp

lemma spacing_pos {a : Params} (v : a.Valid) (U : Correction) (i : ℕ) :
    0 < (run a U).spacing i := by
  apply LJ.Exp.ell_pos (hn a.w) a.w.hm
  change 0 < root a (free a (trajectory a U i) i)
  rw [root]
  split
  · rename_i h
    exact lt_trans zero_lt_one (v.2.2.2.1.trans_le h.choose_spec.1.1)
  exact lt_trans zero_lt_one v.1.1

theorem bit_meas {a : Params} (v : a.Valid) (q : a.τ ≤ 1/100) (U : Correction)
    (p : Period) : BitMeas (run a U) p := by
  intro δ _ X x mx m k
  let r := run a U
  let l := r.spacing (birth a k)
  have s := lift_listed mx p
  have hg : Measurable fun z => r.gate p (X z) (x z).1 k := gate_meas s m.fst l a.τ (2^k)
  have hc := chart_meas s m.fst v.2.2.2.2.2.2.1 q (spacing_pos v U (birth a k)) (2^k)
  have hw : Measurable fun z => r.survival p (X z) (x z).1 k := by
    simp only [Run.survival,Run.args,List.map_map,Function.comp_def]
    exact lengths_meas hc 0 k (f := fun w => wallWeight (Real.sqrt (2^k)*w/a.b))
      (weight_meas.comp (by fun_prop))
  have t := hg.mul ((measurable_const (a := (1:ℝ))).sub hw)
  exact Measurable.ite (m.snd (Set.to_countable {w : Bits | k ∈ w}).measurableSet)
    t ((measurable_const (a := (1:ℝ))).sub t)

end Orient.Evo.Dyn
