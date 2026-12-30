import Orient.Evo.Dyn.Geometry

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient.Evo.Dyn
open Concrete

variable {α : Type} [MeasurableSpace α] {z : α → Plane} {C A : α → Cloud} {V Y : α → Patch}

lemma completion_meas (a : Params) (j : ℕ) (p : Period) (o : Bool)
    (u : Measurable z) (c : Many C) (v : Measurable V) (d : Many A) (m : Measurable Y) :
    MeasurableSet {i | Y i ∈ completions a j p (z i,C i,V i) (A i) o} := by
  let H := patch (a.R j) o
  let I := extend H
  have y (i) := (measurable_pi_apply i).comp m
  have l : MeasurableSet {i | V i ∈ labels a j (C i)} :=
    (labels_listed (run a 0) j c).item _ v
  have b := c.union d
  have s := lift_listed b p
  have insideA : MeasurableSet {i | ∀ t ∈ A i, t.1 ∈ polygon a j p (z i,C i,V i)} :=
    d.list.all fun _ h => polygon_meas _ _ _ u _ v h.fst
  have outsideC : MeasurableSet {i | ∀ t ∈ C i, t.1 ∈ p.domain ∧
      t.1 ∉ polygon a j p (z i,C i,V i)} :=
    c.list.all fun _ h => (h.fst p.domain_measurable).inter (polygon_meas _ _ _ u _ v h.fst).compl
  have mark : MeasurableSet {i | ∀ k ∈ band a j, Y i k = liftAt p (z i) (V i k)} :=
    all_meas fun k => (fixed_pred _).imp (measurableSet_eq_fun (y k)
      (liftAt_meas p u ((measurable_pi_apply k).comp v)))
  have lab : MeasurableSet {i | ∀ k ∈ I, ∃ t ∈ C i ∪ A i,
      liftAt p (z i) t.1 = Y i k ∧ (t ∈ A i ↔ rad k < 5*a.R j) ∧
      (k ∈ H → ∀ e ∈ t.2, a.topBit j < e)} := by
    refine forall_on I fun k _ => b.list.some fun t ht => ?_
    exact (measurableSet_eq_fun (liftAt_meas p u ht.fst) (y k)).inter
      (((d.list.item _ ht).iff (fixed_pred _)).inter ((fixed_pred _).imp
        (ht.snd (Set.to_countable {w : Bits | ∀ e ∈ w, a.topBit j < e}).measurableSet)))
  have full : MeasurableSet {i | o = false → ∀ t ∈ A i, ∃ k ∈ H, Y i k = liftAt p (z i) t.1} :=
    (fixed_pred _).imp (d.list.all fun _ h => exists_on H fun k _ =>
      measurableSet_eq_fun (y k) (liftAt_meas p u h.fst))
  have zero : MeasurableSet {i | ∀ k ∉ I, Y i k = 0} :=
    all_meas fun k => (fixed_pred _).imp (measurableSet_eq_fun (y k) measurable_const)
  have area : Measurable fun i => ∑ k ∈ boundary (5*a.R j),
      Local.cross (Y i k) (Y i (Concrete.next k)) :=
    Finset.measurable_fun_sum _ fun k _ => cross_meas (y k) (y _)
  exact (separated_meas _ _ b).inter ((disjoint_meas c d).inter (l.inter (insideA.inter
    (outsideC.inter (mark.inter (lab.inter (full.inter (zero.inter
      ((injective_meas (y := Y) y _).inter ((embedded_meas _ m s).inter
        (measurableSet_lt measurable_const area)))))))))))

lemma completion_listed (a : Params) (j : ℕ) (p : Period) (o : Bool)
    (u : Measurable z) (c : Many C) (v : Measurable V) (d : Many A) :
    Listed fun i => completions a j p (z i,C i,V i) (A i) o := by
  let F := fun i => (C i ∪ A i).image (fun t => liftAt p (z i) t.1)
  have m : Many F := (c.union d).map (p := fun i t => liftAt p (z i) t.1)
    (fun _ _ _ mg _ ht => liftAt_meas p (u.comp mg) ht.fst)
  refine tuple_listed m.list (extend (patch (a.R j) o)) ?_
    (fun _ h => completion_meas a j p o u c v d h)
  intro i W h
  obtain ⟨_,_,_,_,_,_,lab,_,zero,_⟩ := h
  refine ⟨fun k hk => ?_,zero⟩
  obtain ⟨t,ht,eq,_⟩ := lab k hk
  exact Finset.mem_image.mpr ⟨t,ht,eq⟩

lemma mean_meas (D : Finset Lattice) (m : Measurable Y) :
    Measurable fun i => mean D (Y i) := by
  unfold mean
  exact (measurable_const (a := (D.card:ℝ)⁻¹)).smul
    (Finset.measurable_fun_sum _ fun k _ => (measurable_pi_apply k).comp m)

lemma block_meas (R : ℕ) (p : Period) (u : Measurable z) (V' : α → Cloud)
    (m : Measurable V) (w : Lattice) :
    Measurable fun i => block R p (z i,V' i,V i) w := by
  unfold Concrete.block
  refine mean_meas _ (Measurable.of_eval fun i => ?_)
  exact liftAt_meas p u ((measurable_pi_apply _).comp m)

lemma centre_meas (R : ℕ) (p : Period) (u : Measurable z) (V' : α → Cloud)
    (m : Measurable V) : Measurable fun i => centre R p (z i,V' i,V i) := by
  have b := block_meas R p u V' m
  exact (measurable_const (a := (4:ℝ)⁻¹)).smul (((b _).add (b _)).add (b _) |>.add (b _))

lemma matrix_meas (R : ℕ) (p : Period) (u : Measurable z) (V' : α → Cloud)
    (m : Measurable V) : Measurable fun i => Concrete.matrix R p (z i,V' i,V i) := by
  have b := block_meas R p u V' m
  exact (measurable_const (a := (2*((21*R/4:ℕ):ℝ))⁻¹)).smul
    (columns_meas ((b (1,0)).sub (b (-1,0))) ((b (0,1)).sub (b (0,-1))))

lemma angle_meas (R : ℕ) (p : Period) (u : Measurable z) (V' : α → Cloud)
    (m : Measurable V) : Measurable fun i => angle R p (z i,V' i,V i) := by
  have t := matrix_meas R p u V' m
  let g := fun F : Plane × Plane => Complex.arg ⟨F.1 0+F.2 1,F.1 1-F.2 0⟩
  have h : Measurable g := by unfold g; apply arg_meas <;> fun_prop
  exact h.comp t

lemma rot_meas {f : α → ℝ} (m : Measurable f) (x : Plane) :
    Measurable fun i => rotP (f i) x := by
  have e (i) : rotP (f i) x = Real.cos (f i) • x + Real.sin (f i) • rotJ x := by
    apply plane_ext <;> simp [rotP_apply0,rotP_apply1,rotJ_apply0,rotJ_apply1] <;> ring
  simp only [e]
  fun_prop

lemma motion_meas (R : ℕ) (l : ℝ) (p : Period) (u : Measurable z) (V' : α → Cloud)
    (m : Measurable V) : Measurable fun i => motion R l p (z i,V' i,V i) :=
  Measurable.of_eval fun k => (centre_meas R p u V' m).add
    (rot_meas (angle_meas R p u V' m) (triPoint l k))

end Orient.Evo.Dyn
