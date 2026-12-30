import SunHu.Encoding

/-! Assemble a compatible countable family of restrictions.
The coding topology itself imposes no consistency requirement. -/
open LJ LJ.Local Set MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace SunHu.Spec

abbrev Paths := ℕ → Words
def record (X : Config) (n : ℕ) := encode (trim X n)
def readAt (n : ℕ) (w : Paths) := decode (w n)

theorem record_meas : Measurable record :=
  Measurable.of_eval fun _ => encode_meas.comp (Config.measurable_inn measurableSet_closedBall)
theorem read_meas (n : ℕ) : Measurable (readAt n) :=
  decode_meas.comp (measurable_pi_apply n)
theorem read_exact (X : Config) (n : ℕ) : readAt n (record X) = trim X n :=
  decoded (by rw [trim,Config.inn_carrier]; exact X.2 n)

theorem trim_meas (n : ℕ) : Measurable (fun X => trim X n) :=
  Config.measurable_inn measurableSet_closedBall
theorem trim_trim (X : Config) {n m : ℕ} (e : n ≤ m) : trim (trim X m) n = trim X n := by
  apply Config.ext'
  simp only [trim,Config.inn_carrier,inter_assoc]
  rw [inter_eq_right.mpr (Metric.closedBall_subset_closedBall (by exact_mod_cast e))]

def matchPair (_m n : ℕ) : Set (Words × Words) :=
  {p | trim (decode p.1) n = decode p.2}

theorem match_meas (m n : ℕ) : MeasurableSet (matchPair m n) := by
  have e : matchPair m n = {p : Words × Words |
      encode (trim (decode p.1) n) = encode (decode p.2)} := by
    ext y
    exact encode_inj.eq_iff.symm
  rw [e]
  exact measurableSet_eq_fun
    (encode_meas.comp ((trim_meas n).comp (decode_meas.comp measurable_fst)))
    (encode_meas.comp (decode_meas.comp measurable_snd))

def Compatible (w : Paths) := ∀ m n : ℕ, n ≤ m → (w m,w n) ∈ matchPair m n
theorem compatible_meas : MeasurableSet {w | Compatible w} := by
  simp only [Compatible,Set.ofPred_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply m).prodMk (measurable_pi_apply n)) (match_meas m n)

theorem record_compatible (X : Config) : Compatible (record X) := by
  intro m n h
  change trim (readAt m (record X)) n = readAt n (record X)
  rw [read_exact,read_exact,trim_trim _ h]

theorem Compatible.restrict {w : Paths} (h : Compatible w) {m n : ℕ} (e : n ≤ m) :
    (readAt m w).1 ∩ Metric.closedBall (0:Plane) n = (readAt n w).1 := by
  have f : trim (readAt m w) n = readAt n w := h m n e
  rw [←f,trim,Config.inn_carrier]

def allPoints (w : Paths) : Set Plane := ⋃ i, (readAt i w).1

theorem Compatible.all {w : Paths} (h : Compatible w) (n : ℕ) :
    allPoints w ∩ Metric.closedBall (0:Plane) n = (readAt n w).1 := by
  apply Set.Subset.antisymm
  · rintro x ⟨m,b⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp m
    rcases le_total n i with e|e
    · rw [←h.restrict e]
      exact ⟨hi,b⟩
    · rw [←h.restrict e] at hi
      exact hi.1
  · intro x hx
    have e : x ∈ (readAt n w).1 ∩ Metric.closedBall 0 n := by
      rwa [h.restrict le_rfl]
    exact ⟨mem_iUnion.mpr ⟨n,hx⟩,e.2⟩

def rebuild (w : Paths) : Config :=
  if h : Compatible w then ⟨allPoints w,fun r => by
    obtain ⟨n,e⟩ := exists_nat_gt r
    refine ((readAt n w).2 r).subset ?_
    rintro x ⟨a,b⟩
    exact ⟨(h.all n) ▸ (show x ∈ allPoints w ∩ Metric.closedBall 0 n from
      ⟨a,Metric.closedBall_subset_closedBall e.le b⟩),b⟩⟩
  else blank

theorem rebuild_trim {w : Paths} (h : Compatible w) (n : ℕ) :
    trim (rebuild w) n = readAt n w := by
  apply Config.ext'
  rw [trim,Config.inn_carrier,rebuild]
  erw [dite_eq_left h]
  exact h.all n

theorem rebuild_meas : Measurable rebuild := by
  have r (n : ℕ) : Measurable (fun w => trim (rebuild w) n) := by
    have e : (fun w => trim (rebuild w) n) = fun w =>
        if Compatible w then readAt n w else trim blank n := by
      funext w
      by_cases a : Compatible w
      · rw [ite_eq_left a,rebuild_trim a]
      · rw [ite_eq_right a,rebuild]
        erw [dite_eq_right a]
    rw [e]
    exact Measurable.ite compatible_meas (read_meas n) measurable_const
  apply Config.measurable_of_meas
  intro B m
  have ms (n) := Config.measurable_meas_set (r n) (B:=fun _ => B) (measurable_snd m)
  have e : (fun w => (rebuild w).meas B) = fun w => ⨆ n : ℕ, (trim (rebuild w) n).meas B := by
    funext w
    simp only [trim,Config.meas_inn _ measurableSet_closedBall,Measure.restrict_apply m]
    have inc : Monotone (fun i : ℕ => B ∩ Metric.closedBall (0:Plane) i) :=
      fun _ _ h => inter_subset_inter_right B (Metric.closedBall_subset_closedBall
        (by exact_mod_cast h))
    simpa only [←inter_iUnion,Metric.iUnion_closedBall_nat,inter_univ] using
      inc.measure_iUnion (μ:=(rebuild w).meas)
  rw [e]
  exact Measurable.iSup ms

end SunHu.Spec

