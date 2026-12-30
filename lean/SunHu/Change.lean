import SunHu.Cutoff

/-! The effect of the simultaneous changes of variables on local events
and on the uncompleted exterior tail. -/
open LJ LJ.Local MeasureTheory Set Metric Filter Topology Real
noncomputable section
namespace SunHu.Cutoff

variable {r : ℝ} {n : ℕ} {v : Plane}

def deform (hr : 0 < r) (hn : 0 < n) (v : Plane) (X : Config) : Config :=
  ⟨move r n v '' X.1,fun s => by
    refine ((X.2 (max s (radius r n))).image (move r n v)).subset ?_
    rintro _ ⟨⟨x,hx,rfl⟩,e⟩
    refine ⟨x,⟨hx,mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩
    by_cases h : ‖x‖ ≤ radius r n
    · exact le_max_of_le_right h
    · rw [move,outer hr hn (le_of_not_ge h),zero_smul,add_zero] at e
      exact le_max_of_le_left (mem_closedBall_zero_iff.mp e)⟩

theorem fixes_tail (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n)
    {B : Set Config} (mb : MeasurableSet[tail] B) (X : Config) :
    deform hr hn v X ∈ B ↔ X ∈ B := by
  obtain ⟨k,hk⟩ := exists_nat_gt (radius r n)
  obtain ⟨D,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp
    (MeasurableSpace.measurableSet_iInf.mp mb k)
  have e : (deform hr hn v X).out (closedBall 0 k) = X.out (closedBall 0 k) := by
    apply Config.ext'
    ext x
    simp only [Config.out,Set.mem_sdiff]
    by_cases p : x ∈ closedBall (0:Plane) (k:ℝ)
    · simp [p]
    · have a := hk.le.trans (le_of_not_ge (mt mem_closedBall_zero_iff.mpr p))
      have f : move r n v x = x := by rw [move,outer hr hn a,zero_smul,add_zero]
      have g := (bijective hr hn s).1.mem_set_image (s:=X.1) (a:=x)
      rw [f] at g
      exact and_congr_left' g
  simp only [mem_preimage,e]

theorem local_shift (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n) (X : Config) :
    Agrees r ((deform hr hn v X).shift (-v)) X := by
  intro x hx
  have g := (bijective hr hn s).1.mem_set_image (s:=X.1) (a:=x)
  have m : move r n v x = x + v := by rw [move,inner hr hn hx,one_smul]
  have z := (deform hr hn v X).mem_shift (x:=x+v) (z:=-v)
  rw [add_neg_cancel_right] at z
  rw [m] at g
  exact z.trans g

/-- A measurable density representing a change of variables on events.
The convention is R_v dP = (T_v⁻¹)∗P. -/
def Ratio (P : Measure Config) (hr : 0 < r) (hn : 0 < n) (v : Plane)
    (R : Config → ℝ) :=
  Integrable R P ∧ (∀ᵐ X ∂P, 0 < R X) ∧
    ∀ C : Set Config, MeasurableSet C → (∫ X in deform hr hn v ⁻¹' C, R X ∂P) = P.real C

theorem Ratio.local_event {P : Measure Config} {hr : 0 < r} {hn : 0 < n} {R : Config → ℝ}
    (h : Ratio P hr hn v R) (s : 2*‖v‖ ≤ r*den n)
    {A B : Set Config} (ma : MeasurableSet A) (mb : MeasurableSet[tail] B)
    (loc : ∀ X Y, Agrees r X Y → (X ∈ A ↔ Y ∈ A)) :
    (∫ X in A ∩ B, R X ∂P) = (P.restrict B).real (Config.shift (-v) ⁻¹' A) := by
  have eq : A ∩ B = deform hr hn v ⁻¹' ((Config.shift (-v) ⁻¹' A) ∩ B) := by
    ext X
    simp only [mem_preimage,mem_inter_iff,fixes_tail hr hn s mb,
      loc _ _ (local_shift hr hn s X)]
  rw [eq,h.2.2 _ (((Config.measurable_shift' _) ma).inter (tail_le _ mb))]
  simp only [measureReal_def,Measure.restrict_apply ((Config.measurable_shift' _) ma)]




theorem small (hr : 0 < r) (v : Plane) :
    ∀ᶠ n : ℕ in atTop, 2*‖v‖ ≤ r*den n := by
  have p := log_pos (show (1:ℝ) < 2 by norm_num)
  exact ((tendsto_natCast_atTop_atTop.atTop_mul_const p).const_mul_atTop hr).eventually
    (eventually_ge_atTop _)

/-- Paired logarithms from two rank-one Jacobians. -/
theorem log_pair {x : ℝ} (h : |x| ≤ 1/2) :
    |log (1+x)+log (1-x)| ≤ 2*x^2 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  have u : 0 < 1-x^2 := by nlinarith
  rw [←log_mul (by linarith) (by linarith),show (1+x)*(1-x) = 1-x^2 by ring,
    abs_of_nonpos (log_nonpos u.le (by linarith [sq_nonneg x])),←log_inv]
  apply (log_le_sub_one_of_pos (inv_pos.mpr u)).trans
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ u]
  have c : 0 ≤ 1-2*x^2 := by nlinarith
  linarith [mul_nonneg (sq_nonneg x) c]

def Estimate (P : Measure Config) : Prop :=
  ∀ r : ℝ, ∀ hr : 0 < r, ∀ v : Plane, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ hn : 0 < n,
    ∃ f g : Config → ℝ, Ratio P hr hn (-v) f ∧ Ratio P hr hn v g ∧
      Integrable (fun X => |log (f X) + log (g X)|) P ∧
      (∫ X, |log (f X) + log (g X)| ∂P) ≤ C*(∫ x, majorant r n x)

theorem Estimate.work {P : Measure Config} (a : Estimate P) : Work P := by
  rintro A ⟨ma,s,loc⟩ y δ hd
  let r := max 1 s
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have l (X Y : Config) (e : Agrees r X Y) : X ∈ A ↔ Y ∈ A :=
    loc X Y (fun x h => e x (h.trans (le_max_right _ _)))
  obtain ⟨C,E⟩ := a _ hr y
  have h := (vanishes hr).const_mul C
  rw [mul_zero] at h
  obtain ⟨n,⟨hn,f,g,hf,hg,i,b⟩,e,u⟩ :=
    (E.and ((small hr y).and (h.eventually (ge_mem_nhds hd)))).exists
  refine ⟨f,g,hf.1,hg.1,hf.2.1.and hg.2.1,i,b.trans u,?_⟩
  intro B mb
  exact ⟨by simpa only [neg_neg] using hf.local_event (by simpa using e) ma mb l,
    hg.local_event e ma mb l⟩

end SunHu.Cutoff

