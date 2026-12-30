import Orient.Vib.Mod.Activate
import Orient.Vib.Mod.Lists
import Orient.Design.Calibration

/-! Total finite-volume model for `Family`. Both the energy and the
log partition function include the constant `-M² site`. `Family` asks
for a model even outside the domain of admissible parameters. -/
noncomputable section
open Filter Real MeasureTheory Orient.Concrete Orient.Vib.FinVol
open scoped Classical
namespace Orient.Vib.Mod

variable {M : ℕ} {a : Params} {U : Correction} {x c C : ℝ}

def offset (a : Params) (U : Correction) (M : ℕ) (x : ℝ) := sites M * site a U x

def score (a : Params) (U : Correction) (M : ℕ) (x : ℝ) (z : Vec (dim M)) :=
  deriv (fun y => offset a U M y - smoothEnergy a U y ((pack M).symm z)) x

private lemma default_energy (d : ℕ) : SmoothEnergy (fun z : Vec d => ‖z‖^2) := by
  have q : ContDiff ℝ 2 (fun z : Vec d => ‖z‖^2) := contDiff_id.norm_sq ℝ
  refine ⟨q,2,2,by norm_num,fun z v => ?_⟩
  have e := (Line.along (q.contDiffAt (x := z)) v).second.unique (square_line z v).second
  exact ⟨e.ge,e.le⟩

def slopeField (a : Params) (M : ℕ) (U : Correction) (k n : ℕ) (x : ℝ) :=
  if Integrable (score a U M x) (measure (regularBase a U k x n) (startMass M))
  then score a U M x else 0

lemma slope_int (a : Params) (M : ℕ) (U : Correction) (k n : ℕ) (x : ℝ) :
    Integrable (slopeField a M U k n x) (measure (regularBase a U k x n) (startMass M)) := by
  unfold slopeField
  split
  · assumption
  exact integrable_zero _ _ _

def model (a : Params) (M : ℕ) (U : Correction) (k n : ℕ) (x : ℝ) : Ensemble (dim M) :=
  if h : 0 < M ∧ ∃ c C, Valid a U x c C M then
    let p := h.2.choose_spec.choose_spec
    p.ensemble k n (by have := h.1; unfold startMass; positivity : 0 < startMass M)
      (offset a U M x) _ (slope_int a M U k n x)
  else canonical (default_energy _)

lemma Valid.model_eq (p : Valid a U x c C M) (hm : 0 < M) (k n : ℕ) :
    let E := model a M U k n x
    EndAt a U x n k (startMass M) (offset a U M x) E ∧
    E.Z = partition (regularBase a U k x n (M := M)) (startMass M)*exp (offset a U M x) ∧
    E.score = slopeField a M U k n x := by
  have e : 0 < M ∧ ∃ c C, Valid a U x c C M := ⟨hm,c,C,p⟩
  simp only [model,dite_eq_left e]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

lemma Valid.pressure_eq (p : Valid a U x c C M) (hm : 0 < M) (k n : ℕ) :
    pressure (model a M U k n) (sites M) x =
    site a U x + freeLog (regularBase a U k x n (M := M)) (startMass M) := by
  have t : 0 < startMass M := by unfold startMass; positivity
  rw [pressure,Ensemble.value,(p.model_eq hm k n).2.1,log_mul
    ((p.homogeneous k n).pos t).ne' (exp_pos _).ne',log_exp,offset,freeLog,sites]
  field_simp
  ring

lemma activation_rate (w : Window) (hc : 0 < c) :
    ∀ᶠ a in table w, 1 ≤ rate a c*a.β ∧ 2*a.c ≤ rate a c := by
  let g := fun f : ℕ → ℝ => c*((f 9)⁻¹)^2/18432
  have e := after (by decide : 24 < 26) (fun f => 2/g f) (by
    intro f i hi y
    simp [g,Function.update_of_ne (by omega : 9 ≠ i)])
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ => ?_
  filter_upwards [e,knobs_large (by decide : 9 < 26) 0,knobs_large (by decide : 24 < 26) 0]
    with f hf hb ht
  have p : 0 < g f := by unfold g; positivity
  filter_upwards [eventually_ge_atTop (1/g f)] with β hβ
  intro _ _
  change 1 ≤ g f*β ∧ 2*(f 24)⁻¹ ≤ g f
  refine ⟨(div_le_iff₀' p).mp hβ,?_⟩
  rw [← div_eq_mul_inv,div_le_iff₀ ht]
  exact ((div_lt_iff₀' p).mp hf).le

theorem uniform_activation (tr : MidpointTransport) (bl : BrascampLieb) :
    ∃ B > 0, ∀ w, ∃ δ > 0, ∀ᶠ a in table w, ∀ (U : Correction) L,
      Regular a.η L U → ∀ k l : ℕ, k ≤ l → ∀ x ∈ FinVol.interval a.w,
      ∀ M, 8*2^l ≤ M → ListBound a U x δ M → ∀ n,
      Nonempty (Ensemble.Activation (model a M U k n x) (model a M U l n x)
        (B*sites M*(step a k l)^2)) := by
  obtain ⟨B,hB,H⟩ := activation tr bl
  refine ⟨B,hB,fun w => ?_⟩
  obtain ⟨δ,c,C,hd,hc,_,q⟩ := uniform_forms w
  refine ⟨δ,hd,?_⟩
  filter_upwards [q,activation_rate w hc] with a g r
  intro U L reg k l h x hx M hM hh n
  have le := one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n := l)
  have hm : 0 < M := by omega
  have p := g U L reg x hx M (by omega) hh
  exact H p h hM (by unfold startMass; positivity : 0 < startMass M) r.1 r.2 n _ _
    (p.model_eq hm k n).1 (p.model_eq hm l n).1

end Orient.Vib.Mod
